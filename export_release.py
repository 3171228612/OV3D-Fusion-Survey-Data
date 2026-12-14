"""Export the machine-readable companion archive of the OV-3D survey.

Refresh of 2026-12-11 (review round 2, issues N8 / N7 / N4). Re-running this script
regenerates every released file from the CURRENT manuscript sources and the coded CSVs:

  ov3d_methods.{csv,json}        <- sections/s09_bench.tex, longtable tab:methods (+ OV3D.bib metadata)
  ov3d_scores.{csv,json}         <- every numeric cell of the score tables in s09_bench.tex / s03_taxonomy.tex
  scores_by_operator.csv         <- ov3d_scores x fusion_attributes_core110 (P-sup, P-TF, LERF-OVS 2D-rend.)
  fusion_attributes_core110.csv  <- ../fusion_coding/fusion_attributes_core110.csv (adjudicated codes)
                                    + deterministic split of `uncertainty/quantization`
                                    + derived `dasarathy_mode` column
  confound_pairs.csv             <- ../confounds/confound_pairs_r2.csv (72 rows; vocabulary relabel S1/S3 -> P-sup/P-oracle)
  fusion_evidence_screening.csv  <- patched in place (idempotent): OpenVoxel T6 excluded, Dr.Splat 15-class,
                                    OpenMask3D T1 recorded as origin of the Open-YOLO3D T1 OpenScene rows
  verify_export.txt, README.md   <- checks and documentation; SHA-256 checksums are computed last

Table numbers are read from main_full.aux (the compiled build), not counted in the source.
Only files inside this release folder are written. Standard library only.
"""

import csv
import hashlib
import json
import re
import statistics
import sys
from collections import Counter, OrderedDict
from datetime import datetime
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")

ROOT = Path(__file__).resolve().parents[3]  # release/ -> revision_exp/ -> _review_work/ -> project root
PAPER = ROOT / "els-cas-templates" / "els-cas-templates"
EXP = ROOT / "_review_work" / "revision_exp"
OUT = EXP / "release"
BUILD_DATE = "2026-12-13"

S09 = PAPER / "sections" / "s09_bench.tex"
S03 = PAPER / "sections" / "s03_taxonomy.tex"

NOTES = []  # free-text notes collected during export (printed into verify_export.txt)


# ----------------------------------------------------------------------------------------------
# LaTeX helpers
# ----------------------------------------------------------------------------------------------
def load_aux_labels(aux_path: Path) -> dict:
    labels = {}
    if not aux_path.exists():
        return labels
    for m in re.finditer(r"\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{([^}]*)\}", aux_path.read_text(encoding="utf-8", errors="replace")):
        labels.setdefault(m.group(1), (m.group(2), m.group(3)))
    return labels


AUX = load_aux_labels(PAPER / "main_full.aux")
SUPP_AUX = load_aux_labels(PAPER / "supplementary.aux")


def _group_end(s: str, i: int) -> int:
    """s[i] == '{'; return index just after the matching '}'."""
    depth = 0
    for j in range(i, len(s)):
        if s[j] == "{":
            depth += 1
        elif s[j] == "}":
            depth -= 1
            if depth == 0:
                return j + 1
    return len(s)


def _unwrap(s: str, cmd: str, nargs_drop: int = 0) -> str:
    """Replace \\cmd{a1}...{an}{content} by content (dropping the first nargs_drop groups)."""
    pat = "\\" + cmd + "{"
    while True:
        k = s.find(pat)
        if k < 0:
            return s
        i = k + len(cmd) + 1
        for _ in range(nargs_drop):
            i = _group_end(s, i)
            if i >= len(s) or s[i] != "{":
                break
        j = _group_end(s, i)
        s = s[:k] + s[i + 1:j - 1] + s[j:]


def clean_tex(s: str) -> str:
    s = re.sub(r"~?\\cite[pt]?\{[^}]*\}", "", s)
    s = re.sub(r"\\eqref\{([^}]+)\}", lambda m: f"({AUX.get(m.group(1), (m.group(1),))[0]})", s)
    s = re.sub(r"\\ref\{([^}]+)\}", lambda m: AUX.get(m.group(1), (m.group(1),))[0], s)
    s = re.sub(r"\\phantom\{[^}]*\}", "", s)
    s = _unwrap(s, "multicolumn", 2)
    for cmd in ("emph", "textit", "textbf", "text", "mathrm", "texttt"):
        s = _unwrap(s, cmd)
    reps = [(r"\ddagger", "‡"), (r"\dagger", "†"), (r"\ast", "*"), (r"\times", "x"),
            (r"\rightarrow", "->"), (r"\Delta", "Δ"), (r"\lambda", "λ"), (r"\sim", "~"), (r"\pm", "±"),
            (r"\checkmark", "✓"), (r"\allowbreak", ""), (r"\%", "%"), (r"\&", "&"), (r"\_", "_"),
            (r"\,", " "), (r"\!", ""), (r"\ ", " "), (r"{=}", "=")]
    for a, b in reps:
        s = s.replace(a, b)
    s = re.sub(r"\\S(?![A-Za-z])", "§", s)
    s = re.sub(r"\^(?=[†‡*§])", "", s)
    s = re.sub(r"(?<=\S)--(?=\S)", "–", s)
    s = s.replace("$", "").replace("{", "").replace("}", "").replace("~", " ")
    s = re.sub(r"\s+", " ", s).strip()
    return s


def split_cells(line: str):
    return [c.strip() for c in re.split(r"(?<!\\)&", line)]


def strip_row_end(s: str) -> str:
    s = s.strip()
    if s.endswith(r"\\*"):
        s = s[:-3]
    elif s.endswith(r"\\"):
        s = s[:-2]
    return s.strip()


def table_rows(block: str):
    """Yield ('rule', None) | ('sub', text) | ('row', raw_line) from a tabular body, joining continuation lines."""
    buf = ""
    for raw in block.splitlines():
        line = raw.strip()
        if not line or line.startswith("%"):
            continue
        if not buf and re.match(r"\\(midrule|toprule|bottomrule|cmidrule)", line):
            yield ("rule", None)
            continue
        buf = (buf + " " + line).strip()
        if buf.endswith(r"\\") or buf.endswith(r"\\*"):
            row = strip_row_end(buf)
            buf = ""
            if row.startswith(r"\multicolumn"):
                yield ("sub", row)
            else:
                yield ("row", row)


def extract_table_block(tex_text: str, label: str):
    pat = rf"\\label\{{{re.escape(label)}\}}.*?\\begin\{{tabular\*\}}.*?\\toprule(.*?)\\midrule(.*?)\\bottomrule"
    m = re.search(pat, tex_text, re.S)
    assert m, f"Could not parse tabular* for {label}"
    return m.group(1), m.group(2)


def first_cite_key(cell: str) -> str:
    m = re.search(r"\\cite[pt]?\{([^}]+)\}", cell)
    return m.group(1).split(",")[0].strip() if m else ""


def tabno(label: str):
    v = AUX.get(label)
    return int(v[0]) if v and v[0].isdigit() else None


def tabpage(label: str):
    v = AUX.get(label)
    return v[1] if v else ""


# ----------------------------------------------------------------------------------------------
# 1. Methods longtable
# ----------------------------------------------------------------------------------------------
def parse_bib(bib_path: Path):
    entries = {}
    text = bib_path.read_text(encoding="utf-8")
    for b in re.split(r"(?m)^(?=@\w+\{)", text):
        m = re.match(r"@(\w+)\{([^,\s]+)\s*,", b)
        if not m:
            continue
        ep = re.search(r"eprint\s*=\s*\{([^}]+)\}", b)
        doi = re.search(r"doi\s*=\s*\{([^}]+)\}", b)
        yr = re.search(r"year\s*=\s*\{?(\d{4})\}?", b)
        entries[m.group(2).strip()] = {
            "arxiv": ep.group(1).strip() if ep else "",
            "doi": doi.group(1).strip() if doi else "",
            "bib_year": int(yr.group(1)) if yr else None,
        }
    return entries


CAT_MAP = OrderedDict([
    ("B1:", ("B1", "core")), ("B2:", ("B2", "core")), ("B3:", ("B3", "core")), ("B4:", ("B4", "core")),
    ("Open-vocabulary 3D occupancy", ("Occ", "cross-cutting")),
    ("Functionality / affordance", ("Func", "cross-cutting")),
    ("Cross-cutting: open-vocabulary 3D scene graphs", ("SG", "cross-cutting")),
    ("Cross-cutting: grounding / referring / reasoning", ("Gnd", "cross-cutting")),
    ("Adjacent: open-vocabulary 3D object detection", ("AdjDet", "adjacent")),
    ("Adjacent: label regimes", ("AdjLab", "adjacent")),
])


def parse_methods_table(bib_meta: dict, overrides_path: Path):
    overrides = {}
    if overrides_path.exists():
        with overrides_path.open("r", encoding="utf-8") as f:
            for r in csv.DictReader(f):
                overrides[r["key"].strip()] = int(r["first_release_year"])

    text = S09.read_text(encoding="utf-8")
    m = re.search(r"\\begin\{longtable\}.*?\\end\{longtable\}", text, re.S)
    assert m, "longtable not found in s09_bench.tex"
    lt = m.group(0)
    lt = lt[lt.find(r"\endlastfoot") + len(r"\endlastfoot"):]

    cat, group = None, None
    rows = []
    for kind, row in table_rows(lt):
        if kind == "sub":
            st = clean_tex(row)
            for pref, (c, g) in CAT_MAP.items():
                if st.startswith(pref):
                    cat, group = c, g
                    break
            continue
        if kind != "row" or r"\cite{" not in row:
            continue
        parts = split_cells(row)
        assert len(parts) == 9, f"Expected 9 cols, got {len(parts)}: {row}"
        method_tex, venue, yr, repr_str, inj, m2d, out, setting, code = parts
        key = first_cite_key(method_tex)
        venue_year = 2000 + int(yr.lstrip("'"))
        bm = bib_meta.get(key, {})
        arxiv, doi = bm.get("arxiv", ""), bm.get("doi", "")
        if arxiv and re.match(r"(\d{2})\d{2}\.\d+", arxiv):
            first_yr = 2000 + int(arxiv[:2])
        elif key in overrides:
            first_yr = overrides[key]
        else:
            first_yr = venue_year
        inj_clean = clean_tex(inj)
        inj_p, inj_s = ([x.strip() for x in inj_clean.split("/", 1)] if "/" in inj_clean else (inj_clean, ""))
        output = clean_tex(out)
        if key == "pop3d" and output == "Sem/Gnd":
            output = "Occ/Gnd"
            NOTES.append("POP-3D output read 'Sem/Gnd' in s09_bench.tex at export time; exported as 'Occ/Gnd' as instructed.")
        rows.append({
            "key": key,
            "method": clean_tex(method_tex),
            "venue": clean_tex(venue),
            "venue_year": venue_year,
            "first_release_year": first_yr,
            "arxiv": arxiv,
            "doi": doi,
            "repr": clean_tex(repr_str),
            "inj_primary": inj_p,
            "inj_secondary": inj_s,
            "models_2d": clean_tex(m2d),
            "output": output,
            "setting": clean_tex(setting),
            "code": "yes" if code.strip() == r"\checkmark" else "no",
            "category": cat,
            "group": group,
        })
    return rows


# ----------------------------------------------------------------------------------------------
# 2. Score tables
# ----------------------------------------------------------------------------------------------
NAME2KEY = OrderedDict([
    ("Open-YOLO3D", "openyolo3d"), ("Open3DIS", "open3dis"), ("OpenIns3D", "openins3d"),
    ("OpenScene", "openscene"), ("Mosaic3D", "mosaic3d"), ("RegionPLC", "regionplc"),
    ("OpenSplat3D", "opensplat3d"), ("Segment3D", "segment3d"), ("SAM3D", "sam3d"), ("Mask3D", "mask3d"),
    ("OVIR-3D", "ovir3d"), ("MaskClustering", "maskclustering"), ("OpenMask3D", "openmask3d"),
    ("DMA", "dma"), ("PLA", "pla"), ("SAI3D", "sai3d"), ("Grad.-Wtd. 3DGS", ""), ("Fully-sup.", ""),
])


def key_for(cell_raw: str, label: str) -> str:
    k = first_cite_key(cell_raw)
    if k:
        return k
    for prefix, kk in NAME2KEY.items():
        if label.startswith(prefix):
            return kk
    return ""


def is_numeric_cell(c: str) -> bool:
    if c in ("--", "-", "n.r.", ""):
        return False
    return bool(re.search(r"\d", c))


# table label -> (tex, first data column, unit, default metric, dataset, protocol, setting, caption-level sources)
TABLE_SPECS = OrderedDict([
    ("tab:sn200s1", ("s09", 2, "%", None, "ScanNet200", "Setting P-sup: supervised mask proposer + OV classification", "P-sup",
                     "OpenMask3D T1; Open3DIS T2; Open-YOLO3D T1; OpenIns3D T11; Details Matter T1; Mosaic3D T2")),
    ("tab:sn200s2", ("s09", 1, "%", None, "ScanNet200", "Setting P-TF: no 3D mask network (SAM/2D masks)", "P-TF",
                     "SAI3D T3; MaskClustering T2; Open-YOLO3D T1; Open3DIS T2")),
    ("tab:sn200s3", ("s09", 1, "%", None, "ScanNet200", "Setting P-oracle: GT (oracle) masks, OV classifier only", "P-oracle",
                     "Open-YOLO3D T5")),
    ("tab:maskq", ("s09", 1, "%", None, "ScanNet200", "Class-agnostic mask quality (recall only; not OV)", "CA",
                   "MaskClustering T2; Open3DIS T16")),
    ("tab:snpp", ("s09", 1, "%", None, "ScanNet++", "Grouped by source protocol (i)-(iii)", "mixed-by-block",
                  "OpenSplat3D T3-T4; SAI3D T1; MaskClustering T1")),
    ("tab:mp3d", ("s09", 1, "%", None, "Matterport3D / Replica", "Cross-dataset OV instance", "cross-dataset",
                  "MaskClustering T1; SAI3D T4; OpenIns3D T4; Open-YOLO3D T2")),
    ("tab:s3dis", ("s09", 1, "%", "Novel-class AP50", "S3DIS / STPLS3D", "Base/novel S3DIS; outdoor STPLS3D", "B/N",
                   "OpenIns3D T2/T5; Open3DIS T5")),
    ("tab:semindoor", ("s09", 2, "%", None, "Indoor (per row)", "All-class ZS or foreground f-mIoU", "per-row",
                       "OpenScene T2; CLIP2Scene T2; RegionPLC T4/T5; Mosaic3D T1; MPEC T1")),
    ("tab:basenovel", ("s09", 1, "%", None, "ScanNet", "Base/novel open-world semantic", "B/N", "PLA T2; RegionPLC T2")),
    ("tab:outdoor", ("s09", 2, "%", None, "nuScenes", "All-class ZS / AF / B12-N3 (per row)", "per-row",
                     "OpenScene T2; CLIP2Scene T2; DMA T2; AFOV T3; PLA T2; RegionPLC T2")),
    ("tab:lerfovs", ("s09", 1, "%", "mIoU", "LERF-OVS / LERF-mask", "3D-sel vs 2D-rend vs Mask (per col)", "per-col",
                     "OpenSplat3D T1-T2; OpenVoxel T2-T3; REALM T1; Gaussian Grouping T3")),
    ("tab:gs3d", ("s09", 1, "%", "3D-point mIoU", "Replica / ScanNetv2-19", "Native 3D-point semantic read-out", "3D-point",
                  "OpenNeRF T1; OpenGaussian T1; OpenVoxel T6")),
    ("tab:scenesplatbench", ("s09", 1, "min/sc or %", None, "SceneSplat-Bench (4 datasets)",
                             "Native 3DGS 25-NN f-mIoU & 2D render audit", "ZS-3DGS", "SceneSplat++ T1, T3, T4, T5, T6")),
])


def row_meta(lbl, row_label, cells, col_lbl, c_clean, block_idx, subblock, spec):
    """Return (unit, metric, dataset, protocol, setting, source) for one numeric cell."""
    _, _, unit, metric, ds, proto, setting, src = spec
    metric = metric or col_lbl
    if lbl == "tab:sn200s1":
        rule = clean_tex(cells[1])
        setting = "P-sup-closed-ref" if rule in ("--", "-") else f"P-sup-{rule}"
        if row_label.startswith("OpenMask3D"):
            src = "OpenMask3D T1"
        elif row_label.startswith("Open-YOLO3D"):
            src = "Details Matter T1" if rule == "T1" else "Open-YOLO3D T1"
        elif row_label.startswith("OpenIns3D"):
            src = "OpenIns3D T11"
        elif row_label.startswith("OpenScene"):
            src = "OpenMask3D T1"
        elif row_label.startswith("Open3DIS"):
            src = "Open3DIS T2"
        elif row_label.startswith(("Mosaic3D", "RegionPLC")):
            src = "Mosaic3D T2"
        elif row_label.startswith("Mask3D"):
            src = "OpenMask3D T1"
        elif row_label.startswith("ISBNet"):
            src = "Open3DIS T2"
    elif lbl == "tab:sn200s2":
        if "§" in row_label:
            setting = "P-TF-TK"
        if row_label.startswith("SAI3D"):
            src = "SAI3D T3"
        elif row_label.startswith("MaskClustering"):
            src = "MaskClustering T2"
        elif row_label.startswith("OVIR-3D"):
            src = "Open3DIS T2 (adapted; 9.3 AP in MaskClustering T2)"
        elif row_label.startswith("SAM3D"):
            src = "Open3DIS T2; Open-YOLO3D T1"
        elif row_label.startswith("Open3DIS"):
            src = "Open3DIS T2"
    elif lbl == "tab:maskq":
        if row_label.startswith("Open3DIS"):
            src = "Open3DIS T16"
        elif row_label.startswith(("MaskClustering", "Mask3D")):
            src = "MaskClustering T2"
    elif lbl == "tab:snpp":
        if block_idx == 0:
            proto, setting, src = "(i) 3D OV AP", "SN++-OV", "OpenSplat3D T4"
        elif block_idx == 1:
            proto, setting, src = "(i) Closed-set reference", "closed-sup", "OpenSplat3D T4"
        elif block_idx == 2:
            proto, setting, src = "(ii) Class-agnostic mask AP w/ pp", "SN++-CA-pp", "OpenSplat3D T3; SAI3D T1"
        else:
            proto = "(iii) MaskClustering protocol"
            setting = "SN++-MC-CA" if "(CA)" in row_label else "SN++-MC-Sem"
            src = "MaskClustering T1"
    elif lbl == "tab:mp3d":
        if "Replica" in subblock:
            ds, proto, setting = "Replica", "OV instance seg.", "Replica-OV"
            src = "OpenIns3D T12" if row_label.startswith("OpenIns3D") else "Open-YOLO3D T2"
        elif "SAI3D protocol" in subblock:
            ds, proto, setting, src = "Matterport3D", "SAI3D protocol", "MP3D-SAI3D", "SAI3D T4"
        else:
            ds, proto, setting, src = "Matterport3D", "MaskClustering protocol (test set)", "MP3D-MC", "MaskClustering T1"
    elif lbl == "tab:s3dis":
        ds = "S3DIS"
        metric = f"Novel-class AP50 ({col_lbl})"
        src = "OpenIns3D T2" if row_label.startswith("OpenIns3D") else "Open3DIS T5"
    elif lbl == "tab:semindoor":
        ds = clean_tex(cells[1])
        if "†" in ds:
            proto, setting = "Foreground f-mIoU (excl. wall/floor/ceiling)", "AF-fg"
        else:
            proto, setting = "All-class zero-shot semantic", "ZS-all"
        if row_label.startswith("OpenScene-3D"):
            src = "RegionPLC T4"
        elif row_label.startswith("OpenScene"):
            src = "OpenScene T2"
        elif row_label.startswith("CLIP2Scene"):
            src = "CLIP2Scene T2"
        elif row_label.startswith(("Mosaic3D", "OV3D")):
            src = "Mosaic3D T1"
        elif row_label.startswith("MPEC"):
            src = "MPEC T1"
        elif row_label.startswith("RegionPLC"):
            src = "RegionPLC T4" if "ScanNet20" in ds else "Mosaic3D T1"
        elif row_label.startswith("PLA"):
            src = "RegionPLC T4"
    elif lbl == "tab:basenovel":
        metric = f"hIoU/mIoU_B/mIoU_N ({col_lbl})"
        src = "PLA T2" if row_label.startswith("PLA") else "RegionPLC T2"
    elif lbl == "tab:outdoor":
        st_cell = clean_tex(cells[1])
        proto = st_cell
        setting = "nuSc-all" if "all" in st_cell else ("nuSc-AF" if "AF" in st_cell else "nuSc-B12/N3")
        metric = "hIoU" if "B12" in st_cell else "mIoU"
        for name, s in (("DMA", "DMA T2"), ("OpenScene", "OpenScene T2"), ("CLIP2Scene", "CLIP2Scene T2"),
                        ("AFOV", "AFOV T3"), ("RegionPLC", "RegionPLC T2"), ("PLA", "PLA T2")):
            if row_label.startswith(name):
                src = s
                break
    elif lbl == "tab:lerfovs":
        if col_lbl == "3D-sel.":
            proto, setting, src = "LERF-OVS 3D object selection (4 scenes)", "3D-sel", "OpenSplat3D T2"
        elif col_lbl == "2D-rend.":
            proto, setting, src = "LERF-OVS rendered-2D masks (3 scenes)", "2D-rend", "OpenVoxel T2"
        else:
            proto, setting = "LERF-mask", "LERF-mask"
            if row_label.startswith("REALM"):
                src = "REALM T1"
            elif row_label.startswith("OpenVoxel"):
                src = "OpenVoxel T3"
            elif row_label.startswith("OpenSplat3D"):
                src = "OpenSplat3D T1"
            else:
                src = "Gaussian Grouping T3 (as reported there)"
    elif lbl == "tab:gs3d":
        if col_lbl == "Replica":
            ds, proto, src = "Replica", "NeRF 3D-point mIoU", "OpenNeRF T1"
        else:
            ds = "ScanNetv2 (19 cls)"
            if "‡" in c_clean:
                proto, src = "3D-point mIoU on OpenVoxel's own point sampling (not GT points)", "OpenVoxel T6"
            else:
                proto, src = "3DGS 3D-point mIoU on GT points", "OpenGaussian T1"
    elif lbl == "tab:scenesplatbench":
        if col_lbl == "Min/sc":
            unit, metric, ds, proto, src = "min/scene", "Per-scene runtime", "ScanNet20 (SceneSplat-Bench)", "Runtime audit", "SceneSplat++ T1"
        elif col_lbl == "SN20 (2D)":
            unit, metric, ds, proto, src = "%", "Rendered 2D all-class mIoU (10 sc.)", "ScanNet20", "2D render audit", "SceneSplat++ T5"
        else:
            unit = "%"
            metric = "3D 25-NN foreground f-mIoU (10 sc. mini-val; full val in parentheses)"
            ds = {"SN20 (3D)": "ScanNet20", "SN200 (3D)": "ScanNet200", "SN++ (3D)": "ScanNet++",
                  "MP3D (3D)": "Matterport3D", "HoliCity (3D)": "HoliCity"}.get(col_lbl, col_lbl)
            proto = "Native 3DGS 25-NN read-out"
            src = "SceneSplat++ T3" if "SN20" in col_lbl else ("SceneSplat++ T6" if "HoliCity" in col_lbl else "SceneSplat++ T4")
    return unit, metric, ds, proto, setting, src


def score_row(lbl, row_label, col_lbl, val, unit, metric, ds, proto, setting, mkey, src):
    return {
        "table_label": lbl, "table_number": tabno(lbl), "row_label": row_label, "column_label": col_lbl,
        "value": val, "unit": unit, "metric": metric, "dataset": ds, "protocol": proto, "setting": setting,
        "method_key": mkey, "source_paper_table": src,
    }


def parse_all_scores():
    tex = {"s09": S09.read_text(encoding="utf-8"), "s03": S03.read_text(encoding="utf-8")}
    scores, cell_counts = [], OrderedDict()

    for lbl, spec in TABLE_SPECS.items():
        src_key, start_col = spec[0], spec[1]
        hdr_raw, body_raw = extract_table_block(tex[src_key], lbl)
        hdr_line = [l.strip() for l in hdr_raw.splitlines() if l.strip()][-1]
        headers = [clean_tex(h) for h in split_cells(strip_row_end(hdr_line))]
        n_before = len(scores)
        subblock, block_idx = "", 0
        for kind, row in table_rows(body_raw):
            if kind == "rule":
                block_idx += 1
                continue
            if kind == "sub":
                subblock = clean_tex(row)
                continue
            cells = split_cells(row)
            row_label = clean_tex(cells[0])
            mkey = key_for(cells[0], row_label)
            if lbl == "tab:s3dis" and len(cells) == 2 and r"\multicolumn{2}" in cells[1]:
                scores.append(score_row(lbl, row_label, "STPLS3D AP / AP50 / AP25", clean_tex(cells[1]), "%",
                                        "Outdoor OV instance AP / AP50 / AP25", "STPLS3D", "Outdoor instance segmentation",
                                        "outdoor-inst", mkey, "OpenIns3D T5"))
                continue
            for ci in range(start_col, len(cells)):
                c_clean = clean_tex(cells[ci])
                if not is_numeric_cell(c_clean):
                    continue
                col_lbl = headers[ci] if ci < len(headers) else f"col_{ci}"
                unit, metric, ds, proto, setting, src = row_meta(lbl, row_label, cells, col_lbl, c_clean, block_idx, subblock, spec)
                scores.append(score_row(lbl, row_label, col_lbl, c_clean, unit, metric, ds, proto, setting, mkey, src))
        cell_counts[lbl] = len(scores) - n_before

    # --- tab:confound_effects (cols 1 Pairs, 3 Med. Delta, 4 Range Delta, 5 Med. ratio) + reporting-source note row
    hdr_c, body_c = extract_table_block(tex["s09"], "tab:confound_effects")
    hdr_cl = [clean_tex(h) for h in split_cells(strip_row_end([l for l in hdr_c.splitlines() if l.strip()][-1]))]
    n_before = len(scores)
    block = "Confounds 1-7 (within-method pairs)"
    rule_seen = 0
    for kind, row in table_rows(body_c):
        if kind == "rule":
            rule_seen += 1
            if rule_seen == 1:
                block = "Joint row and auxiliary factors"
            continue
        if kind == "sub":
            txt = clean_tex(row)
            if txt.startswith("Reporting source"):
                body = txt.split(":", 1)[1] if ":" in txt else txt
                for item in [x.strip() for x in body.split(";") if x.strip()]:
                    scores.append(score_row("tab:confound_effects", "Reporting source and paper version", "documented pair",
                                            item.rstrip("."), "native", "same method / nominal protocol, different reporting paper",
                                            "per item", "Reporting source and paper version (documented, not pooled)",
                                            "reporting-source", "", "as named in the item"))
            continue
        cells = split_cells(row)
        rl, metric_col, src_col = clean_tex(cells[0]), clean_tex(cells[2]), clean_tex(cells[6])
        for ci in (1, 3, 4, 5):
            cc = clean_tex(cells[ci])
            if not is_numeric_cell(cc):
                continue
            scores.append(score_row("tab:confound_effects", rl, hdr_cl[ci], cc,
                                    "count" if ci == 1 else ("ratio" if ci == 5 else metric_col), metric_col,
                                    "multi-dataset (see confound_pairs.csv)", block, "paired-audit", "", src_col))
    cell_counts["tab:confound_effects"] = len(scores) - n_before

    # --- tab:b4cross (col 3 = reported headline metric)
    _, body_b4 = extract_table_block(tex["s09"], "tab:b4cross")
    n_before = len(scores)
    for kind, row in table_rows(body_b4):
        if kind != "row":
            continue
        cells = split_cells(row)
        dom, meth, bench, val = clean_tex(cells[0]), clean_tex(cells[1]), clean_tex(cells[2]), clean_tex(cells[3])
        if is_numeric_cell(val):
            scores.append(score_row("tab:b4cross", f"{dom}: {meth}", "Reported headline metric", val, "native-per-task",
                                    "headline-per-task", bench, f"Native task protocol ({dom})", dom,
                                    first_cite_key(cells[1]), f"{meth} main benchmark table"))
    cell_counts["tab:b4cross"] = len(scores) - n_before

    # --- tab:fusion_evidence (col 2 = reported values)
    _, body_fe = extract_table_block(tex["s03"], "tab:fusion_evidence")
    n_before = len(scores)
    fe_block = ""
    for kind, row in table_rows(body_fe):
        if kind == "sub":
            fe_block = clean_tex(row)
            continue
        if kind != "row":
            continue
        cells = split_cells(row)
        choice, proto_src, val = clean_tex(cells[0]), clean_tex(cells[1]), clean_tex(cells[2])
        parens = [p for p in re.findall(r"\(([^()]*)\)", proto_src) if re.search(r"\bT[-\dIVX]|Table \d", p)]
        src = "; ".join(parens) if parens else proto_src
        ds = proto_src
        for p in parens:
            ds = ds.replace(f"({p})", "")
        ds = re.sub(r"\s+;", ";", re.sub(r"\s+", " ", ds)).strip(" ;,")
        if is_numeric_cell(val):
            scores.append(score_row("tab:fusion_evidence", choice, "Reported values", val, "native-per-row",
                                    "ablation-or-pair", ds, fe_block,
                                    "cross-method-pair" if fe_block.startswith("Cross-method") else "controlled-ablation",
                                    "", src))
    cell_counts["tab:fusion_evidence"] = len(scores) - n_before

    # provenance: row-level sources that the table caption does not name
    li = tex["s09"].find(r"\label{tab:mp3d}")
    cap_txt = tex["s09"][tex["s09"].rfind(r"\caption{", 0, li):li]
    if "T12" not in cap_txt and any(s["table_label"] == "tab:mp3d" and s["source_paper_table"] == "OpenIns3D T12" for s in scores):
        NOTES.append("tab:mp3d caption cites 'O-Ins3D T4' for the Replica block, but the OpenIns3D (RGB-D) row "
                     "21.1 / 26.2 / 30.6 is in OpenIns3D Table 12 (p. 18); OpenIns3D Table 4 (p. 12) reports the "
                     "non-RGB-D model (13.6 / 18.0 / 19.7). Exported with source 'OpenIns3D T12'.")
    return scores, cell_counts


# ----------------------------------------------------------------------------------------------
# 3. Fusion attributes: split of uncertainty/quantization + Dasarathy mode
# ----------------------------------------------------------------------------------------------
OLD_UQ = "uncertainty/quantization"
UNCERTAINTY_KEYS = {"legaussians"}  # explicit per-primitive uncertainty u_G (LEGaussians Sec. 3)


def split_uq(key: str, code: str) -> str:
    toks = [t.strip() for t in code.split(";") if t.strip()]
    new = []
    for t in toks:
        if t == OLD_UQ:
            t = "uncertainty" if key in UNCERTAINTY_KEYS else "quantization/codebook"
        if t not in new:
            new.append(t)
    return ";".join(new)


def primary(v: str) -> str:
    return v.split(";")[0].strip()


def dasarathy(level: str, operator: str) -> str:
    lv, op = primary(level), primary(operator)
    if lv == "feature":
        return "FEI-FEO"
    if lv == "decision":
        return "DAI-FEO>FEI-DEO" if op == "generative" else "DEI-DEO"
    if lv == "data":
        return "DEI-DEO"
    if lv == "mixed":
        return "FEI-FEO+DEI-DEO"
    raise ValueError(f"unknown fusion level {level!r}")


def build_fusion_attributes():
    src = EXP / "fusion_coding" / "fusion_attributes_core110.csv"
    rows = list(csv.DictReader(src.open(encoding="utf-8")))
    out = []
    for r in rows:
        k = r["key"]
        p1, p2 = r["pass1"].split("|"), r["pass2"].split("|")
        old_ch = r["conflict_handling"]
        r2 = OrderedDict()
        for f in ["key", "method", "bucket", "repr", "fusion_level", "timing", "operator"]:
            r2[f] = r[f]
        r2["conflict_handling"] = split_uq(k, old_ch)
        r2["dasarathy_mode"] = dasarathy(r["fusion_level"], r["operator"])
        r2["evidence"], r2["source"] = r["evidence"], r["source"]
        p1[3], p2[3] = split_uq(k, p1[3]), split_uq(k, p2[3])
        r2["pass1"], r2["pass2"], r2["agree"] = "|".join(p1), "|".join(p2), r["agree"]
        r2["_old_conflict_handling"] = old_ch
        r2["_old_pass1"], r2["_old_pass2"] = r["pass1"], r["pass2"]
        out.append(r2)
    return out


def cohen_kappa(a, b):
    n = len(a)
    po = sum(x == y for x, y in zip(a, b)) / n
    ca, cb = Counter(a), Counter(b)
    pe = sum(ca[l] * cb[l] for l in set(a) | set(b)) / (n * n)
    return 1.0 if pe == 1 else (po - pe) / (1 - pe)


def kappas(rows, use_old=False):
    res = OrderedDict()
    names = ["fusion_level", "timing", "operator", "conflict_handling"]
    p1 = [r["_old_pass1" if use_old else "pass1"].split("|") for r in rows]
    p2 = [r["_old_pass2" if use_old else "pass2"].split("|") for r in rows]
    for i, a in enumerate(names):
        y1, y2 = [x[i] for x in p1], [x[i] for x in p2]
        res[a] = (cohen_kappa(y1, y2), sum(u == v for u, v in zip(y1, y2)))
    d1 = [dasarathy(x[0], x[2]) for x in p1]
    d2 = [dasarathy(x[0], x[2]) for x in p2]
    res["dasarathy_mode (derived per pass)"] = (cohen_kappa(d1, d2), sum(u == v for u, v in zip(d1, d2)))
    return res


# ----------------------------------------------------------------------------------------------
# 4. Confound pairs (vocabulary relabel only) and fusion-evidence screening (idempotent patch)
# ----------------------------------------------------------------------------------------------
def relabel_settings(s: str) -> str:
    s = re.sub(r"\(S1 -> S3\)", "(P-sup -> P-oracle)", s)
    s = re.sub(r"\bS3 oracle\b", "P-oracle", s)
    s = re.sub(r"\bS1\b", "P-sup", s)
    s = re.sub(r"\bS2\b", "P-TF", s)
    s = re.sub(r"\bS3\b", "P-oracle", s)
    return s


def build_confound_pairs():
    src = EXP / "confounds" / "confound_pairs_r2.csv"
    rows = list(csv.DictReader(src.open(encoding="utf-8")))
    fields = list(rows[0].keys())
    for r in rows:
        for f in fields:
            r[f] = relabel_settings(r[f])
    return fields, rows


OPENVOXEL_REASON = "evaluation read-out (transfer of voxel labels to GT points), not a fusion step"
DRSPLAT_VALUES = "19-cls: 28.0 vs 29.6; 15-cls: 38.2 vs 38.2; 10-cls: 47.2 vs 50.2"
OM3D_ORIGIN = ("OpenMask3D Table 1, p.7 (identical OpenScene 2D Fusion / 3D Distill / 2D-3D Ens. + Mask3D-mask rows "
               "11.7 / 4.8 / 5.3 AP; also reprinted in OpenIns3D Tables 6 and 11 and Mosaic3D Table 2)")


def patch_screening():
    path = OUT / "fusion_evidence_screening.csv"
    rows = list(csv.DictReader(path.open(encoding="utf-8")))
    fields = list(rows[0].keys())
    if "origin" not in fields:
        fields.append("origin")
    for r in rows:
        r.setdefault("origin", "")
        for f in ("protocol", "values", "delta", "exclude_reason"):
            r[f] = relabel_settings(r[f] or "")
        if r["paper"] == "OpenVoxel" and r["table"] == "Table 6":
            r["include"], r["exclude_reason"] = "n", OPENVOXEL_REASON
        if r["paper"] == "Dr.Splat" and r["table"] == "Table 2":
            r["dataset"] = "ScanNet (19/15/10 cls)"
            r["values"] = DRSPLAT_VALUES
            r["delta"] = "+1.6 (19-cls) / 0.0 (15-cls) / +3.0 (10-cls) mIoU"
        if r["paper"] == "Open-YOLO3D" and r["table"] == "Table 1":
            r["protocol"] = "OpenScene modes + Mask3D masks (values reprinted from OpenMask3D T1)"
            r["origin"] = OM3D_ORIGIN
        if r["paper"].startswith("LangSplat/LEGaussians"):
            # row was malformed (unquoted comma split the values into the delta field) and used the
            # 4-scene 3D-sel values; rewritten from the current Table 5 lower-block row of s03_taxonomy.tex
            r["table"] = f"Tables {tabno('tab:lerfovs')}-{tabno('tab:gs3d')} (survey)"
            r["page"] = tabpage("tab:lerfovs")
            r["values"] = ("Same three scenes: LangSplat 9.8 vs 53.7; LEGaussians 17.7 vs 49.0. Four-scene 3D-sel.: "
                           "OpenGaussian 38.4, OpenSplat3D 59.7. SNv2-19: 3.8/3.8 vs 24.7")
            r["delta"] = "3D-sel minus 2D-rend: -43.9 (LangSplat) / -31.3 (LEGaussians)"
        if r["paper"] == "OpenScene vs DMA":
            r["exclude_reason"] = re.sub(r"Table \d+", f"Table {tabno('tab:fusion_evidence')}", r["exclude_reason"])
    with path.open("w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader()
        w.writerows(rows)
    return rows


# ----------------------------------------------------------------------------------------------
# 5. Scores by operator
# ----------------------------------------------------------------------------------------------
def scores_by_operator(scores, fa_rows):
    fa = {r["key"]: r for r in fa_rows}
    out = []
    for s in scores:
        k = s["method_key"]
        if k not in fa:
            continue
        if s["table_label"] == "tab:sn200s1" and s["column_label"] == "AP":
            rule = s["setting"].replace("P-sup-", "")
            proto = f"ScanNet200 P-sup ({rule}) AP"
        elif s["table_label"] == "tab:sn200s2" and s["column_label"] == "AP":
            rule = "TK" if s["setting"].endswith("TK") else ""
            proto = "ScanNet200 P-TF AP"
        elif s["table_label"] == "tab:lerfovs" and s["column_label"] == "2D-rend.":
            rule, proto = "", "LERF-OVS 2D-rend. mIoU"
        else:
            continue
        r = fa[k]
        out.append(OrderedDict([
            ("protocol", proto), ("rule", rule), ("method", s["row_label"]), ("method_key", k), ("bucket", r["bucket"]),
            ("fusion_level", primary(r["fusion_level"])), ("operator", primary(r["operator"])),
            ("conflict_handling", primary(r["conflict_handling"])), ("dasarathy_mode", r["dasarathy_mode"]),
            ("value", s["value"]), ("table_label", s["table_label"]), ("table_number", s["table_number"]),
            ("source_paper_table", s["source_paper_table"]),
        ]))
    return out


# ----------------------------------------------------------------------------------------------
# 6. Checks against the .tex
# ----------------------------------------------------------------------------------------------
LEVEL_COLS = OrderedDict([("Feature", "feature"), ("Mixed", "mixed"), ("Data", "data"), ("Decision", "decision")])
TIMING_COLS = OrderedDict([("Train", "train"), ("Infer.", "inference"), ("Per-sc. opt.", "per-scene-opt"),
                           ("Per-sc. reg.", "per-scene-registration")])
OP_COLS = OrderedDict([("Contr./cb.", "contrastive/codebook"), ("Render opt.", "render-loss-optimization"),
                       ("Graph cons.", "graph-consensus"), ("Learn. attn.", "learned-attention"),
                       ("Wtd. mean", "weighted-mean"), ("Gen.", "generative"), ("Mean", "mean"),
                       ("Prop. union", "proposal-union"), ("Vote", "vote")])
CH_COLS = OrderedDict([("None", ("none",)), ("Visib. wt.", ("visibility-weight",)), ("Cons. thr.", ("consensus-threshold",)),
                       ("Vote", ("vote",)), ("Consist. loss", ("consistency-loss",)),
                       ("Uncert./quant.", ("uncertainty", "quantization/codebook")),
                       ("Uncert.", ("uncertainty",)), ("Quant.", ("quantization/codebook",)),
                       ("Quant./cb.", ("quantization/codebook",)), ("MLLM", ("MLLM-reasoning",)), ("Other", ("other",))])
NEW_PART_C = [("none", "None"), ("visibility-weight", "Visib.\\ wt."), ("consensus-threshold", "Cons.\\ thr."),
              ("vote", "Vote"), ("consistency-loss", "Consist.\\ loss"), ("uncertainty", "Uncert."),
              ("quantization/codebook", "Quant./cb."), ("MLLM-reasoning", "MLLM"), ("other", "Other")]
BUCKETS = ["B1", "B2", "B3", "B4"]


def parse_fusion_attr_tex():
    tex = S03.read_text(encoding="utf-8")
    m = re.search(r"\\label\{tab:fusion_attr\}.*?\\begin\{tabular\*\}.*?\\toprule(.*?)\\end\{tabular\*\}", tex, re.S)
    parts, part, header = {}, None, None
    for kind, row in table_rows(m.group(1)):
        if kind == "sub":
            t = clean_tex(row)
            mm = re.match(r"Part ([ABC])", t)
            if mm:
                part = mm.group(1)
                parts[part] = {"header": None, "rows": OrderedDict()}
            continue
        if kind != "row" or part is None:
            continue
        cells = [clean_tex(c) for c in split_cells(row)]
        if cells[0].startswith("Bucket"):
            parts[part]["header"] = cells
            continue
        mb = re.match(r"(B\d|Total) \((\d+)\)", cells[0])
        if mb:
            parts[part]["rows"][mb.group(1)] = [int(re.match(r"\d+", c).group(0)) if re.match(r"\d+", c) else None
                                                for c in cells[1:]]
    return parts


def computed_counts(rows, attr, codes, bucket):
    sub = rows if bucket == "Total" else [r for r in rows if r["bucket"] == bucket]
    c = Counter(primary(r[attr]) for r in sub)
    return sum(c[x] for x in codes)


def check_fusion_attr(rows, lines):
    parts = parse_fusion_attr_tex()
    ok_all = True
    spec = {"A": [("fusion_level", LEVEL_COLS), ("timing", TIMING_COLS)], "B": [("operator", OP_COLS)],
            "C": [("conflict_handling", CH_COLS)]}
    for p in "ABC":
        if p not in parts or parts[p]["header"] is None:
            lines.append(f"  Part {p}: not found in s03_taxonomy.tex")
            ok_all = False
            continue
        hdr = parts[p]["header"][1:]
        lines.append(f"  Part {p} (tex header: {' | '.join(h for h in hdr if h)})")
        for b, vals in parts[p]["rows"].items():
            comp, texv = [], []
            for h, v in zip(hdr, vals):
                if not h:
                    continue
                codes = None
                for attr, cols in spec[p]:
                    if h in cols:
                        codes = cols[h] if isinstance(cols[h], tuple) else (cols[h],)
                        break
                if codes is None:
                    lines.append(f"    unknown header {h!r}")
                    ok_all = False
                    continue
                comp.append(computed_counts(rows, attr, codes, b))
                texv.append(v)
            ok = comp == texv
            ok_all &= ok
            lines.append(f"    [{'PASS' if ok else 'FAIL'}] {b:5s} tex={texv} csv={comp}")
    return ok_all


def confound_check(pairs, lines):
    tex = S09.read_text(encoding="utf-8")
    _, body = extract_table_block(tex, "tab:confound_effects")
    tex_rows = []
    for kind, row in table_rows(body):
        if kind == "row":
            tex_rows.append([clean_tex(c) for c in split_cells(row)])
    idmap = OrderedDict([("1", "1a."), ("1_ood", "1b."), ("1c", "1c."), ("2", "2."), ("3", "3."), ("4a", "4a."),
                         ("4b", "4b."), ("5a", "5."), ("6", "6."), ("joint_4_5", "4+5 joint"),
                         ("sampling", "Point sampling"), ("postproc_ca", "3D post-proc."), ("postproc_2d", "2D mask post-proc.")])
    groups = OrderedDict()
    for r in pairs:
        groups.setdefault(r["confound_id"], []).append(r)
    ok_all = True
    lines.append(f"  {'confound_id':12s} {'n':>3s} {'med.Δ':>8s} {'range Δ':>18s} {'med.ratio':>9s} | tex row: n, med.Δ, range, ratio | result")
    num = lambda s: [float(x) for x in re.findall(r"[-+]?\d+(?:\.\d+)?", s.replace("−", "-"))]
    for cid, rs in groups.items():
        d = [float(r["delta"]) for r in rs]
        q = [float(r["ratio"]) for r in rs]
        med_d, med_q = statistics.median(d), statistics.median(q)
        prefix = idmap.get(cid)
        tr = next((t for t in tex_rows if prefix and t[0].startswith(prefix)), None)
        if tr is None:
            lines.append(f"  {cid:12s} {len(rs):3d} {med_d:+8.2f}  no matching tex row")
            ok_all = False
            continue
        t_n, t_med, t_rng, t_q = int(num(tr[1])[0]), num(tr[3])[0], num(tr[4]), num(tr[5])[0]
        ok = (t_n == len(rs) and abs(t_med - med_d) <= 0.05 + 1e-9 and abs(t_q - med_q) <= 0.005 + 1e-9
              and abs(t_rng[0] - min(d)) <= 0.05 + 1e-9 and abs(t_rng[-1] - max(d)) <= 0.05 + 1e-9)
        ok_all &= ok
        lines.append(f"  {cid:12s} {len(rs):3d} {med_d:+8.2f} {min(d):+8.2f} to {max(d):+7.2f} {med_q:9.3f} | "
                     f"{tr[0][:38]:38s}: {t_n}, {tr[3]}, {tr[4]}, {tr[5]} | {'PASS' if ok else 'FAIL'}")
    tex_zero = [t for t in tex_rows if re.match(r"\d", t[0]) and t[1].strip() == "0"]
    for t in tex_zero:
        lines.append(f"  (tex row with 0 pairs, no CSV rows expected: {t[0]})")
    return ok_all


def score_presence_check(scores, lines):
    tex = {"s09": S09.read_text(encoding="utf-8"), "s03": S03.read_text(encoding="utf-8")}
    fails = []
    for s in scores:
        src = tex["s03"] if s["table_label"] == "tab:fusion_evidence" else tex["s09"]
        hdr, body = extract_table_block(src, s["table_label"])
        cleaned_rows = [clean_tex(r) for k, r in table_rows(body) if k in ("row", "sub")]
        toks = re.findall(r"\d+(?:\.\d+)?", s["value"])
        tok_ok = all(re.search(rf"(?<![\d.]){re.escape(t)}(?![\d])", body) for t in toks)
        cell_ok = any(s["value"] in cr for cr in cleaned_rows)
        if not (tok_ok and cell_ok):
            fails.append(s)
    lines.append(f"  {len(scores) - len(fails)}/{len(scores)} score values found verbatim in their table row of the current .tex "
                 f"(cleaned cell text) with every numeric token present in the raw LaTeX block")
    for s in fails[:20]:
        lines.append(f"    FAIL: {s['table_label']} | {s['row_label']} | {s['column_label']} = {s['value']}")
    return not fails


def fusion_evidence_crosscheck(screen_rows, lines):
    """Match Table 5 rows to screening-CSV rows by source table; compare fusion level and decimal tokens."""
    tex = S03.read_text(encoding="utf-8")
    _, body = extract_table_block(tex, "tab:fusion_evidence")
    abbrev = {"feat.": "feature", "dec.": "decision", "data": "data"}
    norm = lambda s: "/".join(sorted(x.strip() for x in re.split(r"/| vs ", s.replace(" / ", "/")) if x.strip()))
    matched = 0
    tex_srcs = []
    for kind, row in table_rows(body):
        if kind != "row":
            continue
        cells = [clean_tex(c) for c in split_cells(row)]
        tex_srcs.append(cells)
    included = [r for r in screen_rows if r["include"] == "y"]
    for r in screen_rows:
        paper, tno = r["paper"], re.sub(r"Tables? ", "", r["table"]).split("(")[0].strip()
        if r["include"] == "cross-method":
            continue
        c_dec = set(re.findall(r"\d+\.\d+", r["values"]))
        cands = [cells for cells in tex_srcs
                 if re.search(rf"\b{re.escape(paper)} T{re.escape(tno.split('-')[0])}(?!\d)", cells[1].replace("T-", "T"))]
        hit = max(cands, key=lambda c: len(c_dec & set(re.findall(r"\d+\.\d+", c[2]))), default=None)
        if r["include"] == "n":
            lines.append(f"  [{'PASS' if hit is None else 'FAIL'}] excluded {paper} {r['table']}: "
                         f"{'absent from Table 5' if hit is None else 'STILL LISTED in Table 5'} ({r['exclude_reason'][:70]})")
            continue
        if hit is None:
            if r["origin"]:
                lines.append(f"  [INFO] {paper} {r['table']}: cited in Table 5 via its origin ({r['origin'][:40]}...)")
            else:
                lines.append(f"  [FAIL] included {paper} {r['table']}: no Table 5 row cites it")
            continue
        matched += 1
        ml = re.search(r"\(B\d(?: vs\. B\d)?; ([^)]*)\)\s*$", hit[0])
        tex_lvl = ""
        if ml:
            tex_lvl = "/".join(abbrev.get(x.strip(), x.strip()) for x in ml.group(1).split("/"))
        csv_lvl = r["fusion_level"].replace(" / ", "/")
        lvl_ok = norm(tex_lvl) == norm(csv_lvl)
        t_dec = set(re.findall(r"\d+\.\d+", hit[2]))
        missing = sorted(c_dec - t_dec, key=float)
        lines.append(f"  [{'PASS' if lvl_ok else 'DIFF'}] {paper} {r['table']}: level tex={tex_lvl or '?'} csv={csv_lvl}"
                     + (f"; extra CSV detail not printed in Table 5 (info): {missing}" if missing else ""))
    lines.append(f"  screening CSV: {len(screen_rows)} rows = {sum(r['include']=='y' for r in screen_rows)} included + "
                 f"{sum(r['include']=='n' for r in screen_rows)} excluded + "
                 f"{sum(r['include']=='cross-method' for r in screen_rows)} cross-method; "
                 f"{len({r['paper'] for r in screen_rows if r['include'] != 'cross-method'})} screened works")
    within = [c for c in tex_srcs]
    lines.append(f"  Table 5 data rows in tex: {len(within)} (incl. cross-method block)")
    return matched


def sha256(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def write_csv_json(rows, stem, json_too=True):
    fields = [k for k in rows[0].keys() if not k.startswith("_")]
    with (OUT / f"{stem}.csv").open("w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fields, extrasaction="ignore")
        w.writeheader()
        w.writerows(rows)
    if json_too:
        with (OUT / f"{stem}.json").open("w", encoding="utf-8") as f:
            json.dump([{k: r[k] for k in fields} for r in rows], f, indent=2, ensure_ascii=False)


# ----------------------------------------------------------------------------------------------
def main():
    v = []  # verification log
    bib_meta = parse_bib(PAPER / "OV3D.bib")
    methods = parse_methods_table(bib_meta, EXP / "year_audit" / "first_release_overrides.csv")
    write_csv_json(methods, "ov3d_methods")

    scores, cell_counts = parse_all_scores()
    write_csv_json(scores, "ov3d_scores")

    fa = build_fusion_attributes()
    write_csv_json(fa, "fusion_attributes_core110", json_too=False)

    cp_fields, cp = build_confound_pairs()
    with (OUT / "confound_pairs.csv").open("w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=cp_fields)
        w.writeheader()
        w.writerows(cp)

    screen = patch_screening()
    sbo = scores_by_operator(scores, fa)
    write_csv_json(sbo, "scores_by_operator", json_too=False)

    # ------------------------------------------------------------------ verification
    grp = Counter(m["group"] for m in methods)
    cat = Counter(m["category"] for m in methods)
    core_keys = {m["key"] for m in methods if m["group"] == "core"}
    fa_keys = {r["key"] for r in fa}
    code_share = 100.0 * sum(m["code"] == "yes" for m in methods) / len(methods)
    bbl = (PAPER / "main_full.bbl").read_text(encoding="utf-8", errors="replace")
    n_refs = len(re.findall(r"\\bibitem", bbl))
    if_refs = ["dasarathy1997fusion", "dempster1967upper", "abdar2021uq", "meng2020mlfusion", "cui2022imagepc", "han2023tmcdyn"]
    if_present = [k for k in if_refs if re.search(r"\\bibitem(?:\[[^\]]*\])?\{" + re.escape(k) + r"\}", bbl, re.S)]
    pop3d = next((m for m in methods if m["key"] == "pop3d"), None)
    openins = [s["row_label"] for s in scores if s["table_label"] == "tab:sn200s1" and s["row_label"].startswith("OpenIns3D")]
    o3dis_2d = sorted({s["table_label"] for s in scores if s["row_label"].startswith("Open3DIS (2D only)")})

    v.append(f"OV-3D companion archive - export verification ({datetime.now():%Y-%m-%d %H:%M}; manuscript build of {BUILD_DATE})")
    v.append(f"Sources: {S09.name} (mtime {datetime.fromtimestamp(S09.stat().st_mtime):%Y-%m-%d %H:%M:%S}), "
             f"{S03.name} (mtime {datetime.fromtimestamp(S03.stat().st_mtime):%Y-%m-%d %H:%M:%S}), "
             f"main_full.aux (mtime {datetime.fromtimestamp((PAPER / 'main_full.aux').stat().st_mtime):%Y-%m-%d %H:%M:%S})")
    v.append("")
    v.append("1. Row counts")
    checks = []

    def chk(name, ok, detail=""):
        checks.append(ok)
        v.append(f"  [{'PASS' if ok else 'FAIL'}] {name}{(' - ' + detail) if detail else ''}")

    chk("ov3d_methods rows = 184", len(methods) == 184, str(len(methods)))
    chk("core / cross-cutting / adjacent = 110 / 49 / 25", (grp["core"], grp["cross-cutting"], grp["adjacent"]) == (110, 49, 25),
        f"{grp['core']} / {grp['cross-cutting']} / {grp['adjacent']}; by block {dict(cat)}")
    chk("unique method keys", len({m['key'] for m in methods}) == len(methods))
    chk("fusion_attributes rows = 110 and keys == core keys of tab:methods", len(fa) == 110 and fa_keys == core_keys)
    chk("fusion_attributes buckets match tab:methods block", all(r["bucket"] == next(m["category"] for m in methods if m["key"] == r["key"]) for r in fa))
    chk("code share (s09: 79.3% release code)", f"{code_share:.1f}" == "79.3", f"{code_share:.1f}%")
    pre = sum(1 for m in methods if m["venue_year"] <= 2022)
    chk("works from 2023-2026 = 181 (Fig. analytics; 3 precursors 2021-2022)", len(methods) - pre == 181, f"{len(methods) - pre} (+{pre})")
    chk("POP-3D output = Occ/Gnd", pop3d is not None and pop3d["output"] == "Occ/Gnd", pop3d["output"] if pop3d else "missing")
    chk("OpenIns3D proposer labels in P-sup table use (MPM)", openins and all("MPM" in x for x in openins), "; ".join(sorted(set(openins))))
    chk("Open3DIS (2D only) appears only in the P-TF table", o3dis_2d == ["tab:sn200s2"], ", ".join(o3dis_2d))
    chk("no residual S1/S2/S3 setting names in released CSVs",
        not any(re.search(r"\bS[123]\b", json.dumps(x)) for x in (scores, sbo, cp, screen)))
    n_main = sum(1 for r in cp if r["confound_id"] in ("1", "1_ood", "1c", "2", "3", "4a", "4b", "5a", "6"))
    n_joint = sum(1 for r in cp if r["confound_id"] == "joint_4_5")
    n_aux = sum(1 for r in cp if r["confound_id"] in ("sampling", "postproc_ca", "postproc_2d"))
    n_conf = len({r["confound_id"].split("_")[0][0] for r in cp if r["confound_id"] in ("1", "1_ood", "1c", "2", "3", "4a", "4b", "5a", "6")})
    chk("confound_pairs = 56 within-method + 9 joint (4+5) + 7 auxiliary = 72", (n_main, n_joint, n_aux, len(cp)) == (56, 9, 7, 72),
        f"{n_main} + {n_joint} + {n_aux} = {len(cp)}; confounds covered = {n_conf} of 7")
    chk("bibliography = 266 references", n_refs == 266, str(n_refs))
    chk("6 fusion-methodology references present in bbl", len(if_present) == 6, ", ".join(if_present))
    v.append(f"  ov3d_scores rows: {len(scores)} across {len(cell_counts)} tables")
    v.append(f"  scores_by_operator rows: {len(sbo)}")
    v.append(f"  fusion_evidence_screening rows: {len(screen)}")
    v.append("")
    v.append("  Per-table exported numeric cells (table number from main_full.aux):")
    for lbl, n in cell_counts.items():
        v.append(f"    Table {tabno(lbl)!s:>3} ({lbl:22s}, p.{tabpage(lbl):>3}): {n:3d}")
    missing_src = [s for s in scores if not s["source_paper_table"].strip()]
    chk("every score row has source_paper_table", not missing_src, str(len(missing_src)))
    chk("every score row has a table number from main_full.aux", all(s["table_number"] for s in scores))

    v.append("")
    v.append("2. Every score in ov3d_scores appears in the current .tex")
    checks.append(score_presence_check(scores, v))

    v.append("")
    v.append(f"3. Table {tabno('tab:fusion_attr')} (tab:fusion_attr) Parts A-C recomputed from fusion_attributes_core110.csv (primary codes)")
    checks.append(check_fusion_attr(fa, v))
    v.append("")
    v.append("  New Part C (conflict handling after splitting uncertainty/quantization), primary codes:")
    hdr = ["Bucket (n)"] + [lab.replace("\\ ", " ") for _, lab in NEW_PART_C]
    v.append("    " + " | ".join(f"{h:>12s}" for h in hdr))
    tex_lines = []
    for b in BUCKETS + ["Total"]:
        n = len(fa) if b == "Total" else sum(r["bucket"] == b for r in fa)
        vals = [computed_counts(fa, "conflict_handling", (c,), b) for c, _ in NEW_PART_C]
        assert sum(vals) == n
        v.append("    " + " | ".join(f"{x:>12}" for x in [f"{b} ({n})"] + vals))
        if b == "Total":
            tex_lines.append(f"\\textbf{{Total}} ({n}) & " + " & ".join(f"\\textbf{{{x}}}" for x in vals) + " \\\\")
        else:
            tex_lines.append(f"\\textbf{{{b}}} ({n}) & " + " & ".join(str(x) for x in vals) + " \\\\")
    v.append("  LaTeX rows (10 columns, fits the existing lccccccccc spec):")
    v.append("    Bucket ($n$) & " + " & ".join(lab for _, lab in NEW_PART_C) + " \\\\")
    v += ["    " + t for t in tex_lines]
    v.append("  Split applied (conflict_handling; identical relabel of the pass1/pass2 columns):")
    for r in fa:
        if r["conflict_handling"] != r["_old_conflict_handling"]:
            v.append(f"    {r['key']:12s} {r['_old_conflict_handling']:40s} -> {r['conflict_handling']}")
    v.append("")
    v.append("  Inter-pass agreement on primary codes (Cohen's kappa; exact agreement of 110):")
    k_old, k_new = kappas(fa, use_old=True), kappas(fa)
    for a in k_new:
        ko, ag_o = k_old[a]
        kn, ag_n = k_new[a]
        v.append(f"    {a:34s} before split {ko:.3f} ({ag_o}/110)   after split {kn:.3f} ({ag_n}/110)")
    lvl_dis = [r for r in fa if r["pass1"].split("|")[0] != r["pass2"].split("|")[0]]
    v.append(f"    fusion-level disagreements: {len(lvl_dis)} ({sum(r['bucket'] == 'B2' for r in lvl_dis)} in B2)")
    v.append("  Dasarathy mode (derived column) by bucket:")
    modes = ["FEI-FEO", "FEI-FEO+DEI-DEO", "DEI-DEO", "DAI-FEO>FEI-DEO"]
    for b in BUCKETS + ["Total"]:
        sub = fa if b == "Total" else [r for r in fa if r["bucket"] == b]
        c = Counter(r["dasarathy_mode"] for r in sub)
        v.append(f"    {b:5s} " + ", ".join(f"{m} {c[m]}" for m in modes))
    dd = Counter((primary(r["fusion_level"]), r["dasarathy_mode"]) for r in fa)
    v.append("    by primary level: " + "; ".join(f"{a} -> {b}: {n}" for (a, b), n in sorted(dd.items())))

    v.append("")
    v.append(f"4. Confound medians per row of Table {tabno('tab:confound_effects')} (tab:confound_effects) recomputed from confound_pairs.csv")
    checks.append(confound_check(cp, v))

    v.append("")
    v.append(f"5. Fusion-evidence screening vs Table {tabno('tab:fusion_evidence')} (tab:fusion_evidence) in s03_taxonomy.tex")
    fusion_evidence_crosscheck(screen, v)

    supp = (PAPER / "supplementary.tex").read_text(encoding="utf-8")
    if re.search(r"=\$?\s*260 references", supp) and "266" not in supp:
        NOTES.append(f"Supplementary Fig. S1 (supplementary.tex) still ends at '= 260 references'; the bibliography has {n_refs}. "
                     "The 6 fusion-methodology references (dasarathy1997fusion, dempster1967upper, abdar2021uq, meng2020mlfusion, "
                     "cui2022imagepc, han2023tmcdyn) were added outside the screening flow and are not mentioned there.")
    if "codebook unchanged" in supp and any(r["conflict_handling"] != r["_old_conflict_handling"] for r in fa):
        NOTES.append("Supplementary Sec. S3 says both passes used the codebook 'unchanged', but the uncertainty/quantization "
                     "split was applied after both passes as a deterministic relabel (pass agreement unchanged); consider saying so.")
    if NOTES:
        v.append("")
        v.append("Notes:")
        v += ["  - " + n for n in NOTES]
    v.append("")
    v.append(f"Summary: {sum(checks)}/{len(checks)} checks PASS")
    (OUT / "verify_export.txt").write_text("\n".join(v) + "\n", encoding="utf-8")

    # ------------------------------------------------------------------ README (checksums computed last)
    write_readme(methods, scores, cell_counts, fa, cp, screen, sbo, k_old, k_new, n_refs)
    print("\n".join(v))


def write_readme(methods, scores, cell_counts, fa, cp, screen, sbo, k_old, k_new, n_refs):
    t = tabno
    kc_o, kc_n = k_old["conflict_handling"][0], k_new["conflict_handling"][0]
    pc = {b: [computed_counts(fa, "conflict_handling", (c,), b) for c, _ in NEW_PART_C] for b in BUCKETS + ["Total"]}
    n_inc = sum(r["include"] == "y" for r in screen)
    n_exc = sum(r["include"] == "n" for r in screen)
    n_xm = sum(r["include"] == "cross-method" for r in screen)
    excl = [r for r in screen if r["include"] == "n"]
    supp_s3 = SUPP_AUX.get("app:codebook", ("S3",))[0]
    supp_s4 = SUPP_AUX.get("app:evidence", ("S4",))[0]
    R = []
    R += ["# OV-3D Survey: Machine-Readable Companion Archive", ""]
    R += [f"**Version: matches manuscript build of {BUILD_DATE}.** Regenerated by `export_release.py` from the "
          "LaTeX sources of that build (table numbers read from `main_full.aux`); SHA-256 checksums are at the end.", ""]
    R += ["- **Manuscript:** *Open-Vocabulary 3D Scene Understanding via 2D-3D Multimodal Information Fusion: "
          "A Survey across Point Clouds, Neural Fields, and Gaussian Splatting* (Information Fusion submission).",
          f"- **Corpus:** {len(methods)} tabulated works in Table {t('tab:methods')} (`tab:methods`): "
          f"{sum(m['group'] == 'core' for m in methods)} core B1-B4 / {sum(m['group'] == 'cross-cutting' for m in methods)} "
          f"cross-cutting / {sum(m['group'] == 'adjacent' for m in methods)} adjacent.",
          f"- **References:** {n_refs} in the bibliography = 260 from the screening flow (184 tabulated works + 76 "
          "background; Supplementary Fig. S1) + 6 fusion-methodology references added outside the screening flow: "
          "`dasarathy1997fusion`, `dempster1967upper`, `abdar2021uq`, `meng2020mlfusion`, `cui2022imagepc`, `han2023tmcdyn`.",
          "- **Proposal settings (ScanNet200 instance segmentation):** **P-sup** = supervised 3D mask proposer + OV "
          f"classification (Table {t('tab:sn200s1')}); **P-TF** = no 3D mask network, SAM/2D masks (Table {t('tab:sn200s2')}); "
          f"**P-oracle** = ground-truth masks, scoring only the OV classifier (Table {t('tab:sn200s3')}). These replace the "
          "S1/S2/S3 names of the 2026-12-02 archive in every file.", ""]
    R += ["## Files", "",
          "| File | Rows | Content |", "|---|---:|---|",
          f"| `ov3d_methods.csv` / `.json` | {len(methods)} | Every entry of Table {t('tab:methods')} with BibTeX `arxiv`/`doi`, "
          "`venue_year`, `first_release_year`, split `inj_primary`/`inj_secondary`, block `category` and `group` (core / cross-cutting / adjacent). |",
          f"| `ov3d_scores.csv` / `.json` | {len(scores)} | Every numeric cell of the {len(cell_counts)} quantitative tables "
          "(mapping below), with `protocol`, `setting`, `method_key`, and the row-level `source_paper_table`. |",
          f"| `scores_by_operator.csv` | {len(sbo)} | Protocol-matched scores of core works (ScanNet200 P-sup by assignment rule, "
          "ScanNet200 P-TF, LERF-OVS rendered-2D) joined with their primary fusion codes and Dasarathy mode. |",
          f"| `fusion_attributes_core110.csv` | {len(fa)} | Adjudicated fusion level, timing, operator, conflict handling, "
          f"Dasarathy mode, page-level evidence, and both coding passes for the 110 core works (Table {t('tab:fusion_attr')}). |",
          f"| `confound_pairs.csv` | {len(cp)} | Every pair behind Table {t('tab:confound_effects')} (`tab:confound_effects`) with source table and page. |",
          f"| `fusion_evidence_screening.csv` | {len(screen)} | Screening record of the fusion ablations behind Table "
          f"{t('tab:fusion_evidence')} (`tab:fusion_evidence`): included and excluded candidates with reasons. |",
          "| `export_release.py` | - | Regenerates all files above, `verify_export.txt`, and this README. |",
          "| `verify_export.txt` | - | Automated checks of every file against the current `.tex` sources. |", ""]
    R += ["## Fusion coding (`fusion_attributes_core110.csv`)", "",
          f"- **Codebook:** Supplementary Sec. {supp_s3} (`app:codebook`). Multi-valued codes list the primary value first; "
          "counts and agreement use the primary value.",
          "- **Columns:** `key, method, bucket, repr, fusion_level, timing, operator, conflict_handling, dasarathy_mode, "
          "evidence, source, pass1, pass2, agree`. `pass1`/`pass2` hold each pass's primary codes as `level|timing|operator|conflict`; "
          "`agree` is `yes` or `adjudicated`.",
          "- **Conflict-handling split (2026-12-11):** the former code `uncertainty/quantization` is split into `uncertainty` "
          "(explicit per-view or per-primitive uncertainty estimate; only LEGaussians' u_G) and `quantization/codebook` "
          "(LangSplatV2, FastLGS as primary; OpenGaussian, Dr.Splat, CCL-LGS as secondary). The relabel is deterministic per "
          "method and applied identically to the adjudicated column and to `pass1`/`pass2`, so pass agreement is unchanged.",
          "- **Primary conflict handling (Table " + str(t('tab:fusion_attr')) + ", Part C):**", "",
          "| Bucket (n) | " + " | ".join(lab.replace("\\ ", " ") for _, lab in NEW_PART_C) + " |",
          "|---|" + "---:|" * len(NEW_PART_C)]
    for b in BUCKETS + ["Total"]:
        n = len(fa) if b == "Total" else sum(r["bucket"] == b for r in fa)
        R.append(f"| {b} ({n}) | " + " | ".join(str(x) for x in pc[b]) + " |")
    R += ["",
          f"- **Agreement between the two AI-assisted passes (Cohen's kappa, primary codes):** operator "
          f"{k_new['operator'][0]:.3f}, conflict handling {kc_n:.3f} ({kc_o:.3f} before the split), fusion level "
          f"{k_new['fusion_level'][0]:.3f}, timing {k_new['timing'][0]:.3f}. Agreement measures coding stability, not validity; "
          "no human double-coding has been done.",
          "- **`dasarathy_mode`** (Dasarathy input-output modes; derived by rule from the primary `fusion_level` and primary `operator`, "
          "not coded separately): `feature` -> `FEI-FEO`; `decision` with primary operator `generative` -> `DAI-FEO>FEI-DEO` "
          "(the MLLM's vision encoder, then a generative decision); any other `decision` -> `DEI-DEO`; `data` -> `DEI-DEO` "
          "(the lifted 2D masks are segmenter outputs); `mixed` -> `FEI-FEO+DEI-DEO`.", ""]
    n_main = sum(1 for r in cp if r["confound_id"] in ("1", "1_ood", "1c", "2", "3", "4a", "4b", "5a", "6"))
    n_joint = sum(1 for r in cp if r["confound_id"] == "joint_4_5")
    n_aux = len(cp) - n_main - n_joint
    R += [f"## Confound audit (`confound_pairs.csv`, Table {t('tab:confound_effects')})", "",
          f"- Six of the seven confounds of Sec. {AUX.get('sec:caveats', ('9.2',))[0]} are quantified from {n_main} within-method pairs; "
          "Confound 7 (evaluation views used in training) has no strictly paired ablation on identical ground-truth masks.",
          f"- Plus {n_joint} pairs for the joint row (Confound 4+5: rendered-2D all-class mIoU -> 3D 25-NN foreground f-mIoU, "
          f"SceneSplat++ mini-val) and {n_aux} pairs for three auxiliary factors (point sampling, 3D post-processing, 2D mask "
          f"post-processing): {n_main} + {n_joint} + {n_aux} = {len(cp)} rows.",
          "- `confound_id` -> Table row: `1` 1a, `1_ood` 1b, `1c` 1c, `2` 2, `3` 3, `4a` 4a, `4b` 4b, `5a` 5, `6` 6, "
          "`joint_4_5` 4+5 joint, `sampling` / `postproc_ca` / `postproc_2d` auxiliary rows. Delta = protocol B - protocol A; "
          "ratio = B / A; metrics are never pooled. `verify_export.txt` recomputes every median and range.",
          "- The documented reporting-source pairs (same method and nominal protocol, different reporting paper) are the last "
          "row of the table and are exported in `ov3d_scores.csv` (setting `reporting-source`).", ""]
    R += [f"## Fusion-evidence screening (`fusion_evidence_screening.csv`, Table {t('tab:fusion_evidence')}; Supplementary Sec. {supp_s4})", "",
          f"- 15 screened works; {n_inc + n_exc} single-factor candidates: {n_inc} included, {n_exc} excluded with a reason "
          f"in `exclude_reason`; {n_xm} cross-method pairs (lower block, not controlled) are listed as `cross-method`.",
          "- Excluded: " + "; ".join(f"{r['paper']} {r['table']}: {r['exclude_reason']}" for r in excl) + ".",
          "- Dr.Splat Table 2 now carries all three class sets (19 / 15 / 10 classes; Top-20 vs. Top-40: 28.0 vs. 29.6, "
          "38.2 vs. 38.2, 47.2 vs. 50.2 mIoU; Dr.Splat Table 2(b), p. 6).",
          "- Column `origin` records reprinted values: the OpenScene rows of Open-YOLO3D Table 1 (11.7 / 4.8 / 5.3 AP) "
          "reproduce OpenMask3D Table 1 (p. 7), which is recorded as their origin.",
          "- Columns: `paper, table, page, dataset, metric, protocol, varied_factor, held_fixed, fusion_level, values, delta, "
          "include, exclude_reason, origin`.", ""]
    R += ["## Other schemas", "",
          "- `ov3d_methods`: `key, method, venue, venue_year, first_release_year, arxiv, doi, repr, inj_primary, inj_secondary, "
          "models_2d, output, setting, code, category, group`.",
          "- `ov3d_scores`: `table_label, table_number, row_label, column_label, value, unit, metric, dataset, protocol, setting, "
          "method_key, source_paper_table`. `setting` encodes the proposal setting and assignment rule for ScanNet200 "
          "(`P-sup-T1`, `P-sup-TK`, `P-sup-n.r.`, `P-sup-closed-ref`, `P-TF`, `P-TF-TK`, `P-oracle`). Footnote symbols (†, ‡, §, *) are kept "
          "as printed; their meaning is given in the caption of the source table.",
          "- `scores_by_operator`: `protocol, rule, method, method_key, bucket, fusion_level, operator, conflict_handling, "
          "dasarathy_mode, value, table_label, table_number, source_paper_table`.", ""]
    R += ["## Manuscript table mapping", "", "| Table | LaTeX label | Page | Exported cells |", "|---:|---|---:|---:|"]
    for lbl, n in sorted(cell_counts.items(), key=lambda x: t(x[0]) or 0):
        R.append(f"| {t(lbl)} | `{lbl}` | {tabpage(lbl)} | {n} |")
    R.append(f"| | **{len(cell_counts)} tables** | | **{len(scores)}** |")
    R += ["", "## Changes since the 2026-12-02 archive", "",
          "- Proposal settings renamed S1/S2/S3 -> P-sup/P-TF/P-oracle in all files; table numbers follow the current build.",
          "- OpenIns3D proposer label `(MPM)`; Open3DIS `(2D only)` is in the P-TF table; POP-3D output `Occ/Gnd`.",
          "- `confound_pairs.csv`: 72 rows (was 53; values unchanged from the 2026-12-11 audit, setting names relabelled only).",
          "- `fusion_attributes_core110.csv`: `uncertainty/quantization` split; `dasarathy_mode` column added.",
          "- Screening record updated (OpenVoxel T6 excluded; Dr.Splat 15-class values; OpenMask3D T1 origin; the malformed "
          "LangSplat/LEGaussians cross-method row rewritten from the current Table "
          f"{t('tab:fusion_evidence')}).",
          "- The previous files are kept in `_old_2026-12-02/` (not part of the release).", ""]
    # checksums last
    R += ["## SHA-256 checksums", "",
          "Released files (this README is excluded because it contains the list):", "", "```"]
    files = sorted(p for p in OUT.iterdir() if p.is_file() and p.name != "README.md" and not p.name.endswith(".bak"))
    for p in files:
        R.append(f"{sha256(p)}  {p.name}")
    R += ["```", "", f"Manuscript build fingerprint (files in the LaTeX folder at export time, {datetime.now():%Y-%m-%d %H:%M}):", "", "```"]
    for name in ("main_full.pdf", "supplementary.pdf"):
        p = PAPER / name
        if p.exists():
            R.append(f"{sha256(p)}  {name}  ({datetime.fromtimestamp(p.stat().st_mtime):%Y-%m-%d %H:%M:%S})")
    R += ["```", ""]
    (OUT / "README.md").write_text("\n".join(R), encoding="utf-8")


if __name__ == "__main__":
    main()
