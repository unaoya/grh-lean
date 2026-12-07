#!/usr/bin/env python3
"""文書（TeX）の、タグの付いていない範囲を、ブロックの候補に区切る／決めた欄で、タグを書き込む。

タグの形と欄の意味は block_tags.py の頭の説明のとおり。この道具は、タグ付けの手間のうち、機械でできる所をする。

使い方：
  block_segment.py propose <文書.tex> --lines 行-行 --out 候補.tsv
      範囲を、ブロックの候補に区切る。環境（定義・定理・解釈・証明・図・表など）は一つのブロック。
      環境の外の文は、空行・見出し・環境で切った段落ごとに一つ。入れ子は作らない。
      候補の表の列：seq、start、end、kind（機械の見立て）、label、title、lean（\\lean{…} の名前の最後の成分）、head（最初の 80 字）。
  block_segment.py apply <文書.tex> --decisions 決めた表.tsv [--collated 印] [--dry]
      決めた表（列：seq、start、end、kind、role、topic、basis、lean、join、collated。見出しの行つき）で、タグを書き込む。
      join が prev の行は、前の行のブロックにつなげる（間が空行だけの時）。id は、block_tags.py と同じ作り方で、新しく作る。
      collated の列が空で、--collated が在り、basis が lean-statement か lean-proof の時は、その印を書く。
      書き込む前に、表の start・end の行が、いまの文書の区切りと合うかを確かめる（文書が変わっていたら、止まる）。
"""
import argparse
import csv
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import block_tags as bt  # noqa: E402

ENVS = {"definition": "def", "theorem": "thm", "lemma": "thm", "proposition": "thm", "corollary": "thm",
        "proof": "proof", "interpretation": "interp", "remark": "remark", "figure": "figure", "table": "table",
        "center": "table", "longtable": "table"}
BEGIN = re.compile(r"^\\begin\{(" + "|".join(ENVS) + r")\}")
SKIP = re.compile(r"^\s*$|^\s*%|^\\(section|subsection|subsubsection|appendix|maketitle|tableofcontents|part|newpage|clearpage|linenumbers|nolinenumbers)\b")
HEAD = re.compile(r"^\\(section|subsection|subsubsection|appendix|part)\b")


def segment(lines, lo, hi):
    """行 lo〜hi（1 始まり、両端を含む）を区切る。返すのは (start, end, kind) の列。"""
    out, i = [], lo
    while i <= hi:
        ln = lines[i - 1]
        if SKIP.match(ln) or ln.startswith("\\end{document}"):
            i += 1
            continue
        m = BEGIN.match(ln)
        if m:
            env, depth, j = m.group(1), 0, i
            while j <= hi:
                depth += len(re.findall(r"\\begin\{" + env + r"\}", lines[j - 1]))
                depth -= len(re.findall(r"\\end\{" + env + r"\}", lines[j - 1]))
                if depth <= 0:
                    break
                j += 1
            out.append((i, min(j, hi), ENVS[env]))
            i = j + 1
            continue
        j = i
        while j + 1 <= hi and not re.match(r"^\s*$", lines[j]) and not HEAD.match(lines[j]) and not BEGIN.match(lines[j]) \
                and not lines[j].startswith("\\end{document}"):
            j += 1
        # 段落の終わりが注釈の行なら、そこは入れない
        while j > i and lines[j - 1].lstrip().startswith("%"):
            j -= 1
        out.append((i, j, "prose"))
        i = j + 1
    return out


def describe(lines, a, b):
    text = "\n".join(lines[a - 1:b])
    lab = re.search(r"\\label\{([^}]*)\}", lines[a - 1])
    tit = re.match(r"\\begin\{\w+\}\[(.*)\]\\label", lines[a - 1]) or re.match(r"\\begin\{\w+\}\[(.*?)\]", lines[a - 1])
    names = []
    for m in re.finditer(r"\\lean\{([^}]*)\}", text):
        n = m.group(1).replace("\\_", "_").split(".")[-1]
        if n not in names:
            names.append(n)
    return (lab.group(1) if lab else ""), (tit.group(1) if tit else ""), ",".join(names[:20]), lines[a - 1][:80].replace("\t", " ")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["propose", "apply"])
    ap.add_argument("tex")
    ap.add_argument("--lines")
    ap.add_argument("--out")
    ap.add_argument("--decisions")
    ap.add_argument("--collated", default="")
    ap.add_argument("--dry", action="store_true")
    a = ap.parse_args()
    lines = open(a.tex, encoding="utf-8").read().split("\n")
    if a.cmd == "propose":
        lo, hi = (int(x) for x in a.lines.split("-"))
        hi = min(hi, len(lines))
        rows = segment(lines, lo, hi)
        with open(a.out, "w", encoding="utf-8", newline="") as f:
            w = csv.writer(f, delimiter="\t", lineterminator="\n")
            w.writerow(["seq", "start", "end", "kind", "label", "title", "lean", "head"])
            for k, (s, e, kind) in enumerate(rows, 1):
                w.writerow([k, s, e, kind, *describe(lines, s, e)])
        print("ブロックの候補：", len(rows), "→", a.out)
        return
    rows = list(csv.DictReader(open(a.decisions, encoding="utf-8"), delimiter="\t"))
    # つなげる
    merged = []
    for r in rows:
        s, e = int(r["start"]), int(r["end"])
        if (r.get("join") or "").strip() == "prev" and merged:
            p = merged[-1]
            gap = lines[p["end"]:s - 1]
            if all(re.match(r"^\s*$", g) for g in gap):
                p["end"] = e
                extra = [n for n in filter(None, (r.get("lean") or "").split(",")) if n not in p["lean"]]
                p["lean"] += extra
                continue
            print(f"つなげられない（間に本文か見出しが在る）：seq {r['seq']}。別のブロックにする")
        merged.append({"start": s, "end": e, "kind": r["kind"].strip(), "role": (r.get("role") or "").strip(),
                       "topic": (r.get("topic") or "").strip(), "basis": (r.get("basis") or "").strip(),
                       "lean": [n for n in (r.get("lean") or "").split(",") if n], "collated": (r.get("collated") or "").strip()})
    # 確かめ：範囲が重ならない、端が本文の行
    prev = 0
    for m in merged:
        if m["start"] <= prev or m["end"] < m["start"]:
            sys.exit(f"範囲が重なる・逆順：{m['start']}-{m['end']}")
        if SKIP.match(lines[m["start"] - 1]) and not lines[m["start"] - 1].strip():
            sys.exit(f"頭が空行：{m['start']}")
        if m["kind"] not in bt.KINDS:
            sys.exit(f"kind が語彙に無い：{m['kind']}（{m['start']}）")
        prev = m["end"]
    used = set(re.findall(r"^%% BLOCK id=(\w+)", "\n".join(lines), flags=re.M))
    ids = bt.new_ids(used, len(merged), os.path.basename(a.tex) + str(len(used)))
    for m, bid in zip(reversed(merged), reversed(ids)):
        head = f"%% BLOCK id={bid} kind={m['kind']}"
        if m["role"]:
            head += f" role={m['role']}"
        if m["topic"]:
            head += f" topic={m['topic']}"
        second = []
        if m["lean"]:
            second.append("lean=" + ",".join(m["lean"]))
        third = []
        if m["basis"]:
            third.append("basis=" + m["basis"])
        col = m["collated"] or (a.collated if m["basis"] in ("lean-statement", "lean-proof") else "")
        if col:
            third.append("collated=" + col)
        tag = [head] + (["%%   " + " ".join(second)] if second else []) + (["%%   " + " ".join(third)] if third else [])
        lines[m["end"]:m["end"]] = [f"%% END {bid}"]
        lines[m["start"] - 1:m["start"] - 1] = tag
    print("書き込むブロック：", len(merged))
    if not a.dry:
        open(a.tex, "w", encoding="utf-8").write("\n".join(lines))


if __name__ == "__main__":
    main()
