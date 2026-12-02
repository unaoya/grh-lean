#!/usr/bin/env python3
"""TeX の文書の小節ごとに、その小節が引く Lean のファイルの一覧の行を、置く・作り直す。

使い方：python3 -P -s study/tools/section_files.py <文書.tex> [--init] [--level subsubsection]
- 小節（\\subsection）ごとに、その中の \\leanhead{…}{場所、場所、…} の場所からファイルを集め（出てきた順、重複なし）、
  小節の見出しのすぐ後に、次の形の一行を置く：
    \\noindent\\textbf{Lean のファイル}：\\src{New/…/A.lean}、\\src{New/…/B.lean}。
- 既定では、もうその行がある小節だけを作り直す（場所の付け替えの後に回す）。--init を付けると、\\leanhead のある
  全部の小節に行を置く。
- \\leanhead の無い小節には、何もしない。手で書いた行（「\\noindent\\textbf{Lean のファイル}（…）：」のように、
  コロンの前に括弧書きがあるもの）は、触らない。
場所は \\leanhead の第二引数（fill_leanhead.py が埋める）をそのまま使うので、先に fill_leanhead.py を回しておく。
"""
import re
import sys

PREFIX = r"\noindent\textbf{Lean のファイル}："


def main():
    path = sys.argv[1]; init = "--init" in sys.argv
    L = open(path, encoding="utf-8").read().split("\n")
    # 小節の階層：既定は \\subsection。--level subsubsection で、三階層の文書（部・章・節）の「節」を単位にする
    level = "subsubsection" if "subsubsection" in sys.argv else "subsection"
    heads = [i for i, l in enumerate(L) if re.match(r"\\" + level + r"\*?\{", l)]
    stop = r"\\(sub)?(sub)?section\*?\{|\\end\{document\}" if level == "subsubsection" else r"\\(sub)?section\*?\{|\\end\{document\}"
    ends = [i for i, l in enumerate(L) if re.match(stop, l)]
    out, pos, n = [], 0, 0
    for h in heads:
        e = min(x for x in ends if x > h)
        files = []
        for l in L[h:e]:
            m = re.match(r"\\leanhead\{.*\}\{(.*)\}\s*$", l)
            if m:
                for loc in m.group(1).split("、"):
                    f = loc.rsplit(":", 1)[0].strip()
                    if f.endswith(".lean") and f not in files:
                        files.append(f)
        k = h + 1
        while k < e and L[k].strip() == "":
            k += 1
        has = k < e and L[k].startswith(PREFIX)
        out += L[pos:h + 1]
        if files and (has or init):
            out += ["", PREFIX + "、".join(r"\src{%s}" % f for f in files) + "。"]
            n += 1
            pos = k + 1 if has else h + 1
        else:
            pos = h + 1
    out += L[pos:]
    open(path, "w", encoding="utf-8").write("\n".join(out))
    print(f"{path}：小節 {len(heads)} のうち {n} に、Lean のファイルの行を置いた")


main()
