"""文書（TeX）の \\leanhead{宣言}{場所} のうち、場所が空のものを、版のデータから埋める。文書を書き換える。

使い方：python3 -I study/tools/fill_leanhead.py <版> <文書.tex>… [--refresh]
- 第一引数の \\lean{…} の名前を、版の宣言の表（depgraph.Graph）で解決し、「ファイル:行」を並べて第二引数に入れる。
- 名前が一つに決まらないもの、版に無いものは飛ばして、最後に一覧で出す（手で書く）。
- 場所がすでに書いてある \\leanhead は触らない（行の付け直しは relocate_refs.py）。
- --refresh を付けると、場所が書いてある \\leanhead のうち、場所が版と合わないもの（ファイルが無い、行が無い、
  その行の前後 15 行に、引いている宣言の名前がどれも現れない）を、名前から作り直す（宣言が別のファイルへ移った後に使う）。
  表の行は docstring の先頭を指すので、合っている場所は書き換えない。
  名前が一つでも解決できない \\leanhead は、書いてある場所をそのまま残す。
"""
import re
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import Graph  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def main():
    args = [x for x in sys.argv[1:] if x != "--refresh"]
    refresh = "--refresh" in sys.argv
    ed, docs = args[0], args[1:]
    g = Graph(ed, drop_shared_proofs=True)
    for doc in docs:
        s = open(doc, encoding="utf-8").read()
        miss = []

        def stale(m):
            names = [nm.split(".")[-1] for nm in re.findall(r"\\lean\{([^}]*)\}", m.group(1))]
            for loc in re.findall(r"((?:New|Lib)/[\w/]+\.lean)(?::(\d+))?", m.group(2)):
                path = os.path.join(ROOT, ed, "src", loc[0])
                if not os.path.exists(path) or not loc[1]:
                    return True
                lines = open(path, encoding="utf-8").read().split("\n")
                k = int(loc[1])
                if k > len(lines) or not any(nm in ln for nm in names for ln in lines[max(0, k - 16):k + 15]):
                    return True
            return not re.search(r"(?:New|Lib)/", m.group(2))

        def f(m):
            if m.group(2) and not stale(m):
                return m.group(0)
            locs = []
            for nm in re.findall(r"\\lean\{([^}]*)\}", m.group(1)):
                try:
                    r = g.resolve(nm)
                except KeyError:
                    miss.append(nm)
                    if m.group(2):
                        return m.group(0)
                    continue
                loc = g.module(r).replace(".", "/") + ".lean:" + str(g.decls[r]["line"])
                if loc not in locs:
                    locs.append(loc)
            return "\\leanhead{" + m.group(1) + "}{" + "、".join(locs) + "}"

        pat = r"\\leanhead\{((?:[^{}]|\{[^{}]*\})*)\}\{(%s)\}" % ("[^{}]*" if refresh else "")
        s2, n = re.subn(pat, f, s)
        n = sum(1 for x, y in zip(re.finditer(pat, s), re.finditer(r"\\leanhead\{((?:[^{}]|\{[^{}]*\})*)\}\{([^{}]*)\}", s2)) if x.group(0) != y.group(0)) if refresh else n
        open(doc, "w", encoding="utf-8").write(s2)
        print(f"{os.path.basename(doc)}：{n} 件を{'書き直した' if refresh else '埋めた'}。解決できなかった名前：{miss}")


if __name__ == "__main__":
    main()
