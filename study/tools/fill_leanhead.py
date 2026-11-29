"""文書（TeX）の \\leanhead{宣言}{場所} のうち、場所が空のものを、版のデータから埋める。文書を書き換える。

使い方：python3 -I study/tools/fill_leanhead.py <版> <文書.tex>…
- 第一引数の \\lean{…} の名前を、版の宣言の表（depgraph.Graph）で解決し、「ファイル:行」を並べて第二引数に入れる。
- 名前が一つに決まらないもの、版に無いものは飛ばして、最後に一覧で出す（手で書く）。
- 場所がすでに書いてある \\leanhead は触らない（行の付け直しは relocate_refs.py）。
"""
import re
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import Graph  # noqa: E402


def main():
    ed, docs = sys.argv[1], sys.argv[2:]
    g = Graph(ed, drop_shared_proofs=True)
    for doc in docs:
        s = open(doc, encoding="utf-8").read()
        miss = []

        def f(m):
            locs = []
            for nm in re.findall(r"\\lean\{([^}]*)\}", m.group(1)):
                try:
                    r = g.resolve(nm)
                except KeyError:
                    miss.append(nm)
                    continue
                loc = g.module(r).replace(".", "/") + ".lean:" + str(g.decls[r]["line"])
                if loc not in locs:
                    locs.append(loc)
            return "\\leanhead{" + m.group(1) + "}{" + "、".join(locs) + "}"

        s2, n = re.subn(r"\\leanhead\{((?:[^{}]|\{[^{}]*\})*)\}\{\}", f, s)
        open(doc, "w", encoding="utf-8").write(s2)
        print(f"{os.path.basename(doc)}：{n} 件を埋めた。解決できなかった名前：{miss}")


if __name__ == "__main__":
    main()
