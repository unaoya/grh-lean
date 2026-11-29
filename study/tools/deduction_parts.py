"""推論の段（主不等式を上界・下界から出す段）の、上界・下界以外の部品の大きさ。読むだけ（出力は標準出力）。

使い方：python3 -I study/tools/deduction_parts.py [grh|grh-compact ...]
主不等式が直接使う定理のうち上界・下界の根でないものについて、場所、行数（宣言の始めから終わりまで）、
閉包の大きさ（プロジェクトの宣言。Mathlib は数えない）、そのうち上界・下界の閉包の外にあるもの、
直接使う Mathlib の定数の数（ext_value_deps）を出す。最後に、推論の段だけが使う宣言の行数の合計。
根と辺の見方は deduction_layer.py と同じ。
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from deduction_layer import LOWER, STAR, UPPER  # noqa: E402
from depgraph import base, Graph, md_table  # noqa: E402


def lines(g, n):
    d = g.decls[n]
    try:
        return int(d["end_line"]) - int(d["line"]) + 1
    except (KeyError, ValueError):
        return 0


def main():
    for ed in sys.argv[1:] or ["grh", "grh-compact"]:
        g = Graph(ed, drop_shared_proofs=True)
        star = g.resolve(STAR[base(ed)])
        up = [g.resolve(x) for x in UPPER[base(ed)]]
        lo = [g.resolve(x) for x in LOWER[base(ed)]]
        UL = g.closure(up) | g.closure(lo)
        rows = []
        for y in sorted(g.succ[star]):
            d = g.decls[y]
            if d["kind"] != "thm" or y in up or y in lo or d.get("instance") == "1":
                continue
            c = g.closure([y])
            out = c - UL
            rows.append([f"`{y}`", f"{d['module']}:{d['line']}", lines(g, y), len(c),
                         sum(g.is_new(n) for n in c), len(out), sum(lines(g, n) for n in out), d.get("ext_value_deps", "")])
        rows.sort(key=lambda r: -r[3])
        print(f"## {ed}\n")
        print(md_table(["定理", "場所", "行数", "閉包", "閉包（New）", "閉包のうち上界・下界の外", "その行数", "Mathlib の定数（直接）"], rows))
        only = g.closure([star]) - UL
        print(f"\n推論の段だけが使う宣言：{len(only)}（主不等式を含む）、行数の合計 {sum(lines(g, n) for n in only)}"
              f"（主不等式 {lines(g, star)} 行）\n")


if __name__ == "__main__":
    main()
