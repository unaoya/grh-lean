"""一変数から多変数への正規形の段で、新しく入るもの（New のモジュールと Lib）を数える。読むだけ。

使い方：python3 -I study/tools/nf_multi_inputs.py [grh|grh-compact ...]
  版ごとに study/data/<版>/nf-multi-inputs.md に書く（標準出力にも出す）。
- この段の New の宣言：多変数の正規形の閉包（New の中の辺だけ、一変数の正規形は箱）から箱を除いたもの。モジュールごとの数と行数。
- 新しく入る Lib：この段の閉包（一変数の正規形は箱）の Lib の宣言のうち、一変数の正規形の閉包に無いもの。フォルダごと。
- この段の New の宣言が直接使う、新しい Lib の定理を、そこから届く新しい宣言の数の多い順に。
- その定理に根から届く道（大きいものだけ）。
辺は共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。
"""
import builtins
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import base, Graph, md_table  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CFG = {"grh": ("CMLattice.exists_exponent_tsum", "Parameters.exists_hasNormalForm"),
       "grh-compact": ("CMLattice.exists_formal_parameter", "Parameters.thetaProducts_normal_form")}


def main():
    for ed in sys.argv[1:] or ["grh", "grh-compact"]:
        buf = []

        def print(*a):  # noqa: A001
            builtins.print(*a)
            buf.append(" ".join(str(x) for x in a))
        g = Graph(ed, drop_shared_proofs=True)
        one, multi = (g.resolve(x) for x in CFG[base(ed)])
        lines = lambda n: int(g.decls[n]["end_line"]) - int(g.decls[n]["line"]) + 1 if g.decls[n].get("end_line") else 0
        Cone = g.closure([one])
        Cm = g.closure([multi], stop={one})
        N = g.closure([multi], ban={n for n in Cm if not g.is_new(n)}, stop={one}) - {one}
        libnew = {n for n in Cm if not g.is_new(n)} - Cone
        print(f"## {ed}：一変数 `{one}` から多変数 `{multi}` へ\n")
        c = collections.defaultdict(lambda: [0, 0])
        for n in N:
            c[g.module(n)][0] += 1
            c[g.module(n)][1] += lines(n)
        print(f"この段の New の宣言 {len(N)}（一変数の正規形は除く）。モジュールごと：\n")
        print(md_table(["モジュール", "宣言", "行数"], [[f"`{m.removeprefix('New.')}`", a, b]
                                                for m, (a, b) in sorted(c.items(), key=lambda kv: -kv[1][1])]) + "\n")
        print(f"この段の閉包の Lib の宣言 {sum(1 for n in Cm if not g.is_new(n))}、そのうち一変数の正規形の閉包に無いもの "
              f"**{len(libnew)}**。フォルダごと：" + "、".join(f"`{f}`（{k}）" for f, k in g.count_by(libnew, level=3).most_common(10)) + "\n")
        direct = {y for x in N for y in g.succ[x] if y in libnew and g.decls[y]["kind"] == "thm"}
        size = {y: len(g.closure([y]) - Cone) for y in direct}
        rows = []
        for y in sorted(direct, key=lambda y: -size[y])[:15]:
            users = sorted(x.removeprefix("New.") for x in N if y in g.succ[x])
            rows.append([f"`{y.removeprefix('New.')}`", f"{g.module(y)}", size[y], "、".join(f"`{u}`" for u in users[:3])])
        print("この段の New の宣言が直接使う、新しい Lib の定理（届く新しい宣言の多い順）：\n")
        print(md_table(["Lib の定理", "モジュール", "届く新しい宣言", "使う New の宣言"], rows) + "\n")
        big = [y for y in direct if size[y] >= 100]
        if big:
            print("大きいもの（届く新しい宣言が 100 以上）に根から届く道：\n")
            for y in sorted(big, key=lambda y: -size[y]):
                p = g.path(multi, y)
                print("- " + " → ".join(f"`{x.removeprefix('New.')}`" for x in p))
            print()
        out = os.path.join(ROOT, "study", "data", ed, "nf-multi-inputs.md")
        open(out, "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
