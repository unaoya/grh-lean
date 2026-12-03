"""主不等式を上界・下界の不等式から出す段（推論の段）の宣言と依存。読むだけ（出力は標準出力）。

使い方：python3 -I study/tools/deduction_layer.py [grh|grh-compact ...]
  標準出力に両版をまとめて出し、版ごとに study/data/<版>/deduction-layer.md にも書く（HTML の節「推論の段」の材料）。
上界・下界の不等式（UPPER・LOWER の根）は箱として扱い、その中には入らない。
1. 主不等式が直接使う定理（定義・インスタンスは除く）を、役割で分ける：
   上界の根／下界の根／推論の段だけが使う（上界・下界の閉包の外）／上界・下界と共有の補題。
2. 推論の段だけが使う宣言（主不等式の閉包のうち、上界・下界の閉包の外）と、その間の辺。
3. mermaid の図（推論の段の定理と、それが使う根・補題）。
辺は、共有の補助の証明（`_proof_N`）だけを通る辺を除いた見方（depgraph.Graph の drop_shared_proofs）。
"""
import builtins
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import base, Graph, md_table  # noqa: E402

STAR = {"grh": "New.star_inequality", "grh-compact": "star_inequality"}
UPPER = {
    "grh": ["New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top", "New.Data.targetIndexNorm_projectedPoincare_le",
            "MatrixAlgebra.exists_few_translates_finrank_map_ge"],
    "grh-compact": ["Data.exists_family_covolumeSq_le"],
}
LOWER = {"grh": ["New.Data.integral_forms_long_of_targetIndexNorm_le"], "grh-compact": ["Data.integral_forms_long"]}


# 版ごとの説明（ソースの star_inequality の証明を読んで書いた）
INTRO = {
    "grh": """主不等式 `New.star_inequality`（`New/Reduction/MainInequality.lean:87`）：m·rem ≤ fa(log b)⁵。

- 上界の不等式は**一つの宣言になっていない**。主不等式の証明の中で、A(a) `span_short_integralRamified_eq_top`（短い形式が張る）、A(b) `indexLe_normalizedPoincare`（指数）、B `enough_forms`（十分な数の形式）を組み合わせ、族を選び（Mathlib の `exists_fun_fin_finrank_span_eq`）、余体積と指数に直す（`TwistedLattice.covolumeLe_of_normSqAt_le`、`TwistedLattice.IndexLe.mono`）。
- 下界の不等式は `New.Data.mul_totalRemainder_le_of_short_target_family`（`New/Determinant/Twist/LongForms.lean:214`）：一次独立な族 y が n ≥ (1−4/b²)d、指数 ≤ δ、余体積 ≤ c を満たせば d(main − 3L) ≤ c + 2δ。
- 比べると main が消える。足りない次元の分 n(main+L) ≤ d(main+L) に main ≥ 0（`mainAmount_nonneg`）を使う。この段だけが使う宣言の多くは、その証明（素数の和の粗い評価）。""",
    "grh-compact": """主不等式 `star_inequality`（`New/Main.lean:121`）：m·rem ≤ (log b)²·fa(log b)³。

- 上界の不等式は `Data.exists_family_covolumeSq_le`（`New/Endgame/LongForms.lean:78`）：A（`Data.short_forms`）と B（`Data.enough_forms`）をまとめ、n ≥ (1−4/b²)d 個の一次独立な族で、指数 ≤ 5d log(1+b²)·fa log³b、余体積 ≤ exp(n(main − m·rem + L)) のものがある。
- 下界の不等式は `Data.integral_forms_long`（`New/Endgame/LongForms.lean:63`）：同じ形の族について d(main − 3L) ≤ V + 2δ。
- 主不等式の証明は算数だけ。足りない次元の分は、main ≥ 0 ではなく粗い評価 |main| + m|rem| ≤ b²x⁹⁹（`abs_mainHeight_add_remainder_le`）で処理する。""",
}
# 図では、尺度の比較やインスタンスのような、どこでも使う補題を省く（表には載せる）
HIDE = ("Magnitudes", "Lib.")
HIDE_NAMES = ("toFact", "toIsDomain", "toNumberField", "toIsCMField", "isIntegral_rat", "HasLogBound.out")


def short(n):
    return n.removeprefix("New.").removeprefix("Data.")


def main():
    for ed in sys.argv[1:] or ["grh", "grh-compact"]:
        g = Graph(ed, drop_shared_proofs=True)
        star = g.resolve(STAR[base(ed)])
        up = [g.resolve(x) for x in UPPER[base(ed)]]
        lo = [g.resolve(x) for x in LOWER[base(ed)]]
        U, L = g.closure(up), g.closure(lo)
        only = g.closure([star]) - U - L  # 推論の段だけが使う
        thm = lambda n: g.decls[n]["kind"] == "thm" and not short(n).split(".")[-1].startswith("inst")

        def role(y):
            if y in up:
                return "上界の根"
            if y in lo:
                return "下界の根"
            if y in only:
                return "推論の段だけ"
            return "共有（" + "・".join(k for k, S in (("上界", U), ("下界", L)) if y in S) + "）"

        buf = []

        def print(*a):  # noqa: A001  標準出力と版ごとのファイルの両方へ
            builtins.print(*a)
            buf.append(" ".join(str(x) for x in a))
        print(f"## {ed}\n")
        print(INTRO[base(ed)] + "\n")
        print("上界・下界の不等式の中には入らない。上界の側は下界の根を使わず、下界の側も上界の根を使わない" if
              not any(x in U for x in lo) and not any(x in L for x in up) else "（上界と下界が互いを使う）")
        print("\n（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。）\n")
        print("### 主不等式が直接使う定理\n")
        rows = [[f"`{y}`", g.module(y), role(y)] for y in sorted(g.succ[star]) if thm(y)]
        print(md_table(["定理", "モジュール", "役割"], rows) + "\n")
        print("### 推論の段だけが使う宣言（上界・下界の閉包の外）\n")
        rows = [[f"`{y}`", g.module(y), g.decls[y]["kind"],
                 "、".join(f"`{short(z)}`" for z in sorted(g.succ[y] & only)) or "—"]
                for y in sorted(only)]
        print(md_table(["宣言", "モジュール", "種類", "使う（この中の）"], rows) + "\n")
        # 図：推論の段の定理と、それが直接使う定理（根・共有の補題）
        nodes = {y for y in only if thm(y) or y == star}
        hidden = lambda n: n not in up + lo and (g.module(n).startswith("Lib.") or "Magnitudes" in g.module(n)
                                                  or n.endswith(HIDE_NAMES))
        edges = set()
        for x in nodes:
            for y in g.succ[x]:
                if y in nodes or (thm(y) and y not in only and not hidden(y)):
                    edges.add((x, y))
        allnodes = nodes | {y for _, y in edges}
        ids = {n: f"n{i}" for i, n in enumerate(sorted(allnodes))}
        print("### 図\n")
        print("主不等式（二重枠）から、上界の根・下界の根（台形）と、推論の段だけが使う補題へ。尺度の比較（`le_of_hasLogBound` など）"
              "とインスタンスは省いた（上の表にはある）。\n")
        print("```mermaid\nflowchart TD")
        for n in sorted(allnodes):
            r = role(n) if n != star else "主"
            shape = {"主": ('[["', '"]]'), "上界の根": ('[/"', '"/]'), "下界の根": ('[\\"', '"\\]')}.get(r, ('["', '"]'))
            print(f'  {ids[n]}{shape[0]}{short(n)}{shape[1]}')
        for x, y in sorted(edges):
            print(f"  {ids[x]} --> {ids[y]}")
        for n in sorted(allnodes):
            r = role(n) if n != star else "主"
            cls = {"主": "star", "上界の根": "up", "下界の根": "lo", "推論の段だけ": "ded"}.get(r, "shared")
            print(f"  class {ids[n]} {cls}")
        print("  classDef star stroke-width:3px\n  classDef up stroke-dasharray:4 2\n"
              "  classDef lo stroke-dasharray:1 2\n  classDef shared opacity:0.7\n```\n")
        out = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "data", ed, "deduction-layer.md")
        open(out, "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
