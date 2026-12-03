"""主不等式を上界と下界から出す段の依存を調べる。読むだけ（出力は標準出力）。

使い方：python3 -I study/tools/star_split.py [grh|grh-compact ...]
1. 主不等式が直接使う宣言を、上界の側・下界の側・両方・どちらでもない（一般の補題）に分ける。
   上界の側・下界の側は、下の UPPER・LOWER の根の閉包に入るかで決める。
2. 上界の閉包と下界の閉包の大きさ、共通部分の大きさ（New だけ）と、共通部分の多いフォルダ。
3. 片方の根が、もう片方の閉包に入るか（上界と下界が互いを使うか）。
根は手で選んだ（ソースの star_inequality の証明から）。閉包は依存の全部の辺。
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import base, Graph, md_table  # noqa: E402

STAR = {"grh": "New.star_inequality", "grh-compact": "star_inequality"}
UPPER = {
    # grh では上界をまとめた宣言が無く、主不等式の証明の中で A(a)・A(b)・B を組み合わせる
    "grh": ["New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top", "New.Data.targetIndexNorm_projectedPoincare_le",
            "MatrixAlgebra.exists_few_translates_finrank_map_ge"],
    # compact では A と B を一つの補題にまとめてある
    "grh-compact": ["Data.exists_family_covolumeSq_le"],
}
LOWER = {"grh": ["New.Data.integral_forms_long_of_targetIndexNorm_le"], "grh-compact": ["Data.integral_forms_long"]}


def main():
    for ed in sys.argv[1:] or ["grh", "grh-compact"]:
        g = Graph(ed)
        star = g.resolve(STAR[base(ed)])
        up = [g.resolve(x) for x in UPPER[base(ed)]]
        lo = [g.resolve(x) for x in LOWER[base(ed)]]
        U, L = g.closure(up), g.closure(lo)
        print(f"## {ed}\n")
        print(f"主不等式 `{star}`（{g.module(star)}）。上界の根：" + "、".join(f"`{x}`" for x in up)
              + "。下界の根：" + "、".join(f"`{x}`" for x in lo) + "\n")
        rows = []
        for y in sorted(g.succ[star]):
            side = ("上界" if y in U else "") + ("・下界" if y in L else "")
            side = side.lstrip("・") or "どちらでもない"
            if y in up or y in lo:
                side += "（根）"
            rows.append([f"`{y}`", g.module(y), g.decls[y]["kind"], side])
        print("### 主不等式が直接使う宣言\n")
        print(md_table(["宣言", "モジュール", "種類", "どちらの閉包"], rows) + "\n")
        Un, Ln = {n for n in U if g.is_new(n)}, {n for n in L if g.is_new(n)}
        C = Un & Ln
        print("### 閉包の大きさ\n")
        print(md_table(["", "全部", "New"], [
            ["上界", len(U), len(Un)], ["下界", len(L), len(Ln)], ["共通", len(U & L), len(C)],
            ["上界だけ", len(U - L), len(Un - Ln)], ["下界だけ", len(L - U), len(Ln - Un)]]) + "\n")
        print("上界が下界の根を使うか：" + ("使う" if any(x in U for x in lo) else "使わない")
              + "。下界が上界の根を使うか：" + ("使う" if any(x in L for x in up) else "使わない") + "\n")
        print("### 共通部分（New）の多いフォルダ\n")
        print(md_table(["フォルダ", "数"], [[f, c] for f, c in g.count_by(C, level=3).most_common(12)]) + "\n")
        star_cl = g.closure([star])
        print(f"主不等式の閉包 {len(star_cl)}、上界 ∪ 下界の閉包 {len(U | L)}、"
              f"その外（主不等式の段だけが使う）{len(star_cl - U - L)}：" + "、".join(
                  f"`{x}`" for x in sorted(star_cl - U - L) if g.is_new(x)) + "\n")


if __name__ == "__main__":
    main()
