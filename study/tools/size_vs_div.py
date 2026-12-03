"""上界で、① を使う大きさの側と、③ を使う整除性の側が、どの道具を共有し、どこで合流するか。読むだけ。

使い方：python3 -I study/tools/size_vs_div.py [grh|grh-compact ...]
  版ごとに study/data/<版>/size-vs-div.md に書く（標準出力にも出す）。
- 二つの側：大きさの定理 SIZE（① を使う）と整除性の定理 DIV（③ を使う）。どちらも合成持ち上げについての主張。
- 側の宣言：その定理の閉包の New の宣言（New の中の辺だけ）から、jet の評価（TARGETS）の閉包と、データの設定
  （DATA_PREFIX）を除いたもの。共通部分を「共有する道具」とする。
- 合流点：大きさの定理と整除性の定理の両方に依存する New の宣言のうち、極小のもの。根（上界の不等式）が
  それぞれの側を使うかも表にする。
- 図：主な宣言 NODES だけを残した縮約グラフ（contract_graph.contracted）。
辺は共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。
"""
import builtins
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from contract_graph import contracted  # noqa: E402
from depgraph import base, Graph, md_table  # noqa: E402

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CFG = {
    "grh": dict(
        size="ThetaLift.ChainConjugateNormBound.weylNormSq_le_exp", div="New.Data.exists_err_gaugeLe_compositeLift",
        t1=["CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"],
        t3=["Parameters.norm_schurJet_jetSeries_le_of_charges", "Parameters.mem_raises_predictedDivisibility_factorialLoss"],
        roots=[("A(a)", "New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top"), ("A(b)", "ProductFormula.coordinateMinorNorm_le_of_colengthNorm"),
               ("B", "MatrixAlgebra.exists_few_translates_finrank_map_ge")],
        data=("New.Reduction.Data", "New.Derivatives.Field"),
        nodes=[("A(a) 短い形式が張る", "New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top"),
               ("A(b) 整数性と指数", "ProductFormula.coordinateMinorNorm_le_of_colengthNorm"),
               ("正規化の因子 c_B の大きさ", "New.Data.sum_gain_mul_log_sub_sum_gainExponent_mul_log_le"),
               ("シーソー：下の鎖 = 合成持ち上げ", "New.Data.exists_lowerChain_poincare_eq"),
               ("合成持ち上げの大きさ", "ThetaLift.ChainConjugateNormBound.weylNormSq_le_exp"),
               ("合成持ち上げの整除性", "New.Data.exists_err_gaugeLe_compositeLift"),
               ("鎖を核の積の和に展開", "ThetaLift.IsJointlyInvariant.sum_chain_eq_sum_kernelProduct"),
               ("鎖のデータを平行移動の和に", "New.Data.IsChainDatum.gluedTensor_eq_sum_translates"),
               ("持ち上げ一本の大きさ", "CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"),
               ("衝突の勘定", "New.Data.IsWeakChainDatum.gaugeLe_chain_collisionSum"),
               ("①", "CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"),
               ("③′ 持ち上げ一本", "Parameters.mem_raises_predictedDivisibility_factorialLoss"),
               ("ヤング図形", "New.Data.columnCount")]),
    "grh-compact": dict(
        size="weylNormSq_Bmu_le", div="exists_indexDvd_Bmu_divisible",
        t1=["Parameters.norm_jet_le_of_isAdmissibleComb"], t3=["Data.IsGoodDatum.mem_raises"],
        roots=[("A（a と b）", "Data.short_forms"), ("B", "Data.enough_forms"), ("上界の不等式", "Data.exists_family_covolumeSq_le")],
        data=("New.Data.",),
        nodes=[("上界の不等式", "Data.exists_family_covolumeSq_le"), ("A（a と b）", "Data.short_forms"),
               ("B_μ の大きさ", "weylNormSq_Bmu_le"), ("B_μ の整除性", "exists_indexDvd_Bmu_divisible"),
               ("鎖を和に展開", "exists_chain_eq_sum"), ("①", "Parameters.norm_jet_le_of_isAdmissibleComb"),
               ("③′ 持ち上げ一本", "Data.IsGoodDatum.mem_raises"), ("ヤング図形", "Data.κ")]),
}


def short(n):
    for pre in ("New.", "Data.", "Parameters."):
        n = n.removeprefix(pre)
    return n


def main():
    for ed in sys.argv[1:] or ["grh", "grh-compact"]:
        cf = CFG[base(ed)]
        buf = []

        def print(*a):  # noqa: A001
            builtins.print(*a)
            buf.append(" ".join(str(x) for x in a))
        g = Graph(ed, drop_shared_proofs=True)
        us = g.users()
        s1, s3 = g.resolve(cf["size"]), g.resolve(cf["div"])
        loc = lambda n: f"{g.module(n).removeprefix('New.')}:{g.decls[n]['line']}"

        def side(s, ts):
            C = g.closure([s])
            ex = g.closure([g.resolve(t) for t in ts])
            N = g.closure([s], ban={n for n in C if not g.is_new(n)})
            return {n for n in N if n not in ex and not g.module(n).startswith(cf["data"])}
        A, B = side(s1, cf["t1"]), side(s3, cf["t3"])
        print(f"## {ed}：上界での大きさの側（①）と整除性の側（③）\n")
        print(f"大きさの側：`{short(s1)}`（{loc(s1)}）。整除性の側：`{short(s3)}`（{loc(s3)}）。"
              "それぞれの閉包の New の宣言から、jet の評価の閉包とデータの設定を除いて比べた。\n")
        print(md_table(["", "宣言の数"], [["大きさの側", len(A)], ["整除性の側", len(B)], ["共有する道具", len(A & B)],
                                       ["大きさの側だけ", len(A - B)], ["整除性の側だけ", len(B - A)]]) + "\n")
        mods = lambda S, k: "、".join(f"`{m}`（{c}）" for m, c in collections.Counter(
            g.module(n).removeprefix("New.") for n in S).most_common(k))
        print("### 共有する道具\n")
        print("モジュール：" + mods(A & B, 12) + "\n")
        print("定義：" + "、".join(f"`{short(n)}`" for n in sorted(A & B, key=short)
                                if g.decls[n]["kind"] in ("def", "structure", "inductive", "abbrev")
                                and not short(n).startswith(("inst", "decEq"))) + "\n")
        ln = lambda n: int(g.decls[n].get("end_line") or 0) - int(g.decls[n]["line"] or 0) + 1
        print("定理（8 行以上）：" + "、".join(f"`{short(n)}`" for n in sorted(A & B, key=short)
                                         if g.decls[n]["kind"] == "thm" and ln(n) >= 8) + "\n")
        print("### 片方だけ\n")
        print("大きさの側だけのモジュール：" + mods(A - B, 8) + "\n")
        print("整除性の側だけのモジュール：" + mods(B - A, 12) + "\n")
        # 合流点
        def anc(t):
            s, st = {t}, [t]
            while st:
                x = st.pop()
                for y in us.get(x, ()):
                    if y not in s:
                        s.add(y)
                        st.append(y)
            return s
        both = {x for x in anc(s1) & anc(s3) if g.is_new(x)}
        mins = sorted(x for x in both if not any(y in both for y in g.succ[x]))
        print("### 合流点と、根がどちらの側を使うか\n")
        print("合流点（両方の側に依存する New の宣言のうち極小のもの）：" +
              "、".join(f"`{short(x)}`（{loc(x)}）" for x in mins) + "\n")
        rows = []
        for lab, r in cf["roots"]:
            r = g.resolve(r)
            c = g.closure([r])
            rows.append([lab, f"`{short(r)}`", "○" if s1 in c else "—", "○" if s3 in c else "—"])
        print(md_table(["根", "宣言", "大きさの側を使う", "整除性の側を使う"], rows) + "\n")
        nodes = [(lab, g.resolve(n)) for lab, n in cf["nodes"]]
        E = contracted(g, nodes)
        ids = {n: f"s{i}" for i, (_, n) in enumerate(nodes)}
        print("```mermaid\nflowchart TD")
        for lab, n in nodes:
            print(f'  {ids[n]}["{lab}<br/>{short(n)}"]')
        for x, y in sorted(E, key=lambda e: (ids[e[0]], ids[e[1]])):
            print(f"  {ids[x]} --> {ids[y]}")
        print("```\n")
        print("図：主な宣言だけを残し、間を飛ばした依存（X → Y は、X からほかの節点を通らずに Y に届くこと）。\n")
        open(os.path.join(ROOT_DIR, "study", "data", ed, "size-vs-div.md"), "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
