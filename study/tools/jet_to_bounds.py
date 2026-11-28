"""jet の四つの評価から上界・下界の不等式を出す段（橋の段）の宣言と依存。読むだけ。

使い方：python3 -I study/tools/jet_to_bounds.py [grh|grh-compact ...]
  標準出力に出し、版ごとに study/data/<版>/jet-to-bounds.md にも書く（HTML の節「jet から上界・下界へ」の材料）。

橋の段 = 上界（または下界）の根の閉包のうち、jet の評価の頂点（HEADS）のどれかを使う宣言（頂点そのものは除く）。
つまり、根から頂点への道の上にある宣言。jet の評価の中身と、jet を通らない材料（シーソー、ポアンカレ級数、
ガロア表現など）は箱として扱う。表には、各宣言が届く頂点と、直接使う「橋の外の New の定理」の数（ほかの材料の入り口）を出す。
頂点は study/notes/code-analysis.md の「jet の四つの評価」の表と同じ。辺は共有の補助の証明を除いた見方。
"""
import builtins
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from deduction_layer import LOWER, UPPER  # noqa: E402
from depgraph import Graph, md_table  # noqa: E402

HEADS = {
    "grh": [("①", "New.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination", "大きさ ≤ s_∞"),
            ("②", "New.Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize", "大きさ = s_∞（L 値）"),
            ("③a", "New.Parameters.exists_hasNormalForm", "正規形（フロベニウス合同）"),
            ("③b", "New.Parameters.norm_jet_minorProd_jetSeries_le", "jet の付値 ≥ s_fin"),
            ("③c", "New.Parameters.mem_raises_predictedDivisibility", "持ち上げ一本の付値 ≥ s_fin"),
            ("④", "exists_rpow_neg_localPrimeSumTotal_le_norm_coeff", "付値 ≤ s_fin（鋭さ）")],
    "grh-compact": [("①", "norm_jet_le_of_isAdmissibleComb", "大きさ ≤ s_∞"),
                    ("②", "Data.Pair.log_norm_map_norm_sq_trivialLift", "大きさ = s_∞（L 値）"),
                    ("③a", "thetaProducts_normal_form", "正規形"),
                    ("③c", "Data.IsGoodDatum.mem_raises", "持ち上げ一本の付値 ≥ s_fin"),
                    ("④", "Data.depth_indicator_jet", "付値 ≤ s_fin（鋭さ）")],
}


def short(n):
    return n.removeprefix("New.").removeprefix("Data.").removeprefix("Parameters.")


def main():
    for ed in sys.argv[1:] or ["grh", "grh-compact"]:
        buf = []

        def print(*a):  # noqa: A001
            builtins.print(*a)
            buf.append(" ".join(str(x) for x in a))
        g = Graph(ed, drop_shared_proofs=True)
        us = g.users()
        heads = [(lab, g.resolve(h), what) for lab, h, what in HEADS[ed]]
        hset = {h for _, h, _ in heads}
        # 各頂点を使う宣言（祖先）
        anc = {}
        for lab, h, _ in heads:
            a, st = {h}, [h]
            while st:
                x = st.pop()
                for y in us.get(x, ()):
                    if y not in a:
                        a.add(y)
                        st.append(y)
            anc[lab] = a
        print(f"## {ed}\n")
        print("jet の評価の頂点：" + "、".join(f"{lab} `{short(h)}`（{what}）" for lab, h, what in heads) + "\n")
        print("（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。）\n")
        for side, roots in (("上界", UPPER[ed]), ("下界", LOWER[ed])):
            rs = [g.resolve(r) for r in roots]
            C = g.closure(rs)
            used = [lab for lab, h, _ in heads if h in C]
            B = {x for x in C if x not in hset and any(x in anc[lab] for lab in used)}
            print(f"### {side}（根：" + "、".join(f"`{short(r)}`" for r in rs) + "）\n")
            print("使う評価：" + "、".join(used) + "。使わない評価：" + ("、".join(lab for lab, _, _ in heads if lab not in used) or "なし")
                  + f"。橋の段の宣言 {len(B)}（定理 {sum(g.decls[x]['kind'] == 'thm' for x in B)}）。\n")
            rows = []
            for x in sorted(B, key=lambda n: (g.module(n), n)):
                reach = "".join(lab for lab in used if x in anc[lab])
                other = [y for y in g.succ[x] if y not in B and y not in hset and g.is_new(y)
                         and g.decls[y]["kind"] == "thm" and not any(y in anc[lab] for lab in used)]
                d = g.decls[x]
                ln = int(d["end_line"]) - int(d["line"]) + 1 if d.get("end_line") else ""
                rows.append([f"`{short(x)}`", f"{g.module(x)}:{d['line']}", d["kind"], ln, reach, len(other)])
            print(md_table(["宣言", "場所", "種類", "行数", "届く評価", "ほかの材料（New の定理、直接）"], rows) + "\n")
            # 図
            nodes = B | {h for _, h, _ in heads if h in C}
            ids = {n: f"n{i}" for i, n in enumerate(sorted(nodes))}
            lab_of = {h: lab for lab, h, _ in heads}
            print("```mermaid\nflowchart TD")
            for n in sorted(nodes):
                if n in rs:
                    print(f'  {ids[n]}[["{short(n)}"]]')
                elif n in lab_of:
                    print(f'  {ids[n]}(["{lab_of[n]} {short(n)}"])')
                else:
                    print(f'  {ids[n]}["{short(n)}"]')
            for x in sorted(B):
                for y in sorted(g.succ[x] & nodes):
                    print(f"  {ids[x]} --> {ids[y]}")
            print("```\n")
        out = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "data", ed, "jet-to-bounds.md")
        open(out, "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
