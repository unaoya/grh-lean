"""名前を挙げた宣言だけを残し、間の宣言を飛ばした依存の縮約グラフ。辺の見方を変えて比べる。読むだけ。

使い方：python3 -I study/tools/contract_graph.py [grh|grh-compact ...]
  版ごとに study/data/<版>/contract-upper.md に書く（標準出力にも出す）。
- 節点 NODES（ラベルと宣言名）。X → Y は「X から、ほかの節点を通らずに Y に届く」とき。
- 辺の見方（depgraph.Graph の view）：全部／存在を除く（定義の値の中で存在定理を choose する辺を除く）／
  定義の中の定理を除く（定義の値の中から定理への辺を全部除く）。コードは変えずに、辺の選び方だけを変える。
- 見方ごとに、縮約の辺の表と mermaid の図。見方で消えた辺も書く。
"""
import builtins
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import base, Graph, md_table  # noqa: E402

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
VIEWS = ["全部", "存在を除く", "定義の中の定理を除く"]
NODES = {
    "grh": [("①", "CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"),
            ("③", "CyclotomicTower.Parameters.norm_schurJet_jetSeries_le_of_charges"),
            ("A(a)", "New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top"),
            ("A(b)", "ProductFormula.coordinateMinorNorm_le_of_colengthNorm"),
            ("B", "MatrixAlgebra.exists_few_translates_finrank_map_ge"),
            ("下界 C", "New.Data.mul_totalRemainder_le_of_short_target_family"),
            ("主不等式（上界の組み立てを含む）", "New.star_inequality")],
    "grh-compact": [("①", "norm_jet_le_of_isAdmissibleComb"),
                    ("③′", "Data.IsGoodDatum.mem_raises"),
                    ("A（a と b）", "Data.short_forms"),
                    ("B", "Data.enough_forms"),
                    ("上界の不等式", "Data.exists_family_covolumeSq_le"),
                    ("下界 C", "Data.integral_forms_long"),
                    ("主不等式", "star_inequality")],
}


def contracted(g, nodes):
    names = {n for _, n in nodes}
    edges = set()
    for lab, x in nodes:
        seen, st = {x}, list(g.succ[x])
        while st:
            y = st.pop()
            if y in seen:
                continue
            seen.add(y)
            if y in names:
                edges.add((x, y))
                continue
            st.extend(g.succ[y])
    return edges


def main():
    for ed in sys.argv[1:] or ["grh", "grh-compact"]:
        buf = []

        def print(*a):  # noqa: A001
            builtins.print(*a)
            buf.append(" ".join(str(x) for x in a))
        print(f"## {ed}：jet の評価・上界・下界・主不等式の縮約グラフ\n")
        print("X → Y は「X の証明（か定義）から、ほかの節点を通らずに Y に届く」。間の宣言は飛ばした。\n")
        res = {}
        lab_of = None
        for view in VIEWS:
            g = Graph(ed, view=view, drop_shared_proofs=(view == "全部"))
            nodes = [(lab, g.resolve(n)) for lab, n in NODES[base(ed)]]
            lab_of = {n: lab for lab, n in nodes}
            res[view] = contracted(g, nodes)
        allE = sorted(set().union(*res.values()), key=lambda e: (lab_of[e[0]], lab_of[e[1]]))
        rows = [[lab_of[x], lab_of[y]] + ["○" if (x, y) in res[v] else "—" for v in VIEWS] for x, y in allE]
        print(md_table(["から", "へ"] + VIEWS, rows) + "\n")
        print("（「全部」は共有の補助の証明 `_proof_N` だけを通る辺も除いた見方。ほかの二つは depgraph の view の定義どおり。）\n")
        for view in VIEWS:
            ids = {n: f"n{i}" for i, (_, n) in enumerate(NODES[base(ed)])}
            g = Graph(ed)
            nodes = [(lab, g.resolve(n)) for lab, n in NODES[base(ed)]]
            idm = {n: f"n{i}" for i, (_, n) in enumerate(nodes)}
            print(f"### 見方：{view}\n")
            print("```mermaid\nflowchart TD")
            for lab, n in nodes:
                print(f'  {idm[n]}["{lab}<br/>{n.removeprefix("New.").removeprefix("Data.").removeprefix("Parameters.")}"]')
            for x, y in sorted(res[view]):
                print(f"  {idm[x]} --> {idm[y]}")
            print("```\n")
        out = os.path.join(ROOT_DIR, "study", "data", ed, "contract-upper.md")
        open(out, "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
