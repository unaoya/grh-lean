"""① と ③ が「ヴェイユ表現の側のテータ関数」と「CM 楕円曲線のテータ関数の積」をどうつなぐかの依存。読むだけ。

使い方：python3 -I study/tools/theta_links.py
  study/data/grh/theta-links.md に書く（標準出力にも出す）。grh だけ。
- 二種類のテータ関数：(A) Sch(V) のベクトル（真空の平行移動の組み合わせ）のテータ関数、(B) CM 曲線のテータ関数の積。
- 表：つなぐ宣言（NODES）が ① と ③ の閉包に入るか。「定義を通る道を除く」は、整な真空の尺度を choose する存在定理
  `exists_mul_vacElem_integral_bounded` を通らずに届くか（θ° の定義を通る道だけで届くものを区別する）。
- 図：NODES だけを残した縮約グラフ（contract_graph.contracted）。X → Y は、X からほかの節点を通らずに Y に届くこと。
辺は共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。
"""
import builtins
import os
import sys

ED = sys.argv[1] if len(sys.argv) > 1 else "grh"  # 版（既定は grh）

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from contract_graph import contracted  # noqa: E402
from depgraph import Graph, md_table  # noqa: E402

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SCALE = "Parameters.exists_mul_vacElem_integral_bounded"
NODES = [
    ("①", "目標", "Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"),
    ("③", "目標", "Parameters.norm_schurJet_jetSeries_le_of_charges"),
    ("① 第 4 段：平行移動の共役", "①", "Parameters.exists_isJetConjugate_translates"),
    ("③ 正規形を持つこと", "③", "Parameters.hasNormalForm_jetSeries_atRoot"),
    ("③ 辞書：(A) = (B)^N × 整な級数（ℂ_p で）", "③", "Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul"),
    ("③ 多変数の正規形", "③", "Parameters.hasNormalForm_atRoot"),
    ("③ 真空の展開", "③", "Parameters.isVacuumExpansion_of_fourierRepresentatives"),
    ("① テータ積のベクトルがある：(A) = (B)（ℂ で、一つのベクトル）", "①", "Parameters.exists_isThetaProduct"),
    ("θ° の尺度（choose）", "共通", SCALE),
    ("CM の主定理（Lib）", "共通", "CMLattice.exists_complexMultiplicationData"),
    ("フレームから積の分解", "共通", "Parameters.exists_isResolutionProduct_of_isTightFrame"),
    ("テータ関数が積なら jet の級数も積", "共通", "Space.jetSeries_eq_prod_of_entireTheta_smul"),
]
COLORS = {"目標": ("g", "#eeeeee"), "①": ("a", "#f6d6d6"), "③": ("b", "#d6e4f6"), "共通": ("c", "#f3f0d0")}


def short(n):
    for pre in ("New.", "Parameters.", "CMLattice.", "Space."):
        n = n.removeprefix(pre)
    return n


def main():
    buf = []

    def print(*a):  # noqa: A001
        builtins.print(*a)
        buf.append(" ".join(str(x) for x in a))
    g = Graph(ED, drop_shared_proofs=True)
    nodes = [(lab, k, g.resolve(n)) for lab, k, n in NODES]
    e1, e3 = nodes[0][2], nodes[1][2]
    sc = g.resolve(SCALE)
    C1, C3 = g.closure([e1]), g.closure([e3])
    D1, D3 = g.closure([e1], ban={sc}), g.closure([e3], ban={sc})
    print("## grh：① と ③ は、ヴェイユ表現の側のテータ関数 (A) と CM 曲線のテータ関数の積 (B) をどうつなぐか\n")
    rows = []
    for lab, k, n in nodes[2:]:
        mk = lambda C, D: ("○" if n in D else "定義を通る道だけ") if n in C else "—"
        rows.append([lab, f"`{short(n)}`", f"{g.module(n).removeprefix('New.').removeprefix('Lib.')}:{g.decls[n]['line']}",
                     mk(C1, D1), mk(C3, D3)])
    print(md_table(["宣言", "名前", "場所", "① の閉包", "③ の閉包"], rows) + "\n")
    print(f"「定義を通る道だけ」：整な真空 θ° の尺度を choose する存在定理 `{short(sc)}` を通る道でしか届かない"
          "（θ° の定義から入るだけで、証明では使わない）。\n")
    E = contracted(g, [(lab, n) for lab, _, n in nodes])
    ids = {n: f"t{i}" for i, (_, _, n) in enumerate(nodes)}
    print("```mermaid\nflowchart TD")
    for lab, k, n in nodes:
        print(f'  {ids[n]}["{lab}<br/>{short(n)}"]')
    for x, y in sorted(E, key=lambda e: (ids[e[0]], ids[e[1]])):
        print(f"  {ids[x]} --> {ids[y]}")
    for cid, col in COLORS.values():
        print(f"  classDef k{cid} fill:{col},stroke:#888,color:#111")
    for lab, k, n in nodes:
        print(f"  class {ids[n]} k{COLORS[k][0]}")
    print("```\n")
    print("図：選んだ宣言だけを残し、間を飛ばした依存。色は、灰：目標、赤：① だけが使う、青：③ だけが使う、黄：共通の土台。\n")
    open(os.path.join(ROOT_DIR, "study", "data", ED, "theta-links.md"), "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
