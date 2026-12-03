"""① の証明の主な宣言だけを残した縮約グラフを、層ごとに描く。代数・解析・組合せのどれに届くかも調べる。読むだけ。

使い方：python3 -I study/tools/e1_layers.py [grh|grh-compact ...]
  版ごとに study/data/<版>/e1-layers.md に書く（標準出力にも出す）。
- 節点 NODES：(層, 種類, 宣言)。層と種類は手で付けた（種類は Claude の分類）。
- X → Y は「X から、ほかの節点を通らずに Y に届く」（contract_graph.contracted）。間の宣言は飛ばした。
- 機械の判定：節点の閉包の、フォルダ SETS の Lib の宣言の数。代数＝ `Lib.Shimura`（CM の一意化と複素テータ。
  データの土台の `Lib.ClassField`・`AutomorphicTheory.ThetaFunction.CM` はどこにでも入るので数えない）、解析＝測度・解析・フォック模型・混合模型、
  組合せ＝ `AutomorphicTheory.AutomorphicForm.GLn.SchurModule`。
- jet を積分で書く Lib の基本の式 BASE（`jet_jetSeries_eq_theta`・`theta_integrated`）にはほぼすべての節点が届くので、
  図では三段目の節点からの辺だけを描く（表にはすべての節点の数がある）。
辺は共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。Lib の節点は六角形。
"""
import builtins
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from contract_graph import contracted  # noqa: E402
from depgraph import base as cfg_key, Graph, md_table  # noqa: E402

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
KINDS = {"組": "組み立て", "代": "代数", "解": "解析", "合": "組合せ", "初": "初等的な不等式"}
COLORS = {"組": "#eeeeee", "代": "#f6d6d6", "解": "#d6e4f6", "合": "#dcf0d6", "初": "#f3f0d0"}
LAYERS = {1: "一段目：根", 2: "二段目：二つの部品", 3: "三段目：コーシーの評価", 4: "四段目：ガロア共役と真空の大きさ"}
NODES = {
    "grh": [
        (1, "組", "Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"),
        (1, "合", "sqrt_weylNormSq_le_of_dual"),
        (2, "合", "Parameters.hasConjugateGrowth_schurCoeffPoly"),
        (2, "合", "weylNormSq_schur_le"),
        (2, "初", "sqrt_prod_pow_le_exp"),
        (2, "組", "Parameters.norm_jet_le_of_isVacuumCombination"),
        (2, "代", "pairWeil_apply"),
        (2, "代", "Space.finHeisenbergOp_eq_rho_of_dotProduct_self_eq_zero"),
        (3, "解", "Parameters.norm_jet_translate_le"),
        (3, "解", "Parameters.map_jet_eq_integral"),
        (3, "解", "Space.jet_jetSeries_eq_theta"),
        (3, "解", "Space.theta_integrated"),
        (3, "解", "norm_integral_normalizedVolume_le"),
        (4, "代", "Parameters.exists_isJetConjugation"),
        (4, "代", "Parameters.exists_isJetConjugate_translates"),
        (4, "代", "Space.ScalesTranslations.map_omega"),
        (4, "代", "Parameters.IsJetConjugation.norm_map_intVacuum_le"),
        (4, "代", "Parameters.norm_gal_intVacuum_le"),
        (4, "解", "Parameters.norm_omega_vac_le_packing"),
    ],
    "grh-compact": [
        (1, "組", "Parameters.norm_jet_le_of_isAdmissibleComb"),
        (1, "合", "sqrt_weylNormSq_le_of_dual"),
        (2, "合", "weylNormSq_schur_le"),
        (2, "初", "pow_le_exp_log_factorial_add"),
        (2, "代", "pairWeil_apply"),
        (3, "解", "Space.jet_jetSeries_eq_theta"),
        (3, "解", "Space.theta_integrated"),
        (3, "解", "HasGaussianIntegral.integral_exp_eq"),
        (4, "代", "exists_semilinear_isJetConjugate"),
        (4, "代", "exists_isJetConjugate_generator"),
        (4, "代", "Space.semilinear_intertwines_weil"),
        (4, "代", "norm_intVacuum_le"),
    ],
}
SETS = {"代": ("Lib.Shimura",), "解": ("Foundations.Analysis.General.Measure", "Lib.General.Analysis", "AutomorphicTheory.Weil.Fock", "AutomorphicTheory.Weil.MixedModel"),
        "合": ("AutomorphicTheory.AutomorphicForm.GLn.SchurModule",)}
BASE = ("Space.jet_jetSeries_eq_theta", "Space.theta_integrated")


def short(n):
    for pre in ("New.", "Parameters.", "Space."):
        n = n.removeprefix(pre)
    return n


def main():
    for ed in sys.argv[1:] or ["grh", "grh-compact"]:
        buf = []

        def print(*a):  # noqa: A001
            builtins.print(*a)
            buf.append(" ".join(str(x) for x in a))
        g = Graph(ed, drop_shared_proofs=True)
        nodes = [(lay, k, g.resolve(n)) for lay, k, n in NODES[cfg_key(ed)]]
        base = {g.resolve(n) for n in BASE}
        layer = {n: lay for lay, _, n in nodes}
        E = contracted(g, [(short(n), n) for _, _, n in nodes])
        ids = {n: f"n{i}" for i, (_, _, n) in enumerate(nodes)}
        print(f"## {ed}：① の証明の主な宣言と、その依存（縮約）\n")
        print("```mermaid\nflowchart TD")
        for lay, title in LAYERS.items():
            ms = [(k, n) for l2, k, n in nodes if l2 == lay]
            if not ms:
                continue
            print(f'  subgraph L{lay}["{title}"]')
            for k, n in ms:
                lab = f"{short(n)}<br/>（{KINDS[k]}）"
                print(f'    {ids[n]}["{lab}"]' if g.is_new(n) else f'    {ids[n]}{{{{"{lab}"}}}}')
            print("  end")
        for x, y in sorted(E, key=lambda e: (ids[e[0]], ids[e[1]])):
            if y in base and layer[x] != 3:
                continue
            print(f"  {ids[x]} --> {ids[y]}")
        for k, col in COLORS.items():
            print(f"  classDef k{k} fill:{col},stroke:#888,color:#111")
        for _, k, n in nodes:
            print(f"  class {ids[n]} k{k}")
        print("```\n")
        print("図：四角が New、六角形が Lib。色は種類（灰：組み立て、赤：代数、青：解析、緑：組合せ、黄：初等的な不等式）。"
              "X → Y は、X から、ほかの節点を通らずに Y に届くこと。jet を積分で書く基本の式（`jet_jetSeries_eq_theta`・`theta_integrated`）"
              "への辺は三段目からのものだけを描いた（ほかの節点からの辺：" +
              "、".join(f"`{short(x)}`" for x, y in sorted(E) if y in base and layer[x] != 3 and y == min(base)) + "）。\n")
        rows = []
        for lay, k, n in nodes:
            cl = g.closure([n])
            hit = [sum(1 for x in cl if not g.is_new(x) and g.module(x).startswith(SETS[m])) for m in ("代", "解", "合")]
            rows.append([LAYERS[lay].split("：")[0], f"`{short(n)}`", "New" if g.is_new(n) else "Lib",
                         f"{g.module(n).removeprefix('New.').removeprefix('Lib.')}:{g.decls[n]['line']}", KINDS[k]] + hit +
                        [len(cl)])
        print("表：Claude の分類と、閉包に入る Lib の宣言の数（機械の判定）。代数＝ `Lib.Shimura`、解析＝ `Foundations.Analysis.General.Measure`・"
              "`Lib.General.Analysis`・`AutomorphicTheory.Weil.Fock`・`AutomorphicTheory.Weil.MixedModel`、組合せ＝ `AutomorphicTheory.AutomorphicForm.GLn.SchurModule`。\n")
        print(md_table(["層", "宣言", "", "場所", "Claude の分類", "代数（Shimura）", "解析", "組合せ（シューア加群）", "閉包"], rows) + "\n")
        open(os.path.join(ROOT_DIR, "study", "data", ed, "e1-layers.md"), "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
