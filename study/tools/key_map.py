"""鍵となる主張の地図と、概念の分布。読むだけ。

使い方：python3 -I study/tools/key_map.py
  study/data/grh/key-map.json に書く（build_html_combined.py が読む）。標準出力には要約を出す。

1. 鍵となる主張（KEYS）：主不等式から正規形までの、文書 mainproof.pdf で名前を付けた主張。
   - 主張ごとに、閉包の大きさ（New と Lib の宣言の数）。
   - 主張どうしの依存（縮約グラフ：X → Y は「X から、ほかの鍵となる主張を通らずに Y に届く」）。
     辺の見方は「定義の中の定理を除く」（choose で作った定義を使うだけで、存在定理の証明全体が依存に入るのを除く）。
2. 概念（CONCEPTS）：概念ごとに、芯になる宣言（core）と、その概念のフォルダ（prefix）を決める。
   - 概念に属する宣言＝フォルダの中の宣言と、芯の宣言を直接使う宣言。
   - 概念 × 鍵となる主張の表：主張の閉包の中に、その概念に属する宣言がいくつあるか。
     全体に効く概念と、一か所にだけ入る概念が分かる。
   - 概念ごとに、属する New の宣言のフォルダごとの数。
辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。
"""
import collections
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from contract_graph import contracted  # noqa: E402
from depgraph import Graph  # noqa: E402

STUDY = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# （id、呼び名、宣言、群、HTML の節、一言）
KEYS = [
    ("star", "主不等式", "New.star_inequality", "主不等式", "keychain", "m·rem ≤ f a (log b)^5"),
    ("Aa", "A(a) 短い保型形式", "New.Data.span_short_integralRamified_eq_top", "上界", "ubchain", "作った保型形式は短い"),
    ("Ab", "A(b) 指数", "New.Data.indexLe_normalizedPoincare", "上界", "ubchain", "整除性の分で割っても、ほぼ整"),
    ("B", "B 十分な数", "New.Data.enough_forms", "上界", "keychain", "作った保型形式が、ほぼ全体を張る"),
    ("seesaw", "シーソー恒等式", "New.Data.seesaw_identity", "上界", "ubchain", "下の鎖の値 ＝ 上の鎖の値"),
    ("size", "合成持ち上げの大きさ", "New.Data.weylNormSq_compositeLift_le", "上界", "ubchain", "m 本の鎖の値の共役の大きさ"),
    ("div", "合成持ち上げの整除性", "New.Data.exists_err_gaugeLe_compositeLift", "上界", "ubchain", "m 本の鎖の値の p 進の付値"),
    ("only", "衝突だけが失う", "New.Data.le_divisibilityBound", "上界", "ubchain", "図形の言葉の整除性を、素数の和の言葉に"),
    ("one1", "持ち上げ一本の大きさ", "New.Data.sqrt_weylNormSq_jetMap_le", "上界", "ubchain", "① を図形 c の核に当てる"),
    ("C", "下界 C", "New.Data.integral_forms_long", "下界", "lbchain", "整な保型形式の族は、短すぎない"),
    ("covol", "素数ごとのひねり（積公式）", "New.TwistedLattice.covolume_add_index_nonneg", "下界", "lbchain", "ひねり付きの格子の補題"),
    ("vol", "体積の比", "New.Data.heightLe_chainDeterminant_one_div", "下界", "lbchain", "鎖の体積の比の高さ"),
    ("lift1", "一本の持ち上げの体積の比", "New.Data.heightLe_liftDeterminant_ratio", "下界", "lbchain", "比較作用素とヘッケ値"),
    ("ratio", "主な組の L 値の比", "New.Data.heightLe_inv_ratio", "下界", "lbchain", "四つの因子。② と ④ を使う"),
    ("twist", "良いひねりの族", "New.exists_isRegularFamily", "下界", "galoisarith", "合同が少ないひねりが、素数ごとにある"),
    ("aux", "補助の保型形式", "New.Data.exists_span_isAuxiliaryForm_eq_top", "下界", "lbchain", "族を基底に補う"),
    ("e1", "① 大きさの上界", "New.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination", "jet の評価", "e1proof", "核の行列の、共役のノルム"),
    ("e2", "② 大きさ ＝ L 値", "New.Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize", "jet の評価", "e2proof", "階数 1 の持ち上げのノルム"),
    ("e3p", "③′ 持ち上げ一本の付値", "New.Parameters.mem_raises_predictedDivisibility", "jet の評価", "e3", "核の行列の、p 進のゲージ"),
    ("e3", "③ 付値の下界", "New.Parameters.norm_jet_minorProd_jetSeries_le", "jet の評価", "e3", "標準データの jet の付値"),
    ("dict", "辞書", "New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul", "jet の評価", "e3", "標準データのテータ級数 ＝ テータ積 × 整な級数"),
    ("e4", "④ 鋭さ", "New.Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff", "jet の評価", "e4", "予測より多くは割り切れない jet がある"),
    ("nf", "⓪ 正規形（多変数）", "New.Parameters.exists_hasNormalForm", "jet の評価", "nf", "テータ積の p 進の形"),
    ("conj", "jet のガロア共役", "New.Parameters.exists_isJetConjugation", "jet の評価", "e1proof", "CM の主定理で、共役を別の jet に"),
]

# （id、呼び名、広がり、芯の宣言、フォルダ、一言）
CONCEPTS = [
    ("lift", "テータ持ち上げ", "全体", ["New.Kernel", "New.Kernel.lift", "New.thetaKernel", "New.Space.lift", "New.chain", "New.kernelProduct"],
     ["Lib.Weil.CompactLift", "Lib.Weil.Lift", "Lib.Weil.DualPair", "Lib.Weil.Seesaw"], "核、持ち上げ、鎖"),
    ("theta", "テータ関数（ヴェイユ表現の側）", "全体", ["New.Space.θ", "New.Space.entireTheta", "New.Space.vacElem", "New.Parameters.intVacuum"],
     ["Lib.Weil.Construction", "Lib.Weil.Fock", "Lib.Weil.MixedModel", "New.Derivatives.Vacuum"], "ヴェイユ表現、真空、テータ汎関数"),
    ("jet", "jet", "全体", ["New.jet", "New.schurJet", "New.Space.jetSeries"], [], "テイラー級数と、多項式による微分"),
    ("young", "ヤング図形（一般の図形）", "全体", ["New.WeylIndex", "New.schur"], ["Lib.GLn"], "ワイル加群、シューア行列"),
    ("youngc", "ヤング図形（この証明の図形 c）", "全体", ["New.Data.columnCount"], [], "長い行と短い行を持つ特定の図形"),
    ("cm", "CM（虚数乗法）", "全体", ["New.CMLattice", "New.Parameters.cmCurve"], ["Lib.CM", "New.Derivatives.FormalGroup"], "CM 楕円曲線のテータ関数、形式群"),
    ("height", "格子と高さ", "全体", ["New.TwistedLattice", "New.HeightLe"], ["New.Reduction.Lattices"], "ひねり付きの格子、余体積と指数、積公式"),
    ("algform", "代数的保型形式", "全体", ["New.AlgForm"], ["Lib.Adelic.AutomorphicForms", "Lib.Adelic.Hecke"], "定値の群の上の、有限個の値で決まる保型形式"),
    ("lvalue", "L 値と内積公式", "一か所", [], ["Lib.SiegelWeil", "Lib.ClassField.HeckeL", "Lib.ClassField.HeckeCharacter"], "Rallis の内積公式、ヘッケ指標の L 関数"),
    ("bessel", "離散系列・ベッセル周期・ポアンカレ写像", "一か所", ["New.Data.poincareAt", "New.Data.besselPeriod"],
     ["Lib.DiscreteSeries", "Lib.Weil.Periods", "New.Spanning"], "定理 B と、シーソー恒等式"),
    ("galois", "ガロア表現と数論幾何", "一か所", [],
     ["Lib.GaloisRep", "Lib.Shimura", "Lib.Cohomology", "Lib.PadicHodge", "Lib.PadicComparison", "New.Congruences"], "良いひねりの存在"),
]


def main():
    g = Graph("grh", drop_shared_proofs=True)
    gv = Graph("grh", view="定義の中の定理を除く", drop_shared_proofs=True)
    keys, miss = [], []
    for kid, lab, name, grp, sec, note in KEYS:
        try:
            keys.append((kid, lab, g.resolve(name), grp, sec, note))
        except KeyError:
            miss.append(name)
    if miss:
        print("見つからない宣言：", miss)
    clo = {kid: g.closure([n]) for kid, _, n, _, _, _ in keys}
    # 縮約グラフ（見方：定義の中の定理を除く）と、その推移簡約
    nodes = [(kid, n) for kid, _, n, _, _, _ in keys]
    name2id = {n: kid for kid, n in nodes}
    E = {(name2id[x], name2id[y]) for x, y in contracted(gv, nodes)}
    reach = collections.defaultdict(set)
    for a, b in E:
        reach[a].add(b)
    changed = True
    while changed:
        changed = False
        for a in list(reach):
            new = set().union(*(reach[b] for b in reach[a])) - reach[a]
            if new:
                reach[a] |= new
                changed = True
    red = sorted((a, b) for a, b in E if not any(b in reach[c] for c in {y for x, y in E if x == a} - {b}))
    # 概念
    users = g.users()
    concepts = []
    for cid, lab, scope, core, prefixes, note in CONCEPTS:
        cores = []
        for c in core:
            try:
                cores.append(g.resolve(c))
            except KeyError:
                print("見つからない芯の宣言：", c)
        mem = {x for x in g.nodes if g.module(x).startswith(tuple(prefixes))} if prefixes else set()
        for c in cores:
            mem.add(c)
            mem |= users.get(c, set())
        row = {kid: len(mem & clo[kid]) for kid, *_ in keys}
        newfol = collections.Counter(".".join(g.module(x).split(".")[1:3]) for x in mem & clo["star"] if g.is_new(x))
        concepts.append({"id": cid, "label": lab, "scope": scope, "note": note, "core": [c.removeprefix("New.") for c in cores],
                         "prefixes": prefixes, "size": len(mem & clo["star"]), "row": row,
                         "new_folders": newfol.most_common(8)})
    out = {
        "keys": [{"id": kid, "label": lab, "decl": n.removeprefix("New."), "group": grp, "sec": sec, "note": note,
                  "module": g.module(n), "line": g.decls[n]["line"],
                  "new": sum(1 for x in clo[kid] if g.is_new(x)), "lib": sum(1 for x in clo[kid] if not g.is_new(x))}
                 for kid, lab, n, grp, sec, note in keys],
        "edges": red, "edges_all": sorted(E), "concepts": concepts,
    }
    path = os.path.join(STUDY, "data", "grh", "key-map.json")
    json.dump(out, open(path, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    print("wrote", path)
    print("主張", len(keys), "辺（簡約後）", len(red), "／", len(E))
    for a, b in red:
        print("  ", a, "→", b)
    ids = [k["id"] for k in out["keys"]]
    print("概念 × 主張（閉包の中の、概念に属する宣言の数）")
    print(" " * 22 + " ".join(f"{i:>6s}" for i in ids))
    for c in concepts:
        print(f"{c['label'][:20]:22s}" + " ".join(f"{c['row'][i]:6d}" for i in ids))


if __name__ == "__main__":
    main()
