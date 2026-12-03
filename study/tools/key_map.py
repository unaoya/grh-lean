"""鍵となる主張の地図と、概念の分布。読むだけ。

使い方：python3 -I study/tools/key_map.py
  study/data/<版>/key-map.json に書く（build_html_combined.py が読む）。標準出力には要約を出す。
  python3 -I study/tools/key_map.py <版> --cell <主張の呼び名> <概念の呼び名>
    一つのます目（その主張で新しく入る、その概念の宣言）の一覧と、見かけか本物かの分類だけを出す（ファイルは書かない）。

1. 鍵となる主張（KEYS）：主不等式から正規形までの、文書 mainproof.pdf で名前を付けた主張。
   - 主張ごとに、閉包の大きさ（New と Lib の宣言の数）。
   - 主張どうしの依存（縮約グラフ：X → Y は「X から、ほかの鍵となる主張を通らずに Y に届く」）。
     辺の見方は「定義の中の定理を除く」（choose で作った定義を使うだけで、存在定理の証明全体が依存に入るのを除く）。
3. 入口（ENTRY）：大きな概念が、ある主張の閉包に「どこから」入るか。概念の外の宣言が直接使う、概念の中の宣言（入口）を、
   そこから届く概念の宣言の数の大きい順に並べる。一つの入口が大部分を占めるなら、その主張は概念の全体ではなく、
   その入口の主張だけを使っている。宣言の数で測った「依存」の粗さを見るためのもの。
2. 概念（CONCEPTS）：概念ごとに、芯になる宣言（core）と、その概念のフォルダ（prefix）を決める。
   - 概念に属する宣言＝フォルダの中の宣言と、芯の宣言を直接使う宣言。
   - 概念 × 鍵となる主張の表：主張の閉包の中に、その概念に属する宣言がいくつあるか。
     全体に効く概念と、一か所にだけ入る概念が分かる。
   - 概念ごとに、属する New の宣言のフォルダごとの数。
4. 六つの部分（PARTS6）：主不等式の閉包の New を、フォルダで六つに分ける。部分ごとの宣言の数、
   テータ持ち上げ（概念 lift）の宣言を直接使う宣言の数、部分どうしの直接の辺（使う側の宣言の数）、
   部分の間でよく使われる宣言（境目）。
辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。
"""
import collections
import json
import os
import sys

ED = sys.argv[1] if len(sys.argv) > 1 else "grh"  # 版（既定は grh）

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from contract_graph import contracted  # noqa: E402
from depgraph import Graph  # noqa: E402

STUDY = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# （id、呼び名、宣言、群、HTML の節、一言）
KEYS = [
    ("star", "主不等式", "New.star_inequality", "主不等式", "keychain", "m·rem ≤ f a (log b)^5"),
    ("Aa", "A(a) 短い保型形式", "New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top", "上界", "ubchain", "作った保型形式は短い"),
    ("Ab", "A(b) 指数", "ProductFormula.coordinateMinorNorm_le_of_colengthNorm", "上界", "ubchain", "整除性の分で割っても、ほぼ整"),
    ("B", "B 十分な数", "MatrixAlgebra.exists_few_translates_finrank_map_ge", "上界", "keychain", "作った保型形式が、ほぼ全体を張る"),
    ("seesaw", "シーソー恒等式", "New.Data.seesaw_identity", "上界", "ubchain", "下の鎖の値 ＝ 上の鎖の値"),
    ("size", "合成持ち上げの大きさ", "ThetaLift.ChainConjugateNormBound.weylNormSq_le_exp", "上界", "ubchain", "m 本の鎖の値の共役の大きさ"),
    ("div", "合成持ち上げの整除性", "New.Data.exists_err_gaugeLe_compositeLift", "上界", "ubchain", "m 本の鎖の値の p 進の付値"),
    ("only", "衝突だけが失う", "New.Data.le_divisibilityBound_sub_liftDiagramLoss", "上界", "ubchain", "図形の言葉の整除性を、素数の和の言葉に"),
    ("one1", "持ち上げ一本の大きさ", "CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination", "上界", "ubchain", "① を図形 c の核に当てる"),
    ("C", "下界 C", "New.Data.mul_totalRemainder_le_of_short_target_family", "下界", "lbchain", "整な保型形式の族は、短すぎない"),
    ("covol", "素数ごとのひねり（積公式）", "ProductFormula.TwistedLattice.norm_padic_mul_det_gram_one_le_of_volume_mul_eq", "下界", "lbchain", "ひねり付きの格子の補題"),
    ("vol", "体積の比", "New.Data.norm_padic_chainVolumeReciprocalAtVacuumPoint_le", "下界", "lbchain", "鎖の体積の比の高さ"),
    ("lift1", "一本の持ち上げの体積の比", "New.Data.normalizedLiftVolumeReciprocal_mul_normDet_sq", "下界", "lbchain", "比較作用素とヘッケ値"),
    ("ratio", "主な組の L 値の比", "New.Data.norm_padic_normalizedMainPairReciprocal_le", "下界", "lbchain", "四つの因子。② と ④ を使う"),
    ("twist", "良いひねりの族", "New.exists_isRegularFamily", "下界", "galoisarith", "合同が少ないひねりが、素数ごとにある"),
    ("aux", "補助の保型形式", "New.Data.span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer", "下界", "lbchain", "族を基底に補う"),
    ("e1", "① 大きさの上界", "CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination", "jet の評価", "e1proof", "核の行列の、共役のノルム"),
    ("e2", "② 大きさ ＝ L 値", "New.Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize", "jet の評価", "e2proof", "階数 1 の持ち上げのノルム"),
    ("e3p", "③′ 持ち上げ一本の付値", "CyclotomicTower.Parameters.mem_raises_predictedDivisibility_factorialLoss", "jet の評価", "e3", "核の行列の、p 進のゲージ"),
    ("e3", "③ 付値の下界", "CyclotomicTower.Parameters.norm_schurJet_jetSeries_le_of_charges", "jet の評価", "e3", "標準データの jet の付値"),
    ("dict", "辞書", "CyclotomicTower.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul", "jet の評価", "e3", "標準データのテータ級数 ＝ テータ積 × 整な級数"),
    ("e4", "④ 鋭さ", "New.Data.sharpnessVacuumScale_spec", "jet の評価", "e4", "予測より多くは割り切れない jet がある"),
    ("nf", "⓪ 正規形（多変数）", "CyclotomicTower.Parameters.hasNormalForm_atRoot", "jet の評価", "nf", "テータ積の p 進の形"),
    ("conj", "jet のガロア共役", "CyclotomicTower.Parameters.exists_isJetConjugation", "jet の評価", "e1proof", "CM の主定理で、共役を別の jet に"),
]

# （id、呼び名、広がり、芯の宣言、フォルダ、一言）
CONCEPTS = [
    ("lift", "テータ持ち上げ", "全体", ["ThetaLift.Kernel", "ThetaLift.Kernel.lift", "ThetaLift.thetaKernel", "UnitaryGroups.Space.lift", "ThetaLift.chain", "ThetaLift.kernelProduct"],
     ["AutomorphicTheory.ThetaLift.Weil.CompactLift", "AutomorphicTheory.ThetaLift.Weil.Lift", "Lib.Weil.DualPair", "AutomorphicTheory.ThetaLift.Weil.Seesaw"], "核、持ち上げ、鎖"),
    ("theta", "テータ関数（ヴェイユ表現の側）", "全体", ["UnitaryGroups.Space.θ", "UnitaryGroups.Space.entireTheta", "UnitaryGroups.Space.vacElem", "CyclotomicTower.Parameters.intVacuum"],
     ["Lib.Weil.Construction", "AutomorphicTheory.Weil.Fock", "AutomorphicTheory.Weil.MixedModel", "New.Derivatives.Vacuum"], "ヴェイユ表現、真空、テータ汎関数"),
    ("jet", "jet", "全体", ["FormalSeries.jet", "ThetaFunction.schurJet", "UnitaryGroups.Space.jetSeries"], [], "テイラー級数と、多項式による微分"),
    ("young", "ヤング図形（一般の図形）", "全体", ["SchurModule.WeylIndex", "SchurModule.schur"], ["Lib.GLn"], "ワイル加群、シューア行列"),
    ("youngc", "ヤング図形（Alpöge の証明の図形 c）", "全体", ["New.Data.columnCount"], [], "長い行と短い行を持つ特定の図形"),
    ("cm", "CM（虚数乗法）", "全体", ["ThetaFunction.CMLattice", "CyclotomicTower.Parameters.cmCurve"], ["AutomorphicTheory.ThetaFunction.CM", "New.Derivatives.FormalGroup"], "CM 楕円曲線のテータ関数、形式群"),
    ("height", "格子と高さ", "全体", ["ProductFormula.TwistedLattice"], ["New.Reduction.Lattices"], "ひねり付きの格子、余体積と指数、積公式"),
    ("algform", "代数的保型形式", "全体", ["AutomorphicForm.AlgForm"], ["AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms", "Lib.Adelic.Hecke"], "定値の群の上の、有限個の値で決まる保型形式"),
    ("lvalue", "L 値と内積公式", "一か所", ["New.LValueData.trivialLift"],
     ["AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner", "AutomorphicTheory.ThetaLift.SiegelWeil.UnramifiedSeries", "KeyTheorems.Exchange.SiegelWeil.Tower", "New.OneLift.HeckeValues"], "Rallis の内積公式、階数 1 の持ち上げのノルム"),
    ("periods", "ベッセル周期と、周期の移り方", "一か所", ["New.Data.poincareAt", "UnitaryGroups.Grading.besselPeriodOn"], ["Lib.Weil.Periods"], "次数付きの空間、ベッセル群、展開の一段"),
    ("ds", "離散系列", "一か所", [], ["Lib.DiscreteSeries"], "実の群の表現論。係数、ベッセル関数、最低 K 型"),
    ("spanning", "張る理論（定理 B の側）", "一か所", [], ["New.Spanning"], "ポアンカレ級数、二次モーメント、重複度"),
    ("galois", "ガロア表現と数論幾何", "一か所", [],
     ["Lib.GaloisRep", "Lib.Shimura", "Lib.Cohomology", "Lib.PadicHodge", "GaloisRepresentations.Existence.PadicComparison", "New.Congruences"], "良いひねりの存在"),
]


# 六つの部分：（id、呼び名、フォルダ、性格）
PARTS6 = [
    ("jets", "jet の評価", ["New.Derivatives"], "①〜④ と正規形。CM 楕円曲線のテータ関数"),
    ("upper", "上界の鎖", ["New.UpperBound"], "テータ持ち上げの議論。シーソー恒等式、合成持ち上げ、衝突と例外的な素数"),
    ("lower", "下界の体積の比", ["New.Determinant", "New.OneLift"], "テータ持ち上げの議論。鎖を分ける、比較作用素、L 値の比"),
    ("spanning", "張る理論（定理 B）", ["New.Spanning", "New.Appendix"], "独立した解析的な議論。ポアンカレ級数、二次モーメント"),
    ("arith", "数論幾何（良いひねり）", ["New.Congruences"], "合同、セルマー群、ガロア表現"),
    ("frame", "組み立て", ["New.Reduction", "New.Main"], "データ、格子と高さ、主不等式"),
]
# 境目を見る組（使う側、使われる側）
BORDERS = [("lower", "arith"), ("arith", "lower"), ("arith", "upper"), ("spanning", "upper"), ("lower", "spanning"), ("upper", "spanning"), ("frame", "spanning")]

# 入口を調べる組（主張の id、概念の id）
ENTRY = [("C", "spanning"), ("C", "ds"), ("lift1", "spanning"), ("Aa", "spanning"), ("Aa", "periods"), ("seesaw", "periods"), ("seesaw", "ds"),
         ("B", "spanning"), ("C", "lvalue"), ("C", "galois"), ("Aa", "ds")]


def first_sentence(g, n):
    from decl_graph import first_sentence as fs
    try:
        return fs(ED, g.module(n), int(g.decls[n]["line"] or 0))
    except Exception:
        return ""


def main():
    g = Graph(ED, drop_shared_proofs=True)
    gv = Graph(ED, view="定義の中の定理を除く", drop_shared_proofs=True)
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
    # 図に無い矢印：(a) 推移簡約で省いたもの、(b) 辺の見方を「全部」にすると増えるもの
    E_full = {(name2id[x], name2id[y]) for x, y in contracted(g, nodes)}
    omitted = sorted(E - set(red))
    extra_full = sorted(E_full - E)
    # 各主張で新しく入る分：その主張の閉包から、閉包の中にあるほかの鍵となる主張の閉包を引いた残り
    name_of = {kid: n for kid, _, n, _, _, _ in keys}
    own = {}
    for kid in clo:
        below = set()
        for j in clo:
            if j != kid and name_of[j] in clo[kid] and name_of[kid] not in clo[j]:
                below |= clo[j]
        own[kid] = clo[kid] - below
    key_sizes = {kid: {"clo": len(clo[kid]), "own": len(own[kid])} for kid in clo}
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
        own_row = {kid: len(mem & own[kid]) for kid, *_ in keys}
        newfol = collections.Counter(".".join(g.module(x).split(".")[1:3]) for x in mem & clo["star"] if g.is_new(x))
        concepts.append({"id": cid, "label": lab, "scope": scope, "note": note, "core": [c.removeprefix("New.") for c in cores],
                         "prefixes": prefixes, "size": len(mem & clo["star"]), "row": row, "own_row": own_row,
                         "new_folders": newfol.most_common(8)})
    members, cores_of = {}, {}
    for (cid, lab, scope, core, prefixes, note) in CONCEPTS:
        mem = {x for x in g.nodes if g.module(x).startswith(tuple(prefixes))} if prefixes else set()
        cs = set()
        for c in core:
            try:
                r = g.resolve(c)
                cs.add(r)
                mem.add(r)
                mem |= users.get(r, set())
            except KeyError:
                pass
        members[cid] = mem
        cores_of[cid] = cs
    key_of = {kid: (lab, n) for kid, lab, n, _, _, _ in keys}
    con_of = {c[0]: c[1] for c in CONCEPTS}
    entries = []
    for kid, cid in ENTRY:
        lab, root = key_of[kid]
        C = clo[kid]
        mem = members[cid] & C
        ent = collections.defaultdict(set)
        for x in C - mem:
            for y in g.succ[x]:
                if y in mem:
                    ent[y].add(x)
        size = {y: len(g.closure([y]) & mem) for y in ent}
        top = sorted(ent, key=lambda y: -size[y])[:4]
        rows = [{"decl": y.removeprefix("New."), "module": g.module(y), "reach": size[y], "doc": first_sentence(g, y),
                 "users": sorted(u.removeprefix("New.").split(".")[-1] for u in ent[y])[:3], "n_users": len(ent[y]),
                 "path": [n.removeprefix("New.").split(".")[-1] for n in g.path(root, y)]} for y in top]
        entries.append({"key": kid, "key_label": lab, "concept": cid, "concept_label": con_of[cid], "members": len(mem),
                        "n_entries": len(ent), "top": rows})
    # 集中している所：ある主張で新しく入る概念の宣言が、少ない入口を通して入っているか。
    # 入口＝主張から、概念の宣言を通らずにたどって、最初に当たる概念の宣言（最初の接点）。
    # 主張そのものが概念に属するときは、入口はその主張一つ。入口から届く割合が大きく、入口が少なければ、集中している。
    focus = []
    for kid, (lab, root) in key_of.items():
        for cid in members:
            M = members[cid]
            mem = M & own[kid]
            if len(mem) < 100:
                continue
            if root in M:
                ent = {root: {root}}
            else:
                outside = g.closure([root], ban=M)          # 概念に入らずに届く宣言
                ent = collections.defaultdict(set)
                for x in outside:
                    for y in g.succ[x]:
                        if y in M:
                            ent[y].add(x)
            if not ent:
                continue
            reach = {y: g.closure([y]) & mem for y in ent}
            top = sorted(ent, key=lambda y: -len(reach[y]))[:3]
            cover3 = len(set().union(*(reach[y] for y in top)))
            y = top[0]
            focus.append({"key": kid, "key_label": lab, "concept": cid, "concept_label": con_of[cid], "members": len(mem),
                          "n_entries": len(ent), "self": root in M, "top": y.removeprefix("New."), "top_kind": g.decls[y]["kind"],
                          "top_doc": first_sentence(g, y), "top_reach": len(reach[y]), "top3_reach": cover3,
                          "top3": [t.removeprefix("New.").split(".")[-1] for t in top],
                          "users": sorted(u.removeprefix("New.").split(".")[-1] for u in ent[y])[:3], "n_users": len(ent[y])})
    focus.sort(key=lambda f: -f["members"])
    # 少ないが 0 でない所：その主張で新しく入る概念の宣言が、期待より少ない（半分未満）のに 0 でない所。
    # 宣言ごとに、依存が見かけか本物かを機械的に分ける。
    #   本物：概念の芯の宣言である、または芯の宣言に（推移的に）依存する。
    #   置き場所（独立）：芯に依存せず、概念のほかの宣言も 3 個以下しか使わない。概念のフォルダに置かれているだけ。
    #   置き場所（道具）：芯に依存しないが、概念のほかの宣言を 4 個以上使う。概念の理論が用意した補題で、芯とは独立に使えるもの。
    def cell(kid, cid):
        M, cs = members[cid], cores_of[cid]
        root = key_of[kid][1]
        rows = []
        for y in sorted(M & own[kid]):
            cy = g.closure([y])
            inside = len(cy & M) - 1
            if y in cs:
                kind = "本物（芯）"
            elif cy & cs:
                kind = "本物"
            elif inside <= 3:
                kind = "置き場所（独立）"
            else:
                kind = "置き場所（道具）"
            us = sorted(u for u in users.get(y, ()) if u in clo[kid] and u not in M)
            rows.append({"decl": y.removeprefix("New."), "module": g.module(y), "kind": g.decls[y]["kind"], "class": kind, "inside": inside,
                         "doc": first_sentence(g, y), "users": [u.removeprefix("New.").split(".")[-1] for u in us[:3]], "n_users": len(us)})
        return rows
    thin = []
    U = len(clo["star"])
    for c in concepts:
        cid = c["id"]
        for kid in key_of:
            v = c["own_row"][kid]
            exp = c["size"] * len(own[kid]) / U
            if 0 < v <= 30 and exp >= 3 and v < 0.5 * exp:
                rows = cell(kid, cid)
                cnt = collections.Counter(r["class"].split("（")[0] for r in rows)
                thin.append({"key": kid, "key_label": key_of[kid][0], "concept": cid, "concept_label": c["label"], "n": v, "expected": round(exp, 1),
                             "real": cnt["本物"], "placed": cnt["置き場所"], "rows": rows})
    if "--cell" in sys.argv:
        i = sys.argv.index("--cell")
        kid, cid = sys.argv[i + 1], sys.argv[i + 2]
        rows = cell(kid, cid)
        print(f"## {ED}：{key_of[kid][0]} × {con_of[cid]}（新しく入る宣言 {len(rows)}）\n")
        print("| 宣言 | 種類 | 分類 | 概念の中で使う数 | 概念の外から直接使う宣言 |\n|---|---|---|---:|---|")
        for r in rows:
            print(f"| `{r['decl']}` | {r['kind']} | {r['class']} | {r['inside']} | {'、'.join(r['users'])}{' ほか' if r['n_users'] > 3 else ''} |")
        return
    star = clo["star"]
    P6 = {pid: {x for x in star if g.module(x).startswith(tuple(pre))} for pid, _, pre, _ in PARTS6}
    liftset = members["lift"]
    parts6 = []
    for pid, lab, pre, note in PARTS6:
        row = {qid: (sum(1 for x in P6[pid] if any(y in P6[qid] for y in g.succ[x])) if qid != pid else 0) for qid, *_ in PARTS6}
        used = {qid: ({y for x in P6[pid] for y in g.succ[x] if y in P6[qid]} if qid != pid else set()) for qid, *_ in PARTS6}
        thm = {qid: sum(1 for y in used[qid] if g.decls[y]["kind"] == "thm") for qid in used}
        dfn = {qid: len(used[qid]) - thm[qid] for qid in used}
        mods = {qid: collections.Counter(".".join(g.module(y).split(".")[1:3]) for y in used[qid] if g.decls[y]["kind"] == "thm").most_common(3)
                for qid in used}
        parts6.append({"id": pid, "label": lab, "note": note, "prefixes": pre, "size": len(P6[pid]),
                       "lift_direct": sum(1 for x in P6[pid] if any(y in liftset for y in g.succ[x])), "uses": row,
                       "thm": thm, "def": dfn, "thm_mods": mods})
    borders = []
    for a, b in BORDERS:
        cnt = collections.Counter()
        for x in P6[a]:
            for y in g.succ[x]:
                if y in P6[b]:
                    cnt[y] += 1
        borders.append({"from": a, "to": b, "n_used": len(cnt), "n_thm": sum(1 for y in cnt if g.decls[y]["kind"] == "thm"),
                        "top": [{"decl": y.removeprefix("New."), "kind": g.decls[y]["kind"], "n": n} for y, n in cnt.most_common(6)],
                        "top_thm": [{"decl": y.removeprefix("New."), "n": n} for y, n in cnt.most_common() if g.decls[y]["kind"] == "thm"][:5]})
    out = {
        "keys": [{"id": kid, "label": lab, "decl": n.removeprefix("New."), "group": grp, "sec": sec, "note": note,
                  "module": g.module(n), "line": g.decls[n]["line"],
                  "new": sum(1 for x in clo[kid] if g.is_new(x)), "lib": sum(1 for x in clo[kid] if not g.is_new(x))}
                 for kid, lab, n, grp, sec, note in keys],
        "edges": red, "edges_all": sorted(E), "edges_omitted": omitted, "edges_extra_full": extra_full, "concepts": concepts, "focus": focus, "thin": thin, "key_sizes": key_sizes, "universe": len(clo["star"]), "entries": entries, "parts6": parts6, "borders": borders,
    }
    path = os.path.join(STUDY, "data", ED, "key-map.json")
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
