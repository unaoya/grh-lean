"""ヤング図形がこの証明のどこにどう現れるか。読むだけ。

使い方：python3 -I study/tools/young_diagram.py [grh|grh-compact ...]
  版ごとに study/data/<版>/young-diagram.md に書く（標準出力にも出す）。

対象：
- 図形そのもの DIAGRAM：持ち上げで使う重さのヤング図形（素点ごとに高さ h の列の本数）。grh `New.Data.columnCount`、
  compact `Data.κ`。
- 一般論 THEORY：Lib のフォルダ `AutomorphicTheory.AutomorphicForm.GLn.SchurModule`（シューア加群・ワイル加群、詰め方、シューア行列など）。

角度：
1. 図形を直接使う宣言：主張（型）に出るか、中身（証明・定義の値）だけに出るか。フォルダごと。定義（def）で中身に使うものの一覧。
2. 図形に依存する宣言（推移的）：フォルダごとの数。
3. 証明の主な部品（KEYS）が、図形と一般論のそれぞれに依存するか。
4. 一般論（AutomorphicTheory.AutomorphicForm.GLn.SchurModule）を直接使う New の宣言：フォルダごと。
辺は共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。
"""
import builtins
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from decl_graph import first_sentence  # noqa: E402
from depgraph import base, Graph, md_table  # noqa: E402

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
DIAGRAM = {"grh": "New.Data.columnCount", "grh-compact": "Data.κ"}
THEORY = "AutomorphicTheory.AutomorphicForm.GLn.SchurModule"
KEYS = {
    "grh": [("⓪ 正規形（多変数）", "Parameters.hasNormalForm_atRoot"),
            ("① 大きさ", "CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination"),
            ("② 大きさ＝L 値", "New.Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize"),
            ("③ 標準データの jet", "Parameters.norm_schurJet_jetSeries_le_of_charges"),
            ("③ の勘定", "Parameters.norm_jet_minorProd_le_of_charges"),
            ("③′ 持ち上げ一本", "Parameters.mem_raises_predictedDivisibility_factorialLoss"),
            ("④ 鋭さ", "sharpnessVacuumScale_spec"),
            ("定理「衝突だけが失う」", "Data.le_divisibilityBound"),
            ("合成持ち上げの整除性", "New.Data.exists_err_gaugeLe_compositeLift"),
            ("合成持ち上げの大きさ", "ThetaLift.ChainConjugateNormBound.weylNormSq_le_exp"),
            ("A(a)", "New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top"),
            ("A(b)", "ProductFormula.coordinateMinorNorm_le_of_colengthNorm"),
            ("B", "MatrixAlgebra.exists_few_translates_finrank_map_ge"),
            ("下界 C", "New.Data.mul_totalRemainder_le_of_short_target_family"),
            ("主不等式", "New.star_inequality")],
    "grh-compact": [("⓪ 正規形", "Parameters.thetaProducts_normal_form"),
                    ("① 大きさ", "norm_jet_le_of_isAdmissibleComb"),
                    ("② 大きさ＝L 値", "Data.Pair.log_norm_map_norm_sq_trivialLift"),
                    ("③ の勘定（シューア jet）", "norm_schurJet_le"),
                    ("③′ 持ち上げ一本", "Data.IsGoodDatum.mem_raises"),
                    ("④ 鋭さ", "Data.depth_indicator_jet"),
                    ("A（a と b）", "Data.short_forms"),
                    ("B", "Data.enough_forms"),
                    ("上界の不等式", "Data.exists_family_covolumeSq_le"),
                    ("下界 C", "Data.integral_forms_long"),
                    ("主不等式", "star_inequality")],
}


def short(n):
    for pre in ("New.", "Data.", "Parameters."):
        n = n.removeprefix(pre)
    return n


def main():
    for ed in sys.argv[1:] or ["grh", "grh-compact"]:
        buf = []

        def print(*a):  # noqa: A001
            builtins.print(*a)
            buf.append(" ".join(str(x) for x in a))
        g = Graph(ed, drop_shared_proofs=True)
        us = g.users()
        dg = g.resolve(DIAGRAM[base(ed)])
        theory = {n for n in g.nodes if g.module(n).startswith(THEORY)}
        print(f"## {ed}：ヤング図形の位置\n")
        print(f"図形そのもの：`{short(dg)}`（{g.module(dg)}:{g.decls[dg]['line']}）。{first_sentence(ed, g.module(dg), int(g.decls[dg]['line']))}\n")
        print(f"一般論：Lib のフォルダ `{THEORY}`（宣言 {len(theory)}、モジュール {len({g.module(n) for n in theory})}）。\n")
        # 1. 直接使う宣言
        direct = sorted(us[dg])
        in_type = [x for x in direct if dg in g.type_deps.get(x, set())]
        only_val = [x for x in direct if x not in in_type]
        print(f"### 1. 図形を直接使う宣言：{len(direct)}（主張・型に出る {len(in_type)}、中身だけ {len(only_val)}）\n")
        cnt = collections.defaultdict(lambda: [0, 0])
        for x in direct:
            f = g.folder(x, 3).removeprefix("New.")
            cnt[f][0 if x in in_type else 1] += 1
        print(md_table(["フォルダ", "主張・型に出る", "中身だけ"], [[f"`{f}`", a, b] for f, (a, b) in
                                                       sorted(cnt.items(), key=lambda kv: -sum(kv[1]))]) + "\n")
        defs = [x for x in direct if g.decls[x]["kind"] == "def"]
        print(f"図形を中身に使う定義（{len(defs)}）：\n")
        print(md_table(["定義", "場所", "docstring の最初の文"],
                       [[f"`{short(x)}`", f"{g.module(x).removeprefix('New.')}:{g.decls[x]['line']}",
                         first_sentence(ed, g.module(x), int(g.decls[x]["line"] or 0))] for x in
                        sorted(defs, key=lambda x: (g.module(x), x))]) + "\n")
        # 2. 推移的に依存する宣言
        anc, st = {dg}, [dg]
        while st:
            x = st.pop()
            for y in us.get(x, ()):
                if y not in anc:
                    anc.add(y)
                    st.append(y)
        anc.discard(dg)
        newanc = {x for x in anc if g.is_new(x)}
        allnew = {x for x in g.nodes if g.is_new(x)}
        print(f"### 2. 図形に依存する宣言（推移的）：{len(anc)}（New {len(newanc)}、New 全体 {len(allnew)} の "
              f"{100 * len(newanc) / len(allnew):.0f}%）\n")
        c2 = g.count_by(newanc, level=3)
        tot = g.count_by(allnew, level=3)
        rows = [[f"`{f.removeprefix('New.')}`", k, tot[f], f"{100 * k / tot[f]:.0f}%"] for f, k in c2.most_common(25)]
        print(md_table(["フォルダ（New）", "図形に依存", "フォルダの宣言", "割合"], rows) + "\n")
        # 3. 主な部品
        rows = []
        for lab, name in KEYS[base(ed)]:
            try:
                x = g.resolve(name)
            except KeyError:
                rows.append([lab, f"`{name}`", "（見つからない）", ""])
                continue
            c = g.closure([x])
            rows.append([lab, f"`{short(x)}`", "○" if dg in c else "—", "○" if c & theory else "—",
                         len(c & theory)])
        print("### 3. 証明の主な部品は図形と一般論に依存するか\n")
        print(md_table(["部品", "宣言", "図形に依存", "一般論に依存", "一般論の宣言の数（閉包の中）"], rows) + "\n")
        # 4. 一般論を直接使う New
        users_theory = {x for t in theory for x in us.get(t, ()) if g.is_new(x)}
        print(f"### 4. 一般論 `{THEORY}` を直接使う New の宣言：{len(users_theory)}\n")
        print(md_table(["フォルダ", "数"], [[f"`{f.removeprefix('New.')}`", k] for f, k in
                                          g.count_by(users_theory, level=3).most_common(20)]) + "\n")
        thm = collections.Counter(g.module(t) for x in users_theory for t in g.succ[x] if t in theory)
        print("よく使われる一般論のモジュール（New からの直接の使用の延べ数）：" +
              "、".join(f"`{m.removeprefix('AutomorphicTheory.AutomorphicForm.GLn.SchurModule.')}`（{k}）" for m, k in thm.most_common(10)) + "\n")
        out = os.path.join(ROOT_DIR, "study", "data", ed, "young-diagram.md")
        open(out, "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
