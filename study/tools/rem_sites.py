"""誤差項 rem が関わる宣言（目印）が、主不等式・上界・下界の依存の閉包に入るかと、主不等式からの道を表にする。読むだけ（出力は標準出力）。

使い方：python3 -I study/tools/rem_sites.py [grh|grh-compact ...]
目印は手で選んだ（下の ANCHORS）。段の名前は study/notes の文書の段と同じ：
  定義（rem の定義）、アルキ（a-place の長い行の大きさとレベル N）、p進（a-place の整除性：衝突と例外的な素数）、
  打消（c_B で利得が消えて main − m·rem が残る）、結論（main が消える）、言い換え（rem を誤差項 R_q で書く）。
閉包は依存の全部の辺（depgraph.Graph の既定の見方）。
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import base, Graph, md_table  # noqa: E402

ROOTS = {
    "grh": {"主": "New.star_inequality", "上界": "New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top",
            "下界": "New.Data.integral_forms_long_of_targetIndexNorm_le"},
    "grh-compact": {"主": "star_inequality", "上界": "Data.short_forms", "下界": "Data.integral_forms_long"},
}

# 例外的な素数の枝（印を付けた素点のヘッケ作用素）の入り口。これを除いた閉包と比べる
EXCEPTIONAL = {
    "grh": ["New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark",
            "New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow"],
    "grh-compact": ["Data.IsGoodDatum.gaugeLe_Bmu_of_isMarked", "Data.IsMarked.hasType_prod_markOperator_pow"],
}

ANCHORS = {
    "grh": [
        ("定義", "New.Data.totalRemainder"), ("定義", "New.Data.mainPrimeSum"),
        ("アルキ", "New.Data.jetSize_sub_mainPrimeSum_le"), ("アルキ", "New.Data.card_aPlaces_mul_excess_le"),
        ("アルキ", "New.Data.weylNormSq_restrictToY_le"), ("アルキ", "New.Data.chainSize_sub_le"),
        ("アルキ", "New.Data.weylNormSq_compositeLift_le"),
        ("p進", "New.Data.gain"), ("p進", "New.Data.IsCollision"), ("p進", "New.Data.IsExceptional"),
        ("p進", "New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum"),
        ("p進", "New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark"), ("p進", "New.FrobeniusCycle.elementary_divisors"),
        ("p進", "New.Data.exists_err_gaugeLe_compositeLift"),
        ("打消", "New.Data.two_mul_sum_gain_mul_log"), ("打消", "New.Data.mainAmount_sub_add_two_mul_sum_gain"),
        ("打消", "New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top"),
        ("言い換え", "New.Data.totalRemainder_eq"), ("言い換え", "New.Data.sum_aPlaces_primeSum"),
    ],
    "grh-compact": [
        ("定義", "Data.remainder"), ("定義", "Data.mainAsk"), ("定義", "Data.heightPerRow"),
        ("アルキ", "Data.heightPerRow_le"), ("アルキ", "Data.weylNormSq_restrictToY_le"),
        ("アルキ", "Data.weylNormSq_Bmu_le"),
        ("p進", "Data.gain"), ("p進", "Data.IsCollision"), ("p進", "Data.IsServed"),
        ("p進", "Data.mul_collisionSum_le_loss"), ("p進", "Data.IsFullMark.collisionSum_evenPlaces_eq_zero"),
        ("p進", "Data.IsGoodDatum.gaugeLe_collisionSum"), ("p進", "Data.IsGoodDatum.gaugeLe_Bmu_of_isMarked"),
        ("p進", "Data.IsMarked.hasType_prod_markOperator_pow"), ("p進", "Data.exists_indexDvd_Bmu_divisible"),
        ("打消", "Data.short_forms"),
        ("言い換え", "Data.remainder_eq"),
    ],
}


def main():
    eds = sys.argv[1:] or ["grh", "grh-compact"]
    for ed in eds:
        g = Graph(ed)
        roots = {k: g.resolve(v) for k, v in ROOTS[base(ed)].items()}
        cl = {k: g.closure([r]) for k, r in roots.items()}
        rows = []
        for step, a in ANCHORS[base(ed)]:
            try:
                n = g.resolve(a)
            except Exception as e:  # 名前が見つからない
                rows.append([step, a, "（見つからない）", "", "", "", ""])
                continue
            p = g.path(roots["主"], n) if n in cl["主"] else None
            rows.append([step, n, g.module(n), *("○" if n in cl[k] else "" for k in ("主", "上界", "下界")),
                         str(len(p) - 1) if p else ""])
        print(f"## {ed}\n")
        print("根：" + "、".join(f"{k} = `{v}`" for k, v in roots.items()) + "\n")
        print(md_table(["段", "宣言", "モジュール", "主の閉包", "上界の閉包", "下界の閉包", "主からの段数"], rows))
        ban = [g.resolve(x) for x in EXCEPTIONAL[base(ed)]]
        rest = g.closure([roots["上界"]], ban=ban)
        only = {n for n in cl["上界"] - rest if g.is_new(n)}
        newup = {n for n in cl["上界"] if g.is_new(n)}
        print(f"例外的な素数の枝（{', '.join('`' + b + '`' for b in ban)}）を除くと、上界の閉包の New の宣言 {len(newup)} のうち "
              f"{len(only)} が消える（その枝だけが使う）。消えるものの多いフォルダ：")
        print(md_table(["フォルダ", "数"], [[f, str(c)] for f, c in g.count_by(only, level=3).most_common(8)]))
        print()


if __name__ == "__main__":
    main()
