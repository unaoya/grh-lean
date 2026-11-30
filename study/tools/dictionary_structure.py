"""辞書（標準データのテータ級数 = θ の積 × 整な級数）の証明を、直接使う部品ごとに測る。読むだけ。

使い方：python3 -I study/tools/dictionary_structure.py [grh]
  study/data/grh/dictionary-structure.md に書く（標準出力にも出す）。
- 辞書 ROOT が直接使う New の宣言（定理と定義）を部品とする。
- 部品ごとに：閉包の New の宣言・行数、Lib の宣言、その部品だけが届く（ほかの部品の閉包に無い）New と Lib の宣言、
  その部品だけが届く Lib のフォルダ。
- 部品の主な役割の列は手で付けた（ROLES）。付けていない部品は docstring の最初の文。
辺は共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。
"""
import builtins
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from decl_graph import first_sentence  # noqa: E402
from depgraph import Graph, md_table  # noqa: E402

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
ROOT = "Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul"
ROLES = {
    "exists_isVacuumExpansion": "真空の展開（フーリエ反転で整な真空を一つのベクトル F の平行移動で書く）",
    "IsVacuumExpansion": "真空の展開の性質をまとめた構造体",
    "mem_thetaMultiples_of_jetSeries_eq_prod": "平行移動したものが θ の積の倍数に入る（一つの曲線の整数性を当てる）",
    "IsTightFrame.isResolution": "タイトなフレームから恒等の分解",
    "thetaMultiples": "θ の積の倍数の加群（帰納法で使う）",
    "exists_rho_finiteImage_eq_and_mem_integralAfter": "アデールの平行移動を有理点の平行移動に直す",
    "exists_finHeisenbergOp_rho_eq_smul": "ハイゼンベルク作用素の合成",
    "mul_neg_sum_mul_conj_mem_cmCurve_lattice": "平行移動の点が曲線の格子の点になる",
    "mem_integralAfter_of_nsmul_mem": "整数性の条件の扱い",
    "finiteImage_resolutionVectors_mem": "恒等の分解のベクトルが整",
}


def main():
    ed = (sys.argv[1:] or ["grh"])[0]
    buf = []

    def print(*a):  # noqa: A001
        builtins.print(*a)
        buf.append(" ".join(str(x) for x in a))
    g = Graph(ed, drop_shared_proofs=True)
    r = g.resolve(ROOT)
    lines = lambda n: int(g.decls[n]["end_line"]) - int(g.decls[n]["line"]) + 1 if g.decls[n].get("end_line") else 0
    C = g.closure([r])
    N = g.closure([r], ban={n for n in C if not g.is_new(n)})
    print(f"## {ed}：辞書 `{r.removeprefix('New.')}` の部品\n")
    print(f"辞書（{g.module(r)}:{g.decls[r]['line']}、{lines(r)} 行）の閉包：New の宣言 {len(N)}、Lib の宣言 {sum(1 for n in C if not g.is_new(n))}。\n")
    parts = sorted(y for y in g.succ[r] if g.is_new(y) and g.decls[y]["kind"] in ("thm", "def")
                   and not y.split(".")[-1].startswith("inst"))
    cl = {y: g.closure([y]) for y in parts}
    rows = []
    for y in sorted(parts, key=lambda y: -len(cl[y])):
        others = set().union(*(cl[z] for z in parts if z != y))
        excl = cl[y] - others
        newc = {n for n in cl[y] if g.is_new(n)}
        role = ROLES.get(y.split(".")[-1]) or ROLES.get(y.removeprefix("New.").removeprefix("Parameters.")) or \
            first_sentence(ed, g.module(y), int(g.decls[y]["line"] or 0))
        rows.append([f"`{y.removeprefix('New.').removeprefix('Parameters.')}`", g.module(y).removeprefix("New."),
                     g.decls[y]["kind"], len(newc), sum(lines(n) for n in newc), len(cl[y]) - len(newc),
                     sum(1 for n in excl if g.is_new(n)), sum(1 for n in excl if not g.is_new(n)),
                     "、".join(f"`{f}`（{k}）" for f, k in g.count_by({n for n in excl if not g.is_new(n)}, level=3).most_common(4)), role])
    print(md_table(["部品", "モジュール", "種類", "閉包の New", "その行数", "閉包の Lib", "この部品だけの New", "この部品だけの Lib",
                    "この部品だけの Lib のフォルダ", "役割"], rows) + "\n")
    print("「この部品だけ」は、辞書が直接使うほかの部品の閉包に入らない宣言。部品どうしは土台（データの設定、ヴェイユ表現の基本）を共有する。\n")
    open(os.path.join(ROOT_DIR, "study", "data", ed, "dictionary-structure.md"), "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
