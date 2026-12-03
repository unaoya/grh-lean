"""③ の二つの部品（勘定、正規形を持つこと）が使う Lib を、データの設定を除いた場合と含めた場合で数える。読むだけ。

使い方：python3 -I study/tools/e3_lib_inputs.py
  study/data/grh/e3-lib-inputs.md に書く（標準出力にも出す）。grh だけ（compact の勘定は New が 6 宣言で、中身が Lib にある）。
- データの設定：モジュールが New.Reduction.Data か New.Derivatives.Field の宣言（体と素点の定義など）。これを通らずに届く Lib を数える。
- 正規形を持つことの部品について、New の宣言が直接使う Lib の定理を、閉包の大きい順に挙げる。
- 辞書（`exists_jetSeries_map_eq_thetaProd_pow_mul`）が、正規形（一変数・多変数・定義）やフロベニウス合同を使うかを確かめる。
辺は共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。多変数の正規形は箱。
"""
import builtins
import os
import sys

ED = sys.argv[1] if len(sys.argv) > 1 else "grh"  # 版（既定は grh）

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import Graph, md_table  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def main():
    buf = []

    def print(*a):  # noqa: A001
        builtins.print(*a)
        buf.append(" ".join(str(x) for x in a))
    g = Graph(ED, drop_shared_proofs=True)
    nf = g.resolve("Parameters.hasNormalForm_atRoot")
    parts = [("勘定", g.resolve("Parameters.norm_jet_minorProd_le_of_charges")),
             ("正規形を持つこと", g.resolve("Parameters.hasNormalForm_jetSeries_atRoot"))]
    data = lambda n: g.module(n).startswith(("New.Reduction.Data", "New.Derivatives.Field"))
    print("## grh：③ の部品が使う Lib\n")
    rows = []
    for label, r in parts:
        C = g.closure([r], stop={nf})
        Cnd = g.closure([r], stop={nf}, ban={n for n in C if data(n)})
        lib, libnd = {n for n in C if not g.is_new(n)}, {n for n in Cnd if not g.is_new(n)}
        rows.append([label, len(lib), len(libnd), "、".join(f"`{f}`（{k}）" for f, k in g.count_by(libnd, level=3).most_common(10))])
    print(md_table(["部品", "Lib の宣言", "データの設定を除くと", "フォルダ（データの設定を除く）"], rows) + "\n")
    r = parts[1][1]
    C = g.closure([r], stop={nf})
    N = g.closure([r], stop={nf}, ban={n for n in C if not g.is_new(n)})
    direct = {y for x in N for y in g.succ[x] if not g.is_new(y) and g.decls[y]["kind"] == "thm"}
    size = {y: len(g.closure([y])) for y in direct}
    rows = [[f"`{y.removeprefix('New.')}`", g.module(y), size[y], "、".join(f"`{x.split('.')[-1]}`" for x in sorted(N) if y in g.succ[x])]
            for y in sorted(direct, key=lambda y: -size[y])[:15]]
    print("正規形を持つことの部品で、New の宣言が直接使う Lib の定理（閉包の大きい順）：\n")
    print(md_table(["Lib の定理", "モジュール", "閉包", "使う New の宣言"], rows) + "\n")
    # 辞書（標準データのテータ級数 = テータ積 × 整な級数）が正規形を使うか
    dic = g.resolve("Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul")
    cd = g.closure([dic])
    Nd = g.closure([dic], ban={n for n in cd if not g.is_new(n)})
    checks = [("多変数の正規形 `hasNormalForm_atRoot`（定理 5）", "Parameters.hasNormalForm_atRoot"),
              ("一変数の正規形 `CMLattice.exponentAtRoot_spec`（命題 6）", "CMLattice.exponentAtRoot_spec"),
              ("フロベニウス合同 `thetaRescaleQuotientSubOneDivPrime_spec`", "CMLattice.thetaRescaleQuotientSubOneDivPrime_spec"),
              ("正規形の定義 `HasNormalForm`", "HasNormalForm"),
              ("一つの曲線の整数性 `twistedTranslateThetaProdQuotient_spec`", "CMLattice.twistedTranslateThetaProdQuotient_spec"),
              ("タイトなフレームから恒等の分解 `IsTightFrame.isResolution`", "IsTightFrame.isResolution"),
              ("真空の展開 `isVacuumExpansion_of_fourierRepresentatives`", "Parameters.isVacuumExpansion_of_fourierRepresentatives")]
    js = parts[1][1]
    cj = g.closure([js])
    rows = [[lab, "○" if g.resolve(n) in cd else "—", "○" if g.resolve(n) in cj else "—"] for lab, n in checks]
    print(f"辞書 `{dic.removeprefix('New.')}`（{g.module(dic)}:{g.decls[dic]['line']}）の閉包：New の宣言 {len(Nd)}、"
          f"Lib の宣言 {sum(1 for n in cd if not g.is_new(n))}。辞書と、正規形を持つこと（`hasNormalForm_jetSeries_atRoot`）の閉包に入るか：\n")
    print(md_table(["宣言", "辞書の閉包", "正規形を持つことの閉包"], rows) + "\n")
    print("辞書は正規形（一変数・多変数・定義）もフロベニウス合同も使わない。正規形を持つことの部品は、辞書と多変数の正規形を組み合わせ、"
          "一変数の正規形は多変数の正規形を経由してだけ使う。\n")
    open(os.path.join(ROOT, "study", "data", ED, "e3-lib-inputs.md"), "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
