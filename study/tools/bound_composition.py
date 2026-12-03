"""上界の定理と下界の定理の依存閉包を、フォルダ（2 段目）ごとに比べる。読むだけ。

使い方：python3 -I study/tools/bound_composition.py <版のデータのフォルダ> <見方> <上界の頂点（カンマ区切り）> <下界の頂点（カンマ区切り）> <出力の Markdown>
例：python3 -I study/tools/bound_composition.py study/data/grh 全部 \
      New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top,ProductFormula.coordinateMinorNorm_le_of_colengthNorm,MatrixAlgebra.exists_few_translates_finrank_map_ge \
      New.Data.mul_totalRemainder_le_of_short_target_family study/data/grh/bound-composition.md

見方は edge_kinds.py と同じ：全部／存在を除く／定義の中の定理を除く／仮に整理の案 2 も。
頂点の名前は、`New.` の有無を問わない（resolve）。

出すもの：
1. 頂点ごとの閉包の大きさ。
2. フォルダごとの表：各頂点の閉包に入る数、上界の合併だけ・下界だけ・共通。
3. 上界の閉包に入る、指定の数論のフォルダの宣言：モジュールと、フォルダの外からの入口（直接使う宣言）。
"""
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from summarize_decls import read_tsv, fold_parents, resolve  # noqa: E402
from concept_tree import load  # noqa: E402

HYP = "仮に整理の案 2 も"
ARITH = ["Lib.GaloisRep", "Lib.PadicHodge", "GaloisRepresentations.Existence.PadicComparison", "Lib.Cohomology", "Lib.Shimura",
         "Lib.ClassField", "AutomorphicTheory.ThetaFunction.CM", "GaloisRepresentations.Selmer.Cyclotomic", "New.Selmer", "New.Congruences"]


def edges(datadir, view):
    """(decls, nodes, succ) を返す。中身は depgraph.Graph に一本化した（ほかの道具もこれを使う）。"""
    from depgraph import Graph
    g = Graph(os.path.basename(os.path.normpath(datadir)), view)
    return g.decls, g.nodes, g.succ


def main(datadir, view, ups, lows, out):
    decls, nodes, succ = edges(datadir, view)
    mod = {n: decls[n]["module"] for n in nodes}
    fol = {n: ".".join(mod[n].split(".")[:2]) for n in nodes}

    def reach(r):
        s, st = {r}, [r]
        while st:
            x = st.pop()
            for y in succ[x]:
                if y not in s:
                    s.add(y)
                    st.append(y)
        return s
    ups = [resolve(nodes, h, "New." + h) for h in ups]
    lows = [resolve(nodes, h, "New." + h) for h in lows]
    R = {h: reach(h) for h in ups + lows}
    up = set().union(*(R[h] for h in ups))
    low = set().union(*(R[h] for h in lows))
    sh = lambda n: n.replace("New.", "")
    L = []
    w = L.append
    w(f"# 上界と下界の依存閉包の比べ（{os.path.basename(datadir.rstrip('/'))}、見方：{view}）\n")
    w("生成：`study/tools/bound_composition.py`。機械の集計。依存は型か値に現れること（自動生成は親に寄せる）。"
      "閉包に入ることは、証明の本質に効くことを意味しない。\n")
    w("## 1. 閉包の大きさ\n")
    w("| 頂点 | 側 | 閉包 |")
    w("|---|---|---:|")
    for h in ups:
        w(f"| `{sh(h)}` | 上界 | {len(R[h])} |")
    for h in lows:
        w(f"| `{sh(h)}` | 下界 | {len(R[h])} |")
    w(f"\n上界の合併 {len(up)}、下界の合併 {len(low)}、上界だけ {len(up - low)}、下界だけ {len(low - up)}、共通 {len(up & low)}。\n")
    w("## 2. フォルダごと\n")
    w("| フォルダ | " + " | ".join(f"`{sh(h).split('.')[-1]}`" for h in ups + lows) + " | 上界だけ | 下界だけ | 共通 |")
    w("|---|" + "---:|" * (len(ups) + len(lows) + 3))
    F = sorted({fol[n] for n in up | low}, key=lambda f: (not f.startswith("Lib"), f))
    for f in F:
        row = [sum(1 for n in R[h] if fol[n] == f) for h in ups + lows]
        uo = sum(1 for n in up - low if fol[n] == f)
        lo = sum(1 for n in low - up if fol[n] == f)
        co = sum(1 for n in up & low if fol[n] == f)
        w(f"| {f} | " + " | ".join(map(str, row)) + f" | {uo} | {lo} | {co} |")
    w("")
    w("## 3. 上界の閉包に入る数論のフォルダの宣言\n")
    w("入口：上界の閉包の中で、そのフォルダの外にあり、そのフォルダの宣言を直接使う宣言（使う数の多い順に 6 つ）。\n")
    w("| フォルダ | 宣言 | 主なモジュール | 入口の数 | 主な入口（モジュール） |")
    w("|---|---:|---|---:|---|")
    for f in ARITH:
        S = {n for n in up if fol[n] == f}
        if not S:
            continue
        ent = collections.Counter()
        for u in up:
            if fol[u] != f:
                for v in succ[u]:
                    if v in S:
                        ent[u] += 1
        mods = collections.Counter(mod[n] for n in S).most_common(4)
        w(f"| {f} | {len(S)} | " + "、".join(f"{m} {k}" for m, k in mods) + f" | {len(ent)} | " +
          "、".join(f"`{sh(u)}`（{mod[u]}）" for u, _ in ent.most_common(6)) + " |")
    w("")
    with open(out, "w", encoding="utf-8") as fh:
        fh.write("\n".join(L) + "\n")
    print("\n".join(L[:12]))


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2], sys.argv[3].split(","), sys.argv[4].split(","), sys.argv[5])
