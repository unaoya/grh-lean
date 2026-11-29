"""正規形（多変数）から jet の評価（③・④）を出す段の依存を、「正規形にたどり着く議論」と「それ以外の入力」に分ける。読むだけ。

使い方：python3 -I study/tools/nf_to_estimate.py [grh|grh-compact ...]
  版ごと・評価ごとに study/data/<版>/nf-to-<評価>.md に書く（標準出力にも出す）。

- 正規形の側の目標（NF）：多変数の正規形の存在定理と、正規形の定義（grh `HasNormalForm`、compact `IsIntegralOnNullCone`）。
  これらは箱として扱い、中には入らない。
- 評価の頂点の閉包（New の部分。New の中の辺だけでたどる）のうち、
  * 正規形の側：NF のどれかに届く宣言（評価の頂点を含む）。そのうち、存在定理に届かず定義にだけ届くものは「正規形の性質」。
  * ほかの入力：それ以外。正規形の側の宣言が直接使うもの（入口）を、モジュールごとにまとめる。
- 図：正規形の側の宣言（推移的な辺を省く）と、ほかの入力の入口のモジュール（台形。括弧は入口の数と、入口から届く New の宣言の数）。
  正規形の側の枠から各モジュールへ点線を一本ずつ引く（宣言ごとの使い方は表）。
辺は共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。
"""
import builtins
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from decl_graph import first_sentence  # noqa: E402
from depgraph import base, Graph, md_table  # noqa: E402
from jet_estimates_graph import reduce_edges  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CFG = {
    "grh": ("Parameters.exists_hasNormalForm", ["HasNormalForm"],
            [("3", "③ jet の付値 ≥ s_fin", "Parameters.norm_jet_minorProd_jetSeries_le"),
             ("4", "④ 付値 ≤ s_fin（鋭さ）", "exists_rpow_neg_localPrimeSumTotal_le_norm_coeff")]),
    "grh-compact": ("Parameters.thetaProducts_normal_form", ["IsIntegralOnNullCone"],
                    [("3", "③′ 持ち上げ一本の付値 ≥ s_fin", "Data.IsGoodDatum.mem_raises"),
                     ("4", "④ 付値 ≤ s_fin（鋭さ）", "Data.depth_indicator_jet")]),
}


def short(n):
    return n.removeprefix("New.").removeprefix("CMLattice.").removeprefix("Parameters.").removeprefix("Data.")


def main():
    for ed in sys.argv[1:] or ["grh", "grh-compact"]:
        g = Graph(ed, drop_shared_proofs=True)
        us = g.users()
        multi_name, def_names, heads = CFG[base(ed)]
        multi = g.resolve(multi_name)
        defs = [g.resolve(d) for d in def_names]
        nf = {multi, *defs}
        lines = lambda n: int(g.decls[n]["end_line"]) - int(g.decls[n]["line"]) + 1 if g.decls[n].get("end_line") else 0
        for key, title, hname in heads:
            buf = []

            def print(*a):  # noqa: A001
                builtins.print(*a)
                buf.append(" ".join(str(x) for x in a))
            h = g.resolve(hname)
            C = g.closure([h])
            N = g.closure([h], ban={n for n in C if not g.is_new(n)}, stop=nf)

            def ancestors(targets):
                a, st = set(targets), list(targets)
                while st:
                    x = st.pop()
                    for y in us.get(x, ()):
                        if y in N and y not in a:
                            a.add(y)
                            st.append(y)
                return a & N
            A = ancestors(nf)
            Aexist = ancestors({multi})
            O = N - A
            entries = {y for x in A - nf for y in g.succ[x] if y in O}
            print(f"## {ed}：正規形から {title}\n")
            print(f"評価の頂点 `{h}`（{g.module(h)}:{g.decls[h]['line']}）。閉包（New の部分。正規形の存在定理と定義は箱）："
                  f"{len(N)} 宣言。そのうち**正規形の側** {len(A)}（箱を含む）、**ほかの入力** {len(O)}。"
                  f"正規形の側が直接使うほかの入力（入口）{len(entries)}。\n")
            print("（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）\n")
            # 図
            nodes = sorted(A)
            succ = {x: (g.succ[x] & A) - {x} for x in nodes}
            red = reduce_edges(nodes, succ)
            ids = {n: f"a{i}" for i, n in enumerate(nodes)}
            emod = collections.defaultdict(set)
            for y in entries:
                emod[g.module(y)].add(y)
            mids = {m: f"o{i}" for i, m in enumerate(sorted(emod))}
            reach = {m: len(g.closure(sorted(ys), ban={n for n in C if not g.is_new(n)} | A)) for m, ys in emod.items()}
            print("```mermaid\nflowchart TD")
            print('  subgraph NF["正規形の側"]')
            for n in nodes:
                if n == h:
                    print(f'    {ids[n]}[["{short(n)}"]]')
                elif n in nf:
                    print(f'    {ids[n]}(["箱：{short(n)}"])')
                elif n not in Aexist:
                    print(f'    {ids[n]}["性質：{short(n)}"]')
                else:
                    print(f'    {ids[n]}["{short(n)}"]')
            print("  end")
            folders = collections.defaultdict(list)
            for m in sorted(emod):
                folders[".".join(m.split(".")[:-1]).removeprefix("New.")].append(m)
            print('  subgraph OT["ほかの入力（入口のモジュール）"]')
            for k, (f, ms) in enumerate(sorted(folders.items())):
                print(f'    subgraph f{k}["{f}"]')
                for m in ms:
                    print(f'      {mids[m]}[/"{m.split(".")[-1]}（{len(emod[m])}、{reach[m]}）"/]')
                print("    end")
            print("  end")
            for x in nodes:
                for y in sorted(red[x]):
                    print(f"  {ids[x]} --> {ids[y]}")
            for m in sorted(emod):
                print(f"  NF -.-> {mids[m]}")
            print("```\n")
            print("実線：正規形の側の中の依存（推移的な辺は省いた）。点線：正規形の側の宣言のどれかが、そのモジュールの入口を直接使う（どの宣言がどれを使うかは下の表）。"
                  "二重枠が評価の頂点、丸が箱（正規形の存在定理と定義）、「性質：」は正規形の存在定理には届かず定義にだけ届く宣言"
                  "（正規形を仮定にとる補題）。台形の括弧は（入口の数、入口から届く New の宣言の数。正規形の側は除く）。\n")
            # 表：正規形の側
            rows = []
            for n in sorted(A, key=lambda n: (g.module(n), int(g.decls[n]["line"] or 0))):
                kind = "評価の頂点" if n == h else "箱" if n in nf else "存在定理を使う" if n in Aexist else "性質（定義だけ）"
                rows.append([f"`{short(n)}`", f"{g.module(n).removeprefix('New.')}:{g.decls[n]['line']}", kind, lines(n),
                             first_sentence(ed, g.module(n), int(g.decls[n]["line"] or 0))])
            print("### 正規形の側の宣言\n")
            print(md_table(["宣言", "場所", "役割", "行数", "docstring の最初の文"], rows) + "\n")
            # 表：ほかの入力の入口
            rows = []
            for y in sorted(entries, key=lambda y: (g.module(y), y)):
                users = sorted(short(x) for x in A if y in g.succ[x])
                size = len(g.closure([y], ban={n for n in C if not g.is_new(n)} | A))
                rows.append([f"`{short(y)}`", f"{g.module(y).removeprefix('New.')}:{g.decls[y]['line']}", g.decls[y]["kind"], size,
                             "、".join(users)])
            print("### ほかの入力の入口（モジュール順）\n")
            print(md_table(["入口の宣言", "場所", "種類", "届く New の宣言", "使う正規形の側の宣言"], rows) + "\n")
            out = os.path.join(ROOT, "study", "data", ed, f"nf-to-{key}.md")
            open(out, "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
