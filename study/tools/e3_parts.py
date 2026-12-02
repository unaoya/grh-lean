"""③ の証明を「正規形を持つこと」と「勘定（正規形 ⇒ jet の付値）」に分け、それぞれの大きさを数える。読むだけ。

使い方：python3 -I study/tools/e3_parts.py [grh|grh-compact ...]
  版ごとに study/data/<版>/e3-parts.md に書く（標準出力にも出す）。
- 評価の頂点 HEAD が直接使う二つの部品（COUNT：正規形を仮定にとる勘定、HASNF：具体的な級数が正規形を持つこと）。
- それぞれの閉包（New の中の辺だけ。多変数の正規形 MULTI は箱）の New の宣言の数・行数・モジュール、Lib の宣言の数。
- 勘定の閉包に正規形の存在定理が入らないこと（定義だけを仮定にとること）を確かめる。
辺は共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。
"""
import builtins
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import base, Graph, md_table  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CFG = {
    "grh": dict(head="Parameters.norm_schurJet_jetSeries_le_of_charges", multi="Parameters.hasNormalForm_atRoot",
                parts=[("勘定（正規形 ⇒ jet の付値）", "Parameters.norm_jet_minorProd_le_of_charges"),
                       ("標準データのテータ級数は正規形を持つ", "Parameters.hasNormalForm_jetSeries_atRoot")]),
    "grh-compact": dict(head="Data.IsGoodDatum.mem_raises", multi="Parameters.thetaProducts_normal_form",
                        parts=[("勘定（零錐の上で整 ⇒ シューア jet の付値）", "norm_schurJet_le"),
                               ("テータ積の正規形（多変数）", "Parameters.thetaProducts_normal_form")]),
}


def main():
    for ed in sys.argv[1:] or ["grh", "grh-compact"]:
        buf = []

        def print(*a):  # noqa: A001
            builtins.print(*a)
            buf.append(" ".join(str(x) for x in a))
        g = Graph(ed, drop_shared_proofs=True)
        c = CFG[base(ed)]
        head, multi = g.resolve(c["head"]), g.resolve(c["multi"])
        lines = lambda n: int(g.decls[n]["end_line"]) - int(g.decls[n]["line"]) + 1 if g.decls[n].get("end_line") else 0

        def newcl(r, stop=()):
            C = g.closure([r], stop=set(stop))
            return g.closure([r], ban={n for n in C if not g.is_new(n)}, stop=set(stop)), C
        Nh, _ = newcl(head)
        print(f"## {ed}\n")
        print(f"評価の頂点 `{head}`（{g.module(head)}:{g.decls[head]['line']}、{lines(head)} 行）。閉包の New の宣言 {len(Nh)}。\n")
        direct = [x for _, x in c["parts"]]
        rows, sets = [], []
        for label, name in c["parts"]:
            x = g.resolve(name)
            stop = [] if x == multi else [multi]
            N, C = newcl(x, stop)
            N = N - ({multi} if x != multi else set())
            sets.append(N)
            mods = collections.Counter(g.module(n).removeprefix("New.") for n in N)
            lib = sum(1 for n in C if not g.is_new(n))
            rows.append([label, f"`{x}`", "○" if x in g.succ[head] else "（間接）", len(N), sum(lines(n) for n in N), lib,
                         "○" if multi in C and x != multi else ("—" if x != multi else "（それ自身）"),
                         "、".join(f"`{m}`（{k}）" for m, k in mods.most_common(4))])
        print(md_table(["部品", "宣言", "頂点が直接使う", "New の宣言", "行数", "Lib の宣言", "正規形の存在定理を使う", "主なモジュール"], rows) + "\n")
        print(f"二つの部品の New の共通部分：{len(sets[0] & sets[1])}（データの設定など）。"
              "表の数は、多変数の正規形を箱にして数えた（勘定の行は箱が無くても同じ）。\n")
        out = os.path.join(ROOT, "study", "data", ed, "e3-parts.md")
        open(out, "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
