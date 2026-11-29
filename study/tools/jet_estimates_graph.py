"""jet の四つの評価それぞれの証明の依存（New の部分）を、モジュール単位の図と表にする。読むだけ。

使い方：python3 -I study/tools/jet_estimates_graph.py [grh|grh-compact ...]
  標準出力に出し、版ごとに study/data/<版>/jet-estimates-graph.md にも書く（HTML の節「jet の評価の証明の依存」の材料）。

宣言ごとの図は大きすぎる（New の宣言が 80〜676）ので、次の二つにした。
1. モジュールの図：評価の閉包にある New の宣言をモジュールごとにまとめ、宣言の辺からモジュールの辺を作り、
   推移的な辺を除いて、フォルダごとに枠でまとめる。二重枠は評価そのものがあるモジュール、丸は別の評価の頂点があるモジュール。
2. 評価の証明が直接使う New の定理の表（行数、閉包の New の宣言の数、それを使う別の評価）。
Lib は箱として扱い、数だけ出す。New の部分は New の中の辺だけでたどる（Lib → New の辺は自動生成の補助の使い回しによる見かけだけのもの）。頂点は jet_to_bounds.py の HEADS。辺は共有の補助の証明を除いた見方。
"""
import builtins
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import base, Graph, md_table  # noqa: E402
from jet_to_bounds import HEADS, short  # noqa: E402


def reduce_edges(nodes, succ):
    memo = {}

    def rc(x):
        if x not in memo:
            memo[x] = set()
            r = set()
            for y in succ[x]:
                r |= {y} | rc(y)
            memo[x] = r
        return memo[x]
    return {x: {y for y in succ[x] if not any(y in rc(z) for z in succ[x] if z != y)} for x in nodes}


def main():
    for ed in sys.argv[1:] or ["grh", "grh-compact"]:
        buf = []

        def print(*a):  # noqa: A001
            builtins.print(*a)
            buf.append(" ".join(str(x) for x in a))
        g = Graph(ed, drop_shared_proofs=True)
        heads = [(lab, g.resolve(h), what) for lab, h, what in HEADS[base(ed)]]
        hcl = {lab: g.closure([h]) for lab, h, _ in heads}
        print(f"## {ed}\n")
        print("（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。モジュール名は `New.` を省く。）\n")
        size = {}

        def nsize(x):
            if x not in size:
                size[x] = sum(1 for n in g.closure([x]) if g.is_new(n))
            return size[x]
        for lab, h, what in heads:
            C = hcl[lab]
            # New の部分は New の中の辺だけでたどる。Lib は New を import できないので、Lib → New の辺は見かけだけ
            # （例：compact の Lib の compUpTo が New の非公開の match_1.splitter を指す。自動生成の補助の使い回し）
            N = g.closure([h], ban={n for n in C if not g.is_new(n)})
            lines = lambda n: int(g.decls[n]["end_line"]) - int(g.decls[n]["line"]) + 1 if g.decls[n].get("end_line") else 0
            others = [(l2, h2) for l2, h2, _ in heads if h2 != h and h2 in C]
            print(f"### {lab} {what}：`{short(h)}`（{g.module(h)}:{g.decls[h]['line']}）\n")
            print(f"閉包：New の宣言 {len(N)}（定理 {sum(g.decls[n]['kind'] == 'thm' for n in N)}、行数の合計 {sum(lines(n) for n in N)}）、"
                  f"Lib の宣言 {sum(1 for n in C if not g.is_new(n))}、New のモジュール {len({g.module(n) for n in N})}。"
                  + ("証明の中で使う別の評価：" + "、".join(f"{l2} `{short(h2)}`" for l2, h2 in others) + "。" if others else "別の評価は使わない。")
                  + "\n")
            # モジュールの図
            mods = sorted({g.module(n) for n in N})
            cnt = {m: sum(1 for n in N if g.module(n) == m) for m in mods}
            msucc = {m: set() for m in mods}
            for x in N:
                for y in g.succ[x]:
                    if y in N and g.module(y) != g.module(x):
                        msucc[g.module(x)].add(g.module(y))
            red = reduce_edges(mods, msucc)
            ids = {m: f"m{i}" for i, m in enumerate(mods)}
            hmod = g.module(h)
            omods = {g.module(h2): l2 for l2, h2 in others}
            groups = {}
            for m in mods:
                groups.setdefault(".".join(m.split(".")[:-1]).removeprefix("New."), []).append(m)
            print("```mermaid\nflowchart TD")
            for k, (gname, ms) in enumerate(sorted(groups.items())):
                print(f'  subgraph f{k}["{gname}"]')
                for m in ms:
                    name = m.split(".")[-1] + f"（{cnt[m]}）"
                    if m == hmod:
                        print(f'    {ids[m]}[["{lab} {name}"]]')
                    elif m in omods:
                        print(f'    {ids[m]}(["{omods[m]} {name}"])')
                    else:
                        print(f'    {ids[m]}["{name}"]')
                print("  end")
            for m in mods:
                for y in sorted(red[m]):
                    print(f"  {ids[m]} --> {ids[y]}")
            print("```\n")
            print("図の数はモジュールの中の、閉包にある New の宣言の数。矢印は「使う」（推移的な辺は省いた）。\n")
            # 直接使う定理
            rows = []
            for y in sorted(g.succ[h], key=lambda n: -nsize(n)):
                if not g.is_new(y) or g.decls[y]["kind"] != "thm":
                    continue
                via = "、".join(l2 for l2, h2 in others if y == h2 or (y in hcl[l2]))
                rows.append([f"`{short(y)}`", f"{g.module(y).removeprefix('New.')}:{g.decls[y]['line']}", lines(y), nsize(y), via or ""])
            print("評価の証明が直接使う New の定理（閉包の大きい順）：\n")
            print(md_table(["定理", "場所", "行数", "閉包（New）", "その定理を含む別の評価"], rows) + "\n")
        out = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "data", ed, "jet-estimates-graph.md")
        open(out, "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
