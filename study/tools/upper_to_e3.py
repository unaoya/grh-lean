"""上界の不等式から、標準データの jet の評価（③）までの依存。読むだけ。

使い方：python3 -I study/tools/upper_to_e3.py [grh|grh-compact ...]
  版ごとに study/data/<版>/upper-to-e3.md に書く（標準出力にも出す）。
または：python3 -I study/tools/upper_to_e3.py --edition 版 --roots 宣言 ... --targets 宣言 ... --out 出力名 [--title 題]
  任意の根から任意の目標への橋を、同じやり方で study/data/<版>/<出力名>.md に書く（例：上界から ①、下界から ②）。

- 根 ROOTS：上界の不等式（grh は A(a)・A(b)・B の三つ、compact は A と B をまとめた補題）。
- 目標 TARGETS：標準データの jet の評価（grh は ③ と、目印・電荷付きの版。compact は持ち上げ一本 ③′。
  compact は標準データの jet の評価を ③′ の証明の中で一次結合として移すので、③′ を目標にする）。目標は箱として中に入らない。
- 橋：根の閉包（New の中の辺だけ、目標は箱）のうち、目標のどれかに届く宣言（根から目標への道の上）。
- ほかの入力：橋の宣言が直接使う、橋の外の New の宣言（入口）。モジュールごとにまとめ、入口から届く New の宣言の数
  （橋と目標の中は除く）を数える。どの根から入るかも出す。
- 図：橋（推移的な辺を省き、定理だけ、短い補題は省く）と目標（丸）。ほかの入力はフォルダごとの台形に一本ずつ点線。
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

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CFG = {
    "grh": dict(roots=["New.Data.span_short_integralRamified_eq_top", "New.Data.indexLe_normalizedPoincare",
                       "New.Data.exists_le_finrank_iSup_map_goodPoincare"],
                targets=["Parameters.norm_jet_minorProd_jetSeries_le", "Parameters.norm_schurJet_jetSeries_le_of_charges"]),
    "grh-compact": dict(roots=["Data.exists_family_covolumeSq_le"], targets=["Data.IsGoodDatum.mem_raises"]),
}
MIN_LINES = 15


def short(n):
    for pre in ("New.", "Data.", "Parameters."):
        n = n.removeprefix(pre)
    return n


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("eds", nargs="*")
    ap.add_argument("--edition")
    ap.add_argument("--roots", nargs="*")
    ap.add_argument("--targets", nargs="*")
    ap.add_argument("--out", default="upper-to-e3")
    ap.add_argument("--title", default="上界の不等式から標準データの jet の評価へ")
    a = ap.parse_args()
    jobs = [(a.edition, dict(roots=a.roots, targets=a.targets))] if a.edition else \
        [(ed, CFG[base(ed)]) for ed in (a.eds or ["grh", "grh-compact"])]
    for ed, cfg in jobs:
        buf = []

        def print(*a):  # noqa: A001
            builtins.print(*a)
            buf.append(" ".join(str(x) for x in a))
        g = Graph(ed, drop_shared_proofs=True)
        us = g.users()
        roots = [g.resolve(x) for x in cfg["roots"]]
        targets = [g.resolve(x) for x in cfg["targets"]]
        tset = set(targets)
        lines = lambda n: int(g.decls[n]["end_line"]) - int(g.decls[n]["line"]) + 1 if g.decls[n].get("end_line") else 0
        C = g.closure(roots, stop=tset)
        N = g.closure(roots, ban={n for n in C if not g.is_new(n)}, stop=tset)
        anc, st = set(targets), list(targets)
        while st:
            x = st.pop()
            for y in us.get(x, ()):
                if y in N and y not in anc:
                    anc.add(y)
                    st.append(y)
        B = (anc & N) - tset
        rcl = {r: g.closure([r], stop=tset) for r in roots}
        print(f"## {ed}：{a.title}\n")
        print("根（上界の不等式）：" + "、".join(f"`{short(r)}`" for r in roots) + "。目標（箱）：" +
              "、".join(f"`{short(t)}`（{g.module(t).removeprefix('New.')}:{g.decls[t]['line']}）" for t in targets) + "。\n")
        print(f"根の閉包（New の中の辺、目標は箱）：New の宣言 {len(N)}。そのうち**橋**（根から目標への道の上）{len(B)}"
              f"（行数 {sum(lines(n) for n in B)}）。目標に届く根：" +
              "、".join(f"`{short(r)}`" for r in roots if any(t in rcl[r] for t in targets)) + "。\n")
        print("（辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。）\n")
        # 入口
        tcl = set().union(*(g.closure([t]) for t in targets))
        entries = {y for x in B for y in g.succ[x] if y in N and y not in B and y not in tset}
        emod = collections.defaultdict(set)
        for y in entries:
            emod[g.module(y)].add(y)
        ban = {n for n in C if not g.is_new(n)} | B | tset
        reach = {m: g.closure(sorted(ys), ban=ban) for m, ys in emod.items()}
        # 図
        shown = {n for n in B if n in roots or g.decls[n]["kind"] == "thm" and lines(n) >= MIN_LINES} | tset
        nodes = sorted(shown)

        def vis(x):
            out, seen, stk = set(), set(), list(g.succ[x] & (B | tset))
            while stk:
                y = stk.pop()
                if y in seen or y == x:
                    continue
                seen.add(y)
                if y in shown:
                    out.add(y)
                elif y not in tset:
                    stk.extend(g.succ[y] & (B | tset))
            return out
        red = reduce_edges(nodes, {x: vis(x) for x in nodes})
        ids = {n: f"b{i}" for i, n in enumerate(nodes)}
        groups = collections.defaultdict(list)
        for n in nodes:
            if n not in tset:
                groups[".".join(g.module(n).split(".")[:-1]).removeprefix("New.")].append(n)
        print("```mermaid\nflowchart TD")
        for k, (f, ms) in enumerate(sorted(groups.items())):
            print(f'  subgraph s{k}["{f}"]')
            for n in ms:
                print(f'    {ids[n]}[["{short(n)}"]]' if n in roots else f'    {ids[n]}["{short(n)}"]')
            print("  end")
        print('  subgraph tg["目標"]')
        for t in targets:
            print(f'    {ids[t]}(["{short(t)}"])')
        print("  end")
        for x in nodes:
            for y in sorted(red[x]):
                print(f"  {ids[x]} --> {ids[y]}")
        print("```\n")
        print(f"図：橋の定理（{MIN_LINES} 行未満は省き、つなぎ直した）。二重枠が根、丸が目標。推移的な辺は省いた。\n")
        # 表：ほかの入力（フォルダごと）
        frows = collections.defaultdict(lambda: [0, set(), set()])
        for m, ys in emod.items():
            f = ".".join(m.split(".")[:3]).removeprefix("New.")
            frows[f][0] += len(ys)
            frows[f][1] |= reach[m]
            for y in ys:
                frows[f][2] |= {short(r) for r in roots if y in rcl[r]}
        rows = sorted(([f"`{f}`", a, len(b), "、".join(sorted(c))] for f, (a, b, c) in frows.items()), key=lambda r: -r[2])
        print("### ほかの入力（橋が直接使う、橋の外の宣言。フォルダごと）\n")
        print(md_table(["フォルダ", "入口の数", "入口から届く New の宣言", "その入口を閉包に含む根"], rows) + "\n")
        # 表：橋の宣言
        rows = []
        for n in sorted(B, key=lambda n: (g.module(n), int(g.decls[n]["line"] or 0))):
            rows.append([f"`{short(n)}`", f"{g.module(n).removeprefix('New.')}:{g.decls[n]['line']}", g.decls[n]["kind"], lines(n),
                         "、".join(short(t) for t in targets if t in g.closure([n], stop=tset)),
                         first_sentence(ed, g.module(n), int(g.decls[n]["line"] or 0))])
        print("### 橋の宣言\n")
        print(md_table(["宣言", "場所", "種類", "行数", "届く目標", "docstring の最初の文"], rows) + "\n")
        open(os.path.join(ROOT_DIR, "study", "data", ed, a.out + ".md"), "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
