"""フォルダの輪を解くための材料：逆向きに使われている宣言と、動かすときに一緒に動く宣言の数。読むだけ。

使い方：python3 -I study/tools/folder_backrefs.py <版> [--prefix Lib] [--level 2]
  study/data/<版>/backrefs-<prefix>.tsv（宣言ごと）と backrefs-<prefix>.md（要約）に書く。

やること：
1. <prefix> の下のフォルダ（モジュール名の先頭 level 段）を、土台から順に一列に並べる。
   並びは folder_order.py の結果（study/data/<版>/folder-order.json）を使い、Base と Speed を先頭に置く。
2. 逆向きの辺（並びで下のフォルダの宣言 u が、上のフォルダの宣言 v を使う）を数え、使われている宣言 v（的）を並べる。
3. 的ごとに、v を「一番下の使う側のフォルダ」の位置まで下ろすとき、一緒に下ろす必要のある宣言の数を出す
   （v が推移的に使う宣言のうち、その位置より上のフォルダにあるもの。v 自身を含む）。
   1 なら、v は自分より上の何にも依存していない。そのまま下ろせる。
出力の列（tsv）：decl、kind、module、line、folder、move_with（一緒に動かす数）、lowest_user_folder（下ろす先の目安）、
  user_folders（使う側のフォルダと辺の数）、n_users。
並びは近似で、数は目安。実際に動かすときは、ファイルの import の向きも合わせる必要がある。
"""
import collections
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import Graph, STUDY, md_table  # noqa: E402


def main():
    a = sys.argv[1:]
    ed = a[0]
    prefix = a[a.index("--prefix") + 1] if "--prefix" in a else "Lib"
    level = int(a[a.index("--level") + 1]) if "--level" in a else 2
    g = Graph(ed, drop_shared_proofs=True)
    order = json.load(open(os.path.join(STUDY, "data", ed, "folder-order.json"), encoding="utf-8"))[prefix]["order"]
    first = [f for f in order if f.split(".")[-1] in ("Speed", "Base")]
    order = sorted(first, key=lambda f: f.split(".")[-1] != "Speed") + [f for f in order if f not in first]
    pos = {f: i for i, f in enumerate(order)}
    F = {n: g.folder(n, level) for n in g.nodes if g.module(n).startswith(prefix)}
    F = {n: f for n, f in F.items() if f in pos}
    low, by = {}, collections.defaultdict(collections.Counter)
    nedge = 0
    for u in F:
        for v in g.succ[u]:
            if v in F and pos[F[u]] < pos[F[v]]:
                nedge += 1
                low[v] = min(low.get(v, 10 ** 6), pos[F[u]])
                by[v][F[u]] += 1
    need = {v: {x for x in g.closure([v]) if x in F and pos[F[x]] > p} for v, p in low.items()}
    rows = []
    for v in sorted(low, key=lambda v: (len(need[v]), F[v], v)):
        d = g.decls[v]
        rows.append([v, d["kind"], d["module"], d["line"], F[v], len(need[v]), order[low[v]],
                     " ".join(f"{f}:{c}" for f, c in by[v].most_common()), sum(by[v].values())])
    out = os.path.join(STUDY, "data", ed, f"backrefs-{prefix}")
    with open(out + ".tsv", "w", encoding="utf-8") as f:
        f.write("decl\tkind\tmodule\tline\tfolder\tmove_with\tlowest_user_folder\tuser_folders\tn_users\n")
        for r in rows:
            f.write("\t".join(str(x) for x in r) + "\n")
    sizes = [r[5] for r in rows]
    L = [f"# フォルダの輪を解くための材料：{ed}、{prefix}\n",
         "生成：`study/tools/folder_backrefs.py`。機械の集計。並びは近似で、数は目安。宣言ごとの表は、同じ名前の `.tsv`。\n",
         f"- フォルダ {len(order)}、宣言 {len(F):,}。並び（土台 → 上）：" + " < ".join(f"`{f}`" for f in order),
         f"- 逆向きの辺（下のフォルダが上のフォルダを使う）：{nedge:,} 本。逆向きに使われている宣言（的）：{len(rows):,} 個。",
         f"- 的を全部下ろすのに動かす宣言（合併）：{len(set().union(*need.values())) if need else 0:,} 個。\n",
         "## 一緒に動かす数ごとの、的の数\n",
         md_table(["一緒に動かす数", "的"], [["1（そのまま下ろせる）", sum(1 for s in sizes if s == 1)], ["2〜5", sum(1 for s in sizes if 2 <= s <= 5)],
                                              ["6〜20", sum(1 for s in sizes if 6 <= s <= 20)], ["21〜100", sum(1 for s in sizes if 21 <= s <= 100)],
                                              ["101 以上", sum(1 for s in sizes if s > 100)]]) + "\n"]
    for cap, sel in (("そのまま下ろせる的（一緒に動かす数が 1）", lambda s: s == 1), ("一緒に動かす数が 5 以下の的", lambda s: s <= 5)):
        sub = [r for r in rows if sel(r[5])]
        mv = set().union(*(need[r[0]] for r in sub)) if sub else set()
        rem = sum(1 for u in F for v in g.succ[u] if v in F and pos[F[u]] < pos[F[v]] and v not in mv)
        L += [f"## {cap}：{len(sub)} 個\n",
              f"- 動かす宣言 {len(mv)} 個。動かした後に残る逆向きの辺 {rem:,} 本（{100 * rem / max(1, nedge):.0f}%）。",
              "- フォルダごと：" + "、".join(f"{f} {c}" for f, c in collections.Counter(r[4] for r in sub).most_common()),
              "- ファイルごと（上位 15）：" + "、".join(f"`{m}` {c}" for m, c in collections.Counter(r[2] for r in sub).most_common(15)) + "\n"]
    pair = collections.defaultdict(set)
    for v in low:
        for f in by[v]:
            pair[(f, F[v])].add(v)
    L += ["## 逆向きの依存の多いフォルダの組\n",
          md_table(["使う側", "使われる側", "的", "うち、そのまま下ろせる", "うち、5 以下"],
                   [[f"`{k[0]}`", f"`{k[1]}`", len(vs), sum(1 for v in vs if len(need[v]) == 1), sum(1 for v in vs if len(need[v]) <= 5)]
                    for k, vs in sorted(pair.items(), key=lambda kv: -len(kv[1]))[:25]]) + "\n"]
    open(out + ".md", "w", encoding="utf-8").write("\n".join(L) + "\n")
    print("\n".join(L[:14]))
    print("wrote", out + ".tsv", out + ".md")


if __name__ == "__main__":
    main()
