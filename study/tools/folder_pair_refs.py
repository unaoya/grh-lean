"""二つのフォルダが互いに読み合っているとき、どの宣言がその原因か、動かすなら何が一緒に動くかを出す。読むだけ。

使い方：python3 -I study/tools/folder_pair_refs.py <版> <フォルダ A> <フォルダ B> [--out 出力.tsv] [--show 30]
例：python3 -I study/tools/folder_pair_refs.py grh-snapshot Lib.Adelic.Unitary Lib.Adelic.Hecke
  フォルダは、モジュール名の先頭の成分で書く（何段でもよい。Lib.Adelic でも Lib.Adelic.Unitary でも）。
  材料は study/data/<版>/ の宣言の表と依存（depgraph.Graph）。ビルドは要らない。

出すもの（向きごと。「B が A を使う」と「A が B を使う」）：
- 辺の数、使う側の宣言の数、使われる側の宣言（的）の数、使う側・使われる側のファイルごとの数。
- 的ごとに：使う側の宣言の数（n_users）と、的を相手のフォルダへ移すとき一緒に移す必要のある宣言の数（move_with。
  的が推移的に使う宣言のうち、同じフォルダにあるもの。的自身を含む。1 なら、そのまま移せる）。
- 細い方の向き（辺の少ない方）を消すのが、ふつうは安い。その向きの的を、move_with の小さい順に並べる。
宣言の依存で数える。ファイルの import の向きは、宣言を移した後で合わせる必要がある。
--out を付けると、両方の向きの的を一つの tsv に書く（列：direction、decl、kind、module、line、n_users、move_with、user_modules）。
"""
import argparse
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import Graph, md_table  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ed")
    ap.add_argument("a")
    ap.add_argument("b")
    ap.add_argument("--out")
    ap.add_argument("--show", type=int, default=30)
    o = ap.parse_args()
    g = Graph(o.ed, drop_shared_proofs=True)
    inside = lambda n, f: g.module(n) == f or g.module(n).startswith(f + ".")  # noqa: E731
    S = {f: {n for n in g.nodes if inside(n, f)} for f in (o.a, o.b)}
    if S[o.a] & S[o.b]:
        sys.exit("二つのフォルダが重なっている（片方がもう片方を含む）")
    rows = []
    summary = []
    for user, used in ((o.b, o.a), (o.a, o.b)):
        by = collections.defaultdict(set)
        for u in S[user]:
            for v in g.succ[u]:
                if v in S[used]:
                    by[v].add(u)
        nedge = sum(len(x) for x in by.values())
        tgt = []
        for v, us in by.items():
            mv = sum(1 for x in g.closure([v]) if x in S[used])
            d = g.decls[v]
            tgt.append([f"{user} が {used} を使う", v, d["kind"], d["module"], d["line"], len(us), mv,
                        " ".join(f"{m}:{c}" for m, c in collections.Counter(g.module(u) for u in us).most_common(4))])
        tgt.sort(key=lambda r: (r[6], -r[5], r[1]))
        rows += tgt
        summary.append((user, used, nedge, len({u for us in by.values() for u in us}), tgt,
                        collections.Counter(g.module(u) for us in by.values() for u in us),
                        collections.Counter(r[3] for r in tgt)))
    print(f"## {o.ed}：{o.a}（宣言 {len(S[o.a]):,}）と {o.b}（宣言 {len(S[o.b]):,}）\n")
    for user, used, nedge, nusers, tgt, um, tm in summary:
        print(f"### {user} が {used} を使う：辺 {nedge:,}、使う側の宣言 {nusers:,}、使われる宣言（的）{len(tgt):,}\n")
        if not tgt:
            continue
        print("- そのまま移せる的（move_with = 1）：" + str(sum(1 for r in tgt if r[6] == 1)) +
              f"、5 以下：{sum(1 for r in tgt if r[6] <= 5)}、それより多い：{sum(1 for r in tgt if r[6] > 5)}")
        print("- 使う側のファイル：" + "、".join(f"`{m}` {c}" for m, c in um.most_common(8)))
        print("- 使われる側のファイル：" + "、".join(f"`{m}` {c}" for m, c in tm.most_common(8)) + "\n")
        print(md_table(["的", "種類", "モジュール:行", "使う宣言", "一緒に移す数", "使う側のモジュール"],
                       [[f"`{r[1]}`", r[2], f"{r[3]}:{r[4]}", r[5], r[6], r[7]] for r in tgt[:o.show]]) + "\n")
    if o.out:
        with open(o.out, "w", encoding="utf-8") as f:
            f.write("direction\tdecl\tkind\tmodule\tline\tn_users\tmove_with\tuser_modules\n")
            for r in rows:
                f.write("\t".join(str(x) for x in r) + "\n")


if __name__ == "__main__":
    main()
