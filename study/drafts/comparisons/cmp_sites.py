"""根の閉包（New の中）で、大きさの比べの仕組みを直接使う宣言を出す。読むだけ。
使い方（リポジトリの根から）：python3 -I <この道具> <版> <根の名前>[,<根>...] [--extra 名前,...]
出すもの：(1) 比べの補題（le/lt/nat_le/nat_lt_of_hasLogBound）の直接の使い手、
(2) D.scale_inequalities の直接の使い手、(3) HasLogBound のインスタンスを直接使う宣言、
(4) --extra に挙げた宣言（Setting の小さな補題など）の直接の使い手。どれも閉包の中に限る。
各行：種類、宣言、モジュール、行、根からの段数。"""
import sys, os
sys.path.insert(0, "/Users/sugakubunka/LEAN_Projects/grh-lean/study/tools")
from depgraph import Graph
import argparse
ap = argparse.ArgumentParser()
ap.add_argument("ed"); ap.add_argument("roots"); ap.add_argument("--extra", default="")
a = ap.parse_args()
g = Graph(a.ed, drop_shared_proofs=True)
roots = [g.resolve(r) for r in a.roots.split(",")]
clo = {n for n in g.closure(roots) if g.module(n).startswith("New")}
dist = g.dist(roots)
cmp = {"New.Data.le_of_hasLogBound", "New.Data.lt_of_hasLogBound", "New.Data.nat_le_of_hasLogBound", "New.Data.nat_lt_of_hasLogBound"}
scale = {"New.Data.scale_inequalities"}
insts = {n for n in g.nodes if g.module(n) == "New.Setting.Magnitudes" and (".inst" in n or "hasLogBound_" in n)}
extra = {g.resolve(x) for x in a.extra.split(",") if x}
for kind, S in [("比べ", cmp), ("尺度", scale), ("例", insts), ("追加", extra)]:
    for n in sorted(clo - cmp - scale):
        hit = g.succ[n] & S
        if hit:
            print("\t".join([kind, n, g.module(n), str(g.decls[n]["line"]), str(dist.get(n, "")), " ".join(sorted(h.rsplit(".",1)[-1] for h in hit))]))
