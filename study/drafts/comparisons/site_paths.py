"""比べの場所ごとに、根からの最短の道と、閉包の中の直接の使い手を出す。読むだけ。
使い方（リポジトリの根から）：python3 -I <この道具> <版> <根> <宣言>[,<宣言>...]"""
import sys
sys.path.insert(0, "/Users/sugakubunka/LEAN_Projects/grh-lean/study/tools")
from depgraph import Graph
ed, root, names = sys.argv[1], sys.argv[2], sys.argv[3]
g = Graph(ed, drop_shared_proofs=True)
r = g.resolve(root)
clo = {n for n in g.closure([r]) if g.module(n).startswith("New")}
sh = lambda x: x.removeprefix("New.Data.").removeprefix("New.")
for nm in names.split(","):
    n = g.resolve(nm)
    users = sorted(sh(u) for u in clo if n in g.succ[u])
    p = g.path(r, n)
    print(f"== {sh(n)}\n  道: {' → '.join(sh(x) for x in (p or []))}\n  使い手: {', '.join(users)}")
