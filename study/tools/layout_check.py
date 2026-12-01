#!/usr/bin/env python3
"""フォルダの組み替えの案を、依存のデータで確かめる。

案は JSON で渡す：{"order": [まとまりの名前を、下から上の順に], "rules": [[正規表現, まとまり], …]}。
規則は、モジュール名（先頭の "New." を除いたもの）に上から順に当て、最初に合ったものを採る。

出すもの：まとまりごとの宣言の数と、「下のまとまりが、上のまとまりを使っている」所（逆向きの辺）。
逆向きの辺が無ければ、その順で、まとまりの間に輪ができない。

  PYTHONHASHSEED=0 python3 -P -s study/tools/layout_check.py grh-snapshot study/notes/layout-plan.json
"""
import collections
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import Graph  # noqa: E402


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    g = Graph(sys.argv[1])
    plan = json.load(open(sys.argv[2], encoding="utf-8"))
    order, rules = plan["order"], [(re.compile(r), k) for r, k in plan["rules"]]
    idx = {k: i for i, k in enumerate(order)}

    def group(n):
        m = g.module(n) or ""
        if not m.startswith("New"):
            return None
        for r, k in rules:
            if r.search(m[4:]):
                return k
        return None

    G = {n: group(n) for n in g.nodes}
    cnt = collections.Counter(v for v in G.values() if v)
    print("まとまりごとの宣言の数（自動生成の補題は親に寄せてある）")
    for k in order:
        print("  %-18s %5d" % (k, cnt[k]))
    bad = collections.defaultdict(lambda: collections.defaultdict(set))
    for u in g.nodes:
        a = G[u]
        if not a:
            continue
        for v in g.succ[u]:
            b = G[v]
            if b and idx[b] > idx[a]:
                bad[(a, b)][(g.module(u) or "")[4:]].add(((g.module(v) or "")[4:], v))
    total = sum(len(s) for d in bad.values() for s in d.values())
    print("\n逆向きの辺（下のまとまりが、上のまとまりの宣言を使う）：合わせて %d" % total)
    for (a, b), d in sorted(bad.items(), key=lambda x: (idx[x[0][0]], idx[x[0][1]])):
        print("%s → %s：%d" % (a, b, sum(len(s) for s in d.values())))
        for f, s in sorted(d.items(), key=lambda x: -len(x[1])):
            tg = collections.Counter(t for t, _ in s)
            print("    %-48s %3d  → %s" % (f, len(s), "、".join("%s(%d)" % kv for kv in tg.most_common(3))))


if __name__ == "__main__":
    main()
