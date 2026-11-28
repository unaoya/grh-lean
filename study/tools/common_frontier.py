"""二つの宣言の集まりの依存閉包の共通部分のうち、極大なもの（合流点）を並べる。読むだけ。

使い方：python3 -I study/tools/common_frontier.py <版のデータのフォルダ> <見方> <左の頂点（カンマ区切り）> <右の頂点（カンマ区切り）> [New だけなら new]
共通部分は下に閉じているので、極大 ＝ 共通部分の中に直接の利用者がいない宣言。
出力：極大な宣言（モジュール、種類、左右それぞれの頂点からの距離、閉包の大きさ）。
"""
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bound_composition import edges  # noqa: E402
from summarize_decls import resolve  # noqa: E402


def main(datadir, view, left, right, only_new=False):
    decls, nodes, succ = edges(datadir, view)
    R = lambda h: resolve(nodes, h, "New." + h)
    left = [R(h) for h in left]
    right = [R(h) for h in right]

    def dist(roots):
        d = {r: 0 for r in roots}
        q = collections.deque(roots)
        while q:
            x = q.popleft()
            for y in succ[x]:
                if y not in d:
                    d[y] = d[x] + 1
                    q.append(y)
        return d
    dl, dr = dist(left), dist(right)
    common = set(dl) & set(dr)
    users = collections.defaultdict(set)
    for u in common:
        for v in succ[u]:
            if v in common:
                users[v].add(u)
    maximal = [x for x in common if not users[x]]
    size = {}

    def clsize(x):
        s, st = {x}, [x]
        while st:
            y = st.pop()
            for z in succ[y]:
                if z not in s:
                    s.add(z)
                    st.append(z)
        return len(s)
    rows = []
    for x in maximal:
        m = decls[x]["module"]
        if only_new and not m.startswith("New"):
            continue
        rows.append((m, x, decls[x]["kind"], dl[x], dr[x], clsize(x)))
    rows.sort(key=lambda r: (-r[5], r[0], r[1]))
    print(f"# {os.path.basename(datadir.rstrip('/'))}：左 {left}／右 {right}")
    print(f"閉包 左 {len(dl)}、右 {len(dr)}、共通 {len(common)}、極大 {len(maximal)}（表示 {len(rows)}）")
    print("| 宣言 | モジュール | 種類 | 左からの距離 | 右からの距離 | 閉包 |")
    print("|---|---|---|---:|---:|---:|")
    for m, x, k, a, b, c in rows:
        print(f"| `{x}` | {m} | {k} | {a} | {b} | {c} |")


if __name__ == "__main__":
    a = sys.argv
    main(a[1], a[2], a[3].split(","), a[4].split(","), len(a) > 5 and a[5] == "new")
