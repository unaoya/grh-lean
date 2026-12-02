"""モジュールを手で決めたまとまり（主題）に分けて、まとまりの大きさ・間の依存・外への出入口を数える。読むだけ。

使い方：python3 -I study/tools/cluster_deps.py <版> <まとまりの表.json> [外の上位の数（既定 8）]
  <版>：study/data/<版>/ のデータ（例 grh-snapshot）
  <まとまりの表.json>：{"まとまりの名前": ["モジュール名の接頭辞", …], …}
    接頭辞は "New.LowerBound.Chain.ChainDeterminant" のように書く。長い接頭辞が優先。
    どのまとまりにも入らないモジュールは「外」として扱う。
出すもの（Markdown を標準出力へ）：
  1. まとまりごとの、ファイル数・行数・宣言数（自動生成を親に寄せたもの）
  2. まとまりの間の依存（A の宣言が B の宣言を直接使う辺の数）
  3. まとまりごとに、外のフォルダ（New/Lib の第二層）の宣言を直接使う数と、よく使う宣言の上位
  4. 外からまとまりの宣言を直接使う所
依存は型か値に現れること（depgraph.Graph の「全部」）。行数はソースのファイルを数える（データの版のフォルダの src）。
"""
import collections
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import Graph  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def main(edition, table_path, top=8):
    g = Graph(edition)
    table = json.load(open(table_path, encoding="utf-8"))
    prefixes = sorted(((p, c) for c, ps in table.items() for p in ps), key=lambda x: -len(x[0]))

    def cluster(mod):
        for p, c in prefixes:
            if mod == p or mod.startswith(p + "."):
                return c
        return None

    def folder(mod):
        return ".".join(mod.split(".")[:2])

    members = collections.defaultdict(set)
    for n in g.nodes:
        c = cluster(g.module(n))
        if c:
            members[c].add(n)
    mods = collections.defaultdict(set)
    for c, S in members.items():
        for n in S:
            mods[c].add(g.module(n))

    def lines(m):
        path = os.path.join(ROOT, edition, "src", *m.split(".")) + ".lean"
        try:
            return sum(1 for _ in open(path, encoding="utf-8"))
        except OSError:
            return 0

    w = print
    w(f"# まとまりの依存（{edition}）\n")
    w("生成：`study/tools/cluster_deps.py`。機械の集計。\n")
    w("## 1. 大きさ\n")
    w("| まとまり | ファイル | 行 | 宣言 |")
    w("|---|---:|---:|---:|")
    for c in table:
        w(f"| {c} | {len(mods[c])} | {sum(lines(m) for m in mods[c])} | {len(members[c])} |")
    w("")
    inner = collections.Counter()
    ext = collections.defaultdict(collections.Counter)
    users = collections.defaultdict(collections.Counter)
    for c, S in members.items():
        for u in S:
            for v in g.succ[u]:
                cv = cluster(g.module(v))
                if cv and cv != c:
                    inner[(c, cv)] += 1
                elif not cv and g.module(v).startswith(("New.", "Lib.")):
                    ext[c][v] += 1
    for u in g.nodes:
        if cluster(g.module(u)):
            continue
        for v in g.succ[u]:
            cv = cluster(g.module(v))
            if cv:
                users[cv][(g.module(u), v)] += 1
    w("## 2. まとまりの間の依存（行が使う側、列が使われる側。直接の辺の数）\n")
    names = list(table)
    w("| 使う側 \\ 使われる側 | " + " | ".join(names) + " |")
    w("|---|" + "---:|" * len(names))
    for a in names:
        w(f"| {a} | " + " | ".join(str(inner[(a, b)] or "") for b in names) + " |")
    w("")
    w("## 3. 外への出入口\n")
    for c in names:
        byf = collections.defaultdict(collections.Counter)
        for v, k in ext[c].items():
            byf[folder(g.module(v))][v] += k
        w(f"### {c}\n")
        w("| 外のフォルダ | 宣言の数 | よく使う宣言（辺の数） |")
        w("|---|---:|---|")
        for f, d in sorted(byf.items(), key=lambda x: -len(x[1])):
            tops = "、".join(f"`{v.removeprefix('New.')}` {k}" for v, k in d.most_common(top))
            w(f"| {f} | {len(d)} | {tops} |")
        w("")
    w("## 4. 外から使われる所\n")
    for c in names:
        if users[c]:
            w(f"- {c}：" + "、".join(f"`{m}` → `{v}`" for (m, v) in sorted(users[c])))
    w("")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 8)
