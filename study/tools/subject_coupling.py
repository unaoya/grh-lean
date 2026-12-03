#!/usr/bin/env python3
"""行き先の主題ごとに、大きさと、外との絡みを数える（フォルダを合わせる順番を決める材料）。読むだけ。

  subject_coupling.py <版> <対応表.tsv> [--order 主題,主題,…] [--out 表.tsv]

- <版>：study/data/<版>/ に宣言の表が在る版（grh-snapshot など）。ソースは <版>/src。
- <対応表.tsv>：1 列目がモジュール名、4 列目が行き先の主題の番号、5 列目が主題の名前、6 列目が層
  （study/drafts/combined-layout-2/module_map.tsv の形。1 行目は見出し）。
  対応表に無いモジュールは、同じフォルダ（いちばん長く一致する接頭辞）の多数派の主題に寄せ、数を最後に出す。
- 出す列：主題、名前、層、ファイル、宣言、外の使い手のファイル（その主題の宣言を使う宣言が在る、主題の外のファイル）、
  使い手の主題の数、使う先の主題の数、順番に逆らう使う先（--order を与えた時。下から上へ、コンマ区切り）、
  New の下に無い宣言の数（根に在る宣言。Mathlib の対象に付く補題など。private も含む）。
"""
import argparse, collections, csv, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import Graph  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("edition"); ap.add_argument("map"); ap.add_argument("--order"); ap.add_argument("--out")
    a = ap.parse_args()
    rows = list(csv.reader(open(a.map, encoding="utf-8"), delimiter="\t"))[1:]
    m = {r[0]: r[3] for r in rows}
    names = {r[3]: (r[4], r[5]) for r in rows}
    src = os.path.join(a.edition, "src")
    mods = [os.path.relpath(os.path.join(d, f), src)[:-5].replace("/", ".")
            for d, _, fs in os.walk(src) for f in fs if f.endswith(".lean")]

    def guess(x):
        parts = x.split(".")
        for k in range(len(parts) - 1, 0, -1):
            pre = ".".join(parts[:k]) + "."
            c = collections.Counter(v for y, v in m.items() if y.startswith(pre))
            if c:
                return c.most_common(1)[0][0]
        return None

    filled = {x: guess(x) for x in mods if x not in m}
    M = {x: m.get(x) or filled.get(x) for x in mods}
    g = Graph(a.edition)
    mod = {n: g.decls[n]["module"] for n in g.nodes}
    files = collections.Counter(M[x] for x in mods)
    decl, root = collections.Counter(), collections.Counter()
    users, usersub, deps = (collections.defaultdict(set) for _ in range(3))
    for n in g.nodes:
        s = M.get(mod[n])
        decl[s] += 1
        if not n.startswith("New."):
            root[s] += 1
        for y in g.succ[n]:
            t = M.get(mod[y])
            if s != t and s is not None and t is not None:
                users[t].add(mod[n]); usersub[t].add(s); deps[s].add(t)
    order = a.order.split(",") if a.order else sorted(names)
    pos = {s: i for i, s in enumerate(order)}
    out = open(a.out, "w", encoding="utf-8") if a.out else sys.stdout
    print("主題", "名前", "層", "ファイル", "宣言", "外の使い手のファイル", "使い手の主題", "使う先の主題",
          "順番に逆らう使う先", "New の下に無い宣言", sep="\t", file=out)
    for s in order:
        back = ",".join(sorted(t for t in deps[s] if a.order and pos.get(t, -1) > pos[s]))
        print(s, names[s][0], names[s][1], files[s], decl[s], len(users[s]), len(usersub[s]), len(deps[s]),
              back, root[s], sep="\t", file=out)
    print(f"対応表に無くて寄せたモジュール：{len(filled)}", file=sys.stderr)


if __name__ == "__main__":
    main()
