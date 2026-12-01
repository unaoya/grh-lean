#!/usr/bin/env python3
"""import の行ごとに、その先の宣言を実際に使っているかを、宣言の依存のデータで調べる。読むだけ。

使い方（リポジトリの直下で）：
  PYTHONHASHSEED=0 python3 -P -s study/tools/import_use.py <版> <版のフォルダ> [--out 接頭辞]
例：
  PYTHONHASHSEED=0 python3 -P -s study/tools/import_use.py grh-snapshot grh-snapshot
材料：study/data/<版>/decls.decls.tsv、decls.deps.tsv（宣言の表と、型と値の依存）、<版のフォルダ>/src の import の行。
出すもの（既定の接頭辞は study/data/<版>/import-use）：
  <接頭辞>-unused.tsv   import しているが、import 先のモジュールの宣言を、自分の宣言が一つも直接使っていない行。
  <接頭辞>-cross.tsv    同じまとまり（New.X、Lib.X）の中で、別の下位フォルダのモジュールを import している行と、
                       その原因の宣言（使う宣言 → 使われる宣言。先頭の数個）。
注意（表の冒頭にも書く）：「使う」は、宣言の型と値に現れる参照だけで数える。記法、属性、simp の集合、
型クラスの解決で間接に要る instance、`open` する名前空間だけのために要る import は見えない。また、import 先が
さらに import しているモジュールの宣言を使うための「通り道」の import も、使っていない行として出る
（通り道の列に、その先で使うモジュールの数を書く）。だから、ここに出た行が消せるとは限らない。候補である。
"""
import argparse, collections, csv, glob, os, re, sys

csv.field_size_limit(10**9)
NOTE = ("# 注意：宣言の依存（型と値）から数えた。記法・属性・simp の集合・instance だけを使う import、"
        "open のためだけの import は見えない。消せるとは限らない候補。")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("edition"); ap.add_argument("dir"); ap.add_argument("--out")
    a = ap.parse_args()
    data = os.path.join("study", "data", a.edition)
    out = a.out or os.path.join(data, "import-use")
    src = os.path.join(a.dir, "src")
    mod = {}
    for r in csv.DictReader(open(os.path.join(data, "decls.decls.tsv")), delimiter="\t"):
        mod[r["name"]] = r["module"]
    used = collections.defaultdict(lambda: collections.defaultdict(list))  # module -> used module -> [(user, used)]
    for r in csv.DictReader(open(os.path.join(data, "decls.deps.tsv")), delimiter="\t"):
        m = mod.get(r["name"])
        if not m:
            continue
        for d in (r["type_deps"] + " " + r["value_deps"]).replace(",", " ").split():
            dm = mod.get(d)
            if dm and dm != m:
                used[m][dm].append((r["name"], d))
    imps = {}
    for f in glob.glob(os.path.join(src, "**", "*.lean"), recursive=True):
        m = os.path.relpath(f, src)[:-5].replace(os.sep, ".")
        imps[m] = re.findall(r"^(?:public |private |meta )*import (?:all )?(\S+)", open(f, encoding="utf-8").read(), re.M)
    reach = {}

    def below(m):  # modules reachable through imports
        if m not in reach:
            reach[m] = set()
            for i in imps.get(m, ()):
                if i in imps:
                    reach[m] |= {i} | below(i)
        return reach[m]
    sys.setrecursionlimit(100000)

    def group(m):
        p = m.split(".")
        return ".".join(p[:2]) if len(p) > 2 else p[0]

    def sub(m):
        p = m.split(".")
        return p[2] if len(p) > 3 else "(直下)"
    un, cross = [], []
    for m in sorted(imps):
        if not (m.startswith("New.") or m.startswith("Lib.")):
            continue
        for i in imps[m]:
            if i not in imps:
                continue
            pairs = used[m].get(i, [])
            if not pairs:
                via = [x for x in used[m] if x in below(i)]
                other = [j for j in imps[m] if j != i and j in imps]
                covered = [x for x in via if any(x == j or x in below(j) for j in other)]
                un.append([m, i, "同じまとまり" if group(m) == group(i) else "別のまとまり", len(via), len(via) - len(covered)])
            if group(m) == group(i) and sub(m) != sub(i):
                ex = "; ".join(f"{u} → {d}" for u, d in pairs[:3])
                cross.append([group(m), sub(m), sub(i), m, i, len({d for _, d in pairs}), ex])
    with open(out + "-unused.tsv", "w", encoding="utf-8") as f:
        f.write(NOTE + "\n")
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["モジュール", "import 先", "まとまり", "import 先の下で使うモジュールの数（通り道）", "うち、ほかの import では届かない数"])
        w.writerows(un)
    with open(out + "-cross.tsv", "w", encoding="utf-8") as f:
        f.write(NOTE + "\n")
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["まとまり", "import する側の下位フォルダ", "される側の下位フォルダ", "import する側のモジュール", "される側のモジュール", "使われる宣言の数", "原因の宣言（使う → 使われる。先頭 3 つ）"])
        w.writerows(cross)
    n0 = sum(1 for r in un if r[4] == 0)
    print(f"import の行のうち、先の宣言を直接使っていないもの {len(un)}（うち、通り道としても要らないもの {n0}）→ {out}-unused.tsv")
    print(f"まとまりの中で、別の下位フォルダを import している行 {len(cross)}（うち、宣言を使っていないもの {sum(1 for r in cross if r[5] == 0)}）→ {out}-cross.tsv")
    c = collections.Counter((r[0], r[1], r[2]) for r in cross)
    both = sorted({(g, x, y) for (g, x, y) in c if (g, y, x) in c and x < y})
    print("下位フォルダが互いに import し合っている組：", len(both))
    for g, x, y in both:
        print(f"  {g}：{x} ⇄ {y}（{c[(g, x, y)]} 行、{c[(g, y, x)]} 行）")


main()
