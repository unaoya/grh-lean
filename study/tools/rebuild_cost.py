"""ファイル（モジュール）を一つ直したときの、作り直しの見積もり。読むだけ。

使い方：python3 -I study/tools/rebuild_cost.py <版|both> [--top 25] [--module M ...] [--jobs 10]
材料：study/data/<版>/decls.modules.tsv（モジュールと、それが直接 import するモジュール。dump_decls.lean の出力）と、
      study/data/build-<版>.log（lake build の記録。各モジュールの「Built X (Ns)」）。

モジュール M を直すと、M と、M を推移的に import する全部のモジュールが作り直しになる（このリポジトリは Lean の
module system を使っていないので、証明だけの変更でも .olean が変わり、import する側が作り直しになる）。
出すもの（モジュールごと）：
  作り直しの数     M とその推移的な利用者の数
  時間の和         それらの前回のビルドの時間の和（1 コアで作り直したときの時間の目安）
  最長の鎖         M から利用者をたどる import の鎖の、時間の和の最大（コアが十分あっても避けられない時間）
  目安の実時間     max（最長の鎖、時間の和 / jobs）
前回のビルドの時間は、そのときの並列の負荷を含む（一つだけ作り直すと、もっと速いことがある）。
"""
import argparse
import collections
import os
import re
import sys

STUDY = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def load(ed):
    imp = {}
    for line in open(os.path.join(STUDY, "data", ed, "decls.modules.tsv"), encoding="utf-8"):
        parts = line.rstrip("\n").split("\t")
        imp[parts[0]] = [x for x in (parts[1].split() if len(parts) > 1 else []) if x]
    t = {}
    for line in open(os.path.join(STUDY, "data", f"build-{ed}.log"), encoding="utf-8", errors="replace"):
        m = re.search(r"Built (\S+) \((\d+(?:\.\d+)?)(ms|s)\)", line)
        if m:
            v = float(m.group(2)) / (1000 if m.group(3) == "ms" else 1)
            t[m.group(1)] = v
    users = collections.defaultdict(set)
    for a, bs in imp.items():
        for b in bs:
            users[b].add(a)
    return imp, t, users


def analyse(ed, jobs):
    imp, t, users = load(ed)
    mods = [m for m in imp if m.startswith(("Lib", "New", "Main", "Statements"))]
    # 最長の鎖：利用者の方向へ、時間の和の最大（輪は無い）
    memo = {}

    def longest(m):
        if m in memo:
            return memo[m]
        memo[m] = t.get(m, 0) + max((longest(u) for u in users[m]), default=0)
        return memo[m]
    sys.setrecursionlimit(100000)
    rows = []
    for m in mods:
        s, st = {m}, [m]
        while st:
            x = st.pop()
            for u in users[x]:
                if u not in s:
                    s.add(u)
                    st.append(u)
        total = sum(t.get(x, 0) for x in s)
        chain = longest(m)
        rows.append(dict(module=m, own=t.get(m, 0), count=len(s), total=total, chain=chain,
                         wall=max(chain, total / jobs)))
    return rows, t


def fmt(sec):
    return f"{sec / 60:.0f} 分" if sec >= 60 else f"{sec:.0f} 秒"


def main():
    p = argparse.ArgumentParser()
    p.add_argument("edition")
    p.add_argument("--top", type=int, default=25)
    p.add_argument("--module", nargs="*")
    p.add_argument("--jobs", type=int, default=10)
    a = p.parse_args()
    eds = ["grh", "grh-compact"] if a.edition == "both" else [a.edition]
    for ed in eds:
        rows, t = analyse(ed, a.jobs)
        own = [r for r in rows]
        tot = sum(t.get(r["module"], 0) for r in own)
        print(f"## {ed}\n")
        print(f"本体のモジュール {len(own)}、前回のビルドの時間の和 {fmt(tot)}（1 コアの目安）、"
              f"一番長いファイル {fmt(max(t.get(r['module'], 0) for r in own))}。\n")
        sel = [r for r in rows if not a.module or r["module"] in a.module]
        if not a.module:
            for key, title in (("wall", "直すと作り直しの重いファイル（目安の実時間の順）"),):
                print(f"### {title}\n")
                print("| モジュール | 自分の時間 | 作り直しの数 | 時間の和 | 最長の鎖 | 目安の実時間 |")
                print("|---|---:|---:|---:|---:|---:|")
                for r in sorted(sel, key=lambda r: -r[key])[:a.top]:
                    print(f"| {r['module']} | {fmt(r['own'])} | {r['count']} | {fmt(r['total'])} | {fmt(r['chain'])} | {fmt(r['wall'])} |")
                print()
            # 分布
            buckets = [(0, 60), (60, 300), (300, 900), (900, 1800), (1800, 3600), (3600, 10 ** 9)]
            names = ["1 分未満", "1〜5 分", "5〜15 分", "15〜30 分", "30〜60 分", "60 分以上"]
            print("### 目安の実時間の分布（直したときの作り直し）\n")
            print("| 目安の実時間 | Lib のファイル | New のファイル |")
            print("|---|---:|---:|")
            for (lo, hi), nm in zip(buckets, names):
                lib = sum(1 for r in sel if lo <= r["wall"] < hi and r["module"].startswith("Lib"))
                new = sum(1 for r in sel if lo <= r["wall"] < hi and not r["module"].startswith("Lib"))
                print(f"| {nm} | {lib} | {new} |")
            print()
            print("### 自分のビルドが長いファイル\n")
            print("| モジュール | 自分の時間 | 作り直しの数 | 目安の実時間 |")
            print("|---|---:|---:|---:|")
            for r in sorted(sel, key=lambda r: -r["own"])[:15]:
                print(f"| {r['module']} | {fmt(r['own'])} | {r['count']} | {fmt(r['wall'])} |")
            print()
        else:
            print("| モジュール | 自分の時間 | 作り直しの数 | 時間の和 | 最長の鎖 | 目安の実時間 |")
            print("|---|---:|---:|---:|---:|---:|")
            for r in sel:
                print(f"| {r['module']} | {fmt(r['own'])} | {r['count']} | {fmt(r['total'])} | {fmt(r['chain'])} | {fmt(r['wall'])} |")
            print()


if __name__ == "__main__":
    main()
