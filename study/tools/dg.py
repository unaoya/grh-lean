"""宣言の依存グラフを調べるコマンド。読むだけ。部品は depgraph.py。

使い方：python3 -I study/tools/dg.py <版|both> [--view 見方] <サブコマンド> ...
  版は grh、grh-compact、both（両方の版で同じことをする）。名前は New. の有無を問わない。
  見方は 全部（既定）・存在を除く・定義の中の定理を除く（depgraph.py の説明）。

サブコマンド：
  search PATTERN [--kind thm,def]       名前が正規表現に合う宣言（モジュール・種類・行。行は docstring を含めた宣言の始まり）
  info NAME...                          モジュール・種類・行、閉包の大きさ（うち New）、直接使う／使われる数
  closure ROOT... [--ban X,..] [--stop X,..] [--level 2] [--new] [--top 30]
                                        閉包の大きさと、フォルダごとの数
  path SRC (--to NAME | --to-folder PREFIX) [--ban X,..]
                                        最短の道（各段のモジュール付き）
  compare --a R,.. --b R,.. [--ban-b X,..] [--level 2] [--new] [--only F1,F2]
                                        二つの閉包をフォルダごとに比べる（A だけ・B だけ・共通）
  frontier --a R,.. --b R,.. [--new] [--top 40]
                                        二つの閉包の共通部分の極大（合流点）
  shape ROOT... [--level 3]             各頂点の依存グラフの形：閉包（New・Lib）、New の部分の辺の数・高さ（New の中の最長の鎖）、
                                        頂点からの段ごとの幅、New から Lib へ出る辺、フォルダの内訳。複数なら閉包の重なりの表と、
                                        頂点どうしの道（どの頂点がどの頂点を使うか）も出す
  entries ROOT --into PREFIX [--ban X,..] [--top 10]
                                        ROOT の閉包の中で、PREFIX のモジュールの外から中へ入る辺を、入った先の閉包の大きい順に
例：
  python3 -I study/tools/dg.py both closure Data.integral_forms_long --level 2 --new
  python3 -I study/tools/dg.py grh-compact path Data.enough_forms --to-folder Lib.PadicHodge
  python3 -I study/tools/dg.py grh compare --a Data.enough_forms --b Data.integral_forms_long
"""
import argparse
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import Graph, editions, md_table  # noqa: E402


def names(g, s):
    return [g.resolve(x) for x in s.split(",") if x] if s else []


def cmd_search(g, a):
    kinds = set(a.kind.split(",")) if a.kind else None
    rows = [(f"`{n}`", g.module(n), g.decls[n]["kind"], g.decls[n]["line"]) for n in g.search(a.pattern, kinds)]
    print(md_table(["宣言", "モジュール", "種類", "行"], rows[:a.top]))
    print(f"\n{len(rows)} 件")


def cmd_info(g, a):
    rows = []
    for x in a.names:
        n = g.resolve(x)
        c = g.closure([n])
        rows.append((f"`{n}`", g.module(n), g.decls[n]["kind"], g.decls[n]["line"], len(c),
                     sum(1 for y in c if g.is_new(y)), len(g.succ[n]), len(g.users().get(n, ()))))
    print(md_table(["宣言", "モジュール", "種類", "行", "閉包", "うち New", "直接使う", "直接使われる"], rows))


def cmd_closure(g, a):
    roots = [g.resolve(x) for x in a.roots]
    S = g.closure(roots, names(g, a.ban), names(g, a.stop))
    c = g.count_by(S, a.level, a.new)
    print(f"閉包 {len(S)}（New {sum(1 for y in S if g.is_new(y))}）")
    print(md_table(["フォルダ", "宣言"], c.most_common(a.top)))


def cmd_path(g, a):
    src = g.resolve(a.src)
    ban = names(g, a.ban)
    if a.to:
        p = g.path(src, g.resolve(a.to), ban)
    else:
        p = g.path(src, lambda n: g.module(n).startswith(a.to_folder), ban)
    if not p:
        print("道は無い")
        return
    print(" →\n".join(f"  {n}〔{g.module(n)}〕" for n in p))


def cmd_compare(g, a):
    A = g.closure(names(g, a.a))
    B = g.closure(names(g, a.b), names(g, a.ban_b))
    only = a.only.split(",") if a.only else None
    fol = sorted({g.folder(n, a.level) for n in A | B if (not a.new or g.is_new(n))})
    rows = []
    for f in fol:
        if only and f not in only:
            continue
        inf = lambda S: sum(1 for n in S if g.folder(n, a.level) == f)
        rows.append((f, inf(A), inf(B), inf(A - B), inf(B - A), inf(A & B)))
    print(f"A {len(A)}、B {len(B)}、A だけ {len(A - B)}、B だけ {len(B - A)}、共通 {len(A & B)}")
    print(md_table(["フォルダ", "A", "B", "A だけ", "B だけ", "共通"], rows))


def cmd_frontier(g, a):
    out, common = g.frontier(names(g, a.a), names(g, a.b), a.new)
    rows = sorted(((len(g.closure([x])), x) for x in out), reverse=True)[:a.top]
    print(f"共通 {len(common)}、極大 {len(out)}")
    print(md_table(["宣言", "モジュール", "種類", "閉包"], [(f"`{x}`", g.module(x), g.decls[x]["kind"], k) for k, x in rows]))


def cmd_entries(g, a):
    root = g.resolve(a.root)
    S = g.closure([root], names(g, a.ban))
    inn = lambda n: g.module(n).startswith(a.into)
    es = g.entries(S, inn)
    rows = sorted(((sum(1 for y in g.closure([v]) if inn(y)), u, v) for u, v in set(es)), reverse=True)[:a.top]
    print(f"入る辺 {len(set(es))}")
    print(md_table(["入った先の閉包（PREFIX の中）", "使う側", "使われる側"],
                   [(k, f"`{u}`〔{g.module(u)}〕", f"`{v}`〔{g.module(v)}〕") for k, u, v in rows]))


def cmd_shape(g, a):
    import collections
    roots = [g.resolve(x) for x in a.roots]
    cl = {}
    for r in roots:
        S = g.closure([r])
        N = {x for x in S if g.is_new(x)}
        cl[r] = N
        edges = sum(1 for x in N for y in g.succ[x] if y in N)
        # 高さ：New の中で、x から New の葉までの最長の段数（再帰を使わない帰りがけの順。一度積んだ宣言は積まない）
        memo = {}
        seen = {r}
        stack = [(r, iter([y for y in g.succ[r] if y in N]))]
        while stack:
            x, it = stack[-1]
            nxt = next(it, None)
            if nxt is None:
                stack.pop()
                memo[x] = 1 + max((memo.get(y, 0) for y in g.succ[x] if y in N and y != x), default=0)  # 自分への辺・輪（帰納型など）は 0 とみなす
            elif nxt not in seen:
                seen.add(nxt)
                stack.append((nxt, iter([y for y in g.succ[nxt] if y in N])))
        h = lambda x: memo[x]
        d = g.dist([r])
        width = collections.Counter(d[x] for x in N)
        libout = [(x, y) for x in N for y in g.succ[x] if not g.is_new(y)]
        print(f"### `{r}`（{g.module(r)}）\n")
        print(f"- 閉包 {len(S)}：New {len(N)}、Lib {sum(1 for x in S if g.module(x).startswith('Lib'))}、その他 {len(S) - len(N) - sum(1 for x in S if g.module(x).startswith('Lib'))}")
        print(f"- New の部分：辺 {edges}、高さ {h(r)}（頂点から New の葉までの最長の段数）、頂点から最も遠い New の宣言まで {max(width) if width else 0} 段")
        print(f"- 段ごとの幅（New）：" + " ".join(f"{k}:{width[k]}" for k in sorted(width)))
        print(f"- New から Lib へ出る辺 {len(libout)}（Lib の宣言 {len({y for _, y in libout})}、出口の New の宣言 {len({x for x, _ in libout})}）")
        c = collections.Counter(g.folder(x, a.level) for x in N)
        print("- New のフォルダ：" + "、".join(f"{k} {v}" for k, v in sorted(c.items(), key=lambda kv: (-kv[1], kv[0]))[:8]))
        print()
    if len(roots) > 1:
        sh = lambda r: r.split(".")[-1][:28]
        print("### 閉包（New）の重なり：行の閉包のうち列の閉包にも入る数\n")
        print(md_table([""] + [sh(r) for r in roots], [[sh(r)] + [len(cl[r] & cl[q]) for q in roots] for r in roots]))
        print("\n### 頂点どうし：行の頂点の閉包に列の頂点が入るか\n")
        print(md_table([""] + [sh(r) for r in roots], [[sh(r)] + ["○" if q in g.closure([r]) and q != r else "" for q in roots] for r in roots]))
        print()


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("edition")
    p.add_argument("--view", default="全部")
    sp = p.add_subparsers(dest="cmd", required=True)
    s = sp.add_parser("search"); s.add_argument("pattern"); s.add_argument("--kind"); s.add_argument("--top", type=int, default=60)
    s = sp.add_parser("info"); s.add_argument("names", nargs="+")
    s = sp.add_parser("closure"); s.add_argument("roots", nargs="+"); s.add_argument("--ban"); s.add_argument("--stop")
    s.add_argument("--level", type=int, default=2); s.add_argument("--new", action="store_true"); s.add_argument("--top", type=int, default=30)
    s = sp.add_parser("path"); s.add_argument("src"); s.add_argument("--to"); s.add_argument("--to-folder", dest="to_folder"); s.add_argument("--ban")
    s = sp.add_parser("compare"); s.add_argument("--a", required=True); s.add_argument("--b", required=True); s.add_argument("--ban-b", dest="ban_b")
    s.add_argument("--level", type=int, default=2); s.add_argument("--new", action="store_true"); s.add_argument("--only")
    s = sp.add_parser("frontier"); s.add_argument("--a", required=True); s.add_argument("--b", required=True)
    s.add_argument("--new", action="store_true"); s.add_argument("--top", type=int, default=40)
    s = sp.add_parser("shape"); s.add_argument("roots", nargs="+"); s.add_argument("--level", type=int, default=3)
    s = sp.add_parser("entries"); s.add_argument("root"); s.add_argument("--into", required=True); s.add_argument("--ban"); s.add_argument("--top", type=int, default=10)
    a = p.parse_args()
    for ed in editions(a.edition):
        print(f"## {ed}（見方：{a.view}）\n")
        g = Graph(ed, a.view)
        try:
            globals()["cmd_" + a.cmd](g, a)
        except KeyError as e:
            print("名前が見つからない：", e)
        print()


if __name__ == "__main__":
    main()
