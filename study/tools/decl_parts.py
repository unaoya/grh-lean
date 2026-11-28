"""一つの宣言の証明を、直接使う部品（New の定理）ごとに測る。読むだけ。

使い方：python3 -I study/tools/decl_parts.py <版> <宣言> <出力名> [--expand 部品 ...] [--title 題]
  study/data/<版>/<出力名>.md に書く（標準出力にも出す）。
- 根が直接使う New の定理を部品とする（定義・構造体・インスタンスは「主張の材料」として名前だけ並べる）。
- 部品ごとに：閉包の New の宣言・行数、Lib の宣言、その部品だけが届く（ほかの部品の閉包に無い）New と Lib の宣言、
  その部品だけが届く Lib のフォルダ、docstring の最初の文。
- --expand：その部品について、同じ表をもう一段作る（部品の部品）。
- 最後に、閉包の Lib をフォルダごとに数える。
辺は共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。New の部分は New の中の辺だけでたどる。
"""
import argparse
import builtins
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from decl_graph import first_sentence  # noqa: E402
from depgraph import Graph, md_table  # noqa: E402

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def short(n):
    for pre in ("New.", "Parameters.", "Data."):
        n = n.removeprefix(pre)
    return n


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ed")
    ap.add_argument("root")
    ap.add_argument("out")
    ap.add_argument("--expand", nargs="*", default=[])
    ap.add_argument("--title", default="")
    a = ap.parse_args()
    buf = []

    def print(*x):  # noqa: A001
        builtins.print(*x)
        buf.append(" ".join(str(y) for y in x))
    g = Graph(a.ed, drop_shared_proofs=True)
    lines = lambda n: int(g.decls[n]["end_line"]) - int(g.decls[n]["line"]) + 1 if g.decls[n].get("end_line") else 0
    newcl = lambda r: g.closure([r], ban={n for n in g.closure([r]) if not g.is_new(n)})
    loc = lambda n: f"{g.module(n).removeprefix('New.')}:{g.decls[n]['line']}"

    def parts_table(r):
        direct = [y for y in g.succ[r] if g.is_new(y)]
        parts = sorted(y for y in direct if g.decls[y]["kind"] == "thm" and not y.split(".")[-1].startswith("inst"))
        mats = sorted(short(y) for y in direct if y not in parts and not y.split(".")[-1].startswith("inst"))
        cl = {y: g.closure([y]) for y in parts}
        rows = []
        for y in sorted(parts, key=lambda y: -len(cl[y])):
            others = set().union(set(), *(cl[z] for z in parts if z != y))
            excl = cl[y] - others
            nc = newcl(y)
            libx = {n for n in excl if not g.is_new(n)}
            rows.append([f"`{short(y)}`", loc(y), lines(y), len(nc), sum(lines(n) for n in nc), sum(1 for n in cl[y] if not g.is_new(n)),
                         sum(1 for n in excl if g.is_new(n)), len(libx),
                         "、".join(f"`{f}`（{k}）" for f, k in g.count_by(libx, level=3).most_common(4)),
                         first_sentence(a.ed, g.module(y), int(g.decls[y]["line"] or 0))])
        print(md_table(["部品", "場所", "行数", "閉包の New", "その行数", "閉包の Lib", "この部品だけの New", "この部品だけの Lib",
                        "この部品だけの Lib のフォルダ", "docstring の最初の文"], rows) + "\n")
        print("主張の材料（直接使う定義・構造体）：" + "、".join(f"`{m}`" for m in mats) + "\n")
        libthm = [y for y in g.succ[r] if not g.is_new(y) and g.decls[y]["kind"] == "thm"]
        size = {y: len(g.closure([y])) for y in libthm}
        top = sorted(libthm, key=lambda y: -size[y])[:8]
        if top:
            print("直接使う Lib の定理（閉包の大きい順）：" + "、".join(f"`{y}`（{g.module(y).removeprefix('Lib.')}、閉包 {size[y]}）" for y in top) + "\n")

    r = g.resolve(a.root)
    C = g.closure([r])
    N = newcl(r)
    print(f"## {a.ed}：{a.title or short(r)}\n")
    print(f"根 `{short(r)}`（{loc(r)}、{lines(r)} 行）。{first_sentence(a.ed, g.module(r), int(g.decls[r]['line']))}\n")
    print(f"閉包：New の宣言 {len(N)}（行数 {sum(lines(n) for n in N)}）、Lib の宣言 {sum(1 for n in C if not g.is_new(n))}。\n")
    print("### 根が直接使う部品\n")
    parts_table(r)
    for e in a.expand:
        x = g.resolve(e)
        print(f"### 部品 `{short(x)}` の部品\n")
        print(f"（{loc(x)}、{lines(x)} 行。閉包：New {len(newcl(x))}、Lib {sum(1 for n in g.closure([x]) if not g.is_new(n))}）\n")
        parts_table(x)
    lib = {n for n in C if not g.is_new(n)}
    print("### 閉包の Lib（フォルダごと）\n")
    print(md_table(["フォルダ", "宣言"], [[f"`{f}`", k] for f, k in g.count_by(lib, level=3).most_common(15)]) + "\n")
    open(os.path.join(ROOT_DIR, "study", "data", a.ed, a.out + ".md"), "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
