"""一つの宣言の証明が、決まった Lib のフォルダから直接使う定理（外部からの入力）を並べる。読むだけ。

使い方：python3 -I study/tools/lib_inputs.py <版> <宣言> <出力名> --prefix Lib.フォルダ ... [--title 題]
  study/data/<版>/<出力名>.md に書く（標準出力にも出す）。
- 根の閉包の New の宣言（New の中の辺だけ）が直接使う Lib の定理のうち、モジュールが --prefix のどれかで始まるもの。
- 閉包の大きい順に、モジュール、閉包の大きさ、それを使う New の宣言、docstring の最初の文。
例：② が使う L 値・ジーゲル–ヴェイユ・保型形式の Lib（e2-lib-inputs）。
辺は共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。
"""
import argparse
import builtins
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from decl_graph import first_sentence  # noqa: E402
from depgraph import Graph, md_table  # noqa: E402

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ed")
    ap.add_argument("root")
    ap.add_argument("out")
    ap.add_argument("--prefix", nargs="+", required=True)
    ap.add_argument("--title", default="")
    a = ap.parse_args()
    buf = []

    def print(*x):  # noqa: A001
        builtins.print(*x)
        buf.append(" ".join(str(y) for y in x))
    g = Graph(a.ed, drop_shared_proofs=True)
    r = g.resolve(a.root)
    C = g.closure([r])
    N = g.closure([r], ban={n for n in C if not g.is_new(n)})
    pre = tuple(a.prefix)
    used = collections.defaultdict(set)
    for x in N:
        for y in g.succ[x]:
            if not g.is_new(y) and g.module(y).startswith(pre) and g.decls[y]["kind"] == "thm":
                used[y].add(x.split(".")[-1])
    size = {y: len(g.closure([y])) for y in used}
    print(f"## {a.ed}：{a.title or r}\n")
    print(f"根 `{r.removeprefix('New.')}`。閉包の New の宣言が直接使う、" + "・".join(f"`{p}`" for p in pre) +
          f" の定理：{len(used)}。閉包の大きい順。\n")
    rows = [[f"`{y.removeprefix('New.')}`", g.module(y).removeprefix("Lib."), size[y],
             "、".join(f"`{u}`" for u in sorted(used[y])[:4]) + ("…" if len(used[y]) > 4 else ""),
             first_sentence(a.ed, g.module(y), int(g.decls[y]["line"] or 0))]
            for y in sorted(used, key=lambda y: -size[y])]
    print(md_table(["Lib の定理", "モジュール", "閉包", "使う New の宣言", "docstring の最初の文"], rows) + "\n")
    open(os.path.join(ROOT_DIR, "study", "data", a.ed, a.out + ".md"), "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
