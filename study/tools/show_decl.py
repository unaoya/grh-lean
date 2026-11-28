"""宣言の docstring と主張を、ソースから写して出す。読むだけ（出力は標準出力）。

使い方：python3 -I study/tools/show_decl.py <版> <名前> [<名前> ...] [--proof]
  名前は depgraph.Graph.resolve と同じ（名前空間を省いてもよい）。宣言表（data/<版>/decls.decls.tsv）の
  行の範囲から、docstring と主張（`:=` の前まで）を出す。--proof を付けると宣言の終わりまで出す。
  自動生成の宣言（構造体のフィールドなど）は行の範囲が無いので、場所だけ出す。
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import Graph  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def source_path(ed, module):
    return os.path.join(ROOT, ed, "src", *module.split(".")) + ".lean"


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    proof = "--proof" in sys.argv
    ed, names = args[0], args[1:]
    g = Graph(ed)
    for name in names:
        try:
            n = g.resolve(name)
        except KeyError as e:
            print(f"### {name}\n（見つからない：{e}）\n")
            continue
        d = g.decls[n]
        path = source_path(ed, d["module"])
        print(f"### `{n}`（{d['module']}:{d['line']}、{d['kind']}）\n")
        try:
            a, b = int(d["line"]), int(d["end_line"])
            lines = open(path, encoding="utf-8").read().splitlines()
        except (ValueError, KeyError, OSError):
            print("（行の範囲が無い）\n")
            continue
        # docstring は宣言の始まりより前にあることがあるので、直前の /-- まで戻る
        s = a - 1
        k = s - 1
        while k >= 0 and k >= s - 40:
            if lines[k].lstrip().startswith("/--"):
                s = k
                break
            if lines[k].strip() == "" or lines[k].lstrip().startswith(("lemma", "theorem", "def ", "noncomputable", "@[")):
                if not lines[k].strip() == "":
                    break
            k -= 1
        out = []
        for ln in lines[s:b]:
            out.append(ln)
            if not proof and re.search(r":=\s*(by\b.*)?$|:= by$|\bwhere$", ln.rstrip()):
                break
        print("```lean\n" + "\n".join(out) + "\n```\n")


if __name__ == "__main__":
    main()
