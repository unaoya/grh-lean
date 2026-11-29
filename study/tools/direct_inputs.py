"""一つの宣言が直接使う宣言（入力）を並べ、入力ごとに、その下にあるものの大きさと、決めた目印に届くかを出す。読むだけ。

使い方：python3 -I study/tools/direct_inputs.py <版> <宣言> [--marks 宣言 ...] [--out 出力名] [--title 題] [--min-closure N]
  --marks：目印にする宣言（呼び名でもよい。例：e1 e2 e4 exists_isRegularFamily）。入力ごとに、届くかどうかを出す。
  --out：study/data/<版>/<出力名>.md にも書く。
  --min-closure：閉包（New）がこれ未満の入力は、表の下にまとめて名前だけ出す（既定 20）。
列の意味：
- 閉包（New）：その入力から、New の中の辺だけでたどって届く New の宣言の数（入力自身を含む）。
- この入力だけ：根の閉包のうち、ほかの直接の入力からは届かず、この入力を通らないと届かない New の宣言の数。
- 目印：届く目印に ○。
最後に、入力どうしの重なり（閉包の共通部分の大きさ）の表を出す（--min-closure 以上の入力について）。
辺は、共有の補助の証明 `_proof_N` だけを通る辺を除いた見方。主張に現れる入力（型の依存）には「主張」と付ける。
"""
import argparse
import builtins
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
    ap.add_argument("--marks", nargs="*", default=[])
    ap.add_argument("--out", default="")
    ap.add_argument("--title", default="")
    ap.add_argument("--min-closure", type=int, default=20)
    a = ap.parse_args()
    buf = []

    def print(*x):  # noqa: A001
        builtins.print(*x)
        buf.append(" ".join(str(y) for y in x))

    g = Graph(a.ed, drop_shared_proofs=True)
    r = g.resolve(a.root)
    notnew = {n for n in g.nodes if not g.is_new(n)}
    marks = [g.resolve(m) for m in a.marks]
    short = lambda n: n.removeprefix("New.").removeprefix("Data.")  # noqa: E731
    ins = sorted(y for y in g.succ[r] if g.is_new(y) and y != r)
    clo = {y: g.closure([y], ban=notnew) for y in ins}
    whole = g.closure([r], ban=notnew)
    lib_direct = sorted(y for y in g.succ[r] if not g.is_new(y))
    only = {}
    for y in ins:
        others = set()
        for z in ins:
            if z != y and y not in clo[z]:
                others |= clo[z]
        only[y] = len(clo[y] - others)
    print(f"## {a.ed}：{a.title or short(r) + ' の直接の入力'}\n")
    d = g.decls[r]
    print(f"根 `{short(r)}`（{g.module(r).removeprefix('New.')}:{d['line']}）。根の閉包（New の中の辺）：New の宣言 {len(whole)}。"
          f"直接使う New の宣言 {len(ins)}、Lib・Mathlib の宣言 {len(lib_direct)}。\n")
    head = ["入力", "場所", "種類", "閉包（New）", "この入力だけ"] + [short(m).split(".")[-1][:28] for m in marks] + ["docstring の最初の文"]
    big = sorted((y for y in ins if len(clo[y]) >= a.min_closure), key=lambda y: -len(clo[y]))
    rows = []
    for y in big:
        dy = g.decls[y]
        kind = dy["kind"] + ("・主張" if y in g.type_deps[r] else "")
        rows.append([f"`{short(y)}`", f"{g.module(y).removeprefix('New.')}:{dy['line']}", kind, len(clo[y]), only[y]]
                    + ["○" if m in clo[y] else "" for m in marks]
                    + [first_sentence(a.ed, g.module(y), int(dy["line"] or 0))])
    print(md_table(head, rows) + "\n")
    small = [y for y in ins if len(clo[y]) < a.min_closure]
    if small:
        print(f"閉包が {a.min_closure} 未満の入力（{len(small)}）：" + "、".join(f"`{short(y)}`（{len(clo[y])}）" for y in small) + "\n")
    if marks:
        print("目印：" + "、".join(f"`{short(m)}`" for m in marks) + "\n")
    if len(big) > 1:
        print("### 入力どうしの重なり（閉包の共通部分の New の宣言の数）\n")
        names = [short(y).split(".")[-1] for y in big]
        rows = [[f"`{names[i]}`"] + [len(clo[y] & clo[z]) if i != j else "—" for j, z in enumerate(big)] for i, y in enumerate(big)]
        print(md_table([""] + [str(i + 1) for i in range(len(big))], [[f"{i + 1} " + row[0]] + row[1:] for i, row in enumerate(rows)]) + "\n")
    if a.out:
        open(os.path.join(ROOT_DIR, "study", "data", a.ed, a.out + ".md"), "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
