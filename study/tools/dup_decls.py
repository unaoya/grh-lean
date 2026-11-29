"""宣言の重複を探す：同じ主張の定理、同じ定義、薄い包み。読むだけ。

使い方：python3 -I study/tools/dup_decls.py <版> [--out dup-decls] [--thin 12] [--show 40]
  材料は study/data/<版>/dup-fingerprints.tsv（dup_fingerprints.lean の出力）と decls.deps.tsv（使う宣言の数）。
  study/data/<版>/<出力名>.md に書く。
出すもの：
- 主張の式が同じ定理の組（型の指紋が同じ。名前だけが違う定理）。
- 型も値も同じ定義の組（同じ定義が二度書かれている）。
- 値が同じで型の指紋が違う定義の組（型の書き方だけが違う）。
- 薄い包み：値の大きさが --thin 以下の定義（式の省略に近い）。値の先頭の定数ごとに数える。
自動で作られる宣言（名前の最後が congr_simp、eq_1、injEq など）は除く。
指紋はハッシュなので、まれに偶然の一致がありうる。組は、ソースを見て確かめる。
"""
import argparse
import builtins
import collections
import csv
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from depgraph import md_table  # noqa: E402

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
AUTO = re.compile(r"(^|\.)(congr_simp|hcongr_\d+|eq_\d+|eq_def|injEq|inj|sizeOf_spec|noConfusion\w*|rec\w*|casesOn|"
                  r"mk|ctorIdx|ext|ext_iff|below|brecOn|binductionOn|toCtorIdx|ofNat|match_\d+|proof_\d+|"
                  r"_\w+|elim|unsafe\w*|instDecidableEq\w*|instRepr\w*|instInhabited\w*)$")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ed")
    ap.add_argument("--out", default="dup-decls")
    ap.add_argument("--thin", type=int, default=12)
    ap.add_argument("--show", type=int, default=40)
    a = ap.parse_args()
    csv.field_size_limit(sys.maxsize)
    base = os.path.join(ROOT_DIR, "study", "data", a.ed)
    rows = [r for r in csv.DictReader(open(os.path.join(base, "dup-fingerprints.tsv"), encoding="utf-8"), delimiter="\t")
            if not AUTO.search(r["name"])]
    users = collections.Counter()
    with open(os.path.join(base, "decls.deps.tsv"), encoding="utf-8") as f:
        for r in csv.DictReader(f, delimiter="\t"):
            for col in ("type_deps", "value_deps"):
                for d in set((r[col] or "").split()):
                    users[d] += 1
    buf = []

    def print(*x):  # noqa: A001
        builtins.print(*x)
        buf.append(" ".join(str(y) for y in x))

    short = lambda n: n.removeprefix("New.")  # noqa: E731
    mod = lambda r: r["module"].removeprefix("New.")  # noqa: E731
    thm = [r for r in rows if r["kind"] == "thm"]
    dfn = [r for r in rows if r["kind"] == "def"]
    print(f"## {a.ed}：宣言の重複（機械で拾ったもの）\n")
    print(f"対象：定理 {len(thm)}、定義 {len(dfn)}（自動で作られる宣言を除く）。指紋が同じものを組にした。組は、ソースを見て確かめること。\n")

    def groups(items, key):
        g = collections.defaultdict(list)
        for r in items:
            g[key(r)].append(r)
        return sorted((v for v in g.values() if len(v) > 1), key=lambda v: (-len(v), v[0]["name"]))

    # 1. 同じ主張の定理
    g1 = groups(thm, lambda r: r["type_fp"])
    print(f"### 主張の式が同じ定理の組（{len(g1)} 組、定理 {sum(len(v) for v in g1)} 個）\n")
    same_mod = sum(1 for v in g1 if len({r['module'] for r in v}) == 1)
    print(f"うち、同じモジュールの中の組が {same_mod}、別のモジュールにまたがる組が {len(g1) - same_mod}。\n")
    print(md_table(["定理", "モジュール", "使う宣言の数"],
                   [["<br>".join(f"`{short(r['name'])}`" for r in v), "<br>".join(mod(r) for r in v),
                     "<br>".join(str(users[r['name']]) for r in v)] for v in g1[:a.show]]) + "\n")
    # 2. 同じ定義
    g2 = groups(dfn, lambda r: (r["type_fp"], r["value_fp"]))
    print(f"### 型も値も同じ定義の組（{len(g2)} 組）\n")
    print(md_table(["定義", "モジュール", "値の大きさ", "使う宣言の数"],
                   [["<br>".join(f"`{short(r['name'])}`" for r in v), "<br>".join(mod(r) for r in v), v[0]["value_size"],
                     "<br>".join(str(users[r['name']]) for r in v)] for v in g2[:a.show]]) + "\n")
    # 3. 値が同じで型が違う
    seen = {id(r) for v in g2 for r in v}
    g3 = [v for v in groups([r for r in dfn if int(r["value_size"] or 0) > 3], lambda r: r["value_fp"])
          if len({r["type_fp"] for r in v}) > 1]
    print(f"### 値は同じで、型の指紋が違う定義の組（{len(g3)} 組。値の大きさが 3 以下のものは除く）\n")
    print(md_table(["定義", "モジュール", "値の大きさ"],
                   [["<br>".join(f"`{short(r['name'])}`" for r in v), "<br>".join(mod(r) for r in v), v[0]["value_size"]]
                    for v in g3[:a.show]]) + "\n")
    # 4. 薄い包み
    thin = [r for r in dfn if 0 < int(r["value_size"] or 0) <= a.thin]
    print(f"### 薄い包み：値の大きさが {a.thin} 以下の定義（{len(thin)} 個／定義 {len(dfn)} 個）\n")
    by_folder = collections.Counter(".".join(r["module"].split(".")[1:2]) for r in thin)
    print("フォルダごと：" + "、".join(f"{k} {v}" for k, v in by_folder.most_common()) + "\n")
    few = sorted((r for r in thin if users[r["name"]] <= 2), key=lambda r: (users[r["name"]], r["name"]))
    print(f"そのうち、使う宣言が 2 個以下のもの（{len(few)} 個）。先頭 {a.show} 個：\n")
    print(md_table(["定義", "モジュール", "値の大きさ", "値の先頭の定数", "使う宣言の数"],
                   [[f"`{short(r['name'])}`", mod(r), r["value_size"], f"`{short(r['value_head'])}`" if r["value_head"] else "",
                     users[r["name"]]] for r in few[:a.show]]) + "\n")
    heads = collections.Counter(r["value_head"] for r in thin if r["value_head"])
    print("薄い包みの、値の先頭の定数（多い順）：" + "、".join(f"`{short(k)}` {v}" for k, v in heads.most_common(20)) + "\n")
    open(os.path.join(base, a.out + ".md"), "w", encoding="utf-8").write("\n".join(buf) + "\n")


if __name__ == "__main__":
    main()
