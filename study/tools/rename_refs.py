"""文書（TeX）の \\lean{…} の名前を、差分の表（renamed.tsv）に沿って付け替える。既定は調べるだけ。

使い方：python3 -I study/tools/rename_refs.py <renamed.tsv> <文書.tex>… [--apply]
例：python3 -I study/tools/rename_refs.py grh-snapshot/snapshots/snap-20261129-1/renamed.tsv study/notes/mainproof.tex

- renamed.tsv は、監視の側が印ごとに作る表（列：old、new、module、evidence）。一つの元の名前に、置き換え先が複数あることがある。
- 文書は名前の最後の成分だけを書いていることが多いので、最後の成分で照らす。
- 付け替え先の決め方：呼び名の表（names.json）にその宣言があれば、表の今の名前。無ければ、確かな行（evidence が fp か doc）の
  置き換え先が一つならそれ。差分のまとまりからの推測（hunk）は、近くで変わった別の宣言を指すことがあるので、自動では使わない
  （2026-12-01、三つの名前が、無関係な宣言に付け替わった）。元の名前が `exists_` で始まり、候補のうち `_spec` で終わるものが
  一つなら、それ（存在定理が、値の定義と性質の補題に分かれた場合）。
  決まらないものは、候補を並べて出す（手で直す）。
- --apply を付けると、決まったものだけ文書を書き換える。主張の書き方が変わる所（「…があって」など）は、機械では直さない。
  定理環境の見出しにある名前は「見出し」と印を付けて出すので、主張の文を読み直す。
"""
import csv
import json
import os
import re
import sys

args = sys.argv[1:]
apply = "--apply" in args
args = [a for a in args if a != "--apply"]
table, docs = args[0], args[1:]
last = lambda n: n.split(".")[-1]  # noqa: E731
cands = {}
for r in list(csv.reader(open(table, encoding="utf-8"), delimiter="\t"))[1:]:
    cands.setdefault(last(r[0]), []).append((last(r[1]), r[3] if len(r) > 3 else ""))
prefer = {}
path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "names.json")
if os.path.exists(path):
    for e in json.load(open(path, encoding="utf-8")).values():
        for old in e.get("editions", {}).values():
            if e["name"]:
                prefer[last(old)] = last(e["name"])
done = todo = 0
for doc in docs:
    L = open(doc, encoding="utf-8").read().split("\n")
    print("==", os.path.basename(doc))
    for i, line in enumerate(L):
        head = bool(re.match(r"\\begin\{(theorem|lemma|proposition|corollary|definition)\}\[", line))
        for m in list(re.finditer(r"\\lean(?:br)?\{([^}]*)\}", line)):
            old = last(m.group(1))
            if old not in cands:
                continue
            # 確かな行（指紋が同じ fp、注釈に置き換え先がある doc）だけで決める。
            # 差分のまとまりからの推測（hunk）は、近くで変わった別の宣言を指すことがあるので、候補として出すだけ。
            sure = sorted({c for c, ev in cands[old] if ev in ("fp", "doc")})
            new = prefer.get(old) or (sure[0] if len(sure) == 1 else None)
            mark = "見出し " if head else ""
            if not new and old.startswith("exists_"):
                # 存在定理が「値の定義」と「性質の補題（_spec）」に分かれたとき：元の定理に当たるのは性質の補題
                specs = [c for c, _ in cands[old] if c.endswith("_spec")]
                if len(specs) == 1:
                    new = specs[0]
                    mark += "（_spec を選んだ）"
            if new:
                done += 1
                print(f"  {i + 1}: {mark}{old} → {new}")
                if apply:
                    line = line.replace("{" + m.group(1) + "}", "{" + new + "}")
            else:
                todo += 1
                print(f"  {i + 1}: {mark}{old} → 決まらない。候補：" + "、".join(f"{c}（{ev}）" for c, ev in cands[old]))
        L[i] = line
    if apply:
        open(doc, "w", encoding="utf-8").write("\n".join(L))
print(f"\n付け替えが決まった {done}、決まらない {todo}" + ("（書き換えた）" if apply else "（調べただけ。--apply で書き換える）"))
