"""文書と道具の設定が名前で引いている宣言を、完全な名前の一覧にする。読むだけ（一覧のファイルを書く）。

使い方：python3 -I study/tools/cited_decls.py <版> <出力.txt> <文書や設定のファイル>…
例：python3 -I study/tools/cited_decls.py grh-snapshot study/data/cited-decls.txt study/notes/*.tex study/tools/*.json

- TeX は \\lean{…}（と \\leanbr{…}）の名前、JSON は文字列のうち宣言の名前の形をしたものを拾う。
- 文書は名前の最後の成分だけを書いていることが多いので、版の宣言（New と Lib のモジュールのもの。自動生成と private は除く）の
  うち、名前の末尾が合うものを全部挙げる。候補が --max（既定 6）個を超える名前は、何を指すか決まらないので一覧に入れず、
  <出力>.ambiguous.txt に書く。版に無い名前は <出力>.missing.txt に書く。
- 出力は、完全な名前を一行に一つ（並べ替え済み）。監視が、印ごとの差分メモで、この一覧の宣言の変化（名前の変更・削除・主張の変更）を別に出すのに使う。
"""
import argparse
import csv
import json
import os
import re
import sys

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
NAME = re.compile(r"^[A-Za-z_][\w.'₀-₉!?]*$")


def strings(x):
    if isinstance(x, str):
        yield x
    elif isinstance(x, dict):
        for k, v in x.items():
            yield k
            yield from strings(v)
    elif isinstance(x, list):
        for v in x:
            yield from strings(v)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ed")
    ap.add_argument("out")
    ap.add_argument("files", nargs="+")
    ap.add_argument("--max", type=int, default=6)
    a = ap.parse_args()
    csv.field_size_limit(sys.maxsize)
    full = set()
    with open(os.path.join(ROOT_DIR, "study", "data", a.ed, "decls.decls.tsv"), encoding="utf-8") as f:
        for r in csv.DictReader(f, delimiter="\t"):
            if r["internal"] == "1" or r["private"] == "1":
                continue
            if r["module"].split(".")[0] in ("New", "Lib"):
                full.add(r["name"])
    by_last = {}
    for n in full:
        by_last.setdefault(n.split(".")[-1], []).append(n)
    cited = {}
    for fn in a.files:
        t = open(fn, encoding="utf-8").read()
        if fn.endswith(".json"):
            names = {s for s in strings(json.loads(t)) if NAME.match(s) and ("_" in s or "." in s or s[:1].isupper())}
        else:
            names = {n for n in re.findall(r"\\lean(?:br)?\{([^}]*)\}", t) if NAME.match(n)}
        for n in names:
            cited.setdefault(n, set()).add(os.path.basename(fn))
    keep, amb, miss = set(), [], []
    for n, src in sorted(cited.items()):
        if n in full:
            keep.add(n)
            continue
        if "New." + n in full:
            keep.add("New." + n)
            continue
        cand = [c for c in by_last.get(n.split(".")[-1], []) if c.endswith("." + n) or c == n]
        if not cand:
            miss.append((n, src))
        elif len(cand) > a.max:
            amb.append((n, src, cand))
        else:
            keep |= set(cand)
    open(a.out, "w", encoding="utf-8").write("\n".join(sorted(keep)) + "\n")
    base = a.out.removesuffix(".txt")
    open(base + ".ambiguous.txt", "w", encoding="utf-8").write(
        "".join(f"{n}\t{'、'.join(sorted(s))}\t{len(c)} 個の候補\n" for n, s, c in amb))
    open(base + ".missing.txt", "w", encoding="utf-8").write(
        "".join(f"{n}\t{'、'.join(sorted(s))}\n" for n, s in miss))
    print(f"引いている名前 {len(cited)}：一覧に入れた宣言 {len(keep)}、候補が多くて入れない名前 {len(amb)}、版に無い名前 {len(miss)}")


if __name__ == "__main__":
    main()
