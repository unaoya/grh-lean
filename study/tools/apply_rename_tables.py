#!/usr/bin/env python3
"""名前の対応表（宣言の完全な名前、モジュール名）を、道具や設定のファイルに当てる。

  apply_rename_tables.py --decls <renames.tsv> [--modules <MODULE_RENAMES_*.tsv> …] --files <ファイル> … [--apply]

- --decls：列 old、new（宣言の完全な名前。印の snapshots/<印>/renames.tsv）。
- --modules：列 old、new（モジュール名。ドット区切り）。パスの形（`New/PoincareMap/X`）と、フォルダの接頭辞
  （ファイルを丸ごと動かした時の、共通の親。`New.PoincareMap` → `KeyTheorems.PoincareMap`）にも当てる。
- 置き換えは、語の境目で、長い名前から先に。既定は、数えるだけ。--apply で書き換える。
- --skip-lines <正規表現>：当たる行は、書き換えない（例：names.json の、ほかの版での名前の行 `"grh":`）。
- フォルダの接頭辞は、「古い接頭辞の下の全モジュールが、同じ新しい接頭辞に移る」ものだけ、使う。
  --src <src のフォルダ> を渡すと、古いフォルダが移った後の版にもう無いことを確かめる（一部だけ移ったフォルダは、置き換えない）。
"""
import argparse, csv, os, re, collections


def read(path):
    rows = list(csv.reader(open(path, encoding="utf-8"), delimiter="\t"))
    return [(r[0], r[1]) for r in rows[1:] if len(r) >= 2 and r[0] != r[1]]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--decls"); ap.add_argument("--modules", nargs="*", default=[])
    ap.add_argument("--src"); ap.add_argument("--skip-lines"); ap.add_argument("--files", nargs="+", required=True); ap.add_argument("--apply", action="store_true")
    a = ap.parse_args()
    pairs = {}
    if a.decls:
        pairs.update(read(a.decls))
    mods = {}
    for m in a.modules:
        mods.update(read(m))
    pre = collections.defaultdict(set)
    for o, n in mods.items():
        op, np_ = o.split("."), n.split(".")
        k = 1
        while k <= min(len(op), len(np_)) and op[-k] == np_[-k]:
            k += 1
        k -= 1
        for j in range(k, 0, -1):                     # 共通の尻尾を落とした、親どうし
            pre[".".join(op[:len(op) - j])].add(".".join(np_[:len(np_) - j]))
    folder = {o: next(iter(ns)) for o, ns in pre.items() if len(ns) == 1 and o}
    if a.src:
        folder = {o: n for o, n in folder.items() if not os.path.exists(os.path.join(a.src, *o.split(".")))}
    else:
        folder = {}
    table = dict(pairs); table.update(mods)
    for o, n in folder.items():
        table.setdefault(o, n)
    slash = {o.replace(".", "/"): n.replace(".", "/") for o, n in list(mods.items()) + list(folder.items())}
    names = sorted(table, key=len, reverse=True)
    rx = re.compile(r"(?<![A-Za-z0-9_.])(" + "|".join(re.escape(x) for x in names) + r")(?![A-Za-z0-9_'₀-₉])") if names else None
    paths = sorted(slash, key=len, reverse=True)
    rp = re.compile(r"(?<![A-Za-z0-9_/])(" + "|".join(re.escape(x) for x in paths) + r")(?![A-Za-z0-9_])") if paths else None
    total = 0
    for f in a.files:
        skip = re.compile(a.skip_lines) if a.skip_lines else None
        out = []; n = 0
        for line in open(f, encoding="utf-8").read().split("\n"):
            if not (skip and skip.search(line)):
                if rx:
                    line, k = rx.subn(lambda m: table[m.group(1)], line); n += k
                if rp:
                    line, k = rp.subn(lambda m: slash[m.group(1)], line); n += k
            out.append(line)
        s = "\n".join(out)
        if n:
            print(f"{f}\t{n}")
            total += n
            if a.apply:
                open(f, "w", encoding="utf-8").write(s)
    print(f"合計 {total}（{'書き換えた' if a.apply else '数えただけ'}）")


if __name__ == "__main__":
    main()
