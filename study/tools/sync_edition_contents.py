"""版に付いている CONTENTS.md（ファイルの一覧。「- `パス` (行数): 題」の行）を、その版のソースに合わせる。文書を書き換える。

使い方：python3 -I study/tools/sync_edition_contents.py <版のフォルダ> <データの版> [--apply]
例：python3 -I study/tools/sync_edition_contents.py grh-refactored grh-snapshot --apply
- 行数（コードの行）と題（ファイルの冒頭の `# …`）を、今のソースの値に直す。
- ソースから無くなったファイルの行を消す。
- 一覧に無いファイルを足す。場所は、同じフォルダの行のうち、そのファイルを import している最初の行の前
  （「フォルダの中では、import する側が後」という一覧の決まりに合わせる）。無ければ、同じフォルダの最後の行の後。
  同じフォルダの行が一つも無ければ足さずに、名前を出す（手で場所を決める）。
  冒頭に題の無いファイルは、題を「(no heading)」とする。
- import の関係は、データの版の study/data/<データの版>/decls.modules.tsv から読む。
- 最後に、大きさのまとめ（Lib・New ごとのファイル数とコードの行数、全体の行数）を出す。README などの数を直すのに使う。
--apply を付けないと、何が変わるかを数えて出すだけ。
"""
import argparse
import csv
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_edition_docs import code_lines, title  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
ROW = re.compile(r"^- `((?:New|Lib)/[^`]+)` \((\d+)\): (.*)$")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ed_dir")
    ap.add_argument("data_ed")
    ap.add_argument("--apply", action="store_true")
    a = ap.parse_args()
    src = os.path.join(ROOT, a.ed_dir, "src")
    doc = os.path.join(ROOT, a.ed_dir, "CONTENTS.md")
    files = sorted(os.path.relpath(os.path.join(d, x), src)[:-5] for d, _, fs in os.walk(src) for x in fs if x.endswith(".lean"))
    imports = {}
    csv.field_size_limit(sys.maxsize)
    with open(os.path.join(ROOT, "study", "data", a.data_ed, "decls.modules.tsv"), encoding="utf-8") as f:
        for r in csv.reader(f, delimiter="\t"):
            if len(r) >= 2:
                imports[r[0].replace(".", "/")] = {x.replace(".", "/") for x in r[1].split()}
    lines = open(doc, encoding="utf-8").read().split("\n")
    out, n_count, n_title, n_gone, listed = [], 0, 0, 0, set()
    for l in lines:
        m = ROW.match(l)
        if not m:
            out.append(l)
            continue
        p, n, tt = m.group(1), int(m.group(2)), m.group(3)
        fp = os.path.join(src, p + ".lean")
        if not os.path.exists(fp):
            n_gone += 1
            continue
        listed.add(p)
        c, t = code_lines(fp), title(fp) or tt
        n_count += c != n
        n_title += t != tt
        out.append(f"- `{p}` ({c}): {t}")
    added, unplaced = [], []
    for p in files:
        if p in listed or not p.startswith(("New/", "Lib/")):
            continue
        folder = os.path.dirname(p)
        idx = [i for i, l in enumerate(out) if (m := ROW.match(l)) and os.path.dirname(m.group(1)) == folder]
        if not idx:
            unplaced.append(p)
            continue
        pos = idx[-1] + 1
        for i in idx:
            q = ROW.match(out[i]).group(1)
            if p in imports.get(q, set()):
                pos = i
                break
        fp = os.path.join(src, p + ".lean")
        out.insert(pos, f"- `{p}` ({code_lines(fp)}): {title(fp) or '(no heading)'}")
        added.append(p)
    print(f"行数を直す {n_count}、題を直す {n_title}、消す {n_gone}、足す {len(added)}、場所が決まらない {len(unplaced)}")
    if unplaced:
        print("  場所が決まらない：" + "、".join(unplaced))
    if a.apply:
        open(doc, "w", encoding="utf-8").write("\n".join(out))
        print("書き換えた：" + os.path.relpath(doc, ROOT))
    # 大きさ
    tot = {}
    for p in files:
        fp = os.path.join(src, p + ".lean")
        top = p.split("/")[0] if "/" in p else "(top)"
        t = tot.setdefault(top, [0, 0, 0, 0])
        raw = open(fp, encoding="utf-8").read().split("\n")
        t[0] += 1
        t[1] += code_lines(fp)
        t[2] += sum(1 for x in raw if x.strip())
        t[3] += len(raw) - (1 if raw and raw[-1] == "" else 0)
    print("大きさ（ファイル数、コードの行、空でない行、全部の行）：")
    for k, v in sorted(tot.items()):
        print(f"  {k}: {v[0]}、{v[1]}、{v[2]}、{v[3]}")
    s = [sum(v[i] for v in tot.values()) for i in range(4)]
    print(f"  合計: {s[0]}、{s[1]}、{s[2]}、{s[3]}")


if __name__ == "__main__":
    main()
