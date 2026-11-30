"""版に付いている説明の文書（README、GUIDE、INDEX、CONTENTS など）の中の、動いたファイルのパスを付け替える。文書を書き換える。

使い方：python3 -I study/tools/fix_edition_paths.py <版のフォルダ> <文書.md>… [--apply]
例：python3 -I study/tools/fix_edition_paths.py grh-refactored grh-refactored/GUIDE.md grh-refactored/INDEX.md --apply
- 文書の中の、バッククォートで囲んだパス（`New/…`、`Lib/…`。`.lean` は付けない書き方）のうち、その版の src/ に無いものを探す。
- 同じファイル名（最後の成分）のファイルが src/ にちょうど一つあれば、そのパスに付け替える（ファイルが別のフォルダへ移った場合）。
- 一つに決まらないもの（同じ名前が複数ある、どこにも無い）は、一覧にして出す（手で直す）。
--apply を付けないと、何が変わるかを出すだけ。CONTENTS の行（行数と題）は sync_edition_contents.py で合わせる。
"""
import os
import re
import sys


def main():
    args = [a for a in sys.argv[1:] if a != "--apply"]
    apply = "--apply" in sys.argv
    ed, docs = args[0], args[1:]
    src = os.path.join(ed, "src")
    by_base = {}
    for d, _, fs in os.walk(src):
        for f in fs:
            if f.endswith(".lean"):
                rel = os.path.relpath(os.path.join(d, f), src)[:-5]
                by_base.setdefault(os.path.basename(rel), []).append(rel)
    for doc in docs:
        s = open(doc, encoding="utf-8").read()
        fixed, bad = {}, {}

        def f(m):
            p = m.group(1)
            if os.path.exists(os.path.join(src, p + ".lean")) or os.path.isdir(os.path.join(src, p)):
                return m.group(0)
            c = by_base.get(os.path.basename(p), [])
            if len(c) == 1:
                fixed[p] = c[0]
                return "`" + c[0] + "`"
            bad[p] = len(c)
            return m.group(0)

        s2 = re.sub(r"`((?:New|Lib)/[A-Za-z0-9_/]+)`", f, s)
        print(f"{os.path.basename(doc)}：付け替える {len(fixed)}、決まらない {len(bad)}")
        for p, n in sorted(bad.items()):
            print(f"  決まらない：{p}（同じ名前のファイル {n} 個）")
        if apply and s2 != s:
            open(doc, "w", encoding="utf-8").write(s2)


if __name__ == "__main__":
    main()
