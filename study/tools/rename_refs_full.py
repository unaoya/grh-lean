"""文書（TeX）の \\lean{…} の名前を、完全な名前の対応表（旧 → 新）で付け替える。名前空間の付け替えの後に使う。

使い方：python3 -I study/tools/rename_refs_full.py <対応表.tsv> <宣言の表 decls.decls.tsv> <文書.tex>… [--apply]
例：python3 -I study/tools/rename_refs_full.py study/private/par/for-main/layout/RENAMES_NEW_20261207.tsv \
      grh-export/snapshots/snap-20261207-3/tables/decls.decls.tsv study/notes/mainInequality.tex

- 対応表は、一行目が見出し、列は 旧の完全な名前、新の完全な名前（三列め以降は読まない）。
- `rename_refs.py` は名前の最後の成分で照らすので、名前空間だけが変わる付け替え（`New.Data.x` → `AdmissibleData.x`）は直せない。
  この道具は、文書に書いてある名前を、旧の完全な名前の「後ろの成分の並び」として照らす（文書は `Data.x` のように、前を省いて書くことがある）。
- 付け替える条件：文書の名前が、いまの宣言の表に（後ろの並びとして）在る名前でない／旧の名前のうち、後ろの並びが合うものの新しい名前が、一通り／
  その新しい名前が、いまの宣言の表に在る。
- 書き直す形：文書が名前空間つきで書いていた時は、新しい完全な名前。最後の成分だけで書いていた時は、新しい名前の最後の成分。
- 既定は調べるだけ。--apply で書き換える。決まらないものは、候補を並べて出す。
"""
import csv
import re
import sys

csv.field_size_limit(10**9)
args = [a for a in sys.argv[1:] if a != "--apply"]
apply = "--apply" in sys.argv
table, decls, docs = args[0], args[1], args[2:]

now = set()
for r in csv.DictReader(open(decls, encoding="utf-8"), delimiter="\t"):
    now.add(r["name"])


def suffixes(name):
    p = name.split(".")
    return [".".join(p[i:]) for i in range(len(p))]


now_suffix = set()
for n in now:
    now_suffix.update(suffixes(n))

by_suffix = {}
for r in list(csv.reader(open(table, encoding="utf-8"), delimiter="\t"))[1:]:
    if len(r) < 2 or r[0] == r[1]:
        continue
    for s in suffixes(r[0]):
        by_suffix.setdefault(s, set()).add(r[1])

pat = re.compile(r"\\lean\{([^}]*)\}")
for doc in docs:
    text = open(doc, encoding="utf-8").read()
    done, todo, seen = 0, [], {}

    def sub(m):
        global done
        name = m.group(1).replace("\\_", "_")
        if name in seen:
            new = seen[name]
        else:
            new = None
            if name not in now_suffix:
                targets = {t for t in by_suffix.get(name, ()) if t in now}
                if len(targets) == 1:
                    full = next(iter(targets))
                    new = full if "." in name else full.split(".")[-1]
                elif len(targets) > 1:
                    todo.append((name, sorted(targets)))
            seen[name] = new
        if new is None or new == name:
            return m.group(0)
        done += 1
        return "\\lean{" + (new.replace("_", "\\_") if "\\_" in m.group(1) else new) + "}"

    out = pat.sub(sub, text)
    print("==", doc)
    print("  付け替え：", done, "か所（", len({k for k, v in seen.items() if v and v != k}), "通りの名前）")
    for name, targets in sorted(set((n, tuple(t)) for n, t in todo)):
        print("  決まらない：", name, "→", list(targets)[:4])
    if apply and out != text:
        open(doc, "w", encoding="utf-8").write(out)
        print("  書き換えた")
