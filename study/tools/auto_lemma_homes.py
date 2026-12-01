#!/usr/bin/env python3
"""定義から Lean が自動で作る補題（eq_1・eq_2…、eq_def、eq_unfold、congr_simp）のうち、
元の定義とは別のモジュールで作られているものを、一覧にする。

  auto_lemma_homes.py <表のフォルダ> [--src <src のフォルダ>] [--out 出力.tsv]

- 表のフォルダは、lean_tables.sh の出力（decls.decls.tsv、decls.deps.tsv）。
- Lean は、こういう補題を、最初に必要になったモジュールで作る（`simp [f]`・`rw [f]`・`unfold f`、名指しの
  `f.eq_def` など）。そのため、依存の表では、元の定義のフォルダの外の宣言として数えられる。
- 出力（一行一補題）：parent、parent_module、lemma、lemma_module、kind（eq_N／eq_def／eq_unfold／congr_simp）、
  cross（同じ一段め／別の一段め／Lib と New）、user_modules（その補題を使う宣言のあるモジュールの数）、
  users_outside（そのうち、補題が作られたモジュール以外）、first_use（--src を付けた時：作られたモジュールの
  ファイルで、元の定義の名前が simp・rw・unfold・名指しで最初に出る行。見当）。
- 画面には、種類ごと・またぎ方ごとの集計を出す。
読むのは表とソースだけ（ビルドは要らない）。
"""
import argparse, collections, csv, os, re, sys

AUTO = re.compile(r"^(eq_\d+|eq_def|eq_unfold|congr_simp)$")


def rd(p):
    return list(csv.DictReader(open(p), delimiter="\t", quoting=csv.QUOTE_NONE))


def top(m, n):
    return ".".join(m.split(".")[:n])


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("tables"); ap.add_argument("--src", default=""); ap.add_argument("--out", default="")
    a = ap.parse_args()
    D = rd(os.path.join(a.tables, "decls.decls.tsv"))
    mod = {r["name"]: r["module"] for r in D}
    rows = []
    for r in D:
        if "." not in r["name"]:
            continue
        p, s = r["name"].rsplit(".", 1)
        if AUTO.match(s) and p in mod and mod[p] != r["module"]:
            rows.append((p, mod[p], r["name"], r["module"], "eq_N" if re.match(r"eq_\d+$", s) else s))
    want = {x[2] for x in rows}
    users = collections.defaultdict(set)
    for r in rd(os.path.join(a.tables, "decls.deps.tsv")):
        m = mod.get(r["name"], "")
        for d in set((r.get("type_deps") or "").split() + (r.get("value_deps") or "").split()):
            if d in want and m:
                users[d].add(m)
    cache = {}

    def first_use(lm, parent):
        if not a.src:
            return ""
        f = os.path.join(a.src, lm.replace(".", "/") + ".lean")
        if f not in cache:
            cache[f] = open(f).read().split("\n") if os.path.exists(f) else []
        short = re.escape(parent.split(".")[-1])
        pat = re.compile(r"(\b(simp|simpa|rw|rwa|simp_rw|unfold|delta|dsimp)\b[^\n]*\b%s\b)|(\b%s\.(eq_\d+|eq_def|eq_unfold)\b)" % (short, short))
        for i, l in enumerate(cache[f]):
            if pat.search(l):
                return f"{i + 1}: {l.strip()[:90]}"
        return ""

    out = []
    for p, pm, l, lm, k in sorted(rows, key=lambda x: (x[1], x[0], x[2])):
        cross = ("Lib と New" if top(pm, 1) != top(lm, 1) else "別の一段め" if top(pm, 2) != top(lm, 2) else
                 "別の二段め" if top(pm, 3) != top(lm, 3) else "同じ二段め")
        u = users.get(l, set())
        out.append([p, pm, l, lm, k, cross, str(len(u)), str(len(u - {lm})), first_use(lm, p)])
    if a.out:
        with open(a.out, "w") as fh:
            fh.write("parent\tparent_module\tlemma\tlemma_module\tkind\tcross\tuser_modules\tusers_outside\tfirst_use\n")
            for x in out:
                fh.write("\t".join(x) + "\n")
    print(f"定義とは別のモジュールで作られた自動の補題: {len(out)}（元の定義 {len({x[0] for x in out})} 個）")
    for title, i in (("種類", 4), ("またぎ方", 5)):
        print(f"  {title}: " + "、".join(f"{k} {v}" for k, v in collections.Counter(x[i] for x in out).most_common()))
    ext = [x for x in out if int(x[7]) > 0]
    print(f"  作られたモジュールの外からも使われているもの: {len(ext)}（うち、Lib と New・別の一段めにまたがるもの "
          f"{sum(1 for x in ext if x[5] in ('Lib と New', '別の一段め'))}）")
    kc = collections.Counter((x[4], x[5]) for x in out)
    for k in ("eq_N", "eq_def", "eq_unfold", "congr_simp"):
        print(f"  {k}: " + "、".join(f"{c} {kc[(k, c)]}" for c in ("Lib と New", "別の一段め", "別の二段め", "同じ二段め")))


if __name__ == "__main__":
    main()
