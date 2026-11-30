"""整理の候補の一覧（index-*.tsv）を一つにまとめ、主題ごとの集計と、主題ごとの一覧を作る。

使い方：python3 -I study/tools/survey_index.py [--dir study/notes/refactor-survey]
- <dir>/index-*.tsv（列：report、id、topic、types、place、decls、summary、certainty）を読み、
  <dir>/index.tsv（全部を一つに。主題、報告、番号の順）と、<dir>/GROUPED.md（集計と、主題ごとの一覧）を書く。
- 主題と型の名前は、<dir>/GROUPING.md の表から読む。
- 列の数が合わない行、決まりに無い主題や型の記号は、数えて出す。
- --edition <版> を付けると、候補の宣言（列 decls の名前）を、その版の宣言の表（study/data/<版>/decls.decls.tsv）で引き直し、
  index.tsv に二つの列を足す：now（今の場所。最初に一つに決まった宣言の「ファイル:行」。ファイルが元の place と違えば、
  宣言が移っている）と gone（その版に無い名前。名前が変わったか、消された）。候補を書いた後に版が進んだときに使う。
  名前は最後の成分で照らす。同じ名前が複数あるときは、元の place のファイル名と合うものを選び、それでも決まらなければ引かない。
"""
import argparse
import collections
import csv
import glob
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
COLS = ["report", "id", "topic", "types", "place", "decls", "summary", "certainty"]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--dir", default="study/notes/refactor-survey")
    ap.add_argument("--edition")
    a = ap.parse_args()
    d = os.path.join(ROOT, a.dir)
    names = {}
    for m in re.finditer(r"^\| (T\d\d|F\d) \| ([^|]+) \|", open(os.path.join(d, "GROUPING.md"), encoding="utf-8").read(), re.M):
        names[m.group(1)] = m.group(2).strip()
    rows, bad = [], 0
    for fn in sorted(glob.glob(os.path.join(d, "index-*.tsv"))):
        for i, line in enumerate(open(fn, encoding="utf-8").read().split("\n")):
            if i == 0 or not line.strip():
                continue
            c = line.split("\t")
            if len(c) != 8:
                bad += 1
                continue
            rows.append(dict(zip(COLS, [x.strip() for x in c])))
    cols = list(COLS)
    stat = ""
    if a.edition:
        csv.field_size_limit(10 ** 9)
        by_last = collections.defaultdict(list)
        with open(os.path.join(ROOT, "study", "data", a.edition, "decls.decls.tsv"), encoding="utf-8") as f:
            for r in csv.DictReader(f, delimiter="\t"):
                if r["internal"] != "1" and r["module"].split(".")[0] in ("New", "Lib"):
                    by_last[r["name"].split(".")[-1]].append((r["name"], r["module"].replace(".", "/") + ".lean", r["line"]))
        cols += ["now", "gone"]
        n_gone = n_moved = n_all_gone = 0
        for r in rows:
            base = os.path.basename(r["place"].split(":")[0].split(",")[0].strip())
            now, gone, found = "", [], 0
            for nm in [x.strip().strip("`") for x in re.split(r"[,、]", r["decls"]) if x.strip()]:
                if not re.fullmatch(r"[\w.'₀-₉!?]+", nm):
                    continue
                nm0 = nm
                nm = re.sub(r"^D\.", "Data.", re.sub(r"^P\.", "Parameters.", nm))  # 報告は D.foo、P.foo と書く
                cand = [c for c in by_last.get(nm.split(".")[-1], []) if c[0] == nm or c[0].endswith("." + nm)]
                nm = nm0
                if not cand:
                    gone.append(nm)
                    continue
                found += 1
                if len(cand) > 1:
                    cand = [c for c in cand if base and os.path.basename(c[1]) == base] or cand
                if len(cand) == 1 and not now:
                    now = f"{cand[0][1]}:{cand[0][2]}"
            r["now"], r["gone"] = now, ", ".join(gone)
            n_gone += bool(gone)
            n_all_gone += bool(gone) and not found
            n_moved += bool(now and base and os.path.basename(now.split(":")[0]) != base)
        stat = (f"版 {a.edition} で引き直した：無い名前を含む行 {n_gone}（うち、挙げた名前が全部無い行 {n_all_gone}）、"
                f"宣言が別のファイルにある行 {n_moved}")
    odd = [r for r in rows if r["topic"] not in names]
    rows.sort(key=lambda r: (r["topic"], r["report"], r["id"]))
    with open(os.path.join(d, "index.tsv"), "w", encoding="utf-8", newline="") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n", quoting=csv.QUOTE_NONE, escapechar="\\")
        w.writerow(cols)
        for r in rows:
            w.writerow([r[c] for c in cols])
    T = sorted({r["topic"] for r in rows})
    F = [f"F{i}" for i in range(1, 10)]
    cnt = collections.Counter()
    for r in rows:
        for t in {x.strip() for x in r["types"].split(",") if x.strip()}:
            cnt[(r["topic"], t)] += 1
    per_t = collections.Counter(r["topic"] for r in rows)
    cert = collections.Counter((r["topic"], r["certainty"][:1]) for r in rows)
    out = ["# 整理の候補：主題ごとのまとめ", "",
           "`index-*.tsv`（サブエージェントが、調査の報告から候補を一行ずつ抜き出して分類したもの）を、`study/tools/survey_index.py` でまとめた。"
           "分類の決まりは `GROUPING.md`。全部の行は `index.tsv`。", "",
           f"行の数は {len(rows)}。一つの候補が別々の話を含むときは行を分けてあるので、報告の候補の数（約 800）より多い。"
           "一巡目と二巡目の報告で、同じ所を指している行もある（重なりは除いていない）。", "",
           "**確かさ**：この表は、報告を機械的に並べ直したものである。報告そのものが、メインのチャットの確かめ直しを受けていない。"
           "「確」は、報告の担当が「コードを読んで確かめた」と書いたもの、「推」は推測と書いたもの。", "",
           *([stat + "。`index.tsv` の列 now（今の場所）と gone（その版に無い名前）を見ること。下の一覧の場所と名前は、候補を書いた時点のもの。", ""] if stat else []),
           "## 主題 × 型の件数", "",
           "一つの行に型が複数付くことがあるので、横の合計は行の数より多い。", "",
           "| 主題 | 行 | " + " | ".join(F) + " | 確 | 推・混・不明 |", "|---|---:|" + "---:|" * (len(F) + 2)]
    for t in T:
        sure = cert[(t, "確")]
        out.append(f"| {t} {names.get(t, '?')} | {per_t[t]} | " + " | ".join(str(cnt[(t, f)] or "") for f in F) + f" | {sure} | {per_t[t] - sure} |")
    out.append(f"| 合計 | {len(rows)} | " + " | ".join(str(sum(cnt[(t, f)] for t in T)) for f in F) + f" | {sum(cert[(t, '確')] for t in T)} | {len(rows) - sum(cert[(t, '確')] for t in T)} |")
    out += ["", "型：" + "、".join(f"{f} {names.get(f, '')}" for f in F), ""]
    out += ["## 主題ごとの一覧", ""]
    for t in T:
        rs = [r for r in rows if r["topic"] == t]
        out += [f"### {t}　{names.get(t, '?')}（{len(rs)} 行）", ""]
        byrep = collections.Counter(r["report"] for r in rs)
        out += ["報告ごと：" + "、".join(f"`{k}` {v}" for k, v in byrep.most_common()), ""]
        out += ["| 報告 | 番号 | 型 | 何が起きているか | 宣言 | 確かさ |", "|---|---|---|---|---|---|"]
        for r in rs:
            cell = lambda x: x.replace("|", "∣")  # noqa: E731
            out.append(f"| {r['report']} | {cell(r['id'])} | {r['types']} | {cell(r['summary'])} | {cell(r['decls'])[:80]} | {r['certainty']} |")
        out.append("")
    open(os.path.join(d, "GROUPED.md"), "w", encoding="utf-8").write("\n".join(out) + "\n")
    print(f"行 {len(rows)}、列が合わない行 {bad}、決まりに無い主題 {len(odd)}")
    if stat:
        print(stat)
    for t in T:
        print(f"  {t} {names.get(t, '?')}: {per_t[t]}")
    print("  型：" + "、".join(f"{f} {sum(cnt[(t, f)] for t in T)}" for f in F))


if __name__ == "__main__":
    main()
