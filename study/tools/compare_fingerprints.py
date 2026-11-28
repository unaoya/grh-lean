"""二つの版の、同じ名前の宣言の主張（型）を比べる。読むだけ。

使い方：python3 -I study/tools/compare_fingerprints.py
材料：study/data/editions/fingerprints-grh.tsv と fingerprints-grh-compact.tsv（type_fingerprints.lean の出力）
出力：study/data/editions/fingerprints-compare.md（集計）と fingerprints-compare.tsv（宣言ごと）

名前は先頭の `New.` を外して突き合わせる。指紋が同じ ＝ 定数名の `New.` と宇宙変数の名前を除いて、
型の式が同じ。違うものには、整形した型（`New.` を外したもの）が文字列として同じかどうかも付ける
（式は違うが整形が同じ：暗黙の引数・インスタンス・展開の違いなど）。
"""
import collections
import csv
import re
import os
import sys

D = "study/data/editions"
csv.field_size_limit(10 ** 9)


INST = re.compile(r"\[inst(_\d+)? : [^\[\]]*\]\s*")
QUAL = re.compile(r"(?<![\w.'])(?:[A-Za-z_][\w']*\.)+(?=[^\W\d])")


def loose(t):
    """名前空間とインスタンス引数を無視した整形：`New.` と名前空間の修飾を外し、インスタンス引数の束縛を消す。"""
    t = t.replace("New.", "")
    t = INST.sub("", t)
    t = QUAL.sub("", t)
    t = re.sub(r"\bu_\d+\b", "u", t)
    t = " ".join(t.split())
    return t.replace(" ,", ",")


def read(ed):
    with open(os.path.join(D, f"fingerprints-{ed}.tsv"), encoding="utf-8") as f:
        return {r["name"].removeprefix("New."): r for r in csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE)}


def main():
    a, b = read("grh"), read("grh-compact")
    names = sorted(set(a) & set(b))
    rows = []
    for n in names:
        ra, rb = a[n], b[n]
        if ra["kind"] == "missing" or rb["kind"] == "missing":
            status = "見つからない"
        elif ra["fingerprint"] == rb["fingerprint"]:
            status = "同じ"
        elif ra["type"].replace("New.", "") == rb["type"].replace("New.", ""):
            status = "整形は同じ"
        elif loose(ra["type"]) == loose(rb["type"]):
            status = "修飾とインスタンスを除けば同じ"
        else:
            status = "違う"
        top = lambda m: ".".join(m.split(".")[:2])
        rows.append(dict(name=n, folder=top(ra["module"]), module_grh=ra["module"], module_compact=rb["module"],
                         kind_grh=ra["kind"], kind_compact=rb["kind"], status=status,
                         type_grh=ra["type"], type_compact=rb["type"]))
    with open(os.path.join(D, "fingerprints-compare.tsv"), "w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]), delimiter="\t", quoting=csv.QUOTE_NONE, escapechar="\\")
        w.writeheader()
        w.writerows(rows)
    L = []
    p = L.append
    p("# 二つの版の、同じ名前の宣言の主張の比べ\n")
    p("生成：`study/tools/type_fingerprints.lean`（両版で実行）と `study/tools/compare_fingerprints.py`。機械の集計。\n")
    p("名前は先頭の `New.` を外して突き合わせた（自動生成の宣言は親に寄せた後の名前）。"
      "**同じ**：定数名の `New.` と宇宙変数の名前を除いて、型の式が同じ（ハッシュで比べた）。"
      "**整形は同じ**：式は違うが、整形した文字列（`New.` を外す）は同じ。"
      "**修飾とインスタンスを除けば同じ**：整形から名前空間の修飾とインスタンス引数の束縛（`[inst : …]`）を消し、宇宙変数の名前をそろえると同じ"
      "（`DecidableEq` を引数に取るかどうかなど。粗い文字列の比較）。**違う**：それでも違う。\n")
    c = collections.Counter(r["status"] for r in rows)
    p(f"同じ名前の宣言 {len(rows)}：" + "、".join(f"{k} {v}" for k, v in c.most_common()) + "\n")
    p("## フォルダ（grh の 2 段目）ごと\n")
    p("| フォルダ | 同じ名前 | 同じ | 整形は同じ | 修飾とインスタンスを除けば同じ | 違う | 違うの割合 |")
    p("|---|---:|---:|---:|---:|---:|---:|")
    by = collections.defaultdict(collections.Counter)
    for r in rows:
        by[r["folder"]][r["status"]] += 1
    for f in sorted(by, key=lambda f: (not f.startswith("Lib"), f)):
        x = by[f]
        tot = sum(x.values())
        p(f"| {f} | {tot} | {x['同じ']} | {x['整形は同じ']} | {x['修飾とインスタンスを除けば同じ']} | {x['違う']} | {x['違う'] / tot:.0%} |")
    p("")
    p("## 種類ごと（grh の種類）\n")
    p("| 種類 | 同じ名前 | 同じ | 整形は同じ | 修飾とインスタンスを除けば同じ | 違う |")
    p("|---|---:|---:|---:|---:|---:|")
    byk = collections.defaultdict(collections.Counter)
    for r in rows:
        byk[r["kind_grh"]][r["status"]] += 1
    for k, x in sorted(byk.items(), key=lambda kv: -sum(kv[1].values())):
        p(f"| {k} | {sum(x.values())} | {x['同じ']} | {x['整形は同じ']} | {x['修飾とインスタンスを除けば同じ']} | {x['違う']} |")
    p("")
    p("## 違うものの例（Lib の定理、型の短い順に 15）\n")
    ex = sorted((r for r in rows if r["status"] == "違う" and r["folder"].startswith("Lib") and r["kind_grh"] == "thm"),
                key=lambda r: len(r["type_grh"]) + len(r["type_compact"]))[:15]
    for r in ex:
        p(f"- `{r['name']}`（{r['folder']}）")
        p(f"  - grh：`{r['type_grh'][:300]}`")
        p(f"  - compact：`{r['type_compact'][:300]}`")
    p("")
    with open(os.path.join(D, "fingerprints-compare.md"), "w", encoding="utf-8") as f:
        f.write("\n".join(L) + "\n")
    print("\n".join(L[:30]))


if __name__ == "__main__":
    main()
