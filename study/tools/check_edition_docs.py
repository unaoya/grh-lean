"""版に付いている説明の文書（README、GUIDE、INDEX、CONTENTS など）が、その版のソースと合っているかを調べる。読むだけ。

使い方：python3 -I study/tools/check_edition_docs.py <版のフォルダ> <データの版> <文書.md>… [--list N]
例：python3 -I study/tools/check_edition_docs.py grh-refactored grh-snapshot grh-refactored/README.md grh-refactored/GUIDE.md
- 文書の中の、バッククォートで囲んだ語を拾う。
  - パスの形（`New/…`、`Lib/…`、`src/…`）：その版の src/ に、ファイルかフォルダとして在るか。
  - 宣言の名前の形：データの版の宣言の表（study/data/<データの版>/decls.decls.tsv）に在るか。
    文書は `New.` を省き、`D.foo`（= `New.Data.foo`）、`P.foo`（= `CyclotomicTower.Parameters.foo`）と書くので、末尾が合うものを探す。
- CONTENTS の形の行（「- `パス` (行数): 題」）は、行数（コードの行）と題（ファイルの冒頭の `# …`）を、今のソースと比べる。
  コードの行は、空行と、コメント（`--` の行、`/- … -/` の中）を除いた行。
- その版の src/ にあって、文書（CONTENTS の形の行を持つもの）に載っていないファイルも出す。
無いものは、文書ごとに、先頭 N 個（既定 40）を出す。
"""
import argparse
import csv
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def code_lines(path):
    n, depth = 0, 0
    for line in open(path, encoding="utf-8"):
        s = line.strip()
        i, out = 0, ""
        while i < len(s):
            if s.startswith("/-", i):
                depth += 1
                i += 2
            elif s.startswith("-/", i) and depth > 0:
                depth -= 1
                i += 2
            else:
                if depth == 0:
                    out += s[i]
                i += 1
        out = out.split("--")[0].strip()
        if out:
            n += 1
    return n


def title(path):
    t = open(path, encoding="utf-8").read()
    m = re.search(r"/-!\s*\n?#\s*(.+)", t)
    return re.sub(r"\s*-/$", "", m.group(1).strip()) if m else ""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ed_dir")
    ap.add_argument("data_ed")
    ap.add_argument("docs", nargs="+")
    ap.add_argument("--list", type=int, default=40)
    a = ap.parse_args()
    src = os.path.join(ROOT, a.ed_dir, "src")
    csv.field_size_limit(sys.maxsize)
    names = set()
    with open(os.path.join(ROOT, "study", "data", a.data_ed, "decls.decls.tsv"), encoding="utf-8") as f:
        for r in csv.DictReader(f, delimiter="\t"):
            names.add(r["name"])
    last = {}
    for n in names:
        last.setdefault(n.split(".")[-1], []).append(n)
    files = {os.path.relpath(os.path.join(d, x), src)[:-5] for d, _, fs in os.walk(src) for x in fs if x.endswith(".lean")}
    dirs = {os.path.relpath(d, src) for d, _, _ in os.walk(src)}

    def has_decl(tok):
        t = re.sub(r"^(D|P|S|O|X|T|ϑ)\.", "", tok)
        if tok in names or "New." + tok in names or "New." + t in names:
            return True
        cand = last.get(t.split(".")[-1], [])
        return any(c.endswith("." + t) or c == t for c in cand)

    listed = set()
    for doc in a.docs:
        text = open(doc, encoding="utf-8").read()
        toks = re.findall(r"`([^`\n]+)`", text)
        bad_path, bad_decl, n_path, n_decl = [], [], 0, 0
        for tok in dict.fromkeys(toks):
            t = tok.strip()
            if re.match(r"^(src/)?(New|Lib)(/[\w.]+)+$", t) or t in ("New", "Lib"):
                n_path += 1
                p = t.removeprefix("src/").removesuffix(".lean")
                if p not in files and p not in dirs:
                    bad_path.append(t)
            elif re.match(r"^[A-Za-z_][\w.'₀-₉!?]*$", t) and ("_" in t or "." in t) and not t.endswith((".lean", ".md", ".json", ".toml")):
                n_decl += 1
                if not has_decl(t):
                    bad_decl.append(t)
        print(f"== {os.path.basename(doc)}：パス {n_path}（無い {len(bad_path)}）、宣言らしい名前 {n_decl}（無い {len(bad_decl)}）")
        if bad_path:
            print("  無いパス：" + "、".join(bad_path[:a.list]))
        if bad_decl:
            print("  無い名前：" + "、".join(bad_decl[:a.list]))
        rows = re.findall(r"^- `((?:New|Lib)/[^`]+)` \((\d+)\): (.*)$", text, re.M)
        if rows:
            diff_n, diff_t, gone = [], [], []
            for p, n, tt in rows:
                listed.add(p)
                fp = os.path.join(src, p + ".lean")
                if not os.path.exists(fp):
                    gone.append(p)
                    continue
                c = code_lines(fp)
                if c != int(n):
                    diff_n.append((p, int(n), c))
                if title(fp) != tt.strip():
                    diff_t.append(p)
            extra = sorted(f for f in files if f.startswith(("New/", "Lib/")) and f not in listed)
            print(f"  一覧の行 {len(rows)}：無くなったファイル {len(gone)}、行数が違う {len(diff_n)}、題が違う {len(diff_t)}、載っていないファイル {len(extra)}")
            if gone:
                print("   無くなった：" + "、".join(gone[:a.list]))
            if extra:
                print("   載っていない：" + "、".join(extra[:a.list]))
            if diff_n:
                tot_old = sum(x[1] for x in diff_n)
                tot_new = sum(x[2] for x in diff_n)
                print(f"   行数が違うものの合計：文書 {tot_old} → 今 {tot_new}")


if __name__ == "__main__":
    main()
