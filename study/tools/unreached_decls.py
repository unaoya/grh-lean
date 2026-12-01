#!/usr/bin/env python3
"""主定理から、型と値の参照をたどって届かない宣言の一覧を作る。読むだけ。

使い方（リポジトリの直下で）：
  PYTHONHASHSEED=0 python3 -P -s study/tools/unreached_decls.py <版> [--roots 名前,名前,…] [--out ファイル]
例：
  PYTHONHASHSEED=0 python3 -P -s study/tools/unreached_decls.py grh-snapshot
材料：study/data/<版>/decls.decls.tsv、decls.deps.tsv。既定の根は、Main の五つの主定理。
出すもの（既定は study/data/<版>/unreached-decls.tsv）：届かない宣言ごとに、名前、モジュール、種類、
自動生成か（Lean が作る補題・補助の定義。名前の形と internal の印で判定）、親（自動生成のとき、元の宣言）が
届くか、行数（ソースの宣言の行数。自動生成は 0）、docstring の有無。
注意：参照は、宣言の型と値に現れるものだけ。`@[simp]` の補題が simp で使われた場合は証明の項に現れるので
届く。属性や記法としてだけ使われる宣言、instance の解決で選ばれなかった instance は、届かないと出る。
"""
import argparse, collections, csv, os, re

csv.field_size_limit(10**9)
ROOTS = ["riemannHypothesis", "riemannZeta_eq_zero_re", "LFunction_ne_zero_of_half_lt_re",
         "LFunction_eq_zero_re", "LFunction_eq_zero_re_of_isPrimitive"]
AUTO = re.compile(r"(\.(eq_\d+|eq_def|congr_simp|sizeOf_spec|injEq|inj|noConfusion|noConfusionType|rec|recOn|casesOn|"
                  r"ctorIdx|ctorElim|ctorElimType|brecOn|below|binductionOn|ind|mk\.\w+|toCtorIdx|ofNat|"
                  r"match_\d+(\.\w+)*|proof_\d+|_proof_\d+|_simp_\d+(_\d+)?|_sunfold|_unsafe_rec|_unary|_mutual|_cstage\d|"
                  r"elim|induct|induct_unfolding|fun_cases|fun_cases_unfolding|eq_unfold|unfold|"
                  r"toCtorIdx|ext_iff|ext|mk_inj|sizeOf_spec|const|constType))$|^_private\.|\._")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("edition"); ap.add_argument("--roots"); ap.add_argument("--out")
    a = ap.parse_args()
    data = os.path.join("study", "data", a.edition)
    out = a.out or os.path.join(data, "unreached-decls.tsv")
    decl = {r["name"]: r for r in csv.DictReader(open(os.path.join(data, "decls.decls.tsv")), delimiter="\t")}
    succ = {}
    for r in csv.DictReader(open(os.path.join(data, "decls.deps.tsv")), delimiter="\t"):
        succ[r["name"]] = [d for d in (r["type_deps"] + " " + r["value_deps"]).replace(",", " ").split() if d in decl]
    roots = a.roots.split(",") if a.roots else ROOTS
    miss = [x for x in roots if x not in decl]
    assert not miss, f"根が宣言の表に無い：{miss}"
    seen, stack = set(roots), list(roots)
    while stack:
        for y in succ.get(stack.pop(), ()):
            if y not in seen:
                seen.add(y); stack.append(y)

    def parent(n):
        p = n
        if p.startswith("_private."):
            p = re.sub(r"^_private\..*?\.0\.", "", p)
        while True:
            q = re.sub(r"\.[^.]*$", "", p)
            if p in decl and p != n and not AUTO.search(p):
                return p
            if q == p:
                return ""
            p = q
    rows = []
    for n, r in decl.items():
        if n in seen or not (r["module"].startswith("New") or r["module"].startswith("Lib")):
            continue
        auto = r["internal"] == "1" or bool(AUTO.search(n)) and not (n.startswith("_private.") and not AUTO.search(re.sub(r"^_private\..*?\.0\.", "", n)))
        par = parent(n) if auto else ""
        lines = 0 if auto else max(0, int(r["end_line"] or 0) - int(r["line"] or 0) + 1)
        rows.append([n, r["module"], r["kind"], "自動" if auto else "", ("届く" if par in seen else "届かない") if par else "",
                     lines, "有" if int(r["doc_len"] or 0) > 0 else ""])
    rows.sort(key=lambda t: (t[1], t[3] != "", t[0]))
    with open(out, "w", encoding="utf-8") as f:
        f.write("# 注意：参照は、宣言の型と値に現れるものだけ。属性や記法としてだけ使われる宣言、選ばれなかった instance は、届かないと出る。\n")
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["宣言名", "モジュール", "種類", "自動生成か", "親は届くか", "行数", "docstring"])
        w.writerows(rows)
    hand = [t for t in rows if not t[3]]
    c = collections.Counter(t[1].split(".")[0] + "." + (t[1].split(".")[1] if "." in t[1] else "") for t in hand)
    print(f"宣言 {len(decl)}、主定理から届く {len(seen)}、New・Lib で届かない {len(rows)}（自動生成 {len(rows) - len(hand)}、手で書いたもの {len(hand)}、その行数の合計 {sum(t[5] for t in hand)}）→ {out}")
    print("手で書いたもの、まとまりごと：", ", ".join(f"{k} {v}" for k, v in sorted(c.items(), key=lambda t: -t[1])))
    print("種類：", dict(collections.Counter(t[2] for t in hand)))


main()
