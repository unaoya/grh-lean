#!/usr/bin/env python3
"""二つの時点の宣言の表（snapshot_decls.lean の出力）を比べ、差分の表を作る。
リファクタリングの区切り（印）ごとの差分のメモ（grh-edit/SNAPSHOTS.md）の材料。

  snapshot_diff.py <元.tsv> <新.tsv> <新のソースのフォルダ src/> <出力のフォルダ> [<git のフォルダ> <元のコミット> <新のコミット>]

出すもの（出力のフォルダに）：
  renamed.tsv         名前が変わった宣言（元・新・ファイル・根拠）
  statement-changed.tsv 名前は同じで主張（型）が変わった宣言。列 visible_statement は、表示した主張が
                      変わったか（同じ＝インスタンスの解決など、表示されない項だけが違う。違う＝見える主張が変わった。
                      不明＝どちらかの表に表示の指紋が無い）
  shown-only-changed.tsv 型の指紋は同じで、表示だけが違う宣言（束縛変数の名前など）
  removed.tsv         無くなった宣言（置き換え先の候補と根拠つき）
  def-changed.tsv     名前も型も同じで、中身（値）が変わった定義
  added.tsv           新しく足された宣言
  summary.txt         件数と、主定理の検査
  renamed-by-table.tsv 名前空間の付け替えの対応表で、名前だけが変わった宣言（環境変数 SNAPSHOT_RENAMES に、対応表
                      old<TAB>new を渡した時。新しい表は、逆向きの対応表を当てて取ったものを渡す。snapshot_make.sh が行う）

自動生成の宣言（`_proof_1`、`match_1`、`eq_1` など）は数えない。
「名前が変わった」の根拠は二種類：
  fp    同じモジュールで、型の指紋が同じ宣言が一つだけ足されている（主張は同じ）
  doc   新しいソースの docstring が元の名前を挙げている（書き換えの注記。主張は変わっていることが多い）
  hunk  git の差分で、元の宣言を消したのと同じまとまり（hunk）の中に足されている宣言（git の引数を渡したときだけ。推測）
doc の対応は一対多になりうる（一つの存在定理が、定義と性質の補題に分かれたとき）。
定理の証明だけが変わったものは出さない。
"""
import collections
import csv
import os
import re
import sys

MAIN = ["riemannHypothesis", "riemannZeta_eq_zero_re", "LFunction_ne_zero_of_half_lt_re",
        "LFunction_eq_zero_re", "LFunction_eq_zero_re_of_isPrimitive"]


def load(path):
    d = {}
    with open(path, newline="") as f:
        for r in csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE):
            d[r["name"]] = r
    return d


def user(n):
    return re.sub(r"^_private\..*?\.0\.", "", n)


def apply_renames(old, path):
    """名前空間の付け替え（フォルダを合わせる作業）の対応表（old<TAB>new。完全な名前）を、元の表の名前に当てる。
    自動生成・private の名前は、利用者が書いた部分の接頭辞で付け替える。返すのは、付け替えた表と、付け替わった
    （自動生成でない）宣言の一覧。この時、新しい表は、`snapshot_decls.lean` に逆向きの対応表を渡して取ったもの
    （指紋の中の定数名が、元の名前に戻してある）を渡すこと。そうすれば、名前だけが変わった宣言は、差分に出ない。"""
    pm = []
    for line in open(path, encoding="utf-8"):
        c = line.rstrip("\n").split("\t")
        if len(c) >= 2 and c[0] != "old" and c[0] != c[1]:
            pm.append((c[0], c[1]))
    exact = dict(pm)
    real = {user(n) for n, r in old.items() if r["auto"] == "false"}

    def ren(name, auto=True):
        # 表に在る名前は、そのまま。自動生成・private の名前は、親の宣言（元の表に在る、一番長い接頭辞）が表に在る時だけ、
        # その接頭辞を付け替える（同じ接頭辞の、無関係な名前空間の宣言を、巻き込まない）
        head, sep, u = "", "", name
        m = re.match(r"^(_private\..*?\.0\.)(.*)$", name)
        if m:
            head, u = m.group(1), m.group(2)
        if u in exact:
            return head + exact[u]
        if not auto:        # 人が書いた宣言は、表に在るものだけ（同じ名前の、無関係な名前空間を巻き込まない）
            return name
        parts = u.split(".")
        for i in range(len(parts) - 1, 0, -1):
            p = ".".join(parts[:i])
            if p in real:
                return head + exact[p] + u[len(p):] if p in exact else name
        return name
    out, moved = {}, []
    for name, r in old.items():
        n2 = ren(name, r["auto"] != "false" and not user(name) in real)
        if n2 != name and r["auto"] == "false":
            moved.append((name, n2, r["module"]))
        out[n2] = dict(r, name=n2)
    return out, moved


def doc_mentions(src):
    """docstring が `名前` を挙げている宣言：短い名前 -> [(モジュール, 宣言の短い名前)]"""
    out = collections.defaultdict(list)
    pat = re.compile(r"/--(.*?)-/\s*(?:@\[[^\]]*\]\s*)*((?:(?:private|protected|noncomputable|nonrec|unsafe)\s+)*"
                     r"(?:def|lemma|theorem|abbrev|instance|structure|class|inductive))\s+([^\s:({\[]+)", re.S)
    for root, _, files in os.walk(src):
        for fn in files:
            if not fn.endswith(".lean"):
                continue
            p = os.path.join(root, fn)
            mod = os.path.relpath(p, src)[:-5].replace(os.sep, ".")
            text = open(p, encoding="utf-8").read()
            for m in pat.finditer(text):
                for ref in set(re.findall(r"`([^`\s]+)`", m.group(1))):
                    out[ref.split(".")[-1]].append((mod, m.group(3)))
    return out


def hunk_pairs(repo, base, tip):
    """差分のまとまりごとに、消えた宣言の短い名前 -> 同じまとまりで足された宣言の短い名前"""
    import subprocess
    text = subprocess.run(["git", "-C", repo, "diff", "-U3", base, tip, "--", "src"],
                          capture_output=True, text=True).stdout
    decl = re.compile(r"^([-+])(?:(?:private|protected|noncomputable|nonrec)\s+)*"
                      r"(?:def|lemma|theorem|abbrev|instance)\s+([^\s:({\[]+)")
    out = collections.defaultdict(set)
    for hunk in re.split(r"(?m)^@@ ", text):
        minus, plus = [], []
        for line in hunk.split("\n"):
            m = decl.match(line)
            if m:
                (minus if m.group(1) == "-" else plus).append(m.group(2).split(".")[-1])
        for x in minus:
            out[x] |= {y for y in plus if y != x}
    return out


def main():
    old, new, src, outdir = load(sys.argv[1]), load(sys.argv[2]), sys.argv[3], sys.argv[4]
    os.makedirs(outdir, exist_ok=True)
    by_table = []
    if os.environ.get("SNAPSHOT_RENAMES"):
        old, by_table = apply_renames(old, os.environ["SNAPSHOT_RENAMES"])
    real = lambda d: {n: r for n, r in d.items() if r["auto"] == "false"}
    o, n = real(old), real(new)
    gone = sorted(set(o) - set(n))
    added = sorted(set(n) - set(o))
    added_by = collections.defaultdict(list)
    for a in added:
        added_by[(n[a]["module"], n[a]["type_fp"])].append(a)
    gone_by = collections.Counter((o[g]["module"], o[g]["type_fp"]) for g in gone)
    mentions = doc_mentions(src)
    short = lambda x: x.split(".")[-1]
    by_mod_short = collections.defaultdict(list)
    for a in n:
        by_mod_short[(n[a]["module"], short(a))].append(a)

    hunks = hunk_pairs(*sys.argv[5:8]) if len(sys.argv) >= 8 else {}
    renamed, removed, used = [], [], set()
    for g in gone:
        key = (o[g]["module"], o[g]["type_fp"])
        if len(added_by[key]) == 1 and gone_by[key] == 1:
            renamed.append((g, added_by[key][0], o[g]["module"], "fp"))
            used.add(added_by[key][0])
            continue
        cands = []
        for mod, decl in mentions.get(short(g), []):
            full = by_mod_short.get((mod, short(decl)), [])
            cands += [f for f in full if f in added or f in n]
        cands = sorted(set(c for c in cands if c != g))
        if cands:
            for c in cands:
                renamed.append((g, c, o[g]["module"], "doc"))
                used.add(c)
        else:
            hc = sorted(f for y in hunks.get(short(g), ()) for f in by_mod_short.get((o[g]["module"], y), [])
                        if f in added)
            if hc:
                for c in hc:
                    renamed.append((g, c, o[g]["module"], "hunk"))
                    used.add(c)
            else:
                removed.append((g, "", o[g]["module"], o[g]["kind"]))
    def visible(x):
        """表示した主張が変わったか。表（snapshot_decls.lean の出力）に pp_fp の列が無ければ「不明」"""
        a, b = o[x].get("pp_fp"), n[x].get("pp_fp")
        if not a or not b:
            return "不明"
        return "同じ" if a == b else "違う"

    stmt = [(x, o[x]["kind"], n[x]["kind"], n[x]["module"], visible(x)) for x in sorted(set(o) & set(n))
            if o[x]["type_fp"] != n[x]["type_fp"]]
    # 指紋は同じだが、表示が違うもの（束縛変数の名前だけが変わった、など）
    shown_only = [(x, n[x]["module"]) for x in sorted(set(o) & set(n))
                  if o[x]["type_fp"] == n[x]["type_fp"] and visible(x) == "違う"]
    defc = [(x, n[x]["module"]) for x in sorted(set(o) & set(n))
            if o[x]["type_fp"] == n[x]["type_fp"] and o[x]["kind"] == "def" and n[x]["kind"] == "def"
            and o[x]["value_fp"] != n[x]["value_fp"]]
    moved = [(x, o[x]["module"], n[x]["module"]) for x in sorted(set(o) & set(n)) if o[x]["module"] != n[x]["module"]]

    def write(name, head, rows):
        with open(os.path.join(outdir, name), "w") as f:
            f.write("\t".join(head) + "\n")
            for r in rows:
                f.write("\t".join(r) + "\n")

    write("renamed.tsv", ["old", "new", "module", "evidence"], renamed)
    write("removed.tsv", ["name", "replacement", "module", "kind"], removed)
    write("statement-changed.tsv", ["name", "old_kind", "new_kind", "module", "visible_statement"], stmt)
    write("shown-only-changed.tsv", ["name", "module"], shown_only)
    write("def-changed.tsv", ["name", "module"], defc)
    write("added.tsv", ["name", "module", "kind", "from_rename"],
          [(a, n[a]["module"], n[a]["kind"], str(a in used)) for a in added])
    write("moved.tsv", ["name", "old_module", "new_module"], moved)
    if by_table:
        write("renamed-by-table.tsv", ["old", "new", "old_module"], by_table)
    lines = ([f"名前空間の付け替え（対応表による。下の数には入れない）: {len(by_table)}"] if by_table else []) + [
             f"宣言（自動生成を除く）: 元 {len(o)}、新 {len(n)}",
             f"無くなった名前: {len(gone)}（うち、名前が変わった fp: {sum(r[3] == 'fp' for r in renamed)}、"
             f"docstring に置き換え先 doc: {len(set(r[0] for r in renamed if r[3] == 'doc'))}、"
             f"差分のまとまりから推測 hunk: {len(set(r[0] for r in renamed if r[3] == 'hunk'))}、置き換え先が分からない: {len(removed)}）",
             f"足された名前: {len(added)}",
             f"主張が変わった（名前は同じ）: {len(stmt)}"
             f"（表示した主張が違う {sum(r[4] == '違う' for r in stmt)}、表示は同じ {sum(r[4] == '同じ' for r in stmt)}、"
             f"不明 {sum(r[4] == '不明' for r in stmt)}）",
             f"指紋は同じで、表示だけが違う: {len(shown_only)}",
             f"中身が変わった定義（名前と型は同じ）: {len(defc)}",
             f"モジュールが変わった宣言: {len(moved)}",
             f"モジュール: 元 {len(set(r['module'] for r in old.values()))}、新 {len(set(r['module'] for r in new.values()))}",
             "主定理の型:"]
    for m in MAIN:
        ok = m in old and m in new and old[m]["type_fp"] == new[m]["type_fp"]
        lines.append(f"  {m}: {'同じ' if ok else '違う、または無い'}")
    st = [x for x in old if old[x]["module"] == "Statements"]
    bad = [x for x in st if x not in new or (old[x]["type_fp"], old[x]["value_fp"]) != (new[x]["type_fp"], new[x]["value_fp"])]
    lines.append(f"Statements の宣言 {len(st)} 個のうち、型か値が変わったもの: {len(bad)} {bad[:5]}")
    open(os.path.join(outdir, "summary.txt"), "w").write("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
