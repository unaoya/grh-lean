"""宣言の表（dump_decls.lean の出力）の集計。読むだけ。

使い方：python3 -I study/tools/summarize_decls.py <接頭辞> <出力の Markdown>
例：python3 -I study/tools/summarize_decls.py study/data/grh-compact/decls study/data/grh-compact/summary.md

- 自動で作られた宣言（内部名、構成子・再帰子、等式補題、match_ など）は、名前の接頭辞をたどって親の宣言に寄せる。
- 閉包：New.grh を根に、型と値の依存（本体の中だけ）をたどって届く宣言。
- 出力：Markdown の集計と、`<接頭辞>.closure.tsv`（親に寄せた宣言、根からの最短距離。届かなければ空）。
"""
import collections
import re
import sys

# 根：議論の主定理 New.grh（Re s > 1/2 で L(s, χ) ≠ 0）。Main.lean の五つの定理は、これと
# New.zeros_on_line・New.zeta_zeros_on_line（関数等式による言い換え）から一行で出る形式的な包み。
ROOTS = ["New.grh"]
FORMAL_ROOTS = ["riemannHypothesis", "riemannZeta_eq_zero_re", "LFunction_ne_zero_of_half_lt_re",
                "LFunction_eq_zero_re", "LFunction_eq_zero_re_of_isPrimitive"]
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AUTO_SUFFIXES = ("eq_1", "eq_2", "eq_3", "eq_4", "eq_def", "eq_unfold", "injEq", "inj", "sizeOf_spec",
                 "noConfusion", "noConfusionType", "casesOn", "recOn", "brecOn", "below", "ibelow",
                 "binductionOn", "mk", "rec", "ext", "ext_iff", "congr_simp")


def resolve(names, *candidates):
    """版によって名前空間が違う宣言を探す（例：star_inequality と New.star_inequality）。"""
    for c in candidates:
        if c in names:
            return c
    raise KeyError(candidates)


ROLE_BY_SUFFIX = [("integral_forms_long", "C：整な形式は長い"), ("exists_family_covolumeSq_le", "A＋B をまとめた定理（枝の中身はほぼ A）"),
                  ("span_short_integralRamified_eq_top", "A：短い形式（張る）"), ("indexLe_normalizedPoincare", "A：短い形式（指数）"),
                  ("short_forms", "A：短い形式"), ("enough_forms", "B：十分な形式"),
                  ("ramifiedColumns_fill_rows", "filling"), ("isSpread_goodPoincare", "filling"), ("seesaw", "シーソー恒等式"),
                  ("seesaw_identity", "シーソー恒等式"), ("exists_besselSystem", "ベッセルの系"), ("exchange_theorem", "交換恒等式"),
                  ("exchange_identity", "交換恒等式"), ("laplace_method", "ラプラス法")]


def role(name):
    last = name.rsplit(".", 1)[-1]
    for suf, lab in ROLE_BY_SUFFIX:
        if last == suf:
            return lab
    return ""


def read_tsv(path):
    with open(path, encoding="utf-8") as f:
        header = f.readline().rstrip("\n").split("\t")
        return [dict(zip(header, line.rstrip("\n").split("\t"))) for line in f]


# Lean が必要になった時に作る補助の定理（等式補題、simp の補助、hcongr など）。
# 外の定数（Mathlib など）のものも、最初に作ったモジュールに属して表に出るので、親が本体に無ければ外の宣言として扱う。
REALIZED = re.compile(r"^(eq_\d+|eq_def|eq_unfold|_simp_\d+|hcongr_\d+|congr_simp|injEq|inj|sizeOf_spec|_sunfold|_unfold|eq_iff)$")


def is_auto(name, row):
    last = name.rsplit(".", 1)[-1]
    return (row["internal"] == "1" or row["kind"] in ("ctor", "rec") or last in AUTO_SUFFIXES
            or bool(REALIZED.match(last)) or last.startswith(("match_", "proof_", "_")) or "._" in name)


def fold_parents(decls):
    """宣言の名前 → 親に寄せた名前。外の定数の補助の定理は None（本体の宣言として数えない）。"""
    parent = {}
    for name, row in decls.items():
        p = name
        # module system の版では、補助の宣言の名前が `_private.<モジュール>.0.<もとの名前>` になる。
        # 補助の宣言なら、頭を外して、もとの名前の親をたどる（元の版と同じ寄せ方になる）。
        if name.startswith("_private.") and ".0." in name:
            pre, rest = name.split(".0.", 1)
            pre += ".0."
            last = rest.rsplit(".", 1)[-1]
            aux = (row["kind"] in ("ctor", "rec") or last in AUTO_SUFFIXES or bool(REALIZED.match(last))
                   or last.startswith(("match_", "proof_", "_")))
            if not aux:
                # private な本物の宣言（補題・定義）。そのまま一つの宣言として数える。
                # （内部名の印が付いているので、下の一般の寄せ方に回すと、名前空間の親に誤って寄る。）
                parent[name] = name
                continue
            # 補助の宣言：頭を外して、もとの名前の親をたどる。親は、公開の宣言か、同じモジュールの private な宣言。
            rest = rest.rsplit(".", 1)[0]
            while rest not in decls and pre + rest not in decls and "." in rest:
                rest = rest.rsplit(".", 1)[0]
            if pre + rest in decls:
                p = pre + rest
                last = rest.rsplit(".", 1)[-1]
                if not (last in AUTO_SUFFIXES or bool(REALIZED.match(last)) or last.startswith(("match_", "proof_", "_"))):
                    parent[name] = p
                    continue
            elif rest in decls:
                p = rest
        while p in decls and is_auto(p, decls[p]) and "." in p:
            q = p.rsplit(".", 1)[0]
            if q not in decls:
                break
            p = q
        if p in decls and is_auto(p, decls[p]) and "." in p and REALIZED.match(p.rsplit(".", 1)[-1]):
            parent[name] = None  # 親が本体に無い補助の定理
        else:
            parent[name] = p
    return parent


def folder(module, depth=2):
    parts = module.split(".")
    return ".".join(parts[:depth]) if len(parts) > depth else module


def main(pre, out):
    decls = {r["name"]: r for r in read_tsv(pre + ".decls.tsv")}
    deps = {r["name"]: (r["type_deps"].split(), r["value_deps"].split()) for r in read_tsv(pre + ".deps.tsv")}
    axioms = read_tsv(pre + ".axioms.tsv")
    modules = [line.rstrip("\n").split("\t") for line in open(pre + ".modules.tsv", encoding="utf-8")]

    # 親に寄せる：内部名・構成子・再帰子・自動の接尾辞は、接頭辞をたどって最初の「本物の」宣言へ。
    # 外の定数の補助の定理は表から外す。
    parent = fold_parents(decls)
    external = {n for n, p in parent.items() if p is None}
    for n in external:
        del decls[n]
    real = {n for n in decls if parent[n] == n}

    # 閉包（全宣言の上で幅優先。距離は親に寄せた宣言で数える）
    dist = {}
    queue = collections.deque()
    for r in ROOTS:
        if r not in decls:
            sys.exit(f"根が表に無い：{r}")
        dist[r] = 0
        queue.append(r)
    while queue:
        n = queue.popleft()
        t, v = deps.get(n, ([], []))
        for m in t + v:
            if m in decls and m not in dist:
                step = 0 if parent[m] == parent[n] else 1
                dist[m] = dist[n] + step
                (queue.appendleft if step == 0 else queue.append)(m)
    pdist = {}
    for n, d in dist.items():
        p = parent[n]
        pdist[p] = min(d, pdist.get(p, d))

    # 公理
    bad = [a for a in axioms if a["kind"] == "axiom" or set(a["axioms"].split()) - STANDARD_AXIOMS]

    # 集計
    by_folder = collections.defaultdict(lambda: collections.Counter())
    for n in real:
        row = decls[n]
        f = folder(row["module"])
        c = by_folder[f]
        c["decls"] += 1
        c[row["kind"]] += 1
        c["in_closure"] += n in pdist
        c["instance"] += row["instance"] == "1"
        c["prop"] += row["prop"] == "1"
        c["doc"] += int(row["doc_len"]) > 0
        c["private"] += row["private"] == "1"
    mod_count = collections.Counter(folder(m[0]) for m in modules)

    lines = []
    w = lines.append
    w(f"# 宣言の集計：`{pre}`\n")
    w("生成：`study/tools/summarize_decls.py`。元の表は `dump_decls.lean` の出力。機械の集計で、手で直さない。\n")
    w("## 全体\n")
    total = collections.Counter()
    for c in by_folder.values():
        total.update(c)
    w(f"- モジュール：{len(modules)}")
    w(f"- 宣言（自動で作られたものを含む）：{len(decls)}")
    w(f"- 宣言（親に寄せた後）：{len(real)}（定理 {total['thm']}、定義 {total['def']}、帰納型・構造体 {total['inductive']}、opaque {total['opaque']}、axiom {total['axiom']}）")
    w(f"- うち instance {total['instance']}、private {total['private']}、docstring あり {total['doc']}")
    w(f"- New.grh の閉包に入る宣言（親に寄せた後）：{len(pdist)}（{len(pdist) / len(real):.1%}）。届かない：{len(real) - len(pdist)}")
    if pdist:
        w(f"- 根からの最短距離の最大：{max(pdist.values())}")
    w(f"- 標準の三つ以外の公理を直接使う宣言、axiom の宣言：{len(bad)}")
    for a in bad[:20]:
        w(f"    - `{a['name']}`：{a['axioms']}（{a['kind']}）")
    w("")
    w("## フォルダごと（親に寄せた宣言）\n")
    w("| フォルダ | モジュール | 宣言 | 定理 | 定義 | 構造体ほか | instance | docstring あり | 閉包に入る | 割合 |")
    w("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for f in sorted(by_folder, key=lambda k: -by_folder[k]["decls"]):
        c = by_folder[f]
        w(f"| `{f}` | {mod_count[f]} | {c['decls']} | {c['thm']} | {c['def']} | {c['inductive']} | {c['instance']} | {c['doc']} | {c['in_closure']} | {c['in_closure'] / c['decls']:.0%} |")
    w("")
    w("## 根からの距離の分布（閉包の中）\n")
    hist = collections.Counter(pdist.values())
    w("| 距離 | 宣言 |")
    w("|---:|---:|")
    for d in sorted(hist):
        w(f"| {d} | {hist[d]} |")
    w("")
    w("## 閉包に入らない宣言が多いモジュール（上位 30）\n")
    outside = collections.Counter(decls[n]["module"] for n in real if n not in pdist)
    inside = collections.Counter(decls[n]["module"] for n in real if n in pdist)
    w("| モジュール | 届かない | 届く |")
    w("|---|---:|---:|")
    for m, k in outside.most_common(30):
        w(f"| `{m}` | {k} | {inside[m]} |")
    w("")
    with open(out, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    with open(pre + ".closure.tsv", "w", encoding="utf-8") as f:
        f.write("name\tmodule\tkind\tdistance\n")
        for n in sorted(real):
            f.write(f"{n}\t{decls[n]['module']}\t{decls[n]['kind']}\t{pdist.get(n, '')}\n")
    print("\n".join(lines[:16]))


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
