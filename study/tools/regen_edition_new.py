#!/usr/bin/env python3
"""公開用の写しの案内のうち、New のフォルダの一覧を、今のソースから作り直す。

使い方（リポジトリの直下で）：python3 -P -s study/tools/regen_edition_new.py <版のフォルダ> <案の JSON>
例：python3 -P -s study/tools/regen_edition_new.py grh-refactored study/notes/layout-plan.json
すること：
  - CONTENTS.md の「## New」から「## Lib」の前までを、まとまりごと（案の order の順＝下の層から）、
    下位フォルダごと、import の順に、「- `パス` (コードの行数): 題」で書き直す。
  - GUIDE.md の、New のフォルダの表（「| Folder | Content | Subfolders and files |」の表）の行を、
    今あるフォルダと下位フォルダで書き直す。説明の文（Content の列）は、この道具の中の表 DESC から取る。
    DESC に無いまとまりは、説明を空にして出し、標準出力で知らせる。
Lib の部分と、ほかの文は触らない。
"""
import collections, glob, json, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_edition_docs import code_lines, title  # noqa: E402

DESC = {
    "Setting": "The data: parameters, admissible data, magnitudes, constants of the CM curve",
    "NumberTheory": "The field and its places, levels and twists, prime sums and losses, marked places, L-values, zeros and the prime number theorem",
    "Lattice": "Twisted lattices, colength, heights, graded lattices",
    "ElementaryDivisors": "Elementary divisors of a Hecke operator on polynomial forms over a local ring (no automorphic forms)",
    "YoungDiagram": "Labels and index types, weights, parameters, identities for the diagrams",
    "AutomorphicForm": "Spaces and spaces of forms, levels, source forms and ramified source forms, short forms, good forms, integrals as coset sums",
    "ThetaFunction": "The formal group and the exponential factor, the integral vacuum",
    "ThetaLift": "Chains of lifts on the two sides, descent pairs, norms of lifts, the target lattice, pairs of edges and neighbour lattices",
    "JetEstimates": "Size, divisibility and sharpness of the derivatives of theta functions; Hecke values",
    "Exchange": "The exchange identity",
    "PoincareMap": "The Poincaré map: Bessel functions, local densities, Poincaré series, the remaining terms, the near isometry, and that the target is not zero",
    "UpperBound": "Theorem A: the seesaw identity, the size of the composite lift, its divisibility",
    "Spanning": "Theorem B: few translates of the image of the Poincaré map span almost all of the target",
    "GoodTwists": "Regular families of twists exist: congruences, Galois representations, Selmer groups, the local loss, lifting",
    "LowerBound": "Theorem C: the norm of a chain of lifts, the comparison operator, false lifts, twisted ratios, auxiliary forms",
}


def main():
    ed, plan = sys.argv[1], sys.argv[2]
    src = os.path.join(ed, "src")
    order = [g for g in json.load(open(plan))["order"] if g != "Main"]
    imps = {}
    for f in glob.glob(os.path.join(src, "New", "**", "*.lean"), recursive=True):
        m = os.path.relpath(f, src)[:-5]
        imps[m] = [x.replace(".", "/") for x in re.findall(r"^(?:public )?import\s+(\S+)", open(f, encoding="utf-8").read(), re.M)]
    groups = sorted(d for d in os.listdir(os.path.join(src, "New")) if os.path.isdir(os.path.join(src, "New", d)))
    extra = [g for g in groups if g not in order]
    if extra:
        print("案の order に無いまとまり（最後に置く）：", extra)
    order = [g for g in order if g in groups] + extra

    def topo(ms):
        ms, done, S = sorted(ms), [], set(ms)
        while ms:
            for m in ms:
                if all(i not in S or i in done for i in imps[m]):
                    done.append(m); ms.remove(m); break
            else:
                done += ms; break
        return done
    out = "## New\n\nThe folders are layers, listed from the bottom; see `GUIDE.md`.\n\n"
    for g in order:
        if g not in DESC:
            print("説明が無いまとまり（DESC に足す）：", g)
        out += f"### {g}: {DESC.get(g, '')}\n\n"
        sub = collections.defaultdict(list)
        for m in imps:
            if m.startswith(f"New/{g}/"):
                sub["/".join(m.split("/")[2:-1])].append(m)
        for k in sorted(sub, key=lambda k: (k != "", k)):
            if k:
                out += f"**`{k}`**\n\n"
            for m in topo(sub[k]):
                out += f"- `{m}` ({code_lines(os.path.join(src, m + '.lean'))}): {title(os.path.join(src, m + '.lean'))}\n"
            out += "\n"
    top = sorted(m for m in imps if m.count("/") == 1)
    out += "### The main inequality and the last files\n\n"
    for m in topo(top):
        out += f"- `{m}` ({code_lines(os.path.join(src, m + '.lean'))}): {title(os.path.join(src, m + '.lean'))}\n"
    out += "\n"
    p = os.path.join(ed, "CONTENTS.md"); s = open(p, encoding="utf-8").read()
    a, b = s.index("## New"), s.index("## Lib")
    open(p, "w", encoding="utf-8").write(s[:a] + out + s[b:])
    p = os.path.join(ed, "GUIDE.md"); s = open(p, encoding="utf-8").read()
    head = "| Folder | Content | Subfolders and files |\n|---|---|---|\n"
    if head in s:
        a = s.index(head) + len(head); b = s.index("\n\n", a)
        rows = ""
        for g in order:
            subs = sorted(os.listdir(os.path.join(src, "New", g)))
            dirs = [x for x in subs if not x.endswith(".lean")]
            files = [x[:-5] for x in subs if x.endswith(".lean")]
            names = dirs + files if len(dirs) + len(files) <= 12 else dirs + (["and files"] if files else [])
            rows += f"| `New/{g}` | {DESC.get(g, '')} | " + ", ".join(f"`{x}`" if x != "and files" else x for x in names) + " |\n"
        open(p, "w", encoding="utf-8").write(s[:a] + rows.rstrip("\n") + s[b:])
        print("GUIDE.md の表を書き直した")
    else:
        print("GUIDE.md に、フォルダの表が見つからない（手で確かめる）")
    print(f"CONTENTS.md の New の部分を書き直した（{len(imps)} ファイル、{len(order)} まとまり）")


main()
