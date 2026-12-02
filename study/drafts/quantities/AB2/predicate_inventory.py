"""述語の棚卸し：宣言ごとに、主張の結論に出る宣言（作る）・仮定にだけ出る宣言（使う）・証明の中だけで使う宣言の数。読むだけ。
使い方：python3 -P -s predicate_inventory.py <リポジトリの根> <版> <名前> [<名前> ...] [--list]
結論か仮定かは、ソースの主張の文字列で見る（最初の深さ 0 の「:」より後を結論とする。粗い）。"""
import csv, os, re, sys
csv.field_size_limit(10**9)
root, ed = sys.argv[1], sys.argv[2]
names = [a for a in sys.argv[3:] if not a.startswith("--")]
LIST = "--list" in sys.argv
base = os.path.join(root, "study", "data", ed)
decls = {}
for r in csv.DictReader(open(os.path.join(base, "decls.decls.tsv"), encoding="utf-8"), delimiter="\t", quoting=csv.QUOTE_NONE):
    decls[r["name"]] = r
deps = {}
for r in csv.DictReader(open(os.path.join(base, "decls.deps.tsv"), encoding="utf-8"), delimiter="\t", quoting=csv.QUOTE_NONE):
    deps[r["name"]] = (set((r["type_deps"] or "").split()), set((r["value_deps"] or "").split()))
src_cache = {}
def src(module):
    if module not in src_cache:
        p = os.path.join(root, ed, "src", *module.split(".")) + ".lean"
        try: src_cache[module] = open(p, encoding="utf-8").read().splitlines()
        except OSError: src_cache[module] = []
    return src_cache[module]
def signature(n):
    d = decls[n]
    try: a, b = int(d["line"]), int(d["end_line"])
    except ValueError: return None
    if a == 0: return None
    t = "\n".join(src(d["module"])[a-1:b])
    t = re.sub(r"/-.*?-/", "", t, flags=re.S)
    ks = list(re.finditer(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |public )*(?:theorem|lemma|def|structure|class|abbrev|instance|inductive)\b", t, flags=re.M))
    if ks: t = t[ks[-1].end():]
    depth = 0; split = None
    for i, ch in enumerate(t):
        if ch in "([{⟨": depth += 1
        elif ch in ")]}⟩": depth -= 1
        elif depth == 0 and t[i:i+2] == ":=":
            return (t[:i], "") if split is None else (t[:split], t[split+1:i])
        elif depth == 0 and split is not None and re.match(r"\bwhere\b", t[i:i+6]) and t[i-1] in " \n":
            return t[:split], t[split+1:i]
        elif ch == ":" and depth == 0 and split is None:
            split = i
    return (t, "") if split is None else (t[:split], t[split+1:])
def resolve(name):
    for c in (name, "New." + name):
        if c in decls: return c
    cand = [n for n in decls if n.endswith("." + name)]
    if len(cand) == 1: return cand[0]
    raise KeyError(f"{name}: {cand[:6]}")
def parent(n):
    return n
for name in names:
    try: full = resolve(name)
    except KeyError as e:
        print("??", e); continue
    short = full.split(".")[-1]
    pat = re.compile(r"(?<![A-Za-z0-9_'])" + re.escape(short) + r"(?![A-Za-z0-9_'])")
    make, use, proof_only, own = [], [], [], []
    for n, (td, vd) in deps.items():
        d = decls.get(n)
        if not d or d["internal"] == "1" or n == full: continue
        if not (d["module"].startswith("New.") or d["module"].startswith("Lib.")): continue
        if n.startswith(full + "."):
            own.append(n)
        if full in td:
            s = signature(n)
            if s is None: continue
            hyp, concl = s
            if pat.search(concl): make.append(n)
            elif pat.search(hyp): use.append(n)
            else: make.append(n)  # 省略記法（ドット記法の主語など）
        elif full in vd:
            proof_only.append(n)
    d = decls[full]
    print(f"{full}\t{d['module']}:{d['line']}\t結論に出る={len(make)}\t仮定にだけ={len(use)}\t証明の中だけ={len(proof_only)}")
    if LIST:
        for lab, L in (("結論", make), ("仮定", use), ("証明", proof_only)):
            for n in sorted(L): print(f"   {lab}\t{n}\t{decls[n]['module']}")
