"""定義の本体を、注釈を除いて出す（最大 N 行）。使い方：python3 -P -s show_body.py <根> <版> <N> <名前>..."""
import csv, os, re, sys
csv.field_size_limit(10**9)
root, ed, N = sys.argv[1], sys.argv[2], int(sys.argv[3])
decls = {r["name"]: r for r in csv.DictReader(open(os.path.join(root,"study","data",ed,"decls.decls.tsv"),encoding="utf-8"),delimiter="\t",quoting=csv.QUOTE_NONE)}
for name in sys.argv[4:]:
    cand = [n for n in decls if n == name or n == "New."+name or n.endswith("."+name)]
    cand = [n for n in cand if decls[n]["internal"]=="0" and decls[n]["line"] not in ("0","")]
    if not cand: print("??", name); continue
    for full in cand[:2]:
        d = decls[full]
        L = open(os.path.join(root, ed, "src", *d["module"].split("."))+".lean", encoding="utf-8").read().splitlines()
        t = "\n".join(L[int(d["line"])-1:int(d["end_line"])])
        t = re.sub(r"/-.*?-/\n?", "", t, flags=re.S)
        t = "\n".join(t.splitlines()[:N])
        print(f"### {full}  ({d['module']}:{d['line']})\n{t}\n")
