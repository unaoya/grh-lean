import sys,csv,collections
csv.field_size_limit(10**9)
names=sys.argv[2:]
T=collections.Counter();V=collections.Counter()
full={}
rows=list(csv.reader(open(sys.argv[1]),delimiter='\t'))[1:]
allnames=set(r[0] for r in rows)
def owner(n):
    # strip internal suffix
    parts=n.split('.')
    while parts and (parts[-1].startswith('_') or parts[-1].isdigit()): parts=parts[:-1]
    return '.'.join(parts)
for short in names:
    c=[n for n in allnames if n==short or n.endswith('.'+short)]
    full[short]=c
tu=collections.defaultdict(set);vu=collections.defaultdict(set)
for r in rows:
    n=owner(r[0])
    if n.startswith('_private'): n=n.split('.0.',1)[-1]
    td=set(r[1].split()) if len(r)>1 else set()
    vd=set(r[2].split()) if len(r)>2 else set()
    for short,c in full.items():
        for f in c:
            if f==n: continue
            if f in td: tu[short].add(n)
            elif f in vd: vu[short].add(n)
for short in names:
    print(short, full[short][:2], 'stmt', len(tu[short]), 'proof-only', len(vu[short]-tu[short]))
