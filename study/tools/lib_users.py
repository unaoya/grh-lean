"""土台の側（既定は Lib）の宣言が、上の側（既定は New）のどのフォルダのために在るかを数える。読むだけ。

使い方：python3 -P -s study/tools/lib_users.py <版> [--base Lib] [--top New] [--out 出力.md] [--tsv 宣言ごとの表.tsv]
  材料は study/data/<版>/decls.decls.tsv と decls.deps.tsv。ビルドは要らない。
考え方：上の側の第一層のフォルダ F ごとに、F の宣言が直接使う土台の宣言から始めて、土台の中の依存だけを
  たどって届く宣言の集合 need(F) を作る（上の側のほかのフォルダを通る道は数えない）。土台の宣言 d の
  「使い手」は、d ∈ need(F) となる F の集合。使い手が一つなら「そのフォルダだけのため」、多ければ「広く使われる」。
  どの F からも届かないものは「届かない」（土台の中だけ、または使われていない）。
出すもの：土台のフォルダごとに、使い手の数の分布と、使い手が一つのものの内訳。宣言ごとの表（--tsv）。
自動生成・private の宣言は、道としては通るが、数えない。
"""
import csv, collections, sys, os
def arg(k, d=None):
    return sys.argv[sys.argv.index(k) + 1] if k in sys.argv else d
def main():
    ed = sys.argv[1]; base = arg('--base', 'Lib'); topn = arg('--top', 'New'); out = arg('--out'); tsv = arg('--tsv')
    D = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data', ed)
    mod = {}; shown = set()   # 道は、自動生成・private の宣言も通る。数えるのは、そうでない宣言だけ
    for r in csv.DictReader(open(os.path.join(D, 'decls.decls.tsv'), encoding='utf-8'), delimiter='\t'):
        mod[r['name']] = r['module']
        if r['internal'] == '0' and not r['name'].startswith('_private'):
            shown.add(r['name'])
    deps = {}
    for r in csv.DictReader(open(os.path.join(D, 'decls.deps.tsv'), encoding='utf-8'), delimiter='\t'):
        if r['name'] in mod:
            deps[r['name']] = [d for d in set((r['type_deps'] + ' ' + r['value_deps']).split()) if d in mod]
    isb = lambda m: m == base or m.startswith(base + '.')
    ist = lambda m: m == topn or m.startswith(topn + '.')
    f2 = lambda m: '.'.join(m.split('.')[:2])
    users = collections.defaultdict(set)
    tops = sorted({f2(m) for m in mod.values() if ist(m)})
    for F in tops:
        seen = set(); st = []
        for n, m in mod.items():
            if f2(m) == F and ist(m):
                for d in deps.get(n, ()):
                    if isb(mod[d]) and d not in seen: seen.add(d); st.append(d)
        while st:
            x = st.pop()
            for d in deps.get(x, ()):
                if isb(mod[d]) and d not in seen: seen.add(d); st.append(d)
        for d in seen: users[d].add(F)
    L = ['# %s の宣言は、%s のどのフォルダのために在るか（%s）\n' % (base, topn, ed)]
    bf = sorted({f2(m) for m in mod.values() if isb(m)})
    L.append('| フォルダ | 宣言 | 届かない | 使い手 1 | 2〜3 | 4〜7 | 8 以上 | 使い手が一つのものの内訳 |\n|---|---:|---:|---:|---:|---:|---:|---|')
    rows = []
    for B in bf:
        ds = [n for n, m in mod.items() if f2(m) == B and n in shown]
        k = collections.Counter(); one = collections.Counter()
        for d in ds:
            u = users.get(d, ())
            c = len(u)
            k['0' if c == 0 else '1' if c == 1 else '2-3' if c <= 3 else '4-7' if c <= 7 else '8+'] += 1
            if c == 1: one[next(iter(u))] += 1
            rows.append((B, d, mod[d], c, ' '.join(sorted(x.split('.')[1] for x in u))))
        L.append('| %s | %d | %d | %d | %d | %d | %d | %s |' % (B, len(ds), k['0'], k['1'], k['2-3'], k['4-7'], k['8+'], '、'.join('%s %d' % (a.split('.')[1], b) for a, b in one.most_common(6))))
    tot = collections.Counter()
    for d, m in mod.items():
        if isb(m) and d in shown:
            u = users.get(d, ())
            tot[' '.join(sorted(x.split('.')[1] for x in u)) if len(u) <= 2 else '%d 個' % len(u)] += 1
    L.append('\n## 使い手の組（多い順、上位 25）\n')
    for a, b in tot.most_common(25): L.append('- %s：%d' % (a or '（届かない）', b))
    s = '\n'.join(L) + '\n'
    if out: open(out, 'w', encoding='utf-8').write(s)
    else: print(s)
    if tsv:
        with open(tsv, 'w', encoding='utf-8') as f:
            f.write('folder\tdecl\tmodule\tusers\twho\n')
            for r in rows: f.write('\t'.join(map(str, r)) + '\n')
if __name__ == '__main__':
    main()
