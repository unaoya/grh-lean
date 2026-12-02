"""第一層のフォルダ（Lib.X、New.Y）の間の、宣言の単位の依存を数える。Lib と New を合わせて見る。読むだけ。

使い方：python3 -P -s study/tools/folder_matrix.py <版> [--out 出力.md]
  材料は study/data/<版>/decls.decls.tsv と decls.deps.tsv。ビルドは要らない。
出すもの：
  1. フォルダごとの宣言の数、モジュールの数、外から使われる宣言の数、使い手のフォルダ（辺の多い順）。
  2. 層：フォルダの間の向き（A が B を使う）を、輪をまとめてから下から並べたもの。輪になっているフォルダの組。
  3. フォルダの対ごとの辺の数（使う側 → 使われる側）。
自動生成・private の宣言は数えない。
"""
import csv, collections, sys, os
def top(m):
    p = m.split('.')
    if p[0] in ('Lib', 'New') and len(p) > 1:
        return p[0] + '.' + p[1]
    return p[0]
def main():
    ed = sys.argv[1]; out = None
    if '--out' in sys.argv: out = sys.argv[sys.argv.index('--out') + 1]
    D = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data', ed)
    mod = {}
    for r in csv.DictReader(open(os.path.join(D, 'decls.decls.tsv'), encoding='utf-8'), delimiter='\t'):
        if r['internal'] == '0' and not r['name'].startswith('_private'):
            mod[r['name']] = r['module']
    E = collections.Counter(); usedfrom = collections.defaultdict(set)
    for r in csv.DictReader(open(os.path.join(D, 'decls.deps.tsv'), encoding='utf-8'), delimiter='\t'):
        a = mod.get(r['name'])
        if not a: continue
        for d in set((r['type_deps'] + ' ' + r['value_deps']).split()):
            b = mod.get(d)
            if b and top(a) != top(b):
                E[(top(a), top(b))] += 1; usedfrom[d].add(top(a))
    nd = collections.Counter(top(m) for m in mod.values())
    nm = collections.Counter(top(m) for m in set(mod.values()))
    exported = collections.Counter(top(mod[d]) for d in usedfrom)
    F = sorted(nd)
    succ = {f: {b for (a, b) in E if a == f} for f in F}
    # 強連結成分（Tarjan）
    idx = {}; low = {}; st = []; on = set(); comps = []; c = [0]
    sys.setrecursionlimit(10000)
    def dfs(v):
        idx[v] = low[v] = c[0]; c[0] += 1; st.append(v); on.add(v)
        for w in succ[v]:
            if w not in idx: dfs(w); low[v] = min(low[v], low[w])
            elif w in on: low[v] = min(low[v], idx[w])
        if low[v] == idx[v]:
            comp = []
            while True:
                w = st.pop(); on.discard(w); comp.append(w)
                if w == v: break
            comps.append(sorted(comp))
    for f in F:
        if f not in idx: dfs(f)
    cid = {f: i for i, comp in enumerate(comps) for f in comp}
    level = {}
    def lv(i):
        if i in level: return level[i]
        level[i] = 0
        ds = {cid[w] for f in comps[i] for w in succ[f]} - {i}
        level[i] = 1 + max((lv(j) for j in ds), default=-1)
        return level[i]
    for i in range(len(comps)): lv(i)
    L = []
    L.append('# フォルダの間の依存（%s）\n' % ed)
    L.append('## 1. フォルダごと\n\n| フォルダ | 宣言 | モジュール | 外から使われる宣言 | 使い手（辺の数） |\n|---|---:|---:|---:|---|')
    for f in sorted(F, key=lambda f: (level[cid[f]], f)):
        us = sorted(((a, n) for (a, b), n in E.items() if b == f), key=lambda x: -x[1])
        L.append('| %s | %d | %d | %d | %s |' % (f, nd[f], nm[f], exported[f], '、'.join('%s %d' % u for u in us[:8]) + (' ほか %d' % (len(us) - 8) if len(us) > 8 else '')))
    L.append('\n## 2. 層（下から。同じ行は、輪になっている組）\n')
    for l in sorted(set(level.values())):
        L.append('- 層 %d：%s' % (l, '；'.join('｛' + '、'.join(comps[i]) + '｝' if len(comps[i]) > 1 else comps[i][0] for i in range(len(comps)) if level[i] == l)))
    L.append('\n## 3. 輪の中の辺（使う側 → 使われる側：辺の数）\n')
    for comp in comps:
        if len(comp) > 1:
            for a in comp:
                for b in comp:
                    if E.get((a, b)): L.append('- %s → %s：%d' % (a, b, E[(a, b)]))
    L.append('\n## 4. フォルダの対ごとの辺（多い順、上位 80）\n')
    for (a, b), n in E.most_common(80): L.append('- %s → %s：%d' % (a, b, n))
    s = '\n'.join(L) + '\n'
    if out: open(out, 'w', encoding='utf-8').write(s)
    else: print(s)
if __name__ == '__main__':
    main()
