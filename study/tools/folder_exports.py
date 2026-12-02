"""フォルダの中の宣言のうち、フォルダの外から直接使われているものを、ファイルごとに並べる。読むだけ。

使い方：python3 -P -s study/tools/folder_exports.py <版> <フォルダ（モジュール名の接頭辞）> [--out 出力.tsv]
例：python3 -P -s study/tools/folder_exports.py grh-snapshot New.JetEstimates
  材料は study/data/<版>/ の宣言の表と依存（depgraph.Graph）。ビルドは要らない。
出すもの：宣言ごとに、種類、ファイルと行、外で使う宣言の数、外で使う側のフォルダ（第二層まで）ごとの数。
  共有の補助の証明（`_proof_N`）だけを通る辺は除く。
"""
import argparse, collections, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import depgraph

def top2(m):
    return '.'.join(m.split('.')[:3])

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('edition'); ap.add_argument('folder'); ap.add_argument('--out')
    a = ap.parse_args()
    G = depgraph.Graph(a.edition, drop_shared_proofs=True)
    U = G.users()
    pre = a.folder
    inside = lambda m: m == pre or m.startswith(pre + '.')
    rows = []
    for d in G.nodes:
        info = G.decls[d]
        if not inside(info['module']):
            continue
        users = [u for u in U.get(d, ()) if not inside(G.decls[u]['module'])]
        if not users:
            continue
        c = collections.Counter(top2(G.decls[u]['module']) for u in users)
        rows.append((info['module'], int(info.get('line', 0) or 0), d, info.get('kind', ''), len(users), c))
    rows.sort()
    out = []
    cur = None
    for m, ln, d, k, n, c in rows:
        if m != cur:
            print(f'\n## {m}'); cur = m
        us = '、'.join(f'{x}:{y}' for x, y in c.most_common())
        print(f'- {d}（{k}、{ln} 行）← {n}：{us}')
        out.append('\t'.join([d, k, m, str(ln), str(n), us]))
    print(f'\n外から使われる宣言：{len(rows)}')
    if a.out:
        open(a.out, 'w').write('decl\tkind\tmodule\tline\tn_users\tuser_folders\n' + '\n'.join(out) + '\n')

if __name__ == '__main__':
    main()
