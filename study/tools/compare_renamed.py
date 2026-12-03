#!/usr/bin/env python3
"""名前の付け替えの前後の、宣言の表を照らし合わせる（読むだけ）。

使い方：
  compare_renamed.py <前の表.tsv> <後の表.tsv> <接頭辞の表（old<TAB>new）>

- 前の表は、`snapshot_decls.lean` に、三つ目の引数として同じ接頭辞の表を渡して出したもの（指紋の中の定数名が、
  もう付け替えてある。名前の列は、元のまま）。後の表は、付け替えた後の版から、ふつうに出したもの。
- 前の表の名前の列を、接頭辞の表で付け替え（private な名前・自動生成の名前は、利用者の書いた部分に当てる）、
  後の表と、名前の集合、モジュール、種類、型の指紋、値の指紋を比べる。表示した型の指紋（pp_fp）は、名前が
  入るので、比べない。
終了コード：違いの数（0 なら、付け替えの前後で、宣言は名前を除いて同じ）。
"""
import csv
import re
import sys

csv.field_size_limit(10 ** 9)


def main():
    before, after, pre = sys.argv[1:4]
    pm = [l.rstrip('\n').split('\t') for l in open(pre, encoding='utf-8') if '\t' in l]
    pmap = dict(pm)

    def ren(name):
        # private・自動生成の名前は、利用者が書いた部分（`….<数字>.` の後ろ）に当てる。一番長く一致する接頭辞を使う
        m = re.match(r'^(.*\.\d+\.)(.*)$', name) if name.startswith('_private.') else None
        head, u = (m.group(1), m.group(2)) if m else ('', name)
        parts = u.split('.')
        for i in range(len(parts), 0, -1):
            q = '.'.join(parts[:i])
            if q in pmap:
                return head + pmap[q] + u[len(q):]
        return name
    rd = lambda p: list(csv.DictReader(open(p, encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE))
    B, A = rd(before), rd(after)
    b = {}
    changed = 0
    for r in B:
        n = ren(r['name'])
        changed += n != r['name']
        b[n] = r
    a = {r['name']: r for r in A}
    bad = 0
    only_b = sorted(set(b) - set(a))
    only_a = sorted(set(a) - set(b))
    for n in only_b[:20]:
        print('前にだけ在る：', n, '（元の名前', b[n]['name'], '）')
    for n in only_a[:20]:
        print('後にだけ在る：', n)
    bad += len(only_b) + len(only_a)
    diff = {k: 0 for k in ('module', 'kind', 'type_fp', 'value_fp')}
    shown = 0
    for n in set(a) & set(b):
        for k in diff:
            if a[n][k] != b[n][k]:
                diff[k] += 1
                if shown < 20:
                    print(f'違う（{k}）：{n}：{b[n][k]} → {a[n][k]}')
                    shown += 1
    bad += sum(diff.values())
    print(f'前 {len(B)}、後 {len(A)}、名前が付け替わった行 {changed}（自動生成・private を含む）')
    print(f'前にだけ {len(only_b)}、後にだけ {len(only_a)}、違い：' + '、'.join(f'{k} {v}' for k, v in diff.items()))
    sys.exit(min(bad, 255))


if __name__ == '__main__':
    main()
