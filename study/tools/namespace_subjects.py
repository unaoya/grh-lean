#!/usr/bin/env python3
"""名前空間と主題の関係を、宣言の表から拾う（読むだけ）。フォルダを合わせる作業（名前空間の付け替え）の下調べ。

使い方：
  namespace_subjects.py <宣言の表.tsv> <モジュールの対応表.tsv> <出力のフォルダ> [--outer New]

- 宣言の表は `snapshot_decls.lean` の出力。
- モジュールの対応表：列「モジュール」「行き先の主題」「層」を持つ tsv（`study/drafts/combined-layout-2/module_map.tsv`）。
  表に無いモジュール（その後に、足された・動いたもの）は、同じフォルダ（無ければ、その上のフォルダ）のモジュールの
  多数の主題を当てる（列「主題の決め方」に「推定」と出す）。
- 見るのは、一番外の名前空間（既定 `New`）の直下の成分 `X`（`New.X` と `New.X.…`）。private は、利用者が書いた
  名前で数える。自動生成は数えない。

出すもの：
  namespaces.tsv   `X` ごとに：持ち主（`New.X` という宣言が在れば、その種類・モジュール・主題）、中の宣言の数、
                   主題ごとの内訳、またがる主題の数。
  spanning.tsv     二つ以上の主題にまたがる `X` だけ（多い順）。持ち主の無い名前空間（使い道で付けた名前）と、
                   持ち主の在る名前空間（構造体・述語に、外の主題が補題を足している）を、列で分ける。
  collisions.tsv   持ち主の宣言 `New.X` の主題と、`New.X.…` の中の宣言の主題が違う組（宣言ごと）。`rename_namespace.py`
                   の `--no-follow`（無関係な名前空間）・`--follow`（本当に、その定義に付く補題）を決める材料。
                   列「主張に持ち主が現れる」は、表示した型（300 字まで）に `New.X` が現れるか（目安。切り詰めのため、
                   「いいえ」は当てにならない）。
  subjects.tsv     主題ごとに：モジュールの数、宣言の数、その主題の宣言が入っている名前空間 `X` の数、
                   ほかの主題と分け合う `X` の数。
"""
import argparse
import collections
import csv
import os
import re

csv.field_size_limit(10 ** 9)
INTERNAL = re.compile(r'(^|\.)(_|match_\d|proof_\d|eq_\d|unfold_\d|sizeOf_spec|congr_simp|rec$|recOn$|casesOn$|noConfusion)')


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('decls')
    ap.add_argument('module_map')
    ap.add_argument('outdir')
    ap.add_argument('--outer', default='New')
    a = ap.parse_args()
    outer = a.outer

    subj = {}
    for r in csv.DictReader(open(a.module_map, encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE):
        subj[r['モジュール']] = (r['層'].split('（')[0] + ' / ' + r['行き先の主題'])
    by_folder = collections.defaultdict(collections.Counter)
    for m, s in subj.items():
        p = m.split('.')
        for i in range(1, len(p)):
            by_folder['.'.join(p[:i])][s] += 1
    guessed = set()

    def subject(m):
        if m in subj:
            return subj[m]
        p = m.split('.')
        for i in range(len(p) - 1, 0, -1):
            c = by_folder.get('.'.join(p[:i]))
            if c:
                guessed.add(m)
                return c.most_common(1)[0][0]
        guessed.add(m)
        return '?'

    user = lambda n: re.sub(r'^_private\..*?\.0\.', '', n)
    rows = []
    for r in csv.DictReader(open(a.decls, encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE):
        n = user(r['name'])
        if r['auto'] != 'false' and not (r['name'].startswith('_private.') and not INTERNAL.search(n)):
            continue
        if n.startswith(outer + '.'):
            rows.append((n, r['module'], r['kind'], r['type_pp']))
    owner = {n: (m, k) for n, m, k, _ in rows if n.count('.') == 1}
    members = collections.defaultdict(list)
    for n, m, k, pp in rows:
        p = n.split('.')
        if len(p) > 2:
            members[p[1]].append((n, m, pp))
    os.makedirs(a.outdir, exist_ok=True)

    def write(name, head, data):
        with open(os.path.join(a.outdir, name), 'w', encoding='utf-8') as f:
            f.write('\t'.join(head) + '\n')
            for d in data:
                f.write('\t'.join(str(x) for x in d) + '\n')

    ns_rows, span_rows, col_rows = [], [], []
    per_subject = collections.defaultdict(lambda: [set(), 0, set(), set()])
    for n, m, k, _ in rows:
        s = subject(m)
        per_subject[s][0].add(m)
        per_subject[s][1] += 1
    for x, ms in sorted(members.items(), key=lambda kv: -len(kv[1])):
        full = f'{outer}.{x}'
        c = collections.Counter(subject(m) for _, m, _ in ms)
        own = owner.get(full)
        own_s = subject(own[0]) if own else ''
        allsub = set(c) | ({own_s} if own else set())
        breakdown = '；'.join(f'{s}:{k}' for s, k in c.most_common())
        ns_rows.append((x, own[1] if own else '（持ち主なし）', own[0] if own else '', own_s, len(ms), len(allsub), breakdown))
        for s in c:
            per_subject[s][2].add(x)
            if len(allsub) > 1:
                per_subject[s][3].add(x)
        if len(allsub) > 1:
            span_rows.append((x, '持ち主あり' if own else '持ち主なし', own_s, len(ms), len(allsub), breakdown))
        if own:
            pat = re.compile(r"(?<![A-Za-z0-9_.'])" + re.escape(full) + r"(?![A-Za-z0-9_.'])")
            for n, m, pp in ms:
                if subject(m) != own_s:
                    col_rows.append((full, own[1], own_s, n, m, subject(m), 'はい' if pat.search(pp) else 'いいえ（目安）'))
    write('namespaces.tsv', ['名前空間', '持ち主の種類', '持ち主のモジュール', '持ち主の主題', '中の宣言', '主題の数', '主題ごとの内訳'], ns_rows)
    write('spanning.tsv', ['名前空間', '持ち主', '持ち主の主題', '中の宣言', '主題の数', '主題ごとの内訳'],
          sorted(span_rows, key=lambda r: (-r[4], -r[3])))
    write('collisions.tsv', ['持ち主', '持ち主の種類', '持ち主の主題', '中の宣言', 'そのモジュール', 'その主題', '主張に持ち主が現れる'], col_rows)
    write('subjects.tsv', ['主題', 'モジュール', '宣言', '入っている名前空間', 'ほかの主題と分け合う名前空間'],
          sorted(((s, len(v[0]), v[1], len(v[2]), len(v[3])) for s, v in per_subject.items()), key=lambda r: r[0]))
    direct = sum(1 for n, *_ in rows if n.count('.') == 1)
    print(f'{outer}. の下の宣言 {len(rows)}（直下 {direct}、名前空間の中 {len(rows) - direct}）、名前空間 {len(members)}')
    print(f'二つ以上の主題にまたがる名前空間 {len(span_rows)}（持ち主なし {sum(r[1] == "持ち主なし" for r in span_rows)}、'
          f'持ち主あり {sum(r[1] == "持ち主あり" for r in span_rows)}）')
    print(f'持ち主と主題が違う、中の宣言 {len(col_rows)}（持ち主 {len(set(r[0] for r in col_rows))} 個）')
    print(f'主題を推定したモジュール {len(guessed)}')


if __name__ == '__main__':
    main()
