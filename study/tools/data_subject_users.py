#!/usr/bin/env python3
"""ある定数（既定 `New.Data`）を型で取る宣言ごとに、使い手がどこに在るかを数える（配置の整理の、移せるかの判定に）。

使い方：data_subject_users.py <表のフォルダ> <出力.tsv> --exits <出口の宣言…> [--app New.Application] [--const New.Data]
                              [--lane <持ち場>]

- 表は dump_decls.lean の decls.decls.tsv・decls.deps.tsv。
- 「使い手」は、その宣言を型か値で直に参照する宣言（自動生成の宣言は、在るモジュールで数える）。
- 使い手のモジュールを四つに分ける：
    出口    --exits に渡した宣言の在るモジュール
    共有    --app で始まるモジュール
    同じ    その宣言と同じモジュール
    主題    それ以外
  主題と同じは、さらに、使い手自身が定数を型で取るか（D 版）、取らないか（一般）で分ける。
- 出力の列：宣言、モジュール、種類、在る場所（出口／共有／主題）、直に使う出口のモジュール、
  出口の使い手の数、共有の使い手の数、同じモジュールの D 版の使い手の数、同じモジュールの一般の使い手の数、
  ほかの主題のモジュールの D 版の使い手の数、ほかの主題のモジュールの一般の使い手の数、主題の使い手のモジュール。
- `--lane X` を付けると、列「X の中で閉じる」を足す：持ち場 X（data_files_by_lane.lane）の主題のモジュールに在り、
  使い手が、出口・共有のモジュールか、同じく閉じている X の宣言だけ（＝ひとかたまりで共有のファイルへ移しても、
  ほかの持ち場の主題のファイルに使い手が残らない）なら 1。モジュールごとの数を、標準出力に。
- 標準出力：在る場所ごとの宣言の数と、「主題に在り、主題の使い手（同じ＋ほか）が 0」の数。
"""
import argparse, collections, csv, sys
csv.field_size_limit(10 ** 9)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('tables'); ap.add_argument('out')
    ap.add_argument('--exits', nargs='+', required=True)
    ap.add_argument('--app', default='New.Application'); ap.add_argument('--const', default='New.Data')
    ap.add_argument('--lane')
    a = ap.parse_args()
    rd = lambda p: csv.DictReader(open(p, encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE)
    info = {r['name']: r for r in rd(a.tables + '/decls.decls.tsv')}
    deps = list(rd(a.tables + '/decls.deps.tsv'))
    missing = [e for e in a.exits if e not in info]
    if missing:
        sys.exit('表に無い出口：' + ' '.join(missing))
    exit_mods = {info[e]['module'] for e in a.exits}
    takes = {r['name'] for r in deps if r['name'] in info and a.const in r['type_deps'].split()}
    taking = {n for n in takes if info[n]['internal'] == '0'}

    def place(m):
        return '出口' if m in exit_mods else '共有' if m.startswith(a.app) else '主題'

    users = collections.defaultdict(set)
    for r in deps:
        if r['name'] not in info:
            continue
        for d in set(r['type_deps'].split()) | set((r['value_deps'] or '').split()):
            if d in taking and d != r['name']:
                users[d].add(r['name'])
    closed = set()
    if a.lane:
        import os
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        from data_files_by_lane import lane
        closed = {d for d in taking if place(info[d]['module']) == '主題' and lane(info[d]['module']) == a.lane}
        while True:
            bad = {d for d in closed if any(u not in closed and place(info[u]['module']) == '主題' for u in users[d])}
            if not bad:
                break
            closed -= bad
    cnt = collections.Counter(); free = 0
    with open(a.out, 'w', encoding='utf-8') as f:
        f.write('宣言\tモジュール\t種類\t在る場所\t直に使う出口\t出口の使い手\t共有の使い手\t同じ・D 版\t同じ・一般\tほかの主題・D 版\tほかの主題・一般\t主題の使い手のモジュール' + (f'\t{a.lane} の中で閉じる' if a.lane else '') + '\n')
        for d in sorted(taking, key=lambda d: (info[d]['module'], int(info[d]['line'] or 0))):
            m = info[d]['module']; c = collections.Counter(); ex = set(); sub = set()
            for u in users[d]:
                um = info[u]['module']; dv = 'D 版' if u in takes else '一般'
                if um == m:
                    c['同じ・' + dv] += 1
                elif um in exit_mods:
                    c['出口'] += 1; ex.add(um)
                elif um.startswith(a.app):
                    c['共有'] += 1
                else:
                    c['ほか・' + dv] += 1; sub.add(um)
            if m in exit_mods and users[d]:
                ex.add(m) if c['同じ・D 版'] + c['同じ・一般'] else None
            p = place(m); cnt[p] += 1
            n_sub = c['ほか・D 版'] + c['ほか・一般'] + (c['同じ・D 版'] + c['同じ・一般'] if p == '主題' else 0)
            if p == '主題' and n_sub == 0:
                free += 1
            f.write('\t'.join(str(x) for x in (d, m, info[d]['kind'], p, ' '.join(sorted(ex)), c['出口'], c['共有'],
                                                 c['同じ・D 版'], c['同じ・一般'], c['ほか・D 版'], c['ほか・一般'], ' '.join(sorted(sub)))
                                                + ((int(d in closed),) if a.lane else ())) + '\n')
    print(f'{a.const} を型で取る宣言 {len(taking)}：' + '、'.join(f'{k} {v}' for k, v in cnt.items()))
    print(f'主題に在り、主題の使い手（同じモジュール＋ほかの主題）が 0：{free}')
    if a.lane:
        own = [d for d in taking if place(info[d]['module']) == '主題' and lane(info[d]['module']) == a.lane]
        print(f'持ち場 {a.lane} の主題のモジュールに在る {len(own)}、そのうち {a.lane} の中で閉じる {len(closed)}')
        per = collections.Counter(info[d]['module'] for d in own); pc = collections.Counter(info[d]['module'] for d in closed)
        for m in sorted(per):
            print(f'  {m}\t{pc[m]}/{per[m]}')


if __name__ == '__main__':
    main()
