#!/usr/bin/env python3
"""ある定数（既定 `New.Data`）を型で取る宣言ごとに、使い手がどこに在るかを数える（配置の整理の、移せるかの判定に）。

使い方：data_subject_users.py <表のフォルダ> <出力.tsv> --exits <出口の宣言…> [--app New.Application] [--const New.Data]
                              [--lane <持ち場>] [--rounds <出力のフォルダ>] [--outside <モジュールの頭…>]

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
- `--rounds DIR` を付けると、列「はがす回」「private」「持ち場」を足し、DIR に、持ち場ごとの一覧 round-<持ち場>.tsv を書く。
  はがす回：主題のモジュールに使い手が無い宣言が第 1 回。使い手（定数を取る宣言）が全部、第 k 回までに移っていれば、
  第 k+1 回（＝ 1 + 主題の使い手の回の最大）。出口に近い側から、この順に移せば、移した後に主題のファイルに使い手が残らない。
  使い手に、定数を取らない宣言が在るもの、それを通ってしか上に届かないものは「止」（先に、その使い手を直す）。
  出口・共有のモジュールに在るものは 0。自動生成の宣言は、使い手としては数え、一覧には出さない。
  一覧の列「いま移せる」：その持ち場の宣言のうち、使い手が、出口・共有のモジュールか、同じく移せる同じ持ち場の宣言だけ
  のもの（ほかの持ち場が移るのを待たずに、ひとかたまりで移せる）。持ち場 × 回の数を、標準出力に。
- `--outside P…`：P で始まるモジュール（例 New.NumberTheory.DataExistence）を、持ち場によらず「対象外」に数える
  （Data の定義・存在の側。共有のファイルへ移す対象でないもの）。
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
    ap.add_argument('--rounds')
    ap.add_argument('--outside', nargs='*', default=[])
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
            if d in takes and d != r['name']:
                users[d].add(r['name'])
    rnd = {}
    if a.rounds:
        import os
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        from data_files_by_lane import lane as lane0
        lane = lambda m: '対象外' if any(m.startswith(p) for p in a.outside) else lane0(m)
        INF = 10 ** 6
        for d0 in takes:
            stack = [d0]
            while stack:
                d = stack[-1]
                if d in rnd:
                    stack.pop(); continue
                if place(info[d]['module']) != '主題':
                    rnd[d] = 0; stack.pop(); continue
                su = [u for u in users[d] if place(info[u]['module']) == '主題']
                if any(u not in takes for u in su):
                    rnd[d] = INF; stack.pop(); continue
                todo = [u for u in su if u not in rnd]
                if todo:
                    stack.extend(todo); continue
                rnd[d] = min(INF, 1 + max((rnd[u] for u in su), default=0)); stack.pop()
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
        f.write('宣言\tモジュール\t種類\t在る場所\t直に使う出口\t出口の使い手\t共有の使い手\t同じ・D 版\t同じ・一般\tほかの主題・D 版\tほかの主題・一般\t主題の使い手のモジュール' + (f'\t{a.lane} の中で閉じる' if a.lane else '')
                + ('\tはがす回\tprivate\t持ち場' if a.rounds else '') + '\n')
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
                                                + ((int(d in closed),) if a.lane else ())
                                                + ((('止' if rnd[d] >= 10 ** 6 else rnd[d]), info[d]['private'], lane(m)) if a.rounds else ())) + '\n')
    print(f'{a.const} を型で取る宣言 {len(taking)}：' + '、'.join(f'{k} {v}' for k, v in cnt.items()))
    print(f'主題に在り、主題の使い手（同じモジュール＋ほかの主題）が 0：{free}')
    if a.rounds:
        os.makedirs(a.rounds, exist_ok=True)
        tab = collections.Counter(); per = collections.defaultdict(list)
        now = set()   # いま移せる：持ち場ごとに、使い手が出口・共有か、同じく移せる同じ持ち場の宣言だけ
        for l0 in {lane(info[d]['module']) for d in takes}:
            cl = {d for d in takes if place(info[d]['module']) == '主題' and lane(info[d]['module']) == l0 and rnd[d] < 10 ** 6}
            while True:
                bad = {d for d in cl if any(u not in cl and place(info[u]['module']) == '主題' for u in users[d])}
                if not bad:
                    break
                cl -= bad
            now |= cl
        for d in taking:
            m = info[d]['module']
            if place(m) != '主題':
                continue
            k = '止' if rnd[d] >= 10 ** 6 else rnd[d]
            tab[(lane(m), k)] += 1; per[lane(m)].append((k if k != '止' else 10 ** 6, m, int(info[d]['line'] or 0), d, info[d]['kind'], info[d]['private'], int(d in now)))
            tab[(lane(m), 'いま')] += int(d in now)
        ks = sorted({k for _, k in tab if k not in ('止', 'いま')}) + (['止'] if any(k == '止' for _, k in tab) else [])
        ls = sorted({l for l, _ in tab})
        print('持ち場＼はがす回\t' + '\t'.join(str(k) for k in ks) + '\t計\tいま持ち場の中で移せる')
        for l in ls:
            print(l + '\t' + '\t'.join(str(tab[(l, k)]) for k in ks) + f'\t{sum(tab[(l, k)] for k in ks)}' + f"\t{tab[(l, 'いま')]}")
        print('計\t' + '\t'.join(str(sum(tab[(l, k)] for l in ls)) for k in ks)
              + f"\t{sum(tab[(l, k)] for l in ls for k in ks)}\t{sum(tab[(l, 'いま')] for l in ls)}")
        for l, rs in per.items():
            with open(os.path.join(a.rounds, f'round-{l}.tsv'), 'w', encoding='utf-8') as f:
                f.write('はがす回\tいま移せる\tモジュール\t行\t宣言\t種類\tprivate\n')
                for k, m, ln, d, kd, pv, nw in sorted(rs):
                    f.write(f"{'止' if k >= 10 ** 6 else k}\t{nw}\t{m}\t{ln}\t{d}\t{kd}\t{pv}\n")
    if a.lane:
        own = [d for d in taking if place(info[d]['module']) == '主題' and lane(info[d]['module']) == a.lane]
        print(f'持ち場 {a.lane} の主題のモジュールに在る {len(own)}、そのうち {a.lane} の中で閉じる {len(closed)}')
        per = collections.Counter(info[d]['module'] for d in own); pc = collections.Counter(info[d]['module'] for d in closed)
        for m in sorted(per):
            print(f'  {m}\t{pc[m]}/{per[m]}')


if __name__ == '__main__':
    main()
