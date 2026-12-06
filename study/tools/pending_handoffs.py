#!/usr/bin/env python3
"""レーンの報告から、まだ入っていない「またぐ付け替え」（verdict が "ready" で、差分 ```diff が在る節）を拾い、
当てる先のファイルの持ち主ごとに一覧にする（監視の道具）。

使い方：pending_handoffs.py <リポジトリの根> <出力のフォルダ>
- 読むもの：<根>/grh-par-{a..f}/REPORT_X.md。持ち主は data_files_by_lane.lane()（New/MainInequality は A）。
- 書くもの：<出力>/TO_<レーン>.md（受け手ごと。足した側、節の名前、当てる先のファイル、import の行だけかどうか）。
- 標準出力：受け手ごとの件数。import の行だけの差分（監視が合流の写しで入れるもの）は、別に並べる。
"""
import collections, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from data_files_by_lane import lane


def owner(path):
    m = path.replace('src/', '').replace('.lean', '').replace('/', '.')
    if m.startswith('New.MainInequality'):
        return 'C' if m.endswith('VolumeProductFormula') else 'A'
    return lane(m)


def main():
    root, out = sys.argv[1], sys.argv[2]
    os.makedirs(out, exist_ok=True)
    pend = collections.defaultdict(list); imports = []
    for x in 'ABCDEF':
        p = f'{root}/grh-par-{x.lower()}/REPORT_{x}.md'
        if not os.path.exists(p):
            continue
        t = open(p, encoding='utf-8').read()
        for sname in re.findall(r'\{"id": ?"([^"]+)", ?"verdict": ?"ready"', t):
            i = t.find('# ' + sname)
            if i < 0:
                continue
            js = [y for y in (t.find('\n## ', i + 5), t.find('\n### ', i + 5)) if y > 0]
            sec = t[i:min(js) if js else len(t)]
            for b in re.findall(r'```diff\n(.*?)```', sec, flags=re.S):
                files = re.findall(r'^\+\+\+ b/(\S+)', b, flags=re.M)
                changed = [l for l in b.split('\n') if l[:1] in '+-' and not l.startswith(('+++', '---'))]
                only_imports = bool(changed) and all(re.match(r'^[+-]\s*(public |private |meta )*import ', l) or l[1:].strip() == '' for l in changed)
                for f in files:
                    o = owner(f)
                    if o == x:
                        continue
                    (imports if only_imports else pend[o]).append((o, x, sname, f))
    for o in 'ABCDEF':
        rows = [r for r in pend.get(o, [])]
        with open(f'{out}/TO_{o}.md', 'w', encoding='utf-8') as f:
            f.write(f'# レーン {o} 宛ての、まだ入っていない付け替え（監視が、報告の "ready" から機械で拾った）\n\n')
            f.write('検査済みを取り込んだ区切りで、まとめて当てる。差分は、足した側の報告の写し（`../study/private/par/for-main/REPORT_<足した側>.md`）の、同じ名前の節。入れたら、id を報告に一行。\n\n')
            if not rows:
                f.write('いまは無い。\n')
            for _, x, s, fl in rows:
                f.write(f'- {x} の「{s}」 → `{fl}`\n')
        print(o, len(rows))
    print('import の行だけ（監視が入れる）：')
    for o, x, s, fl in imports:
        print(f'  {x} の「{s}」 → {fl}（持ち主 {o}）')


if __name__ == '__main__':
    main()
