#!/usr/bin/env python3
"""合流のぶつかりのうち、import の行だけのものを、機械で解く。監視のチャットの道具。

使い方（まとめの写しで、`git merge` がぶつかって止まっている時に）：
  resolve_import_conflicts.py <リポジトリ> [--src src] [--apply]

ぶつかっているファイル（`git diff --name-only --diff-filter=U`）のそれぞれについて、ぶつかりの塊を見る。
塊の両側が、import の行（と空行）だけなら、両側の行を合わせ（こちら側の順を先に、向こう側にしか無い行を
後ろに）、そのうち、作業ツリーに在るモジュールを読む行だけを残す（二つのレーンが、別々のモジュールを
動かした時、古い名前の行は、どちらかの側に残るが、ファイルが無いので落ちる）。同じモジュールの行が
重なれば、注釈（`-- shake: keep` など）の付いた方を残す。
import でない行を含む塊は、解かない（ファイルと、塊の行数を出す）。`--apply` を付けると、全部の塊が
解けたファイルだけ、書き換えて `git add` する。コミットはしない。
終了コード：解けなかったファイルの数。
"""
import argparse, os, re, subprocess, sys

OWN_ROOTS = {'New', 'Lib', 'Foundations', 'NumberTheory', 'Representations', 'AutomorphicTheory',
             'GaloisRepresentations', 'KeyTheorems', 'LiftTower', 'MainProof'}   # 本体の第一層（code-quality.md 7.6）

IMP = re.compile(r'^(?:public\s+|private\s+)?(?:meta\s+)?import(?:\s+all)?\s+([A-Za-z0-9_.«»]+)')


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('repo')
    ap.add_argument('--src', default='src')
    ap.add_argument('--apply', action='store_true')
    a = ap.parse_args()
    src = os.path.join(a.repo, a.src)
    mods = set()
    for d, _, fs in os.walk(src):
        for f in fs:
            if f.endswith('.lean'):
                mods.add(os.path.relpath(os.path.join(d, f), src)[:-5].replace(os.sep, '.'))
    st = subprocess.run(['git', '-C', a.repo, 'status', '--porcelain'], capture_output=True, text=True).stdout.split('\n')
    conf = [(l[:2], l[3:]) for l in st if l[:2] in ('UU', 'AA', 'UD', 'DU', 'AU', 'UA', 'DD')]
    files = [f for c, f in conf if c == 'UU']
    unresolved = 0
    for c, f in conf:
        if c != 'UU':   # 片方が消した・両方が足した、などは、機械では解かない
            print(f'{f}: ぶつかりの種類 {c}（両方が中身を変えた、ではない）。解かない'); unresolved += 1
    for f in files:
        p = os.path.join(a.repo, f)
        if not os.path.exists(p):
            print(f'{f}: ファイルが無い（片方が消した）。解かない'); unresolved += 1; continue
        lines = open(p, encoding='utf-8').read().split('\n')
        out, i, ok, n = [], 0, True, 0
        while i < len(lines):
            if lines[i].startswith('<<<<<<< '):
                try:
                    m = next(j for j in range(i, len(lines)) if lines[j].startswith('======='))
                    e = next(j for j in range(m, len(lines)) if lines[j].startswith('>>>>>>> '))
                except StopIteration:
                    ok = False; break
                ours = [l for l in lines[i + 1:m] if not l.startswith('|||||||')]
                theirs = lines[m + 1:e]
                both = ours + theirs
                if not all(l.strip() == '' or IMP.match(l) for l in both):
                    print(f'{f}: import でない行を含む塊（こちら {len(ours)} 行、向こう {len(theirs)} 行）。解かない')
                    ok = False; break
                seen, merged = {}, []
                for l in both:
                    g = IMP.match(l)
                    if not g:
                        continue
                    mod = g.group(1)
                    if mod.split('.')[0] in OWN_ROOTS and mod not in mods:
                        continue
                    if mod in seen:
                        if '--' in l and '--' not in merged[seen[mod]]:
                            merged[seen[mod]] = l
                        continue
                    seen[mod] = len(merged); merged.append(l)
                out += merged; n += 1; i = e + 1
            else:
                out.append(lines[i]); i += 1
        if not ok:
            unresolved += 1; continue
        if n == 0:
            print(f'{f}: ぶつかりの印が無い。解かない'); unresolved += 1; continue
        print(f'{f}: import の塊 {n} 個を解いた' + ('' if a.apply else '（--apply で書く）'))
        if a.apply:
            tmp = p + '.tmp-resolve'
            open(tmp, 'w', encoding='utf-8').write('\n'.join(out)); os.replace(tmp, p)
            subprocess.run(['git', '-C', a.repo, 'add', f])
    print(f'ぶつかっているファイル {len(conf)}、解けなかった {unresolved}')
    sys.exit(min(unresolved, 100))


if __name__ == '__main__':
    main()
