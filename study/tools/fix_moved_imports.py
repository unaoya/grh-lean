#!/usr/bin/env python3
"""合流の後に、「無いモジュールを読んでいる import の行」を探し、直せるものを直す。監視のチャットの道具。

使い方：
  fix_moved_imports.py <リポジトリ> [--src src] [--apply]

二つのレーンが、同じ時に、片方はモジュールを動かし、片方は新しいファイルを書くと、新しいファイルに、動く前の
名前の import が残る（git は、ぶつかりとして検出しない）。この道具は、src の下の全部の .lean について、
import の先が在るかを調べる。無いものは、同じファイル名（最後の成分）のモジュールが、ちょうど一つ在れば、
それを行き先の候補として出す（二つ以上在る時は、元と同じ側＝New か Lib か＝のものが一つなら、それ）。`--apply` を付けると、候補が一つのものだけ、その行を書き換える。
候補が無い・二つ以上在るものは、出すだけで、変えない。終了コード：残った「無い import」の数（0 なら 0）。
"""
import argparse, os, re, sys

IMP = re.compile(r'^(?P<head>(?:public\s+|private\s+)?(?:meta\s+)?import(?:\s+all)?\s+)(?P<mod>(?:New|Lib|Foundations|NumberTheory|Representations|AutomorphicTheory|GaloisRepresentations|KeyTheorems|LiftTower|MainProof)\.[A-Za-z0-9_.«»]+)(?P<tail>.*)$')


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('repo')
    ap.add_argument('--src', default='src')
    ap.add_argument('--apply', action='store_true')
    a = ap.parse_args()
    src = os.path.join(a.repo, a.src)
    mods, byname = set(), {}
    for d, _, fs in os.walk(src):
        for f in fs:
            if f.endswith('.lean'):
                m = os.path.relpath(os.path.join(d, f), src)[:-5].replace(os.sep, '.')
                mods.add(m)
                byname.setdefault(m.split('.')[-1], []).append(m)
    left = 0
    for d, _, fs in os.walk(src):
        for f in fs:
            if not f.endswith('.lean'):
                continue
            p = os.path.join(d, f)
            lines = open(p, encoding='utf-8').read().split('\n')
            changed = False
            for i, l in enumerate(lines):
                g = IMP.match(l)
                if not g or g.group('mod') in mods:
                    continue
                cand = byname.get(g.group('mod').split('.')[-1], [])
                if len(cand) > 1:   # 同じ名前が複数在る時は、まず、後ろから一致する成分が一番多いもの（第一層だけ変わった移動）
                    old = g.group('mod').split('.')

                    def tail(c):
                        n = 0
                        for x, y in zip(reversed(c.split('.')), reversed(old)):
                            if x != y:
                                break
                            n += 1
                        return n
                    best = max(tail(c) for c in cand)
                    top = [c for c in cand if tail(c) == best]
                    if len(top) == 1 and best >= 2:
                        cand = top
                    else:           # それで決まらなければ、元と同じ第一層のものが一つなら、それ
                        same = [c for c in cand if c.split('.')[0] == old[0]]
                        if len(same) == 1:
                            cand = same
                rel = os.path.relpath(p, a.repo)
                if len(cand) == 1:
                    print(f'{rel}:{i + 1}: {g.group("mod")} → {cand[0]}' + ('（直した）' if a.apply else ''))
                    if a.apply:
                        lines[i] = g.group('head') + cand[0] + g.group('tail')
                        changed = True
                    else:
                        left += 1
                else:
                    print(f'{rel}:{i + 1}: {g.group("mod")} → 候補 {cand or "なし"}（直さない）')
                    left += 1
            if changed:
                tmp = p + '.tmp-fix'
                open(tmp, 'w', encoding='utf-8').write('\n'.join(lines))
                os.replace(tmp, p)
    print(f'残った「無い import」：{left}')
    sys.exit(min(left, 100))


if __name__ == '__main__':
    main()
