#!/usr/bin/env python3
"""Lean のモジュールを、対応表のとおりに移す（ファイルの移動と、import の付け替え）。

使い方：
  move_modules.py <リポジトリ> <対応表.tsv> [--src src] [--dry] [--docs] [--drop-hubs 一覧.txt]

対応表：一行に「いまのモジュール名<TAB>新しいモジュール名」。先頭の行が見出し（モジュール名でない）なら読み
飛ばす。`#` で始まる行と空行も読み飛ばす。例：
  New.UpperBound.Objects.Rows	New.ThetaLift.Rows

すること：
  1. 確かめる：いまのファイルが在る、新しい名前どうしが重ならない、新しいファイルが（移される予定のもの
     以外に）もう在る、ということが無い。一つでも当たれば、何も変えずに止まる。
  2. `git mv` でファイルを移す（入れ替わりや連鎖があってもよいように、いったん仮の名前を経由する）。
  3. src の下の全部の .lean と、リポジトリ直下の .lean、scripts/ の .lean で、import の行
     （`import`、`public import`、`private import`、`meta import`、`import all` の組み合わせ）の
     モジュール名を付け替える。
  4. `--docs` を付けると、注釈の中のバッククォートで囲んだモジュール名（`New.UpperBound.Objects.Rows`
     と、ちょうど一致するもの）も付け替える。宣言の名前の一部になっているものは触らない。
  5. `--drop-hubs 一覧.txt`：読み込み口のモジュール（一行に一つ）を消す。それを import している行は、
     その読み込み口が import していたモジュール（付け替えの後の名前）の行に置き換える。新しい名前が、消す
     読み込み口の名前と同じになってもよい（読み込み口を先に消してから移す）。同じ行が重なれば
     一つにする。自分自身を import することになる行は落とす。

`--dry` は、何をするかを出すだけで、何も変えない。コミットはしない（呼んだ側が、ビルドを通してから行う）。
import の順は並べ替えない。空になったフォルダは消す。
"""
import argparse
import os
import re
import subprocess
import sys

IMP = re.compile(r'^(?P<head>(?:public\s+|private\s+)?(?:meta\s+)?import(?:\s+all)?\s+)(?P<mod>[A-Za-z0-9_.«»]+)(?P<tail>\s*(?:--.*)?)$')


def path_of(src, mod):
    return os.path.join(src, *mod.split('.')) + '.lean'


def lean_files(repo, src):
    out = []
    for base in (os.path.join(repo, src), os.path.join(repo, 'scripts')):
        for d, _, fs in os.walk(base):
            if '.lake' in d.split(os.sep):
                continue
            out += [os.path.join(d, f) for f in fs if f.endswith('.lean')]
    out += [os.path.join(repo, f) for f in os.listdir(repo) if f.endswith('.lean')]
    return sorted(set(out))


def read_map(p):
    m = {}
    for i, line in enumerate(open(p, encoding='utf-8')):
        line = line.rstrip('\n')
        if not line.strip() or line.startswith('#'):
            continue
        c = line.split('\t')
        if len(c) < 2:
            sys.exit(f'{p}:{i + 1}: 列が足りない')
        a, b = c[0].strip(), c[1].strip()
        if i == 0 and not re.fullmatch(r'[A-Za-z0-9_.«»]+', a):
            continue
        if a in m and m[a] != b:
            sys.exit(f'{p}:{i + 1}: {a} の行き先が二つある')
        m[a] = b
    return m


def git(repo, *a):
    r = subprocess.run(['git', '-C', repo, *a], capture_output=True, text=True)
    if r.returncode:
        sys.exit(f'git {" ".join(a)} が失敗：{r.stderr.strip()}')
    return r.stdout


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('repo')
    ap.add_argument('table')
    ap.add_argument('--src', default='src')
    ap.add_argument('--dry', action='store_true')
    ap.add_argument('--docs', action='store_true')
    ap.add_argument('--drop-hubs')
    a = ap.parse_args()
    repo, src = a.repo, a.src
    mp = {k: v for k, v in read_map(a.table).items() if k != v}
    hubs = []
    if a.drop_hubs:
        hubs = [l.strip() for l in open(a.drop_hubs, encoding='utf-8') if l.strip() and not l.startswith('#')]

    # 1. 確かめ
    bad = []
    news = {}
    for old, new in mp.items():
        if not os.path.exists(os.path.join(repo, path_of(src, old))):
            bad.append(f'いまのファイルが無い：{old}')
        if new in news:
            bad.append(f'新しい名前が重なる：{new} ← {news[new]}、{old}')
        news[new] = old
    for new, old in news.items():
        if os.path.exists(os.path.join(repo, path_of(src, new))) and new not in mp and new not in hubs:
            bad.append(f'新しいファイルがもう在る：{new}（{old} の行き先）')
    for h in hubs:
        if h in mp:
            bad.append(f'読み込み口が対応表にもある：{h}')
        if not os.path.exists(os.path.join(repo, path_of(src, h))):
            bad.append(f'読み込み口のファイルが無い：{h}')
    if bad:
        print('\n'.join(bad))
        sys.exit(f'確かめに落ちた（{len(bad)} 件）。何も変えていない。')

    # 読み込み口が import しているもの（いまの名前のまま持つ。新しい名前が、消す読み込み口の名前と同じに
    # なるモジュールがあるので、開くかどうかは、いまの名前で決める）
    hub_imports = {}
    for h in hubs:
        mods = []
        for line in open(os.path.join(repo, path_of(src, h)), encoding='utf-8'):
            m = IMP.match(line.rstrip('\n'))
            if m:
                mods.append(m.group('mod'))
        hub_imports[h] = mods

    def expand(mod, seen=()):
        """いまの名前のモジュールを、新しい名前の並びにする。読み込み口は、その中身の import に開く
        （読み込み口が読み込み口を読んでいてもよい）。"""
        if mod not in hub_imports or mod in seen:
            return [mp.get(mod, mod)]
        out = []
        for x in hub_imports[mod]:
            out += expand(x, seen + (mod,))
        return out

    files = lean_files(repo, src)
    moved_path = {os.path.join(repo, path_of(src, o)): os.path.join(repo, path_of(src, n)) for o, n in mp.items()}
    hub_path = {os.path.join(repo, path_of(src, h)) for h in hubs}
    doc_pat = re.compile(r'`(' + '|'.join(re.escape(k) for k in sorted(mp, key=len, reverse=True)) + r')`') if (a.docs and mp) else None

    changed = 0
    lines_changed = 0
    for f in files:
        if f in hub_path:
            continue
        self_mod = None
        rel = os.path.relpath(f, os.path.join(repo, src))
        if not rel.startswith('..'):
            self_mod = rel[:-5].replace(os.sep, '.')
            self_mod = mp.get(self_mod, self_mod)
        s = open(f, encoding='utf-8').read()
        out = []
        seen_imports = set()
        n = 0
        for line in s.split('\n'):
            m = IMP.match(line)
            if m:
                mods = expand(m.group('mod'))
                new_lines = []
                for x in mods:
                    if x == self_mod:
                        continue
                    key = (re.sub(r'\s+', ' ', m.group('head')).strip(), x)
                    if key in seen_imports:
                        continue
                    seen_imports.add(key)
                    new_lines.append(f"{m.group('head')}{x}{m.group('tail') if len(mods) == 1 else ''}")
                if new_lines != [line]:
                    n += 1
                out += new_lines
            else:
                if doc_pat:
                    l2 = doc_pat.sub(lambda g: '`' + mp[g.group(1)] + '`', line)
                    if l2 != line:
                        n += 1
                    line = l2
                out.append(line)
        if n:
            changed += 1
            lines_changed += n
            if not a.dry:
                tmp = f + '.tmp-move'
                open(tmp, 'w', encoding='utf-8').write('\n'.join(out))
                os.replace(tmp, f)

    print(f'移すモジュール {len(mp)}、消す読み込み口 {len(hubs)}、import などを直すファイル {changed}（{lines_changed} 行）')
    if a.dry:
        for o, n in sorted(mp.items())[:20]:
            print(f'  {o} → {n}')
        if len(mp) > 20:
            print(f'  …ほか {len(mp) - 20}')
        return

    # 2. 移す（仮の名前を経由）
    tmp_of = {}
    for i, (o, n) in enumerate(sorted(mp.items())):
        op = path_of(src, o)
        tp = op + f'.moving{i}'
        git(repo, 'mv', op, tp)
        tmp_of[tp] = path_of(src, n)
    for h in hubs:   # 新しい名前が読み込み口の名前と同じになるモジュールがあるので、先に消す
        git(repo, 'rm', '-q', path_of(src, h))
    for tp, np_ in tmp_of.items():
        os.makedirs(os.path.dirname(os.path.join(repo, np_)), exist_ok=True)
        git(repo, 'mv', tp, np_)
    # 空のフォルダを消す
    for d, ds, fs in os.walk(os.path.join(repo, src), topdown=False):
        if not os.listdir(d):
            os.rmdir(d)
    print('済み。ビルドを通してから、コミットする。')


if __name__ == '__main__':
    main()
