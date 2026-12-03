#!/usr/bin/env python3
"""Lean のソースの、注釈を除いた行数と、宣言の数を数える（読むだけ）。

使い方：
  code_size.py <src のフォルダ> [<src のフォルダ> ...] [--git <リポジトリ> <コミット> <パス>] [--by 1]

  例： code_size.py grh/src grh-par-verified/src
       code_size.py --git grh-par-verified cdb441ed src

数えるもの（第一層のフォルダごと＝`--by` の深さ、と合計）：
  files   .lean のファイルの数
  all     全部の行
  code    注釈（`--` の行末まで、入れ子の `/- … -/`、docstring）と空行を除いた行
  import  code のうち import の行（`public import`・`meta import` なども）
  decl    宣言の数（注釈を除いた後、行の頭の修飾を外して、次の語で始まる行）：
          theorem・lemma／def・abbrev・opaque／structure・class・inductive／instance／axiom

文字列の中の `--` と `/-` は注釈に数えない。宣言の数はソースの字面から数えるので、
`to_additive` などが作るもの、構造体の欄、自動生成のものは入らない（環境から数えた数より少ない）。
"""
import argparse
import collections
import os
import re
import subprocess
import sys

KINDS = {
    'theorem': 'thm', 'lemma': 'thm',
    'def': 'def', 'abbrev': 'def', 'opaque': 'def',
    'structure': 'type', 'class': 'type', 'inductive': 'type',
    'instance': 'inst', 'axiom': 'axiom',
}
MODS = r'(?:(?:private|protected|public|noncomputable|unsafe|partial|nonrec|scoped|local|meta)\s+)*'
ATTR = r'(?:@\[[^\]]*\]\s*)*'
DECL = re.compile(r'^\s*' + ATTR + MODS + ATTR + MODS + r'(theorem|lemma|def|abbrev|opaque|structure|class|inductive|instance|axiom)\b')
IMPORT = re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\b')


def strip_comments(s):
    out = []
    i, n, depth = 0, len(s), 0
    in_str = False
    while i < n:
        c = s[i]
        two = s[i:i + 2]
        if depth:
            if two == '/-':
                depth += 1
                i += 2
            elif two == '-/':
                depth -= 1
                i += 2
            else:
                if c == '\n':
                    out.append(c)
                i += 1
        elif in_str:
            out.append(c)
            if c == '\\' and i + 1 < n:
                out.append(s[i + 1])
                i += 2
                continue
            if c == '"':
                in_str = False
            i += 1
        elif two == '/-':
            depth = 1
            i += 2
        elif two == '--':
            while i < n and s[i] != '\n':
                i += 1
        elif c == '"':
            in_str = True
            out.append(c)
            i += 1
        elif c == "'" and i + 2 < n and (s[i + 2] == "'" or (s[i + 1] == '\\' and "'" in s[i + 2:i + 5])):
            j = s.index("'", i + 2) if s[i + 1] == '\\' else i + 2   # 文字のリテラル（'"' など）
            out.append(s[i:j + 1])
            i = j + 1
        else:
            out.append(c)
            i += 1
    return ''.join(out)


def measure(text):
    r = collections.Counter()
    r['files'] = 1
    r['all'] = text.count('\n') + (0 if text.endswith('\n') or not text else 1)
    for line in strip_comments(text).split('\n'):
        if not line.strip():
            continue
        r['code'] += 1
        if IMPORT.match(line):
            r['import'] += 1
            continue
        m = DECL.match(line)
        if m:
            r['decl'] += 1
            r[KINDS[m.group(1)]] += 1
    return r


def sources_dir(root):
    for d, ds, fs in os.walk(root):
        ds[:] = [x for x in ds if x != '.lake']
        for f in fs:
            if f.endswith('.lean'):
                p = os.path.join(d, f)
                yield os.path.relpath(p, root), open(p, encoding='utf-8').read()


def sources_git(repo, rev, path):
    names = subprocess.run(['git', '-C', repo, 'ls-tree', '-r', '--name-only', rev, '--', path],
                           capture_output=True, text=True, check=True).stdout.split('\n')
    for nm in names:
        if nm.endswith('.lean'):
            t = subprocess.run(['git', '-C', repo, 'show', f'{rev}:{nm}'], capture_output=True, text=True, check=True).stdout
            yield os.path.relpath(nm, path), t


COLS = ['files', 'all', 'code', 'import', 'decl', 'thm', 'def', 'type', 'inst', 'axiom']


def report(label, items, by):
    groups = collections.defaultdict(collections.Counter)
    for rel, text in items:
        parts = rel.split(os.sep)
        key = '/'.join(parts[:by]) if len(parts) > by else '(直下)'
        groups[key].update(measure(text))
    total = collections.Counter()
    for g in groups.values():
        total.update(g)
    print(f'# {label}')
    print('\t'.join(['group'] + COLS))
    for k in sorted(groups):
        print('\t'.join([k] + [str(groups[k][c]) for c in COLS]))
    print('\t'.join(['合計'] + [str(total[c]) for c in COLS]))
    print()


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('dirs', nargs='*')
    ap.add_argument('--git', nargs=3, action='append', default=[], metavar=('REPO', 'REV', 'PATH'))
    ap.add_argument('--by', type=int, default=1)
    a = ap.parse_args()
    if not a.dirs and not a.git:
        sys.exit(__doc__)
    for d in a.dirs:
        report(d, sources_dir(d), a.by)
    for repo, rev, path in a.git:
        report(f'{repo}@{rev}:{path}', sources_git(repo, rev, path), a.by)


if __name__ == '__main__':
    main()
