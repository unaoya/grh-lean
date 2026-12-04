#!/usr/bin/env python3
"""TeX の文書の、二つの版を比べる（並べ替え・整理の後の、機械的な照合）。

使い方:
  python3 study/tools/compare_tex_versions.py <前の版.tex | git の版:パス> <後の版.tex>
  例: python3 study/tools/compare_tex_versions.py HEAD:study/notes/mainInequality.tex study/notes/mainInequality.tex

見るもの: \\label（失われたもの・足したもの・重複）、定理類の環境（中身の文字列の集合が同じか）、
\\lean{} と \\src{}（失われたもの）、figure・tikzpicture・tabular・interpretation の数。
失われたものがあれば、終了コード 1。
"""
import re
import subprocess
import sys
from collections import Counter

ENVS = ['theorem', 'lemma', 'definition', 'proposition', 'corollary']


def read(spec):
    if ':' in spec and not spec.endswith('.tex') or (':' in spec and not __import__('os').path.exists(spec)):
        return subprocess.run(['git', 'show', spec], capture_output=True, text=True, check=True).stdout
    return open(spec, encoding='utf-8').read()


def envs(s):
    pat = r'\\begin\{(%s)\}.*?\\end\{\1\}' % '|'.join(ENVS)
    return sorted(m.group(0) for m in re.finditer(pat, s, re.S))


def main():
    if len(sys.argv) != 3:
        print(__doc__)
        sys.exit(2)
    old, new = read(sys.argv[1]), read(sys.argv[2])
    bad = False
    lab = lambda s: re.findall(r'\\label\{([^}]*)\}', s)
    lo, ln = set(lab(old)), set(lab(new))
    dup = sorted(k for k, v in Counter(lab(new)).items() if v > 1)
    print('\\label: 前 %d、後 %d、失われたもの %s、足したもの %s、重複 %s'
          % (len(lo), len(ln), sorted(lo - ln), sorted(ln - lo), dup))
    bad |= bool(lo - ln) or bool(dup)
    eo, en = envs(old), envs(new)
    print('定理類の環境: 前 %d、後 %d、中身の集合が同じ: %s' % (len(eo), len(en), eo == en))
    if eo != en:
        bad = True
        co, cn = Counter(eo), Counter(en)
        for e in list((co - cn).keys())[:5]:
            print('  前にだけ在る:', e[:120].replace('\n', ' '))
        for e in list((cn - co).keys())[:5]:
            print('  後にだけ在る:', e[:120].replace('\n', ' '))
    for k in ('lean', 'src'):
        f = lambda s: set(re.findall(r'\\%s\{([^}]*)\}' % k, s))
        lost = sorted(f(old) - f(new))
        print('\\%s: 前 %d、後 %d、失われたもの %s' % (k, len(f(old)), len(f(new)), lost))
        bad |= bool(lost)
    for k in ('figure', 'tikzpicture', 'tabular', 'longtable', 'interpretation'):
        print('%s: %d → %d' % (k, old.count(r'\begin{%s}' % k), new.count(r'\begin{%s}' % k)))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
