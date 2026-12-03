#!/usr/bin/env python3
"""出どころの注釈（`Source: …` の行）を、表から、ファイルの冒頭の注釈に入れる。

使い方：
  apply_sources.py <リポジトリ> <表.tsv> [<表.tsv> …] [--dry]

表：見出し `file<TAB>source<TAB>line<TAB>basis`。`file` はリポジトリからの相対パス、`line` は入れる文（`Source:` から始まる）。
- 冒頭の注釈（最初の `/-! … -/`）の `## Relation to the literature` の節の、最初の行に入れる。節が無ければ、注釈の
  終わりに節を足す。冒頭の注釈が無ければ、`public section` の行の前に作る。
- もう `Source:` の行が在るファイルは、触らない（一覧に出す。表の分類と違う時は、違いも出す）。
- 文は、100 字で折り返す。
"""
import csv
import re
import sys
import textwrap

H = '## Relation to the literature\n'


def main():
    args = [a for a in sys.argv[1:] if a != '--dry']
    dry = '--dry' in sys.argv
    repo, tables = args[0], args[1:]
    done = kept = 0
    for tb in tables:
        for r in csv.DictReader(open(tb, encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE):
            p = repo.rstrip('/') + '/' + r['file']
            s = open(p, encoding='utf-8').read()
            head = re.search(r'/-!.*?-/', s, flags=re.S)
            old = re.search(r'^Source: ([a-z ]+)\.', head.group(0) if head else '', flags=re.M)
            if old:
                kept += 1
                if old.group(1) != r['source']:
                    print(f'もう在る（{old.group(1)}）。表は {r["source"]}：{r["file"]}')
                continue
            line = '\n'.join(textwrap.wrap(r['line'].strip(), 100, break_long_words=False, break_on_hyphens=False))
            if head and H in head.group(0):
                i = s.index(H) + len(H)
                rest = s[i:].lstrip('\n')
                s = s[:i] + '\n' + line + '\n' + ('\n' if not rest.startswith('-/') else '') + rest
            elif head:
                j = head.end() - 2
                s = s[:j].rstrip() + '\n\n' + H + '\n' + line + '\n' + s[j:]
            else:
                m = re.search(r'^(@\[expose\] )?public section', s, flags=re.M)
                if not m:
                    print(f'冒頭の注釈も `public section` も無い：{r["file"]}')
                    continue
                s = s[:m.start()] + '/-!\n' + H + '\n' + line + '\n-/\n\n' + s[m.start():]
            done += 1
            if not dry:
                open(p, 'w', encoding='utf-8').write(s)
    print(f'入れた {done}、もう在ったので触らなかった {kept}')


if __name__ == '__main__':
    main()
