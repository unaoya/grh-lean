#!/usr/bin/env python3
"""ビルドの記録の「Ambiguous term」（短い名前が、二通りに読める）を、機械で直す。名前空間の付け替えの後に使う。

使い方：
  fix_ambiguous.py <ビルドの記録> <リポジトリ> <名前の対応表.tsv> [--record 直しの記録.tsv] [--dry]

エラーの文面の候補のうち、ちょうど一つが、付け替えた宣言（対応表の new の列）である時、その場所の短い名前を、
その宣言の完全な名前に書き直す（付け替えの前は、名前空間の中に居たので、そちらが優先されていた）。候補に、付け替えた
宣言が無い・二つ以上在る時は、直さずに、一覧に出す。直した行は、記録に足す（道具を当て直した後に、同じ直しを
`--replay` で当て直せる）。

  fix_ambiguous.py --replay <直しの記録.tsv> <リポジトリ>
"""
import csv
import re
import sys

csv.field_size_limit(10 ** 9)


_src = {}


def context_ns(repo, f, ln):
    """行 ln を含む宣言の名前空間（目安）。上へたどって、`_root_.A.B.c` の頭なら `A.B`、`-- declarations of` の行、
    `namespace A.B` の行。"""
    if f not in _src:
        _src[f] = open(repo.rstrip('/') + '/' + f, encoding='utf-8').read().split('\n')
    L = _src[f]
    stack = []
    for line in L[:ln]:
        m = re.match(r'^namespace (\S+)', line)
        if m:
            stack.append(m.group(1))
        elif re.match(r'^section\b', line):
            m2 = re.search(r'declarations of `([^`]+)`', line)
            stack.append('#' + (m2.group(1) if m2 else ''))
        elif re.match(r'^end\b', line) and stack:
            stack.pop()
    for i in range(ln - 1, -1, -1):
        m = re.match(r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|unsafe)\s+)*(?:theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(\S+)', L[i])
        if m:
            nm = m.group(1)
            if nm.startswith('_root_.'):
                return nm[len('_root_.'):].rsplit('.', 1)[0]
            break
    for x in reversed(stack):
        if x.startswith('#') and len(x) > 1:
            return x[1:]
    return '.'.join(x for x in stack if not x.startswith('#'))


def replay(rec, repo):
    n = bad = 0
    for line in open(rec, encoding='utf-8'):
        f, old, new = line.rstrip('\n').split('\t')
        p = repo.rstrip('/') + '/' + f
        t = open(p, encoding='utf-8').read()
        if old in t:
            open(p, 'w', encoding='utf-8').write(t.replace(old, new, 1))
            n += 1
        elif new not in t:
            bad += 1
    print(f'当て直した {n}、当たらなかった {bad}')


def main():
    if sys.argv[1] == '--replay':
        return replay(sys.argv[2], sys.argv[3])
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    log, repo, table = args[:3]
    dry = '--dry' in sys.argv
    rec = sys.argv[sys.argv.index('--record') + 1] if '--record' in sys.argv else None
    ours = set()
    for r in csv.DictReader(open(table, encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE):
        ours.add(r['new'])
    by_suffix = {}
    for n in ours:
        p = n.split('.')
        for i in range(len(p)):
            by_suffix.setdefault('.'.join(p[i:]), set()).add(n)
    L = open(log, encoding='utf-8', errors='replace').read().split('\n')
    fixes = {}
    skipped = []
    i = 0
    while i < len(L):
        m = re.match(r'^error: (src/\S+?):(\d+):(\d+): Ambiguous term', L[i])
        if not m:
            i += 1
            continue
        f, ln, col = m.group(1), int(m.group(2)), int(m.group(3))
        name = L[i + 1].strip() if i + 1 < len(L) else ''
        cands = []
        j = i + 3
        while j < len(L) and not re.match(r'^(error|warning|info|✔|✖|⚠|trace)', L[j]):
            if L[j].startswith('  ') and not L[j].startswith('   ') and L[j].strip():
                cands.append(L[j].strip().split()[0].lstrip('@'))
            j += 1
        i = j
        mine = set()
        for c in cands:
            c = c.rstrip(':')
            if c in ours:
                mine.add(c)
            elif c in by_suffix and len(by_suffix[c]) == 1 and (c == name or c.endswith('.' + name)):
                mine |= by_suffix[c]
        if len(mine) > 1:
            # その場所を含む宣言・名前空間の名前（上へたどって、最初に見つかる宣言の頭か namespace の行）に、
            # 一番長く前が一致する候補（付け替えの前は、内側の名前空間が優先されていた）
            ctx = context_ns(repo, f, ln)
            def score(c):
                a_, b_ = c.split('.'), ctx.split('.')
                k = 0
                while k < min(len(a_), len(b_)) and a_[k] == b_[k]:
                    k += 1
                return k
            best = max(score(c) for c in mine)
            top = [c for c in mine if score(c) == best]
            if best > 0 and len(top) == 1:
                mine = set(top)
        if len(mine) == 1:
            fixes[(f, ln, col)] = (name, next(iter(mine)))
        else:
            skipped.append((f, ln, col, name, cands))
    done = 0
    recs = []
    by_file = {}
    for (f, ln, col), v in fixes.items():
        by_file.setdefault(f, []).append((ln, col, v))
    for f, items in by_file.items():
        p = repo.rstrip('/') + '/' + f
        lines = open(p, encoding='utf-8').read().split('\n')
        for ln, col, (name, full) in sorted(items, reverse=True):
            s = lines[ln - 1]
            # 列は、符号位置（code point）で数える
            if s[col:col + len(name)] != name:
                k = s.find(name, max(0, col - 2))
                if k < 0:
                    skipped.append((f, ln, col, name, ['位置が合わない']))
                    continue
                col = k
            new = s[:col] + full + s[col + len(name):]
            recs.append((f, s, new))
            lines[ln - 1] = new
            done += 1
        if not dry:
            open(p, 'w', encoding='utf-8').write('\n'.join(lines))
    if rec and not dry and recs:
        with open(rec, 'a', encoding='utf-8') as h:
            for f, a, b in recs:
                if '\t' not in a and '\t' not in b:
                    h.write(f'{f}\t{a}\t{b}\n')
    print(f'直した {done}、直せなかった {len(skipped)}')
    for x in skipped[:12]:
        print('  直せない：', x[0], x[1], x[2], x[3], x[4][:3])


if __name__ == '__main__':
    main()
