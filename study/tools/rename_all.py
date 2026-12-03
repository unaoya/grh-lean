#!/usr/bin/env python3
"""多くの主題の宣言を、古い一番外の名前空間（`New`）から、主題ごとの名前空間へ、一度に付け替える。

使い方：
  rename_all.py <リポジトリ> --subjects <主題の表.tsv> --decls <付け替え前の宣言の表.tsv> --out-map <対応表.tsv>
                [--from New] [--src src] [--dry] [--map-only]

主題の表：一行に「モジュール名の接頭辞<TAB>名前空間」（例 `Foundations.PowerSeries<TAB>FormalSeries`）。ここに無い
モジュールの宣言は、付け替えない（持ち主に付いて行く場合を除く）。

名前の決まり（`code-quality.md` 7.6）：
- 宣言 `New.a.b.c` の途中の接頭辞 `New.a.b` が宣言（構造体・定義＝持ち主）なら、持ち主に付いて行く
  （持ち主の新しい名前 + `.c`。ほかの主題のファイルに在っても。ドットで引くため）。
- 持ち主が無ければ、その宣言の在るモジュールの主題の名前空間 `N` に：`N.a.b.c`。主題の名前と同じ名前空間は畳む
  （`New.N.x` → `N.x`）。畳んだ結果、名前がぶつかる時は、何も変えずに止まる。
- 自動生成の宣言は、親に付いて行く。

ソースの書き換え（ファイルごとに、`namespace`・`section`・`end` をたどる）：
- `namespace New` は、そのファイルの主題の名前空間 `N` に。中の `namespace X` は、行き先が `N.X` なら、そのまま。
  行き先が別の名前空間（持ち主に付く補題のかたまり）なら、外の名前空間をいったん閉じて、`namespace 持ち主.X` の
  区画として開き、終わりで、外を開き直す（間に `section` が在って閉じられない時は、`section` ＋宣言ごとの
  `_root_.` で書く）。
- 宣言の頭：その場所の名前空間で付く名前が、行き先の名前と違う時だけ、頭を書き直す（`_root_.行き先`）。
- 古い名前空間 `Q` を開いていた所（`namespace`、`open Q`、完全な名前で書いた宣言の頭）は、`Q` の中の宣言の行き先の
  名前空間のうち、そのファイルから見えるものを、`open` で補う。ファイルの頭（`public section` の次）に、見える主題の
  名前空間を `open` する一行を置く。
- 完全な名前（`New.a.b`、`_root_.New.a.b`）は、コードも注釈も、行き先の名前に。

出すもの：対応表（`old<TAB>new<TAB>module`）と、接頭辞の表（`<対応表>.prefix`。`snapshot_decls.lean` の三つ目の引数と、
`compare_renamed.py` に渡す）。字面で済まない所は、ビルドのエラーを見て、手で直す。
"""
import argparse
import csv
import os
import re
import sys

csv.field_size_limit(10 ** 9)
sys.setrecursionlimit(100000)
ID = r"A-Za-z0-9_'!?ª-￿"
INTERNAL = re.compile(r'(^|\.)(_|match_\d|proof_\d|eq_\d|unfold_\d|sizeOf_spec|congr_simp|rec$|recOn$|casesOn$|noConfusion)')
HEAD = re.compile(r'^(\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|unsafe|partial|public|meta)\s+)*'
                  r'(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|alias)\s+)([' + ID + r'.«»]+)')
IMPORT = re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import(?:\s+all)?\s+(\S+)', re.M)
EXTERNAL = ('Mathlib', 'Lean', 'Std', 'Batteries', 'Init', 'Aesop', 'Qq', 'Plausible', 'ProofWidgets', 'LeanSearchClient', 'ImportGraph')


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('repo')
    ap.add_argument('--subjects', required=True)
    ap.add_argument('--decls', required=True)
    ap.add_argument('--out-map', required=True)
    ap.add_argument('--from', dest='frm', default='New')
    ap.add_argument('--src', default='src')
    ap.add_argument('--dry', action='store_true')
    ap.add_argument('--map-only', action='store_true')
    a = ap.parse_args()
    frm = a.frm
    subj = [l.rstrip('\n').split('\t') for l in open(a.subjects, encoding='utf-8') if '\t' in l and not l.startswith('#')]
    subj.sort(key=lambda x: -len(x[0]))
    all_ns = {n for _, n in subj}

    def subject_ns(mod):
        for pre, n in subj:
            if mod == pre or mod.startswith(pre + '.'):
                return n
        return None

    user = lambda n: re.sub(r'^_private\..*?\.0\.', '', n)
    rows = list(csv.DictReader(open(a.decls, encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE))
    own = {}
    for r in rows:
        u = user(r['name'])
        if r['auto'] == 'false' or (r['name'].startswith('_private.') and not INTERNAL.search(u)):
            own[u] = r['module']

    def owner(n):               # 一番長い、宣言である接頭辞（自分を除く。一番外の成分だけのものは除く）
        p = n.split('.')
        for i in range(len(p) - 1, 1, -1):
            q = '.'.join(p[:i])
            if q in own:
                return q
        return None
    memo = {}

    def target(n):
        if n in memo:
            return memo[n]
        memo[n] = n
        if n.startswith(frm + '.'):
            q = owner(n)
            if q:
                memo[n] = target(q) + n[len(q):]
            else:
                N = subject_ns(own.get(n, ''))
                if N:
                    rest = n[len(frm):]
                    if rest == '.' + N or rest.startswith('.' + N + '.'):
                        rest = rest[len(N) + 1:]
                    memo[n] = N + rest
        return memo[n]
    ren = {n: target(n) for n in own if target(n) != n}
    clash = {}
    final = {target(n) for n in own}
    seen = {}
    for n in own:
        seen.setdefault(target(n), []).append(n)
    clash = {v: ns for v, ns in seen.items() if len(ns) > 1}
    for v, ns in sorted(clash.items())[:40]:
        print(f'  名前がぶつかる：{v} ← {ns}')
    if clash:
        sys.exit(f'名前がぶつかる組が {len(clash)} 在る。何も変えていない。')
    by_ns = {}
    for n in ren:
        by_ns[ren[n].split('.')[0]] = by_ns.get(ren[n].split('.')[0], 0) + 1
    print(f'付け替える宣言 {len(ren)}：' + '、'.join(f'{k} {v}' for k, v in sorted(by_ns.items(), key=lambda kv: -kv[1])))
    follow = sum(1 for n in ren if owner(n) and subject_ns(own[n]) != ren[n].split('.')[0])
    print(f'  うち、持ち主に付いて行って、ファイルの主題と違う名前空間に入るもの {follow}')
    if not a.dry:
        with open(a.out_map, 'w', encoding='utf-8') as f:
            f.write('old\tnew\tmodule\n')
            for n in sorted(ren):
                f.write(f'{n}\t{ren[n]}\t{own[n]}\n')
        with open(a.out_map + '.prefix', 'w', encoding='utf-8') as f:
            for n in sorted(ren):
                q = owner(n)
                if not (q and q in ren):
                    f.write(f'{n}\t{ren[n]}\n')
    if a.map_only:
        return

    srcdir = os.path.join(a.repo, a.src)
    files = []
    for d, ds, fs in os.walk(srcdir):
        ds[:] = [x for x in ds if x != '.lake']
        files += [os.path.join(d, f) for f in fs if f.endswith('.lean')]
    mod_of = lambda q: os.path.relpath(q, srcdir)[:-5].replace(os.sep, '.')
    text = {mod_of(q): open(q, encoding='utf-8').read() for q in files}
    imports = {m: set(IMPORT.findall(t)) for m, t in text.items()}
    cl = {}

    def closure(m):             # m が（間接に）読む、本体のモジュール（自分は除く）
        if m not in cl:
            cl[m] = set()
            acc = set()
            for x in imports.get(m, ()):
                if x in imports:
                    acc.add(x)
                    acc |= closure(x)
            cl[m] = acc
        return cl[m]

    # 古い名前空間 Q の直下の宣言の、行き先の名前空間（と、それを持つモジュール）
    members = {}                # Q -> {new namespace -> set(modules)}
    for n, m in own.items():
        if '.' not in n:
            continue
        t = target(n)
        members.setdefault(n.rsplit('.', 1)[0], {}).setdefault(t.rsplit('.', 1)[0] if '.' in t else '', set()).add(m)

    def spread(Q, mod):         # Q を開いていた所で、開くべき新しい名前空間（そのファイルから見えるもの）
        vis = closure(mod)
        out = []
        for ns_, mods in members.get(Q, {}).items():
            if ns_ and (mods & vis):
                out.append(ns_)
        return sorted(out)

    def ns_target(Q, mod):      # 古い名前空間 Q を、ファイル mod の中で開いた時の、新しい名前空間
        if Q in own:
            return target(Q)
        q = owner(Q)
        if q:
            return target(q) + Q[len(q):]
        if Q == frm or Q.startswith(frm + '.'):
            N = subject_ns(mod)
            if not N:
                return Q
            rest = Q[len(frm):]
            if rest == '.' + N or rest.startswith('.' + N + '.'):
                rest = rest[len(N) + 1:]
            return N + rest
        return Q

    def full_target(full):      # 完全な名前（宣言か、宣言の中の名前）の行き先。分からなければ None
        p = full.split('.')
        for i in range(len(p), 1, -1):
            q = '.'.join(p[:i])
            if q in own:
                t = target(q)
                return t + full[len(q):] if t != q else None
        return None
    tok = re.compile(r'(?:(?<=_root_\.)|(?<![' + ID + r'.]))' + re.escape(frm) + r'((?:\.[' + ID + r']+)+)')

    def fix_tokens(line):
        return tok.sub(lambda g: full_target(g.group(0)) or g.group(0), line)

    def decl_start(out):
        j = len(out)
        while j > 0:
            prev = out[j - 1].rstrip()
            if prev.lstrip().startswith('@[') or re.search(r'\bin$', prev):
                j -= 1
            elif prev.endswith('-/'):
                k = j - 1
                while k >= 0 and '/--' not in out[k]:
                    k -= 1
                if k < 0:
                    break
                j = k
            else:
                break
        return j

    n_files = 0
    stats = {'split': 0, 'fallback': 0, 'heads': 0, 'opens': 0}
    for p in sorted(files):
        mod = mod_of(p)
        s = text[mod]
        vis = closure(mod)
        N = subject_ns(mod)
        # このファイルに関係が在るか：付け替わる宣言を持つ、または、付け替わる宣言を持つモジュールを読む
        touches = any(own[n] == mod for n in ren) or any(own[n] in vis for n in ren)
        if not touches:
            continue
        head_ns = sorted({ren[n].split('.')[0] for n in ren if own[n] in vis and ren[n].split('.')[0] in all_ns})
        out, stack = [], []     # stack：dict(kind, text, old, new, emit, suspended)
        cur = lambda: next((f for f in reversed(stack) if f['kind'] == 'ns'), None)
        emitted = lambda: next((f['E'] for f in reversed(stack) if f['kind'] == 'ns'), '')
        head_done = False
        in_block = False        # `/- … -/` の中（注釈）。完全な名前の付け替えだけ行う
        for line in s.split('\n'):
            if in_block:
                out.append(fix_tokens(line))
                if '-/' in line:
                    in_block = False
                continue
            if re.match(r'^\s*/-', line) and '-/' not in line:
                in_block = True
                out.append(fix_tokens(line))
                continue
            if re.match(r'^\s*(public |private )?(meta )?import ', line):
                out.append(line)
                continue
            if not head_done and re.match(r'^(@\[expose\] )?public section\s*$', line):
                out.append(line)
                head_done = True
                continue
            if head_done is True and line.strip() and not line.startswith('open '):
                # 頭の `open` の行が無い：足す
                opens = ([frm] if any(x.split('.')[0] not in EXTERNAL for x in imports[mod]) else []) + head_ns
                if opens:
                    out += ['open ' + ' '.join(opens), '']
                    stats['opens'] += 1
                head_done = 2
            if head_done is True and line.startswith('open '):
                toks = line.split()[1:]
                if toks and toks[0] == frm or any(t in all_ns for t in toks):
                    extra = [x for x in head_ns if x not in toks]
                    keep = []
                    for t in toks:      # 古い名前空間の語は、行き先に
                        if t.startswith(frm + '.'):
                            keep += [x for x in (spread(t, mod) or [ns_target(t, mod)]) if x not in keep]
                        elif t not in keep:
                            keep.append(t)
                    line = 'open ' + ' '.join(keep + [x for x in extra if x not in keep])
                    out.append(line)
                    head_done = 2
                    continue
                opens = ([frm] if any(x.split('.')[0] not in EXTERNAL for x in imports[mod]) else []) + head_ns
                if opens:
                    out += ['open ' + ' '.join(opens), '']
                    stats['opens'] += 1
                head_done = 2
            g_ns = re.match(r'^namespace ([' + ID + r'.«»]+)\s*$', line)
            g_sec = re.match(r'^(?:noncomputable\s+|public\s+|@\[expose\]\s+)*section(?:\s+([' + ID + r'.«»]+))?\s*(--.*)?$', line)
            g_end = re.match(r'^end(?:\s+([' + ID + r'.«»]+))?\s*(--.*)?$', line)
            if g_ns:
                for comp in g_ns.group(1).split('.'):
                    c = cur()
                    old = (c['old'] + '.' if c else '') + comp
                    R = ns_target(old, mod)
                    E = emitted()
                    Pnew = c['new'] if c else ''
                    f = {'kind': 'ns', 'text': comp, 'old': old, 'new': R, 'emit': 'nested', 'E': R, 'reopen': None}
                    par_fallback = c is not None and c['emit'] == 'fallback'
                    if c is None:
                        out.append(f'namespace {R}')
                    elif not par_fallback and R == E:
                        out.append(f'section  -- was `namespace {comp}`')
                        f['emit'] = 'same'
                    elif not par_fallback and R.startswith(E + '.'):
                        out.append(f'namespace {R[len(E) + 1:]}')
                    elif not par_fallback and not any(x['kind'] == 'sec' for x in stack):
                        out += [f'end {E}', f'namespace {R}']       # 外を閉じて、持ち主の名前空間の区画に
                        f['emit'], f['reopen'] = 'split', E
                        stats['split'] += 1
                    else:
                        out += [f'section  -- declarations of `{R}`']
                        f['emit'], f['E'] = 'fallback', E
                        stats['fallback'] += 1
                    stack.append(f)
                    # 古い名前空間 old を開いていた：その中の宣言の行き先のうち、いまの名前空間で届かないものを開く
                    if old != frm:
                        Enow = emitted()
                        need = [x for x in spread(old, mod) if not (Enow == x or Enow.startswith(x + '.'))]
                        if f['emit'] == 'fallback' and R not in need:
                            need.append(R)
                        if need:
                            out.append('open ' + ' '.join(need))
                    elif stack[-1]['emit'] != 'nested' or (N is None):
                        pass
                continue
            if g_sec:
                stack.append({'kind': 'sec', 'text': g_sec.group(1) or '', 'emit': 'sec'})
                out.append(line)
                continue
            if g_end and stack:
                x = g_end.group(1)
                if stack[-1]['kind'] == 'sec' or not x:
                    stack.pop()
                    out.append(line)
                    continue
                for _ in x.split('.'):
                    if not stack or stack[-1]['kind'] != 'ns':
                        break
                    f = stack.pop()
                    c = cur()
                    E_parent = emitted()
                    if f['emit'] == 'nested':
                        out.append('end ' + (f['E'] if c is None else f['E'][len(E_parent) + 1:]))
                    elif f['emit'] in ('same', 'fallback'):
                        out.append('end')
                    else:
                        out += [f"end {f['new']}", f"namespace {f['reopen']}"]
                continue
            # 宣言の頭
            h = HEAD.match(line)
            if h and not re.match(r'^[:(\[{]', line[h.end(1):] or ':'):
                name = h.group(2)
                c = cur()
                root = name.startswith('_root_.')
                oldfull = name[len('_root_.'):] if root else ((c['old'] + '.' if c else '') + name)
                if oldfull in own:
                    tgt = target(oldfull)
                    E = '' if root else emitted()
                    default = name[len('_root_.'):] if root else ((E + '.' if E else '') + name)
                    if default != tgt:
                        Enow = emitted()
                        if Enow and tgt.startswith(Enow + '.') and not root:
                            newname = tgt[len(Enow) + 1:]
                        elif not Enow:
                            newname = tgt
                        else:
                            newname = '_root_.' + tgt
                        line = h.group(1) + newname + line[h.end(2):]
                        stats['heads'] += 1
                    # 頭が点つき（`A.b`）か、完全な名前の時、古い名前空間を自動で開いていた：行き先で届かないものを補う
                    olds = oldfull.split('.')
                    base = len((c['old'] if (c and not root) else '').split('.')) if (c and not root) else 0
                    autos = ['.'.join(olds[:i]) for i in range(max(base + 1, 2), len(olds))]
                    tgt_pre = {'.'.join(tgt.split('.')[:i]) for i in range(1, len(tgt.split('.')))}
                    Enow = emitted()
                    need = []
                    for q in autos:
                        for x in spread(q, mod):
                            if x not in tgt_pre and not (Enow == x or Enow.startswith(x + '.')) and x not in need and x not in head_ns and x != frm:
                                need.append(x)
                    if need:
                        out.insert(decl_start(out), 'open ' + ' '.join(need) + ' in')
                    out.append(fix_tokens(line) if default == tgt else line)
                    continue
            if re.match(r'^\s*open\b', line):
                # `open New.X …`：行き先の名前空間（見えるもの）に
                def sub(g):
                    q = g.group(0)
                    if q in own:
                        return target(q)
                    sp = spread(q, mod)
                    return ' '.join(sp) if sp else ns_target(q, mod)
                out.append(tok.sub(sub, line))
                continue
            out.append(fix_tokens(line))
        t = '\n'.join(out)
        # 空の区画（開いて、すぐ閉じる）を消す
        prev = None
        while prev != t:
            prev = t
            t = re.sub(r'^namespace ([^\n]+)\n(?:\s*\n)*end \1\n', '', t, flags=re.M)
            t = re.sub(r'^end ([^\n]+)\n(?:\s*\n)*namespace \1\n', '', t, flags=re.M)
        if t != s:
            n_files += 1
            if not a.dry:
                open(p + '.tmp-ns', 'w', encoding='utf-8').write(t)
                os.replace(p + '.tmp-ns', p)
    print(f'書き換えたファイル {n_files}：区画に分けた所 {stats["split"]}、section ＋ _root_ にした所 {stats["fallback"]}、'
          f'頭を書き直した宣言 {stats["heads"]}、頭に open を足したファイル {stats["opens"]}')


if __name__ == '__main__':
    main()
