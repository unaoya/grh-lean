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
ID = (r"A-Za-z0-9_'!?\u00aa\u00b5\u00ba\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u024f\u0370-\u03ff\u1d00-\u1dbf\u1e00-\u1fff"
      r"\u2070-\u209f\u2100-\u214f\U0001d400-\U0001d7ff")   # 識別子に使う文字（括弧・演算子は含めない）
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
        vis = closure(mod) | {mod}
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
    alias = {}
    for m_, t_ in text.items():
        st_ = []
        for line in t_.split('\n'):
            g = re.match(r'^namespace ([' + ID + r'.«»]+)\s*$', line)
            if g:
                st_.append(('ns', (st_ and next((x[1] for x in reversed(st_) if x[0] == 'ns'), '') + '.' or '') + g.group(1) if any(x[0] == 'ns' for x in st_) else g.group(1), len(g.group(1).split('.'))))
                continue
            if re.match(r'^(?:noncomputable\s+|public\s+|@\[expose\]\s+)*section\b', line):
                st_.append(('sec', '', 1))
                continue
            if re.match(r'^end\b', line) and st_:
                st_.pop()
                continue
            g = re.match(r'^\s*export\s+[' + ID + r'.]+\s*\(([^)]*)\)', line)
            if g:
                cur_old = next((x[1] for x in reversed(st_) if x[0] == 'ns'), '')
                if cur_old:
                    for nm in g.group(1).split():
                        alias[cur_old + '.' + nm] = ns_target(cur_old, m_) + '.' + nm
    tok = re.compile(r'(?:(?<=_root_\.)|(?<![' + ID + r'.]))' + re.escape(frm) + r'((?:\.[' + ID + r']+)+)')

    def fix_tokens(line):
        return tok.sub(lambda g: full_target(g.group(0)) or alias.get(g.group(0)) or g.group(0), line)

    def decl_start(out):
        j = len(out)
        k0 = j
        while k0 > 0 and not out[k0 - 1].strip():
            k0 -= 1
        if k0 < j and k0 > 0 and out[k0 - 1].rstrip().endswith('-/'):
            j = k0                  # docstring の後の空行は、飛ばす
        while j > 0:
            prev = out[j - 1].rstrip()
            if prev.lstrip().startswith('@[') or re.search(r'\bin$', prev):
                j -= 1
                while j > 0 and out[j].startswith((' ', '\t')) and out[j].strip():      # 続きの行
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

    newns_mods = {}             # 新しい名前空間 → その直下の宣言を持つモジュール
    for n_, m_ in own.items():
        t_ = target(n_)
        if '.' in t_:
            newns_mods.setdefault(t_.rsplit('.', 1)[0], set()).add(m_)
    # 付け替えた後も、古い一番外の名前空間に残る宣言を持つモジュール（それを読むファイルだけが、`open <from>` できる）
    stay_mods = {m for n, m in own.items() if target(n).startswith(frm + '.')}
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
        open_cont = False       # `open` の行の、字下げした続きの行
        declared = set()        # このファイルで、ここまでに宣言した名前の、名前空間
        register = []           # 空の `namespace … end` で、在ることにする名前空間（`_root_` で書く宣言の持ち主など）
        opened = []
        reg_pos = [None]
        pend = {'frame': None, 'lines': []}

        def flush():
            # 続きの行まで集めてから決める：最後が `in` で終わるもの（次の宣言だけに掛かる）は、文脈ではない
            if pend['frame'] is not None and pend['lines'] and not pend['lines'][-1].rstrip().endswith(' in'):
                pend['frame'].setdefault('ctx', []).extend(pend['lines'])
            pend['frame'], pend['lines'] = None, []

        def remember(text_line, raw):
            # 名前空間の直下（section の中でない）の、変数・open・universe・unseal などの宣言を、その枠に覚える
            cont = pend['frame'] is not None and raw.startswith((' ', '\t')) and bool(raw.strip())
            if cont:
                pend['lines'].append(text_line)
                return
            flush()
            if re.match(r'^(variable|universe|open|include|omit|local |attribute \[local|set_option|scoped |noncomputable local|unseal|seal)\b', raw) \
                    and stack and stack[-1]['kind'] == 'ns' and stack[-1]['emit'] in ('nested', 'same', 'split'):
                pend['frame'], pend['lines'] = stack[-1], [text_line]

        in_block = False        # `/- … -/` の中（注釈）。完全な名前の付け替えだけ行う
        for line in s.split('\n'):
            if not (line.startswith((' ', '\t')) and line.strip()):
                flush()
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
                opened = ([frm] if (stay_mods & vis) else []) + head_ns
                if opened:
                    out += ['open ' + ' '.join(opened), '']
                    stats['opens'] += 1
                reg_pos[0] = len(out)        # 空の名前空間の宣言を置く場所（頭の open の次。後の open より前）
                out.append(line)
                head_done = True
                continue
            if head_done is True and line.strip():
                head_done = 2
                if line.startswith('open ') and not line.rstrip().endswith(' in'):
                    toks = line.split()[1:]
                    if (toks and toks[0] == frm) or any(t in all_ns for t in toks):
                        # 前の波で入れた、頭の `open New 主題 …` の行：もう開いたものを除いて、残りだけ
                        keep = []
                        for t in toks:
                            if t.startswith(frm + '.'):
                                keep += [x for x in spread(t, mod) if x not in keep]
                            elif t != frm and t not in keep:
                                keep.append(t)
                        keep = [x for x in keep if x not in opened]
                        if keep:
                            out.append('open ' + ' '.join(keep))
                        continue
            g_ns = re.match(r'^namespace ([' + ID + r'.«»]+)\s*$', line)
            g_sec = re.match(r'^(?:(?:noncomputable|public|private|meta|@\[expose\])\s+)*(?:section(?:\s+([' + ID + r'.«»]+))?|mutual)\s*(--.*)?$', line)
            g_end = re.match(r'^end(?:\s+([' + ID + r'.«»]+))?\s*(--.*)?$', line)
            if g_ns:
                mark_ns = len(out)
                for comp_raw in g_ns.group(1).split('.'):
                    comp = comp_raw.strip('«»')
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
                        out.append('namespace ' + (comp_raw if R[len(E) + 1:] == comp else R[len(E) + 1:]))
                    elif not par_fallback and all(x['kind'] == 'ns' and x['emit'] != 'fallback' for x in stack[next(i for i, x in enumerate(stack) if x['kind'] == 'ns'):]):
                        carry = [l for x in stack if x['kind'] == 'ns' for l in x.get('ctx', [])]
                        f['carry'] = carry
                        out += [f'end {E}\x00', f'namespace {R}\x00', f'open {E}'] + carry      # 外を閉じて、持ち主の名前空間の区画に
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
                        if f['emit'] == 'fallback' and not (newns_mods.get(R, set()) & vis) and R not in register:
                            register.append(R)
                        if need:
                            out.append('open ' + ' '.join(need))
                new_lines = out[mark_ns:]
                nsl = [x for x in new_lines if x.startswith('namespace ')]
                rest_l = [x for x in new_lines if not x.startswith('namespace ')]
                if len(nsl) > 1 and all(re.match(r'^namespace [^\x00]+$', x) for x in nsl) and all(x.startswith('open ') for x in rest_l):
                    out[mark_ns:] = ['namespace ' + '.'.join(x[len('namespace '):] for x in nsl)] + rest_l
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
                mark_end = len(out)
                for comp_text in reversed(x.split('.')):
                    if not stack or stack[-1]['kind'] != 'ns':
                        break
                    f = stack.pop()
                    c = cur()
                    E_parent = emitted()
                    if f['emit'] == 'nested':
                        tail = f['E'] if c is None else f['E'][len(E_parent) + 1:]
                        # 名前が変わらない成分は、元の書き方のまま（`«GL»` のように、囲んで書いてあるもの）
                        out.append('end ' + (comp_text if comp_text.strip('«»') == tail else tail))
                    elif f['emit'] in ('same', 'fallback'):
                        out.append('end')
                    else:
                        out += [f"end {f['new']}\x00", f"namespace {f['reopen']}\x00"] + f.get('carry', [])
                new_lines = out[mark_end:]
                if len(new_lines) > 1 and all(re.match(r'^end [^\x00]+$', x) for x in new_lines):
                    out[mark_end:] = ['end ' + '.'.join(x[len('end '):] for x in reversed(new_lines))]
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
                    if default != tgt and newname.startswith('_root_.'):
                        tgt_pre = set()             # `_root_.…` の頭は、名前空間を開かない
                        for q in autos:             # 持ち主の名前空間（まだ宣言が無くても）
                            x = ns_target(q, mod)
                            if x not in register:
                                register.append(x)
                    Enow = emitted()
                    need = []
                    for q in autos:
                        cand = spread(q, mod)
                        if default != tgt and newname.startswith('_root_.') and ns_target(q, mod) not in cand:
                            cand = cand + [ns_target(q, mod)]
                        for x in cand:
                            if x not in tgt_pre and not (Enow == x or Enow.startswith(x + '.')) and x not in need and x not in head_ns and x != frm:
                                need.append(x)
                    if not Enow and N and N not in head_ns and N in declared and not tgt.startswith(N + '.') and N not in need:
                        need.append(N)
                    if need:
                        out.insert(decl_start(out), 'open ' + ' '.join(need) + ' in')
                    h2 = HEAD.match(line)
                    out.append(line[:h2.end(2)] + fix_tokens(line[h2.end(2):]) if h2 else fix_tokens(line))
                    for fr in stack:
                        fr['content'] = True
                    declared.add(tgt.rsplit('.', 1)[0] if '.' in tgt else '')
                    continue
            g_exp = re.match(r'^(\s*(?:export|open)\s+)([' + ID + r'.]+)(\s*\(.*)$', line)
            if g_exp:
                # `export X (…)`：`open` と名前空間の両方から同じ名前が見えると、取り違えになるので、完全な名前で
                c = cur()
                x = g_exp.group(2)
                cands = ([c['old'] + '.' + x] if c else []) + [frm + '.' + x, x]
                q = next((y for y in cands if y in own or y in members), None)
                if q:
                    sp = [y for y in spread(q, mod) if not y.startswith(frm)]
                    names_ = re.findall(r'[' + ID + r'.]+', g_exp.group(3).split(')')[0])
                    hit = next((target(q + '.' + nm) for nm in names_ if (q + '.' + nm) in own), None)
                    dest = hit.rsplit('.', 1)[0] if hit else (sp[0] if len(sp) == 1 else ns_target(q, mod))
                    line = g_exp.group(1) + dest + g_exp.group(3)
                if line.lstrip().startswith('open'):
                    remember(line, line)
                out.append(line)
                continue
            is_open = bool(re.match(r'^\s*open\b', line)) or (open_cont and line.startswith((' ', '\t')) and bool(line.strip()))
            open_cont = is_open and not line.rstrip().endswith(' in')
            if is_open:
                # `open New.X …`：行き先の名前空間（見えるもの）に
                def sub(g):
                    q = g.group(0)
                    if q in own:
                        return target(q)
                    sp = spread(q, mod)
                    if sp:
                        return ' '.join(sp)
                    # 見える宣言が無い：古い名前空間が、まだ在る（残る宣言が見える）時だけ、そのまま
                    return q if any(m_ in vis for ns_, ms in members.get(q, {}).items() if ns_.startswith(frm) for m_ in ms) else '\x01'
                l2 = tok.sub(sub, line)
                if not (stay_mods & vis):
                    l2 = re.sub(r'(?<![' + ID + r'.])' + re.escape(frm) + r'(?![' + ID + r'.])', '\x01', l2)
                l2 = re.sub(r'\s*\x01', '', l2)
                if re.match(r'^\s*open(\s+scoped)?\s*(in)?\s*$', l2) or (not l2.strip() and line.strip()):
                    continue                # 開くものが無くなった
                remember(l2, line)
                out.append(l2)
                continue
            if line.strip() and not line.lstrip().startswith('--'):
                for fr in stack:
                    fr['content'] = True
            remember(fix_tokens(line), line)
            out.append(fix_tokens(line))
        mine_ns = {}
        for n_ in own:
            if own[n_] == mod and '.' in target(n_):
                mine_ns.setdefault(target(n_).rsplit('.', 1)[0], 0)
        # このファイルが初めて作る名前空間のうち、`open` の行が（短い名前か、完全な名前で）指しているものだけ、頭で在ることにする
        open_toks = set()
        for l in out:
            if re.match(r'^\s*open\b', l):
                open_toks.update(re.findall(r'[' + ID + r'.«»]+', l))
        open_last = {x.split('.')[-1].strip('«»') for x in open_toks}
        for q in sorted(mine_ns):
            if q.count('.') >= 1 and q not in register and not (newns_mods.get(q, set()) & vis) and q != frm \
                    and (q in open_toks or q.split('.')[-1] in open_last):
                register.append(q)
        if register:
            k = reg_pos[0] if reg_pos[0] is not None else next((i for i, l in enumerate(out) if l.startswith('namespace ')), None)
            if k is not None:
                reg = []
                for q in register:
                    reg += [f'namespace {q}', f'end {q}']
                out[k:k] = reg + ['']
        t = '\n'.join(out)
        # 空の区画（開いて、すぐ閉じる）を消す
        prev = None
        while prev != t:
            prev = t
            t = re.sub(r'^namespace ([^\n\x00]+)\x00\n(?:\s*\n)*end \1\x00\n', '', t, flags=re.M)
            t = re.sub(r'^end ([^\n\x00]+)\x00\n(?:\s*\n)*namespace \1\x00\n', '', t, flags=re.M)
        t = t.replace('\x00', '')
        if t != s:
            n_files += 1
            if not a.dry:
                open(p + '.tmp-ns', 'w', encoding='utf-8').write(t)
                os.replace(p + '.tmp-ns', p)
    print(f'書き換えたファイル {n_files}：区画に分けた所 {stats["split"]}、section ＋ _root_ にした所 {stats["fallback"]}、'
          f'頭を書き直した宣言 {stats["heads"]}、頭に open を足したファイル {stats["opens"]}')


if __name__ == '__main__':
    main()
