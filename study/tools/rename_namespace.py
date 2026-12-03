#!/usr/bin/env python3
"""一つの主題のモジュールの宣言を、古い一番外の名前空間（`New`）から、主題の名前空間へ付け替える。

使い方：
  rename_namespace.py <リポジトリ> --subject KeyTheorems.HeckeColength --to HeckeColength \\
      --decls <付け替え前の宣言の表.tsv> --out-map <名前の対応表.tsv> [--from New] [--src src] [--dry] [--map-only]

- 宣言の表は `snapshot_decls.lean` の出力（付け替えの前の版。モジュールは、もう新しい場所に在ること）。
- 付け替える宣言：モジュールが `--subject` で始まり、名前が `<from>.` で始まるもの。ただし、名前の途中の接頭辞が、
  主題の外のモジュールで定義された宣言であるもの（外の定義に付く補題。ドットで引くためのもの）は、付け替えない。
  主題の外のモジュールに在っても、付け替わる宣言（構造体など）の名前空間の中に在る宣言は、付いて行く
  （同じ名前の、無関係な名前空間が外に在る時は、`--no-follow <宣言の名前>` で、付いて行かせない）。
- ソースの書き換え：
  1. 主題のファイル：`namespace <from>` → `namespace <to>`（`namespace <from>.X`、`end <from>…` も）。ファイルの頭
     （`public section` の行の次）に、`open <from>` を一つ足す（途中の間、まだ `<from>.` の下に在る、ほかの主題の
     宣言を、短い名前で引くため）。
  2. 全部のファイル（コードも注釈も）：`<from>.A.B…` と書いた完全な名前のうち、付け替わる宣言（か、その中）を
     指すものを、`<to>.A.B…` に。`_root_.<from>.…` も。
  3. 主題の外のファイルで、付け替わる宣言の短い名前（一つ目の成分）が現れるもの：`namespace <from>…` の行の
     次に、`open <to>` を足す。
- 出すもの：名前の対応表（`old<TAB>new`。自動生成でない宣言の全部）と、接頭辞の表（`<out-map>.prefix`。
  `snapshot_decls.lean` の三つ目の引数に渡すと、付け替えの前の版から、付け替えた後と同じ指紋の表が出る）。

`--collapse`：主題の名前と同じ名前の名前空間（`<from>.<to>.…`。例：`New.Exchange.…` と、主題 `Exchange`）を畳む。
主題のモジュールの `<from>.<to>.foo` は `<to>.foo` に。主題のファイルの中の `namespace <to>` … `end <to>` は、
`section` … `end` に替える（変数と `open` の届く範囲を保つ）。畳んで名前がぶつかる組が在れば、何も変えずに止まる。
主題の外のモジュールに在る `<from>.<to>.…` は、そのまま。

主題のファイルが開く名前空間 `X` に、ほかの主題の宣言（付け替わらない `<from>.X.foo`）が在る時は、`namespace` の行の
次に `open <from>.X` を足す（その名前空間の中から、短い名前で引いている所のため）。

主題のファイルの中で、外の定義 `Y` の名前空間を開いて（`namespace Y` … `end Y`）補題を足している所は、中の宣言を
付け替えない：`namespace Y` を `section` ＋ `open <from>.Y` に替え、宣言の頭を `_root_.<from>.Y.foo` と書く。

字面の置き換えで済まない所（`open … in`、`export`、属性の中の名前、主題の外の `namespace X` の中から、主題の
`X.…` を短い名前で引く所）は、ビルドのエラーを見て、手で直す。照合は、宣言の表で行う（`compare_renamed.py`）。
"""
import argparse
import csv
import os
import re
import sys

csv.field_size_limit(10 ** 9)
IDCH = r"A-Za-z0-9_'!?ª-￿"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('repo')
    ap.add_argument('--subject', required=True)
    ap.add_argument('--to', required=True)
    ap.add_argument('--from', dest='frm', default='New')
    ap.add_argument('--decls', required=True)
    ap.add_argument('--out-map', required=True)
    ap.add_argument('--src', default='src')
    ap.add_argument('--dry', action='store_true')
    ap.add_argument('--no-follow', action='append', default=[], metavar='名前',
                    help='この宣言の名前空間に在る、主題の外の宣言は、付いて行かせない（同じ名前の、無関係な名前空間）')
    ap.add_argument('--follow', action='append', default=[], metavar='名前',
                    help='--no-follow の例外：この宣言は、付いて行く（その名前空間の中で、本当に、その定義に付く補題）')
    ap.add_argument('--collapse', action='store_true',
                    help='主題の名前と同じ名前の名前空間 `<from>.<to>.…` を畳む（`<from>.<to>.foo` → `<to>.foo`）')
    ap.add_argument('--map-only', action='store_true', help='対応表だけを書いて、ソースは変えない')
    a = ap.parse_args()
    frm, to = a.frm, a.to

    rows = list(csv.DictReader(open(a.decls, encoding='utf-8'), delimiter='\t', quoting=csv.QUOTE_NONE))
    # private な宣言は、利用者の書いた名前（`_private.<モジュール>.0.` の後ろ）で扱う
    user = lambda n: re.sub(r'^_private\..*?\.0\.', '', n)
    # 表の auto の列は、private な名前を全部「自動生成」としているので、private で、利用者が書いた名前のものは拾い直す
    internal = re.compile(r'(^|\.)(_|match_\d|proof_\d|eq_\d|unfold_\d|sizeOf_spec|congr_simp|rec$|recOn$|casesOn$|noConfusion)')

    def is_own(r):
        if r['auto'] == 'false':
            return True
        return r['name'].startswith('_private.') and not internal.search(user(r['name']))
    own = {user(r['name']): r['module'] for r in rows if is_own(r)}
    in_subject = lambda m: m == a.subject or m.startswith(a.subject + '.')

    def new_name(n):            # 付け替えた後の名前。--collapse の時は、`<from>.<to>.foo` → `<to>.foo`
        rest = n[len(frm):]
        if a.collapse and (rest == '.' + to or rest.startswith('.' + to + '.')):
            rest = rest[len(to) + 1:]
        return to + rest

    def prefixes(n):            # 長い順。自分自身は含めない。一番外の名前空間は除く
        p = n.split('.')
        return ['.'.join(p[:i]) for i in range(len(p) - 1, 1, -1)]

    ren = {}
    kept = []
    kept_set = set()
    for n, m in sorted(own.items(), key=lambda kv: kv[0].count('.')):     # 親から先に（残す宣言の子も、残す）
        if in_subject(m) and n.startswith(frm + '.'):
            q = next((x for x in prefixes(n) if x in own), None)
            if q is not None and (not in_subject(own[q]) or q in kept_set):
                kept.append((n, q))
                kept_set.add(n)
            else:
                ren[n] = new_name(n)
    follow = []
    skipped = {}
    for n, m in own.items():
        if not in_subject(m) and n.startswith(frm + '.'):
            q = next((x for x in prefixes(n) if x in ren), None)
            if q is None:
                continue
            if q in a.no_follow and n not in a.follow:
                skipped[q] = skipped.get(q, 0) + 1
                continue
            ren[n] = new_name(n)
            follow.append((n, m))
    clash = {}
    for n, v in ren.items():
        clash.setdefault(v, []).append(n)
    clash = {v: ns for v, ns in clash.items() if len(ns) > 1}
    for v, ns in sorted(clash.items()):
        print(f'  名前がぶつかる：{v} ← {ns}')
    if clash:
        sys.exit(f'畳むと、名前がぶつかる組が {len(clash)} 在る。何も変えていない。')
    print(f'付け替える宣言 {len(ren)}（うち、主題の外に在って、付いて行くもの {len(follow)}）、外の定義に付くので残すもの {len(kept)}')
    for q, k in skipped.items():
        print(f'  付いて行かせない（--no-follow）：{q} の名前空間に在る、主題の外の宣言 {k}')
    for n, m in follow:
        print(f'  付いて行く：{n}（{m}）')
    for n, q in kept:
        print(f'  残す：{n}（{q} は {own[q]}）')

    # 接頭辞の表：付け替わる宣言のうち、親が付け替わらないもの（一番上のもの）だけで足りる
    tops = sorted(n for n in ren if not any(x in ren for x in prefixes(n)))
    # 持ち主の無い名前空間（宣言でない接頭辞）にまとまる分は、名前空間ごとに一行
    if not a.dry:
        with open(a.out_map, 'w', encoding='utf-8') as f:
            f.write('old\tnew\tmodule\n')
            for n in sorted(ren):
                f.write(f'{n}\t{ren[n]}\t{own[n]}\n')
        with open(a.out_map + '.prefix', 'w', encoding='utf-8') as f:
            if a.collapse:
                # 名前空間 `<from>.<to>` の中の、主題の宣言（一つずつの行）。主題の外に在る、同じ名前空間の宣言は、
                # 行が無いので、付け替わらない
                tops = sorted(n for n in ren if not any(x in ren for x in prefixes(n)))
            for n in tops:
                f.write(f'{n}\t{ren[n]}\n')
            # 付いて行かせない宣言は、自分自身に写す行を入れる（上の接頭辞の行より長く一致するので、付け替わらない）
            for n in sorted(own):
                if n not in ren and any(x in skipped for x in prefixes(n)):
                    f.write(f'{n}\t{n}\n')

    if a.map_only:
        return

    stay = {n for n in own if n.startswith(frm + '.') and n not in ren}

    def renamed(full):          # 完全な名前（か、付け替わる宣言の中の名前）なら、新しい名前
        p = full.split('.')
        for i in range(len(p), 1, -1):
            q = '.'.join(p[:i])
            if q in stay:       # 付け替わらない宣言（付いて行かないもの）を指している
                return None
            if q in ren:
                return new_name(full)
        return None

    tok = re.compile(r'(?:(?<=_root_\.)|(?<![' + IDCH + r'.]))' + re.escape(frm) + r'((?:\.[' + IDCH + r']+)+)')
    shorts = sorted({n.split('.')[1] for n in ren}, key=len, reverse=True)
    short_pat = re.compile(r'(?<![' + IDCH + r'.])(?:' + '|'.join(re.escape(s) for s in shorts) + r')(?![' + IDCH + r'])')
    ns_line = re.compile(r'^(namespace|end) ' + re.escape(frm) + r'((?:\.[' + IDCH + r']+)*)\s*$')

    def fix_tokens(line):
        def sub(g):
            return renamed(g.group(0)) or g.group(0)
        return tok.sub(sub, line)

    files = []
    for d, ds, fs in os.walk(os.path.join(a.repo, a.src)):
        ds[:] = [x for x in ds if x != '.lake']
        files += [os.path.join(d, f) for f in fs if f.endswith('.lean')]
    # 主題のモジュールを（間接にでも）読むファイルだけが、主題の名前空間を開ける
    imp_re = re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import(?:\s+all)?\s+(\S+)', re.M)
    mod_of = lambda q: os.path.relpath(q, os.path.join(a.repo, a.src))[:-5].replace(os.sep, '.')
    imports = {mod_of(q): set(imp_re.findall(open(q, encoding='utf-8').read())) for q in files}
    reach = {}

    def reaches(m, stack=()):
        if m not in imports:
            return False
        if m not in reach:
            reach[m] = False
            reach[m] = any(in_subject(x) or reaches(x) for x in imports[m])
        return reach[m]
    sys.setrecursionlimit(100000)
    outside_owned = {n for n, m in own.items() if n.startswith(frm + '.') and not in_subject(m)}
    head_re = re.compile(r'^(\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|unsafe|partial)\s+)*'
                         r'(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|alias)\s+)([' + IDCH + r'.«»]+)')

    ren_mods = {own[n] for n in ren}        # 付け替わる宣言を持つモジュール
    closure_memo = {}

    def closure(m):                 # m が（間接に）読む、本体のモジュール（自分も含む）
        if m not in closure_memo:
            closure_memo[m] = {m}
            acc = {m}
            for x in imports.get(m, ()):
                if x in imports:
                    acc |= closure(x)
            closure_memo[m] = acc
        return closure_memo[m]
    ns_mods_stay, ns_mods_ren = {}, {}      # 名前空間（元の名前）→ その中の宣言を持つモジュール
    for n, m in own.items():
        if n.startswith(frm + '.'):
            for q in prefixes(n):
                (ns_mods_ren if n in ren else ns_mods_stay).setdefault(q, set()).add(m)
    seen_stay = lambda q, mod: bool(ns_mods_stay.get(q, set()) & closure(mod))
    seen_ren = lambda q, mod: bool(ns_mods_ren.get(q, set()) & closure(mod))
    open_tok = re.compile(r'(?<![' + IDCH + r'.])' + re.escape(frm) + r'((?:\.[' + IDCH + r']+)+)')

    def fix_open_line(line, mod):
        """`open <from>.X …` の行：名前空間 `<from>.X` の中の宣言が、付け替わったもの・付け替わらないものに分かれる時、
        そのファイルで見える方（import の閉包に、その宣言を持つモジュールが在る方）を、並べて開く。"""
        def sub(g):
            q = g.group(0)
            if q in ren:                        # 宣言そのもの（構造体など）の名前空間
                return to + q[len(frm):] if not a.collapse else new_name(q)
            r_, s_ = seen_ren(q, mod), seen_stay(q, mod)
            new = new_name(q)
            if r_ and s_:
                return f'{new} {q}'
            return new if r_ else q
        return open_tok.sub(sub, line)

    # 付け替わらない宣言（主題の外に在るもの、残すもの）の、名前空間の接頭辞
    stay_prefixes = set()
    for n in own:
        if n.startswith(frm + '.') and n not in ren:
            stay_prefixes.update(prefixes(n))

    def open_spanning(t, mod):
        """主題のファイルが開いている名前空間 `X`（元は `<from>.….X`）に、付け替わらない宣言（ほかの主題のモジュールに
        在る `<from>.….X.foo`）が在る時：その中から、短い名前で引けるように、`namespace` の行の次に `open <from>.….X` を足す。"""
        out2, stack = [], []        # stack の要素：[種類, 名前, 元の完全な名前]
        for raw in t.split('\n'):
            line, _, mark = raw.partition('\x00')
            g1 = re.match(r'^namespace ([' + IDCH + r'.«»]+)\s*$', line)
            g2 = re.match(r'^(?:noncomputable\s+|public\s+|@\[expose\]\s+)*section(?:\s+([' + IDCH + r'.«»]+))?\s*(--.*)?$', line)
            g3 = re.match(r'^end(?:\s+([' + IDCH + r'.«»]+))?\s*(--.*)?$', line)
            out2.append(raw)
            if g1:
                name = g1.group(1)
                cur = next((f for f in reversed(stack) if f[0] == 'ns'), None)
                if mark:
                    old = mark
                elif cur is None:
                    old = frm + name[len(to):] if (name == to or name.startswith(to + '.')) else name
                else:
                    old = cur[2] + '.' + name
                stack.append(['ns', name, old])
                # 一番外の `<to>` 自身（元は `<from>`）は、ファイルの頭の `open <from>` で足りる
                parts = old.split('.')
                for i in range(2, len(parts) + 1):
                    q = '.'.join(parts[:i])
                    if q in stay_prefixes and seen_stay(q, mod) and (cur is None or len(cur[2].split('.')) < i):
                        out2.append(f'open {q}')
            elif g2:
                stack.append(['sec', g2.group(1) or '', ''])
            elif g3 and stack:
                f = stack[-1]
                x = g3.group(1) or ''
                if f[0] == 'ns' and x and f[1] != x and f[1].endswith('.' + x):      # `namespace A.B` … `end B`
                    k = len(x.split('.'))
                    f[1] = '.'.join(f[1].split('.')[:-k])
                    f[2] = '.'.join(f[2].split('.')[:-k])
                else:
                    stack.pop()
        return '\n'.join(out2)

    kept_names = None

    def keep_blocks(t, mod):
        """主題のファイルの中で、外の定義 `Y`（`<from>.….Y` が、主題の外の定義か、その中）に補題を足している所は、
        宣言を付け替えない。二つの書き方を扱う。
        (1) `namespace Y` … `end Y` のかたまり：`section` ＋ `open <from>.….Y` に替え、中の宣言の頭を
            `_root_.<from>.….Y.foo` と書く（変数と `open` の届く範囲は、そのまま）。
        (2) 名前空間の中の、点つきの頭 `def Y.foo`：`def _root_.<from>.….Y.foo` と書く。
        残す宣言が無いファイルは、触らない。`namespace A.B` は、成分ごとの行に割ってから見る。"""
        nonlocal kept_names
        if kept_names is None:
            kept_names = {n for n, _ in kept}
        if not any(own[n] == mod for n in kept_names):
            return re.sub('\x00[^\n]*', '', t)
        lines = []
        for raw in t.split('\n'):           # `namespace A.B` → `namespace A`、`namespace B`。`end A.B` → `end B`、`end A`
            line, _, mark = raw.partition('\x00')
            g = re.match(r'^(namespace|end) ([' + IDCH + r'«»]+(?:\.[' + IDCH + r'«»]+)+)\s*$', line)
            if g:
                parts = g.group(2).split('.')
                new_lines = [f'{g.group(1)} {x}' for x in (parts if g.group(1) == 'namespace' else reversed(parts))]
                if mark:                     # 元の名前の印は、最初の成分に（後ろの成分の分を引いた名前）
                    new_lines[0] += '\x00' + '.'.join(mark.split('.')[:len(mark.split('.')) - (len(parts) - 1)])
                lines += new_lines
            else:
                lines.append(raw)
        out2, stack = [], []        # stack の要素：(種類 'ns'|'sec', 名前, 元の完全な名前, 残す名前空間か)
        for raw in lines:
            line, _, mark = raw.partition('\x00')
            g1 = re.match(r'^namespace ([' + IDCH + r'«»]+)\s*$', line)
            g2 = re.match(r'^(?:noncomputable\s+|public\s+|@\[expose\]\s+)*section(?:\s+([' + IDCH + r'.«»]+))?\s*(--.*)?$', line)
            g3 = re.match(r'^end(?:\s+([' + IDCH + r'.«»]+))?\s*(--.*)?$', line)
            cur = next((f for f in reversed(stack) if f[0] == 'ns'), None)
            if g1:
                name = g1.group(1)
                if cur is None:                                         # 一番外：もう `<to>` に替えてある
                    stack.append(('ns', name, mark or (frm if name == to else name), False))
                    out2.append(line)
                    continue
                old = cur[2] + '.' + name
                keep = cur[3] or any(old == q or old.startswith(q + '.') for q in outside_owned)
                stack.append(('ns', name, old, keep))
                out2 += ([f'section  -- declarations of `{old}`', f'open {old}'] if keep else [line])
                continue
            if g2:
                stack.append(('sec', g2.group(1) or '', '', False))
                out2.append(line)
                continue
            if g3 and stack:
                f = stack.pop()
                out2.append('end' if (f[0] == 'ns' and f[3]) else line)
                continue
            if cur:
                h = head_re.match(line)
                anonymous = h and re.match(r'^[:(\[{]', line[h.end(1):])
                if h and not anonymous and not h.group(2).startswith('_root_'):
                    full = cur[2] + '.' + h.group(2)
                    if cur[3] or full in kept_names:
                        line = h.group(1) + f'_root_.{cur[2]}.' + line[h.end(1):]
                elif cur[3] and re.match(r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec)\s+)*instance\s*[:(\[{]', line):
                    print(f'  名前の無い instance が、残す名前空間 {cur[2]} の中に在る（手で確かめる）：{mod}')
            out2.append(line)
        return '\n'.join(out2)

    n_files = n_open = 0
    for p in sorted(files):
        mod = os.path.relpath(p, os.path.join(a.repo, a.src))[:-5].replace(os.sep, '.')
        s = open(p, encoding='utf-8').read()
        out = []
        subject_file = in_subject(mod)
        uses_short = (not subject_file) and reaches(mod) and bool(short_pat.search(re.sub(r'^.*\bimport\b.*$', '', s, flags=re.M)))
        opened = False
        depth_ns = 0                # 主題のファイルで、一番外の `namespace <from>…` の中に居るか
        # Mathlib だけを読むファイルには、まだ `<from>` の名前空間が無い（open すると、エラー）
        own_imports = any(x.split('.')[0] not in ('Mathlib', 'Lean', 'Std', 'Batteries', 'Init', 'Aesop', 'Qq') for x in imports[mod])
        for line in s.split('\n'):
            g = ns_line.match(line)
            if g and subject_file:
                depth_ns += 1 if g.group(1) == 'namespace' else -1
                tail = g.group(2)
                if a.collapse and (tail == '.' + to or tail.startswith('.' + to + '.')):
                    tail = tail[len(to) + 1:]      # `namespace <from>.<to>` → `namespace <to>`
                out.append(f'{g.group(1)} {to}{tail}' + (f'\x00{frm}{g.group(2)}' if g.group(1) == 'namespace' else ''))
                continue
            if uses_short and not opened and re.match(r'^(@\[expose\] )?public section\s*$', line):
                out += [line, '', f'open {to}']       # 主題の外の使い手：ファイルの頭に一行（名前空間の外の宣言にも効く）
                opened = True
                continue
            if a.collapse and subject_file:
                h2 = re.match(r'^(namespace|end) ' + re.escape(to) + r'((?:\.[' + IDCH + r']+)*)\s*$', line)
                if h2 and depth_ns > 0:
                    rest = h2.group(2).lstrip('.')
                    if h2.group(1) == 'namespace':
                        out.append(f'namespace {rest}' if rest else f'section  -- was `namespace {to}`')
                    else:
                        out.append(f'end {rest}' if rest else 'end')
                    continue
            if subject_file and not opened and own_imports and re.match(r'^(@\[expose\] )?public section\s*$', line):
                # 途中の間：まだ `<from>.` の下に在る宣言を、短い名前で引く。主題の名前空間も開く（名前空間の外に書いた
                # 宣言や `open` の行で、主題の中の名前空間を、短い名前で引いている所のため）
                # （主題の名前空間が、まだ無いファイル＝主題の宣言を一つも読まないファイル、では、開けない）
                has_to = bool((ren_mods - {mod}) & closure(mod))
                # 畳んだ時：名前空間 `<from>.<to>` に、ほかの主題の宣言が残っていれば、それも開く
                extra = f' {frm}.{to}' if (a.collapse and seen_stay(f'{frm}.{to}', mod)) else ''
                out += [line, '', (f'open {frm} {to}' if has_to else f'open {frm}') + extra]
                opened = True
                continue
            # 主題の外の `namespace`・`end`・`open` の行で、付いて行かせない宣言と同じ名前の名前空間を指すものは、触らない
            keep_line = (not subject_file) and re.match(r'^\s*(namespace|end|open)\b', line) and any(
                re.search(r'(?<![' + IDCH + r'.])' + re.escape(q) + r'(?![' + IDCH + r'])', line) for q in skipped)
            if a.collapse and subject_file and depth_ns > 0:
                # `namespace <from>` の中で `theorem <to>.foo` と書いた宣言：`<to>.` を外す（名前空間の外の、完全な名前の
                # 宣言 `theorem <from>.<to>.foo` は、下の付け替えで `theorem <to>.foo` になるので、触らない）
                line = re.sub(r'^((?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|unsafe)\s+)*'
                              r'(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque)\s+)' + re.escape(to) + r'\.(?=[' + IDCH + r'])',
                              r'\1', line)
            if (subject_file or reaches(mod)) and re.match(r'^\s*open\b', line) and not keep_line:
                line2 = fix_open_line(line, mod)
            else:
                line2 = line if (keep_line or re.match(r'^\s*(public |private )?(meta )?import ', line)) else fix_tokens(line)
            out.append(line2)
            if uses_short and not opened and re.match(r'^open ' + re.escape(frm) + r'( [' + IDCH + r'. ]+)?\s*$', line):
                out[-1] = line.rstrip() + f' {to}'     # もう合わせた、ほかの主題のファイル（頭の `open <from>`）
                opened = True
            if g and g.group(1) == 'namespace' and uses_short and not opened:
                out.append(f'open {to}')
                opened = True
                if g.group(2) and seen_ren(f'{frm}{g.group(2)}', mod):   # `namespace <from>.X` の形
                    out.append(f'open {to}{g.group(2)}')
            # 主題の外で、付け替わる名前空間 X（`<from>.X.…` が付け替わる）を `namespace X` で開いている所：その中から
            # 主題の `X.…` を短い名前で引けるように、`open <to>.X` を足す
            h = re.match(r'^namespace ([' + IDCH + r'.]+)\s*$', line)
            if h and uses_short and not g and seen_ren(f'{frm}.{h.group(1)}', mod):
                out.append(f'open {to}.{h.group(1)}')
        t = '\n'.join(out)
        if subject_file:
            t = keep_blocks(open_spanning(t, mod), mod)
            for n, q in kept:
                if own[n] != mod:
                    continue
                short = n[len(frm) + 1:]
                pat = re.compile(r'^((?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*(?:theorem|lemma|def|abbrev|instance)\s+)'
                                 + re.escape(short) + r'(?![' + IDCH + r'.])', re.M)
                t, k = pat.subn(lambda g_: g_.group(1) + f'_root_.{frm}.{short}', t)
                written = f'_root_.{n}' in t or re.search(r'(?:theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+' + re.escape(n) + r'(?![' + IDCH + r'.])', t)
                if k != 1 and not written and not n.endswith('.congr_simp') and '._' not in n:
                    print(f'  残す宣言の書き方を、手で確かめる：{n}（{mod}。見つかった数 {k}）')
        if t != s:
            n_files += 1
            n_open += opened
            if not a.dry:
                open(p + '.tmp-ns', 'w', encoding='utf-8').write(t)
                os.replace(p + '.tmp-ns', p)
            elif uses_short and not opened:
                print(f'  短い名前が在るが、namespace {frm} の行が無い：{mod}')
        elif uses_short and not opened:
            print(f'  短い名前が在るが、namespace {frm} の行が無い：{mod}')
    print(f'書き換えたファイル {n_files}（うち、主題の外で `open {to}` を足したもの {n_open}）')


if __name__ == '__main__':
    main()
