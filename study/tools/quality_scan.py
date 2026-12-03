#!/usr/bin/env python3
"""コードの品質の約束（code-quality.md）のうち、機械で数えられる項目を、ファイルごとに数える。

使い方：
  quality_scan.py <src のフォルダ> <出力の接頭辞> [--depth 2]

出すもの：
  <接頭辞>.files.tsv    ファイルごとに、各項目の数（一行に一ファイル）
  <接頭辞>.groups.tsv   まとまりごとの合計（まとまりは、モジュール名の先頭 --depth 個。既定 2：New.Setting、Lib.Weil など）
  <接頭辞>.decls.tsv    宣言ごとの候補（docstring が無い、一文目に式が無い、本体がタクティクの定義、理由の無い
                        abbrev、結論が存在の定理、主張の中の直書きの数、など。列：ファイル、行、宣言、項目）

数え方は字面による（Lean は動かさない）。注釈と文字列は、証明の書き方の項目では除く。docstring の項目では
注釈を読む。字面なので、取りこぼしと数えすぎがある。項目の意味と、対応する節は、下の ITEMS を見る。
読むだけで、何も書き換えない。
"""
import argparse
import os
import re
import sys
from collections import defaultdict

# 項目：名前、節、説明
ITEMS = [
    ('lines', '4', '行数'),
    ('over500', '4', 'ファイルが 500 行を超える（1 か 0）'),
    ('over1000', '4', 'ファイルが 1000 行を超える（1 か 0）'),
    ('long_lines', '4', '100 文字を超える行'),
    ('dollar', '4', '`$` の適用（`<|` を使う決まり）'),
    ('fun_arrow', '4', '`fun … =>`（`↦` を使う決まり）'),
    ('by_own_line', '4', '行頭の `by`（`by` は行末に置く決まり）'),
    ('decls', '-', '宣言（theorem・lemma・def・abbrev・structure・class・instance・inductive）の数'),
    ('theorems', '-', 'theorem・lemma の数'),
    ('defs', '-', 'def・abbrev の数'),
    ('abbrevs', '2', 'abbrev の数'),
    ('instances', '2', 'instance の数'),
    ('structures', '7.4', 'structure・class の数'),
    ('private_decls', '3', 'private の宣言'),
    ('change', '3', '`change`（タクティクとして）'),
    ('show_tac', '3', '行頭の `show`（言い直し）'),
    ('erw', '3', '`erw`'),
    ('unfold', '3', '`unfold`・`delta`'),
    ('max_heartbeats', '3', '`set_option maxHeartbeats`'),
    ('set_option_in', '3', '`set_option … in`'),
    ('simp_args', '3.1', '引数つきの `simp […]`（`simp only` を除く）'),
    ('simpa_args', '3.1', '引数つきの `simpa […]`'),
    ('simp_only', '3.1', '`simp only […]`'),
    ('simp_bare', '3.1', '引数なしの `simp`'),
    ('rfl_after_simp', '3', '`simp`・`rw` の次の行が `rfl`'),
    ('attr_simp', '3.1', '`@[simp]`（ほかの属性と一緒のものも）'),
    ('attr_simps', '3', '`@[simps]`'),
    ('rfl_lemmas', '3.1', '`:= rfl` で終わる補題'),
    ('choose', '2', '`choose`・`.choose`・`Classical.choose`・`Classical.epsilon`・`indefiniteDescription`'),
    ('exists_concl', '2', '結論の先頭が `∃`・`∃!`・`Nonempty`・`Function.Bijective` の theorem・lemma（字面）'),
    ('tactic_def', '2', '本体がタクティク（`:= by`）の def・abbrev'),
    ('subtype_def', '2', '型が部分型 `{x // …}` の def'),
    ('irreducible', '2', '`irreducible`'),
    ('type_fixed', '2', '`Type`（`Type*`・`Type u` でない）を束縛に書いた所'),
    ('no_doc', '5', 'docstring の無い宣言（private と instance を除く）'),
    ('doc_no_formula', '5', 'docstring の一文目に式（バッククォート）が無い宣言'),
    ('module_doc', '5', 'ファイル冒頭の注釈が有る（1 か 0）'),
    ('module_doc_main', '5', '冒頭に「Main definitions and results」の節が有る（1 か 0）'),
    ('module_doc_lit', '5', '冒頭に「Relation to the literature」の節が有る（1 か 0）'),
    ('history_words', '5', '注釈の中の作業の記録の言葉（Rewritten、HANDOFF、lane、stage S など）'),
    ('todo', '5', '注釈の中の TODO・FIXME・XXX'),
    ('literal_numbers', '7.5', '主張（署名）の中に 3 桁以上の直書きの数がある宣言'),
    ('nolint', '6', '`nolint`'),
    ('sorry', '6', '`sorry`・`admit`'),
]
NAMES = [x[0] for x in ITEMS]

DECL = re.compile(r'^(?P<mods>(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|unsafe|partial|public|meta)\s+)*)'
                  r'(?P<kind>theorem|lemma|def|abbrev|structure|class|instance|inductive)\b\s*(?P<name>[^\s:({\[]*)')
TOP = re.compile(r'^(?:@\[|private |protected |noncomputable |nonrec |public |meta |theorem |lemma |def |abbrev |structure |class |instance |inductive |'
                 r'namespace |section|end\b|open |variable|universe|set_option|attribute|omit |include |export |macro|syntax|notation|/--|/-!|example|alias |deriving|initialize|elab)')


def strip_comments(s):
    """注釈と文字列を、同じ長さの空白に置き換える（行の位置を保つ）。"""
    out = list(s)
    i, n, depth = 0, len(s), 0
    in_str = False
    while i < n:
        if depth == 0 and not in_str and s.startswith('--', i):
            j = s.find('\n', i)
            j = n if j < 0 else j
            for k in range(i, j):
                out[k] = ' '
            i = j
            continue
        if not in_str and s.startswith('/-', i):
            depth += 1
            out[i] = out[i + 1] = ' '
            i += 2
            continue
        if depth and s.startswith('-/', i):
            depth -= 1
            out[i] = out[i + 1] = ' '
            i += 2
            continue
        if depth:
            if s[i] != '\n':
                out[i] = ' '
            i += 1
            continue
        if s[i] == '"':
            in_str = not in_str
            i += 1
            continue
        if in_str:
            if s[i] == '\\':
                out[i] = ' '
                if i + 1 < n and s[i + 1] != '\n':
                    out[i + 1] = ' '
                i += 2
                continue
            if s[i] != '\n':
                out[i] = ' '
        i += 1
    return ''.join(out)


def scan(path, rel):
    raw = open(path, encoding='utf-8').read()
    code = strip_comments(raw)
    rl = raw.split('\n')
    cl = code.split('\n')
    c = defaultdict(int)
    cand = []
    c['lines'] = len(rl)
    c['over500'] = int(len(rl) > 500)
    c['over1000'] = int(len(rl) > 1000)
    c['long_lines'] = sum(1 for l in rl if len(l) > 100)
    for i, l in enumerate(cl):
        st = l.strip()
        if not st:
            continue
        c['dollar'] += len(re.findall(r'(?<![\w$])\$(?=\s)', l))
        c['fun_arrow'] += len(re.findall(r'\b(?:fun|λ)\b[^↦\n]*?=>', l))
        c['by_own_line'] += int(st == 'by')
        c['change'] += len(re.findall(r'(?:^|[;·(<]|\bby\b)\s*change\b', l))
        c['show_tac'] += int(bool(re.match(r'\s*(?:·\s*)?show\b', l)))
        c['erw'] += len(re.findall(r'\berw\b', l))
        c['unfold'] += len(re.findall(r'\b(?:unfold|delta)\b', l))
        c['max_heartbeats'] += len(re.findall(r'set_option\s+maxHeartbeats', l))
        c['set_option_in'] += len(re.findall(r'set_option\s+\S+\s+\S+\s+in\b', l))
        c['simp_only'] += len(re.findall(r'\bsimp(?:_all)?\s+only\b', l))
        c['simp_args'] += len(re.findall(r'\bsimp(?:_all|_rw)?!?\??\s*(?:\(config[^)]*\)\s*|\([^)]*:=[^)]*\)\s*)?\[', l))
        c['simpa_args'] += len(re.findall(r'\bsimpa!?\??\s*(?:only\s*)?\[', l))
        c['simp_bare'] += len(re.findall(r'\bsimp(?:_all)?\b(?!\s*(?:only\b|\[|\(|at\b|\?|!|_))', l))
        if re.match(r'\s*(?:·\s*)?rfl\s*$', l) and i > 0 and re.search(r'\b(?:simp|rw|rewrite|simp_rw)\b', cl[i - 1]):
            c['rfl_after_simp'] += 1
        c['attr_simp'] += len(re.findall(r'@\[[^\]]*\bsimp\b(?!s)[^\]]*\]', l))
        c['attr_simps'] += len(re.findall(r'@\[[^\]]*\bsimps\b[^\]]*\]', l))
        c['choose'] += len(re.findall(r'\bchoose\b(?!_)|\.choose\b|Classical\.epsilon|indefiniteDescription', l))
        c['irreducible'] += len(re.findall(r'\birreducible(?:_def)?\b', l))
        c['type_fixed'] += len(re.findall(r':\s*Type\s*(?=[)}\]])', l))
        c['nolint'] += len(re.findall(r'\bnolint\b', l))
        c['sorry'] += len(re.findall(r'\b(?:sorry|admit)\b', l))
    # 注釈の中の言葉
    comments = ''.join(a if b == ' ' and a != ' ' else (' ' if a != '\n' else '\n') for a, b in zip(raw, code))
    c['history_words'] = len(re.findall(r'Rewritten (?:from|using|to|by|as|with|for)|HANDOFF:|\b[Ll]ane [A-E]\b|\bstage [SM]\b|PAR-COMPAT', comments))
    c['todo'] = len(re.findall(r'\b(?:TODO|FIXME|XXX)\b', comments))
    # 冒頭の注釈
    m = re.search(r'/-!(.*?)-/', raw, re.S)
    if m:
        c['module_doc'] = 1
        c['module_doc_main'] = int('Main definitions and results' in m.group(1) or 'Main results' in m.group(1) or 'Main definitions' in m.group(1))
        c['module_doc_lit'] = int('Relation to the literature' in m.group(1))
    # 宣言
    i = 0
    n = len(cl)
    while i < n:
        m = DECL.match(cl[i].lstrip()) if cl[i] and not cl[i].startswith((' ', '\t')) else None
        if not m:
            i += 1
            continue
        kind, name, mods = m.group('kind'), m.group('name'), m.group('mods')
        # 属性が前の行にある場合も見る
        j = i - 1
        attrs = mods
        while j >= 0 and cl[j].strip().startswith('@['):
            attrs = cl[j] + ' ' + attrs
            j -= 1
        # 宣言の終わり（次の行頭の区切りまで）
        k = i + 1
        while k < n and not (cl[k] and not cl[k].startswith((' ', '\t')) and TOP.match(cl[k])):
            k += 1
        body = '\n'.join(cl[i:k])
        sig_end = re.search(r':=|\bwhere\b|^\s*\|', body, re.M)
        sig = body[:sig_end.start()] if sig_end else body
        after = body[sig_end.end():] if sig_end else ''
        c['decls'] += 1
        is_private = 'private' in mods
        if kind in ('theorem', 'lemma'):
            c['theorems'] += 1
        if kind in ('def', 'abbrev'):
            c['defs'] += 1
        if kind == 'abbrev':
            c['abbrevs'] += 1
        if kind == 'instance':
            c['instances'] += 1
        if kind in ('structure', 'class'):
            c['structures'] += 1
        if is_private:
            c['private_decls'] += 1
        # docstring
        j = i - 1
        while j >= 0 and (rl[j].strip().startswith('@[') or not rl[j].strip()):
            if not rl[j].strip():
                break
            j -= 1
        doc = None
        if j >= 0 and rl[j].rstrip().endswith('-/'):
            d0 = j
            while d0 >= 0 and '/--' not in rl[d0]:
                if '/-!' in rl[d0] or (d0 < j and rl[d0].rstrip().endswith('-/')):
                    d0 = -1
                    break
                d0 -= 1
            if d0 >= 0:
                doc = '\n'.join(rl[d0:j + 1])
        if kind != 'instance' and not is_private:
            if doc is None:
                c['no_doc'] += 1
                cand.append((rel, i + 1, name, 'no_doc'))
            else:
                text = re.sub(r'^/--\s*', '', doc)
                first = re.split(r'(?<=[.。])\s|\n\s*\n', text, maxsplit=1)[0]
                if '`' not in first and '$' not in first:
                    c['doc_no_formula'] += 1
                    cand.append((rel, i + 1, name, 'doc_no_formula'))
        # 結論が存在
        if kind in ('theorem', 'lemma'):
            concl = sig.rsplit(':', 1)[-1] if ':' in sig else ''
            # 最後の「→」「,」の後を結論と見る（字面）
            t = re.split(r'→|,\s*(?![^()\[\]{}]*[)\]}])', concl)[-1].strip()
            if re.match(r'(?:∃!?|Nonempty\b|Function\.Bijective\b)', t):
                c['exists_concl'] += 1
                cand.append((rel, i + 1, name, 'exists_concl'))
            if re.search(r':=\s*rfl\s*$', body.strip()):
                c['rfl_lemmas'] += 1
        if kind in ('def', 'abbrev'):
            if re.match(r'\s*by\b', after):
                c['tactic_def'] += 1
                cand.append((rel, i + 1, name, 'tactic_def'))
            if re.search(r':\s*\{[^}]*//', sig):
                c['subtype_def'] += 1
                cand.append((rel, i + 1, name, 'subtype_def'))
        if kind == 'abbrev' and (doc is None or not re.search(r'abbrev|reducib|unfold|略記|notation|shorthand|abbreviat', doc, re.I)):
            cand.append((rel, i + 1, name, 'abbrev_no_reason'))
        if re.search(r'(?<![\w.])\d{3,}(?![\w.])', sig):
            c['literal_numbers'] += 1
            cand.append((rel, i + 1, name, 'literal_numbers'))
        i = k
    return c, cand


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('src')
    ap.add_argument('out')
    ap.add_argument('--depth', type=int, default=2)
    a = ap.parse_args()
    files = []
    for d, _, fs in os.walk(a.src):
        if '.lake' in d.split(os.sep):
            continue
        files += [os.path.join(d, f) for f in fs if f.endswith('.lean')]
    files.sort()
    groups = defaultdict(lambda: defaultdict(int))
    allc = []
    with open(a.out + '.files.tsv', 'w', encoding='utf-8') as fo, open(a.out + '.decls.tsv', 'w', encoding='utf-8') as fd:
        fo.write('file\tgroup\t' + '\t'.join(NAMES) + '\n')
        fd.write('file\tline\tdecl\titem\n')
        for f in files:
            rel = os.path.relpath(f, a.src)
            parts = rel[:-5].split(os.sep)
            g = '.'.join(parts[:a.depth]) if len(parts) > a.depth else '.'.join(parts[:max(1, len(parts) - 1)]) + '.(直下)' if len(parts) > 1 else parts[0]
            c, cand = scan(f, rel)
            fo.write(rel + '\t' + g + '\t' + '\t'.join(str(c[k]) for k in NAMES) + '\n')
            for x in cand:
                fd.write('\t'.join(str(y) for y in x) + '\n')
            groups[g]['files'] += 1
            for k in NAMES:
                groups[g][k] += c[k]
            allc.append(c)
    with open(a.out + '.groups.tsv', 'w', encoding='utf-8') as fg:
        fg.write('group\tfiles\t' + '\t'.join(NAMES) + '\n')
        tot = defaultdict(int)
        for g in sorted(groups):
            fg.write(g + '\t' + str(groups[g]['files']) + '\t' + '\t'.join(str(groups[g][k]) for k in NAMES) + '\n')
            tot['files'] += groups[g]['files']
            for k in NAMES:
                tot[k] += groups[g][k]
        fg.write('合計\t' + str(tot['files']) + '\t' + '\t'.join(str(tot[k]) for k in NAMES) + '\n')
    print(f'{len(files)} ファイル。' + '、'.join(f'{k} {sum(c[k] for c in allc)}' for k in NAMES))


if __name__ == '__main__':
    main()
