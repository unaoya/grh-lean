"""文書（TeX）が名前を挙げている Lean の宣言が、ある版のソースに在るかを調べる。読むだけ（出力は標準出力）。

使い方：python3 -I study/tools/check_doc_refs.py <版のフォルダ> <文書.tex>… [--diff <差分の表のフォルダ>]
例：python3 -I study/tools/check_doc_refs.py grh-snapshot study/notes/mainproof.tex --diff grh-snapshot/snapshots/snap-20261129-1

文書の \\lean{…} の名前（最後の成分）が、版のソースに宣言として在るかを見る。定理環境の見出しに在る名前は、別に示す。
--diff を付けると、監視の差分の表（renamed.tsv、statement-changed.tsv、def-changed.tsv、removed.tsv）と突き合わせる。
名前の最後の成分だけで照らすので、同じ綴りの別の宣言を拾うことがある。
"""
import re,os,sys,csv
args=sys.argv[1:]; diff=None
if '--diff' in args:
    k=args.index('--diff'); diff=args[k+1]; del args[k:k+2]
root,docs=args[0],args[1:]
PAT=re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:private |protected |noncomputable |public |nonrec |unsafe )*(theorem|lemma|def|abbrev|structure|class|instance|inductive|opaque)\s+([^\s:({\[]+)')
have=set()
for d,_,fs in os.walk(os.path.join(root,'src')):
    for f in fs:
        if f.endswith('.lean'):
            for l in open(os.path.join(d,f),encoding='utf-8'):
                m=PAT.match(l)
                if m: have.add(m.group(2).split('.')[-1])
last=lambda n:n.split('.')[-1]
tables={}
if diff:
    for f in ['renamed.tsv','statement-changed.tsv','def-changed.tsv','removed.tsv']:
        rows=list(csv.reader(open(os.path.join(diff,f),encoding='utf-8'),delimiter='\t'))[1:]
        tables[f]={last(r[0]) for r in rows if r and r[0].startswith('New')}
for doc in docs:
    s=open(doc,encoding='utf-8').read()
    names={last(n) for n in re.findall(r'\\lean(?:br)?\{([^}]*)\}',s) if re.match(r"^[A-Za-z_][\w.'₀-₉]*$",n)}
    heads=set()
    for m in re.finditer(r'\\begin\{(?:theorem|lemma|proposition|corollary|definition)\}\[([^\n]*)\]',s):
        heads|={last(x) for x in re.findall(r'\\lean\{([^}]*)\}',m.group(1))}
    # 新しい様式：環境の先頭の \leanhead{宣言}{場所} の宣言も、見出しの名前として数える
    for m in re.finditer(r'\\leanhead\{((?:[^{}]|\{[^{}]*\})*)\}',s):
        heads|={last(x) for x in re.findall(r'\\lean\{([^}]*)\}',m.group(1))}
    miss=sorted(n for n in names if n not in have)
    print('==',os.path.basename(doc),'：名前',len(names),'／版に在る',len(names)-len(miss),'／無い',len(miss))
    print('  見出しの名前で、版に無いもの:',[n for n in miss if n in heads])
    print('  版に無い名前（Mathlib の名前、構造体のフィールド、タクティクなども含む）:',miss)
    for f,t in tables.items():
        hit=sorted(n for n in names if n in t)
        print('  %s に在る: %d（見出し %s）'%(f,len(hit),[n for n in hit if n in heads])); print('    ',hit)
