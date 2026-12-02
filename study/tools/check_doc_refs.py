"""文書（TeX）が名前を挙げている Lean の宣言が、ある版のソースに在るかを調べる。読むだけ（出力は標準出力）。

使い方：python3 -I study/tools/check_doc_refs.py <版のフォルダ> <文書.tex>… [--diff <差分の表のフォルダ>]
例：python3 -I study/tools/check_doc_refs.py grh-snapshot study/notes/mainproof.tex --diff grh-snapshot/snapshots/snap-20261129-1

文書の \\lean{…} の名前（最後の成分）が、版のソースに宣言として在るかを見る。定理環境の見出しに在る名前は、別に示す。
--diff を付けると、監視の差分の表（renamed.tsv、statement-changed.tsv、def-changed.tsv、removed.tsv）と突き合わせる。
「版に在る」は、名前の最後の成分だけで照らすので、同じ綴りの別の宣言を拾うことがある。
そこで、版の宣言の表（study/data/<版>/decls.decls.tsv。取り込みの時に作る）が在れば、名前の全体でも照らす：
点を含む名前（名前空間つき）について、表に、その名前（New. の有無は問わない）で終わる宣言が在るかを見る。
最後の成分は在るのに、名前空間つきでは無いもの（宣言が別の名前空間へ移った、構造体の名前が変わった、など）を、候補と一緒に示す。
名前空間を省いた名前が、表の二つ以上の宣言に当たるものも、数だけ示す（--ambiguous を付けると一覧）。
"""
import re,os,sys,csv
args=sys.argv[1:]; diff=None
show_amb='--ambiguous' in args
args=[a for a in args if a!='--ambiguous']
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
# 版の宣言の表（在れば）。名前の全体で照らすために、すべての「点で区切った末尾」を引けるようにする
full=None
tsv=os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),'data',os.path.basename(os.path.normpath(root)),'decls.decls.tsv')
if os.path.exists(tsv):
    full={}
    for r in csv.DictReader(open(tsv,encoding='utf-8'),delimiter='\t'):
        if r.get('internal')=='1' or r['name'].startswith('_private'): continue
        parts=r['name'].split('.')
        for k in range(len(parts)):
            full.setdefault('.'.join(parts[k:]),[]).append(r['name'])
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
    if full is None:
        print('  （版の宣言の表が無いので、名前空間つきの照合はしていない：%s）'%tsv)
    else:
        raw=sorted({n for n in re.findall(r'\\lean(?:br)?\{([^}]*)\}',s) if re.match(r"^[A-Za-z_][\w.'₀-₉]*$",n)})
        wrong=[(n,sorted(set(full.get(last(n),[])))[:4]) for n in raw if '.' in n and n not in full and last(n) in full]
        print('  名前空間つきでは版に無いもの（最後の成分は在る）: %d'%len(wrong))
        for n,c in wrong: print('    %s  → 候補 %s'%(n,c))
        amb=[(n,sorted(set(full[n]))) for n in raw if n in full and len(set(full[n]))>1 and ('New.'+n) not in set(full[n]) and n not in set(full[n])]
        print('  名前が、版の二つ以上の宣言に当たるもの: %d%s'%(len(amb),'' if show_amb or not amb else '（一覧は --ambiguous）'))
        if show_amb:
            for n,c in amb: print('    %s  → %d 個 %s'%(n,len(c),c[:4]))
    for f,t in tables.items():
        hit=sorted(n for n in names if n in t)
        print('  %s に在る: %d（見出し %s）'%(f,len(hit),[n for n in hit if n in heads])); print('    ',hit)
