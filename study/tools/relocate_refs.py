"""文書（TeX）の「ファイル:行」を、ある版から別の版（取り込んだ写し）の行に付け直す。文書を書き換える。

使い方：python3 -I study/tools/relocate_refs.py <元の版のフォルダ> <新しい版のフォルダ> <文書.tex>…
例：python3 -I study/tools/relocate_refs.py grh grh-snapshot study/notes/mainproof.tex

行のすぐ上（その行を含む）で始まる宣言を元の版で探し、同じ名前の宣言の、新しい版での行に直す。
パスが `New/` `Lib/` で始まらない書き方（`Count.lean:541` など）は、ファイル名の末尾が一つに決まるときだけ直す。
宣言が同じファイルに無く、同じ名前の宣言が新しい版の別のファイルにちょうど一つあれば、パスごと付け替える（ファイルの移動）。
直せなかったもの（宣言が無くなった、ファイルが決まらない）は、一覧にして出す。
"""
import re,sys,os
OLD,NEW=sys.argv[1],sys.argv[2]; docs=sys.argv[3:]
PAT=re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:private |protected |noncomputable |public |nonrec |unsafe )*(theorem|lemma|def|abbrev|structure|class|instance|inductive|opaque)\s+([^\s:({\[]+)')
cache={}
FILES=[os.path.relpath(os.path.join(d,f),os.path.join(OLD,'src')) for d,_,fs in os.walk(os.path.join(OLD,'src')) for f in fs if f.endswith('.lean')]
def decls(root,rel):
    k=(root,rel)
    if k not in cache:
        p=os.path.join(root,'src',rel)
        if not os.path.exists(p): cache[k]=None
        else:
            L=open(p,encoding='utf-8').read().split('\n')
            cache[k]=[(i+1,m.group(2)) for i,l in enumerate(L) if (m:=PAT.match(l))]
    return cache[k]
def remap(rel,line):
    a=decls(OLD,rel); b=decls(NEW,rel)
    if a is None: return None,'nofile'
    if b is None: b=[]   # 新しい版にファイルが無い（ファイルごと移った）：宣言の名前で探す
    prev=[(l,n) for l,n in a if l<=line]
    if not prev: return None,'nodecl'
    l0,name=prev[-1]
    # 元の行より前に doc コメントがあって、行が宣言の少し上を指す場合
    nxt=[(l,n) for l,n in a if l>line]
    if nxt and nxt[0][0]-line<=12 and line-l0>12: l0,name=nxt[0]
    cand=[l for l,n in b if n==name]
    if len(cand)!=1:
        # 同じ名前が複数：元での順番で対応
        ia=[l for l,n in a if n==name]
        if len(cand)==len(ia) and cand: return cand[ia.index(l0)]+(line-l0),name
        return None,'gone:'+name
    return cand[0]+(line-l0),name
NEWFILES=None
def moved(name):
    """同じ名前の宣言が、新しい版の別のファイルにちょうど一つあれば、(ファイル, 行)。"""
    global NEWFILES
    if NEWFILES is None:
        NEWFILES={}
        for d,_,fs in os.walk(os.path.join(NEW,'src')):
            for f in fs:
                if f.endswith('.lean'):
                    rel=os.path.relpath(os.path.join(d,f),os.path.join(NEW,'src'))
                    for l,n in decls(NEW,rel): NEWFILES.setdefault(n,[]).append((rel,l))
    c=NEWFILES.get(name,[])
    return c[0] if len(c)==1 else None
stats={'ok':0,'same':0,'fail':[]}
for doc in docs:
    s=open(doc,encoding='utf-8').read()
    def fix(m):
        rel=m.group(1); nums=m.group(2)
        out=[]; rels=set(); fails=[]
        for part in re.split(r'(,\s*)',nums):
            if not part.strip().isdigit(): out.append(part); continue
            new,info=remap(rel,int(part))
            if new is None and info.startswith('gone:') and (mv:=moved(info[5:])):
                # 宣言が別のファイルへ移った：パスも付け替える
                rels.add(mv[0]); stats['ok']+=1; stats['moved']=stats.get('moved',0)+1; out.append(str(mv[1])); continue
            if new is None: fails.append((doc.split('/')[-1],rel,part,info)); out.append(part)
            else:
                rels.add(rel); stats['ok']+=1; stats['same']+= (new==int(part)); out.append(str(new))
        if len(rels|({rel} if fails else set()))>1:
            # 一つの参照の中の行が、別々のファイルに分かれた：機械では直さない
            stats['fail'].append((doc.split('/')[-1],rel,nums,'split:'+','.join(sorted(rels)))); return m.group(0)
        stats['fail']+=fails
        return (rels.pop() if rels else rel)+':'+''.join(out)
    s2=re.sub(r'((?:New|Lib)/[A-Za-z0-9_/]+\.lean):(\d+(?:,\s*\d+)*)',fix,s)
    def fix_short(m):
        suf=m.group(1)
        cand=[f for f in FILES if f==suf or f.endswith('/'+suf)]
        if len(cand)!=1:
            stats['fail'].append((doc.split('/')[-1],suf,m.group(2),'file?%d'%len(cand))); return m.group(0)
        full=fix(re.match(r'(.*):(.*)',cand[0]+':'+m.group(2)))
        return (suf if full.startswith(cand[0]+':') else full.split(':',1)[0])+':'+full.split(':',1)[1]
    s2=re.sub(r'(?<![A-Za-z0-9_/])((?!New/|Lib/)[A-Za-z0-9_/]+\.lean):(\d+(?:,\s*\d+)*)',fix_short,s2)
    open(doc,'w',encoding='utf-8').write(s2)
print('relocated',stats['ok'],'unchanged',stats['same'],'moved to another file',stats.get('moved',0),'failed',len(stats['fail']))
for f in stats['fail']: print('  ',f)
