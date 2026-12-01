"""コミットが注釈だけを変えたかを確かめる。使い方：comment_only_commit.py <リポジトリ> <コミット>。
src の下で変わったファイルについて、注釈（/- -/ と --）と空白を除いた本文が、前後で同じかを比べる。"""
import sys,subprocess,re
repo,c=sys.argv[1],sys.argv[2]
def strip(s):
    out=[];i=0;d=0;n=len(s)
    while i<n:
        if s.startswith('/-',i): d+=1;i+=2;continue
        if d and s.startswith('-/',i): d-=1;i+=2;continue
        if d: i+=1;continue
        if s.startswith('--',i):
            j=s.find('\n',i); i=n if j<0 else j;continue
        out.append(s[i]);i+=1
    return re.sub(r'\s+',' ',''.join(out))
fs=subprocess.run(['git','-C',repo,'diff','--name-only',c+'^',c,'--','src'],capture_output=True,text=True).stdout.split()
bad=[]
for f in fs:
    a=subprocess.run(['git','-C',repo,'show',c+'^:'+f],capture_output=True,text=True).stdout
    b=subprocess.run(['git','-C',repo,'show',c+':'+f],capture_output=True,text=True).stdout
    if strip(a)!=strip(b): bad.append(f)
print(repo,c,len(fs),'files; 注釈の外が違う:',len(bad),bad[:5])
