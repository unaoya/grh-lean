#!/bin/zsh
# 並列の作業のビルドを、借りた Linux の機械で回す。手元の写し（編集とコミットは手元）の作業ツリーを
# 向こうの同じ名前のフォルダに送り、向こうで lake を呼んで、出力と終了コードをそのまま返す。
# 写しのフォルダの中で呼ぶ：
#   ../study/tools/par_remote.sh build [モジュール名 …]   lake build の代わり（名前なしは全体）
#   ../study/tools/par_remote.sh lean <ファイル>            lake env lean の代わり（向こうでは lake lean。依存を先に作り直す）
#   ../study/tools/par_remote.sh exec <コマンド …>         送ってから、向こうのフォルダで任意のコマンド
#   ../study/tools/par_remote.sh adopt                     向こうのビルドの成果物を、検査済みのものに入れ替える
#   ../study/tools/par_remote.sh promote                   向こうのこのフォルダを、検査済み（grh/verified）にする
# 接続先は study/private/par/remote.conf に書く（git に入れない）：
#   HOST=ユーザー名@アドレス      THREADS=一本のビルドが同時に動かす数（既定 16）
# 向こうの配置：~/grh/<写しの名前>、~/grh/verified（検査済み、成果物つき）、~/grh/packages（Mathlib など。
# 各写しの .lake/packages はここへのリンク）、~/grh/study/tools（この道具のフォルダの写し）。
# 送らないもの：.lake、.git、.par-relay。向こうに有って手元に無いファイルは消す（.lake の中は除く）。
# 中継（2026-11-30、利用者の了解で）：呼ぶ側（Codex）の実行環境がネットワークを止めているので、監視の側で
#   nohup study/tools/par_remote.sh relay <写しのフォルダ> … &
# を動かしておく。写しに .par-relay/ があると、build・lean・adopt は、そこに依頼のファイルを置いて結果を
# 待つだけになる（ssh・rsync は中継の側が呼ぶ）。中継が通すのはこの三つだけ（exec は通さない）。
# 止めるには study/private/par/STOP_RELAY を置く。中継が動いていないと、依頼は 90 秒で失敗として返る。
set -u
SELF=${0:A}
ROOT=${0:A:h:h:h}; CONF=$ROOT/study/private/par/remote.conf
[[ -f $CONF ]] || { echo "接続先のファイルが無い：$CONF"; exit 1; }
THREADS=16; source $CONF
D=$(git rev-parse --show-toplevel) || exit 1; N=${D:t}; RD=grh/$N
SSHO=(-o BatchMode=yes -o ControlMaster=auto -o "ControlPath=$HOME/.ssh/cm-%C" -o ControlPersist=900 -o ServerAliveInterval=30)
ENV='ulimit -n 1048576 2>/dev/null; export PATH=$HOME/.elan/bin:$PATH;'
# 接続が切れた（ssh の終了コード 255）ときは、間をおいて三回までやり直す。lake build はやり直しても害がない。
r() {
  local rc try
  for try in 1 2 3 4; do
    ssh $SSHO $HOST "$ENV $1"; rc=$?
    (( rc != 255 )) && return $rc
    (( try < 4 )) && { echo "（接続が切れた。$((try * 30)) 秒待って、やり直す：$try 回目）" >&2; sleep $((try * 30)); }
  done
  return $rc
}
up() {
  r "mkdir -p $RD/.lake grh/study/tools && [ -e $RD/.lake/packages ] || ln -s ../../packages $RD/.lake/packages; [ -d $RD/.lake/build ] || cp -a grh/verified/.lake/build $RD/.lake/build" || exit 1
  rsync -az --delete --exclude /.lake --exclude /.git --exclude /.par-relay -e "ssh $SSHO" $D/ $HOST:$RD/ || exit 1
  rsync -az --delete --include '*.lean' --include 'lean_tables.sh' --exclude '*' -e "ssh $SSHO" $ROOT/study/tools/ ${HOST}:grh/study/tools/ || exit 1
}
cmd=${1:-}; (( $# )) && shift
if [[ $cmd == relay ]]; then   # 監視の側で動かす。引数は写しのフォルダ
  for d in $@; do mkdir -p $d/.par-relay; grep -qx '.par-relay/' $d/.git/info/exclude 2>/dev/null || echo '.par-relay/' >> $d/.git/info/exclude; done
  while [[ ! -e $ROOT/study/private/par/STOP_RELAY ]]; do
    for d in $@; do for q in $d/.par-relay/*.req(N); do
      b=${q:r}; mv $q $b.run; a=(${(f)"$(<$b.run)"})
      if [[ ${a[1]:-} == (build|lean|adopt) ]]; then
        ( cd $d && PAR_DIRECT=1 $SELF $a > $b.out 2>&1; echo $? > $b.rc.tmp; mv $b.rc.tmp $b.rc ) &
      else
        echo "中継は build・lean・adopt だけを通す" > $b.out; echo 64 > $b.rc
      fi
      echo "$(date '+%m-%d %H:%M:%S') ${d:t} $a"
    done; done
    sleep 1
  done; exit 0
fi
if [[ -d $D/.par-relay && -z ${PAR_DIRECT:-} && $cmd == (build|lean|adopt) ]]; then
  b=$D/.par-relay/$(date +%s)-$$; print -l -- $cmd $@ > $b.tmp; : > $b.out; mv $b.tmp $b.req
  n=0; while [[ -e $b.req ]]; do sleep 1; (( ++n > 90 )) && { rm -f $b.req $b.out; echo "中継が動いていない（90 秒待った）。そこで止まって、人に伝える。"; exit 75; }; done
  tail -n +1 -f $b.out & tp=$!
  while [[ ! -e $b.rc ]]; do sleep 1; done
  sleep 1; kill $tp 2>/dev/null; rc=$(<$b.rc); rm -f $b.run $b.out $b.rc; exit $rc
fi
A="${(j: :)${(q)@}}"
case $cmd in
  build)   up; r "cd $RD && LEAN_NUM_THREADS=$THREADS lake build $A" ;;
  lean)    up; r "cd $RD && LEAN_NUM_THREADS=$THREADS lake lean $A" ;;
  exec)    up; r "cd $RD && export LEAN_NUM_THREADS=$THREADS && $A" ;;
  adopt)   r "mkdir -p $RD/.lake && rsync -a --delete grh/verified/.lake/build/ $RD/.lake/build/ && echo 向こうの成果物を、検査済みのものに入れ替えた" ;;
  promote) r "rsync -a --delete --exclude /.lake/packages $RD/ grh/verified/ && { [ -e grh/verified/.lake/packages ] || ln -s ../../packages grh/verified/.lake/packages; }" ;;
  *) sed -n 2,16p $0; exit 1 ;;
esac
