#!/bin/zsh
# 監視のチャットの見張り。次のどれかが起きたら、何が起きたかを出して終わる（起きなければ、既定で 1 時間で終わる）：
#   - 合わせ処理の記録（daemon.log）に、異常の行（^!!）が増えた
#   - レーンの報告（grh-par-{a..f}/REPORT_X.md）の、返事待ちの案（"verdict":"proposal"）の数が増えた
#   - どれかのレーンが、40 分（二つ目の引数）より長く、コミットしていない
#   par_watch.sh [分] [コミットの無い分]
set -u
ROOT=${0:A:h:h:h}; P=$ROOT/study/private/par; MIN=${1:-60}
bang() { grep -c '^!!' $P/daemon.log }
props() { for l in $LANES; do grep -cE '"verdict": *"(proposal|ready)"' $ROOT/grh-par-$l/REPORT_${l:u}.md 2>/dev/null; done | tr '\n' ' ' }
# レーンの、最後の（合流でない）コミットからの分
# そのレーン自身の、最後のコミットの時刻：自分の報告（REPORT_X.md）を触った最後のコミットと、まだ検査済みに入っていない
# 自分のコミット（verified..HEAD の、マージでないもの）の、新しいほう。取り込んだ、ほかのレーンのコミットは数えない。
own() { local d=$ROOT/grh-par-$1 U=${(U)1} a b; a=$(git -C $d log -1 --format=%ct -- REPORT_$U.md 2>/dev/null); b=$(git -C $d log -1 --no-merges --format=%ct $(git -C $ROOT/grh-par-merge rev-parse verified)..HEAD 2>/dev/null); echo $(( ${a:-0} > ${b:-0} ? ${a:-0} : ${b:-0} )) }
idle() { echo $(( ( $(date +%s) - $(own $1) ) / 60 )) }
# 直近 12 分に、そのレーンが中継へ build か lean を頼んでいれば、動いていると見る（区切りの長い作業で鳴らさない。adopt は数えない）。
busy() { local now=$(date '+%m-%d %H:%M:%S') cut=$(date -v-12M '+%m-%d %H:%M:%S')
  cat $P/relay.log $P/relay-f.log 2>/dev/null | grep -a " grh-par-$1 \(build\|lean\)" | tail -1 | awk -v c="$cut" '{ if (($1 " " $2) >= c) print "y" }' }
LANES=(a b c d e); [[ -d $ROOT/grh-par-f/.git ]] && LANES+=(f)
b0=$(bang); p0=$(props); IDLE=${2:-40}
for i in {1..$MIN}; do
  sleep 60
  [[ $(bang) != $b0 ]] && { echo "異常の行が出た："; tail -5 $P/daemon.log; exit 0 }
  p1=$(props)
  if [[ $p1 != $p0 ]]; then
    # 増えた時だけ知らせる（減ったのは、案の段が閉じただけ）
    x=(${=p0}); y=(${=p1}); up=0
    for k in {1..${#LANES}}; do (( ${y[$k]:-0} > ${x[$k]:-0} )) && up=1; done
    (( up )) && { echo "返事待ちの案が増えた（$LANES）：$p0 → $p1"; exit 0 }
    p0=$p1
  fi
  for l in $LANES; do
    [[ -e $ROOT/study/private/par/WAIT_$l ]] && continue   # 待機させているレーン（印のファイルが在る間）は、手すきに数えない
    [[ -n $(busy $l) ]] && continue
    (( $(idle $l) > IDLE )) && { echo "レーン $l が $IDLE 分より長くコミットしていない（最後：$(date -r $(own $l) +%H:%M)）"; exit 0 }
  done
done
echo "時間切れ（$MIN 分、異常なし）"; tail -2 $P/daemon.log
