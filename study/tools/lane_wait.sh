#!/bin/zsh
# レーンが、指示のファイル（LANE.md、その先の仕事の一覧 LANE_QUEUE.md、決まり LANE_RULES.md）の書き換えを待つための道具。レーンの作業フォルダの中で呼ぶ。
#   ../study/tools/lane_wait.sh        読んだ時から LANE.md が変わっていれば、すぐ「指示が変わった」と出して終わる。
#                                      変わっていなければ、変わるまで待つ（20 秒ごとに見る。既定で 25 分まで）。
#                                      25 分たっても変わらなければ「変化なし」と出して終わる（また呼ぶ）。
#   ../study/tools/lane_wait.sh ack    いまの LANE.md を「読んだ」と記録する（指示を読んだ直後に呼ぶ）。
#   ../study/tools/lane_wait.sh check  待たずに、変わったかどうかだけを出す（作業の途中で、区切りごとに呼ぶ）。
# 待つ時間は LANE_WAIT_MIN（分）で変えられる。読んだ記録は、作業フォルダの .lane-seen（git に入れない）。
# 待っている間は何も読み書きしないので、費用はかからない。
set -u
D=$(git rev-parse --show-toplevel 2>/dev/null) || { echo "git の作業フォルダの中で呼ぶ"; exit 1; }
F=$D/LANE.md; Q=$D/LANE_QUEUE.md; R=$D/LANE_RULES.md; S=$D/.lane-seen
[[ -f $F ]] || { echo "LANE.md が無い：$F"; exit 1; }
grep -qx '.lane-seen' $D/.git/info/exclude 2>/dev/null || echo '.lane-seen' >> $D/.git/info/exclude 2>/dev/null
sum() { cat $F $Q $R 2>/dev/null | { md5 -q 2>/dev/null || md5sum | cut -d' ' -f1; }; }
case ${1:-wait} in
  ack) sum > $S; echo "LANE.md を読んだと記録した（$(date '+%m-%d %H:%M')）"; exit 0 ;;
  check) [[ -f $S && $(sum) == $(<$S) ]] && echo "変化なし" || echo "指示が変わった：LANE.md の「いまの指示」と LANE_QUEUE.md を読み直す"; exit 0 ;;
esac
n=$(( ${LANE_WAIT_MIN:-25} * 3 ))
for i in {1..$n}; do
  if [[ ! -f $S || $(sum) != $(<$S) ]]; then echo "指示が変わった：LANE.md の「いまの指示」と LANE_QUEUE.md を読み直す（$(date '+%m-%d %H:%M')）"; exit 0; fi
  sleep 20
done
echo "変化なし（$(date '+%m-%d %H:%M')）。もう一度 ../study/tools/lane_wait.sh を呼んで待つ。"
