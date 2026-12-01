#!/bin/zsh
# 並列の作業で、一つのレーンが自分で同期する。レーンの Codex が、区切り（コミット済みで、作業ツリーが
# クリーンな時）に呼ぶ：
#   ../study/tools/par_sync_lane.sh          （自分の作業フォルダの中で）
#   ../study/tools/par_sync_lane.sh --latest （全体のビルドが自分の持ち場で落ちているとき。検査前の最新のまとめを取り込む）
# すること：検査済みの状態（grh-par-verified。全体のビルドと公理の検査が通った、五つのレーンのまとめ）を
# 自分のブランチに取り込み、ビルドの成果物を検査済みのものに入れ替え、持ち場の待ち行列・境界の一覧・
# ファイルの一覧を新しいものに置き換える。まとめの状態（PAR_STATUS.md）を表示する。
# 取り込みの後、自分のまだ検査されていないコミットで変えたモジュールは、作り直しになる。
set -u
ROOT=${0:A:h:h:h}; D=$(git rev-parse --show-toplevel) || exit 1; V=$ROOT/grh-par-verified
typeset -A TERR=(grh-par-a 1 grh-par-b 2 grh-par-d 3 grh-par-e 4 grh-par-c 5)
K=${TERR[${D:t}]:-}; [[ -n $K ]] || { echo "このフォルダは、どの持ち場でもない: $D"; exit 1; }
[[ -z $(git -C $D status --short | grep -v '^??') ]] || { echo "作業ツリーに未コミットの変更がある。コミットしてから呼ぶ。"; exit 2; }
[[ -d $V ]] || { echo "検査済みの写しが、まだ無い。そのまま作業を続けてよい。"; exit 0; }
echo "---- まとめの状態 ----"; cat $ROOT/study/private/par/PAR_STATUS.md 2>/dev/null; echo "----------------------"
if [[ ${1:-} == --latest ]]; then
  # 検査前の最新のまとめ（全体のビルドが落ちている状態）を取り込む。自分の持ち場のエラーを直すため。
  V=$ROOT/grh-par-merge
  T=$(git -C $V rev-parse merge) || exit 1; REF=merge
else
  T=$(git -C $V rev-parse verified) || exit 1; REF=verified
fi
if git -C $D merge-base --is-ancestor $T HEAD 2>/dev/null; then
  echo "その状態（$(git -C $V rev-parse --short $REF)）は、もう取り込んである。"
else
  git -C $D fetch -q $V $REF || exit 1
  if ! git -C $D merge -q --no-edit FETCH_HEAD; then
    echo "取り込みでぶつかった："; git -C $D diff --name-only --diff-filter=U; git -C $D merge --abort
    echo "取り込みを取り消した。今の状態のまま作業を続け、NOTES にこのことを書く。"; exit 3
  fi
  if [[ -f $ROOT/study/private/par/remote.conf ]]; then
    # ビルドは借りた機械で回している。向こうの成果物を、検査済みのものに入れ替える。
    [[ ${1:-} == --latest ]] || $ROOT/study/tools/par_remote.sh adopt
    echo "取り込んだ：$(git -C $D log -1 --format='%h')。"
  else
    for try in 1 2 3; do
      rm -rf $D/.lake/build.new && cp -c -R $V/.lake/build $D/.lake/build.new 2>/dev/null && break
      sleep 20
    done
    [[ -d $D/.lake/build.new ]] || { echo "ビルドの成果物を写せなかった。lake build で作り直しになる。"; exit 0; }
    rm -rf $D/.lake/build && mv $D/.lake/build.new $D/.lake/build
    echo "取り込んだ：$(git -C $D log -1 --format='%h')。ビルドの成果物を、検査済みのものに入れ替えた。"
  fi
  mine=$(git -C $D diff --name-only $T HEAD -- src | wc -l | tr -d ' ')
  echo "自分のまだ検査されていない変更：$mine ファイル（次のビルドで、その分が作り直しになる）。"
fi
for f in QUEUE_$K.tsv BOUNDARY_$K.tsv FILES_$K.txt; do
  [[ -f $ROOT/study/private/par/territory/$f ]] && cp $ROOT/study/private/par/territory/$f $D/$f
done
echo "待ち行列・境界の一覧を置き換えた（QUEUE_$K.tsv $(( $(wc -l < $D/QUEUE_$K.tsv) - 1 )) 行）。ほかの持ち場からの引き継ぎ：HANDOFF_*.md を読む。"
