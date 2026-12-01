#!/bin/zsh
# 並列の作業の配り直し。まとめ用の写し grh-par-merge（ビルド済み）の状態を、四つの作業場
# （grh-par-a/b/c のブランチ par-*、grh-edit の main）に、ビルドの成果物ごと写す。監視のチャットの道具。
#   study/tools/par_redistribute.sh
# 前提：par_merge.sh が通っていること。四つの作業場に未コミットの変更が無く、どの作業場のコミットも
# すでに merge に入っていること（そうでなければ止まる）。作業場のフォルダ自体は置き換えない
# （開いている Codex の作業フォルダが変わらないように、中で fast-forward し、.lake/build だけ入れ替える）。
set -eu
ROOT=${0:A:h:h:h}; cd $ROOT
M=$(git -C grh-par-merge rev-parse merge)
[[ -z $(git -C grh-par-merge status --short | grep -v '^??') ]] || { echo "grh-par-merge に未コミットの変更がある"; exit 1; }
typeset -A DIR=(a grh-par-a b grh-par-b c grh-par-c d grh-edit e grh-par-e)
for k in a b c d e; do
  d=${DIR[$k]}
  [[ -z $(git -C $d status --short | grep -v '^??') ]] || { echo "$d に未コミットの変更がある"; exit 2; }
  git -C grh-par-merge merge-base --is-ancestor $(git -C $d rev-parse HEAD) $M || { echo "$d のコミットが merge に入っていない"; exit 3; }
done
for k in a b c d e; do
  d=${DIR[$k]}
  git -C $d fetch -q $ROOT/grh-par-merge merge
  git -C $d merge -q --ff-only $M
  rm -rf $d/.lake/build && cp -c -R grh-par-merge/.lake/build $d/.lake/build
  echo "$d: $(git -C $d branch --show-current) → $(git -C $d log -1 --format=%h)"
done
git -C grh-par-merge rev-parse --short merge > study/private/par/base
