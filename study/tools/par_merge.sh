#!/bin/zsh
# 並列の作業（grh-par-a/b/c のブランチ par-*、grh-edit の main）を、まとめ用の写し grh-par-merge の
# ブランチ merge に合わせ、全体のビルド、公理の検査、残りの存在定理の数を出す。監視のチャットの道具。
#   study/tools/par_merge.sh            合わせてビルドする
#   study/tools/par_merge.sh --status   各担当の新しいコミットを見るだけ
# 五つ目の担当 E（grh-par-e。Lib の移動）は、全体の作り直しになるので、ここでは合わせない。
# E の作業が済んだ時に、grh-par-merge で手で合わせる（git merge e/par-e）。
# 合流でぶつかったら、そこで止まる（git merge --abort して、ぶつかったファイルを出す）。
set -u
ROOT=${0:A:h:h:h}
cd $ROOT/grh-par-merge || exit 1
typeset -A BR=(a par-a b par-b c par-c d main e par-e)
# 担当の外の編集を調べる起点：最後に配り直したコミット（study/private/par/base に書く）
BASE=$(cat $ROOT/study/private/par/base 2>/dev/null || echo dbc2ad6)
git fetch -q --all
for k in a b c d e; do
  echo "== $k: $(git rev-list --count merge..$k/${BR[$k]}) 個の新しいコミット、最新 $(git log -1 --format='%h %ad %s' --date=format:'%H:%M' $k/${BR[$k]})"
done
[[ ${1:-} == --status ]] && exit 0
for k in a b c d e; do
  if ! git merge -q --no-edit $k/${BR[$k]} 2>&1 | tail -5; then :; fi
  if [[ -n $(git diff --name-only --diff-filter=U) ]]; then
    echo "!! $k の合流でぶつかった:"; git diff --name-only --diff-filter=U; git merge --abort; exit 2
  fi
done
echo "== 合わせた: $(git log -1 --format='%h')"
echo "== 二つ以上の担当が編集したファイル（最後の配り直し $BASE から。その担当だけのコミットで数える。あれば）"
for k in a b c d e; do
  others=()
  for j in a b c d e; do [[ $j != $k ]] && others+=("^$j/${BR[$j]}"); done
  git log --no-merges --format= --name-only $k/${BR[$k]} "${others[@]}" ^$BASE -- src | sort -u | sed "s/$/ $k/"
done | sort | awk '{f[$1]=f[$1] " " $2; n[$1]++} END{for (x in n) if (n[x]>1) print "  " x ":" f[x]}'
LOG=$ROOT/study/private/par/merge-$(git log -1 --format=%h).log
lake build > $LOG 2>&1; rc=$?
echo "== lake build: 終了コード $rc（$(grep -c '^error' $LOG) 個の error 行。ログ $LOG）"
grep -E '^error|✖' $LOG | head -20
[[ $rc -ne 0 ]] && exit 3
lake env lean scripts/PrintAxioms.lean 2>&1 | sed 's/^/  /'
lake env lean --run ../study/tools/exists_theorems.lean $ROOT/study/private/par/exists-merge.tsv && echo "== 残りの存在定理: $(wc -l < $ROOT/study/private/par/exists-merge.tsv)"
echo "== PAR-COMPAT の数: $(grep -rl 'PAR-COMPAT' src | wc -l | tr -d ' ') ファイル、$(grep -r 'PAR-COMPAT' src | wc -l | tr -d ' ') 箇所"
