#!/bin/zsh
# 並列の作業を、止めずに合わせ続ける。監視のチャットの道具。切り離して動かす：
#   nohup study/tools/par_daemon.sh > study/private/par/daemon.log 2>&1 &
# 止めるには： touch study/private/par/STOP
# くり返すこと：五つのレーンのブランチに新しいコミットがあれば、まとめ用の写し grh-par-merge の
# ブランチ merge に合わせ、全体のビルドと公理の検査を回す。通ったら、タグ verified を進め、
# 検査済みの写し grh-par-verified（ビルドの成果物つき）を置き換え、持ち場ごとの待ち行列と境界の一覧を
# 作り直す。結果は grh-par-verified/PAR_STATUS.md と study/private/par/PAR_STATUS.md に書く。
# ぶつかった・ビルドが落ちたときは、検査済みは進めず、状態ファイルに原因を書く。
# study/private/par/remote.conf があれば、ビルドと検査は借りた機械で回す（par_remote.sh）。合わせるのは手元の git。
set -u
ROOT=${0:A:h:h:h}; P=$ROOT/study/private/par; M=$ROOT/grh-par-merge
typeset -A BR=(a par-a b par-b c par-c d main e par-e)
typeset -A TERR=(a 1 b 2 c 5 d 3 e 4)
status() {  # $1 = 見出し、残りは本文
  { echo "# まとめの状態"; echo; echo "- 更新：$(date '+%Y-%m-%d %H:%M')"; echo "- 検査済みのコミット：$(git -C $M rev-parse --short verified 2>/dev/null)（$(git -C $M log -1 --format='%ad' --date=format:'%m-%d %H:%M' verified 2>/dev/null) のまとめ）"
    echo "- 最新のまとめ：$(git -C $M rev-parse --short merge)"; echo; echo "## $1"; echo; shift; print -l -- "$@"; } > $P/PAR_STATUS.md
  [[ -d $ROOT/grh-par-verified ]] && cp $P/PAR_STATUS.md $ROOT/grh-par-verified/PAR_STATUS.md
}
RT=$ROOT/study/tools/par_remote.sh
if [[ -f $P/remote.conf ]]; then
  source $P/remote.conf
  build() { $RT build; }
  axioms() { $RT exec lake env lean scripts/PrintAxioms.lean; }
  tool() {  # $1 = study/tools の Lean の道具、$2 = 手元の出力先
    $RT exec lake env lean --run ../study/tools/$1 /tmp/par-${2:t} >/dev/null && ssh -o BatchMode=yes $HOST cat /tmp/par-${2:t} > $2
  }
else
  build() { lake build; }
  axioms() { lake env lean scripts/PrintAxioms.lean; }
  tool() { lake env lean --run ../study/tools/$1 $2; }
fi
cd $M || exit 1
git rev-parse -q --verify verified >/dev/null || git tag verified merge
while [[ ! -e $P/STOP ]]; do
  git fetch -q --all
  n=0; for k in a b c d e; do n=$(( n + $(git rev-list --count merge..$k/${BR[$k]}) )); done
  if (( n == 0 )); then sleep 60; continue; fi
  echo "== $(date '+%m-%d %H:%M') 新しいコミット $n"
  conflict=""
  for k in a b c d e; do
    git merge -q --no-edit $k/${BR[$k]} >/dev/null 2>&1
    if [[ -n $(git diff --name-only --diff-filter=U) ]]; then
      conflict="持ち場 ${TERR[$k]}（${BR[$k]}）の合流でぶつかった：$(git diff --name-only --diff-filter=U | tr '\n' ' ')"; git merge --abort; break
    fi
  done
  if [[ -n $conflict ]]; then echo "!! $conflict"; status "合流でぶつかった（監視が直すまで、検査済みは進まない）" "$conflict"; sleep 600; continue; fi
  H=$(git rev-parse --short merge); LOG=$P/merge-$H.log
  build > $LOG 2>&1; rc=$?
  if (( rc != 0 )); then
    errs=$(grep -E '^error: src/' $LOG | sed -E 's/^error: (src\/[^:]*):([0-9]+).*$/\1:\2/' | sort -u | head -40)
    echo "!! ビルド失敗 $H"; status "全体のビルドが落ちている（まとめ $H。自分の持ち場のファイルがあれば、先に直す）" '```' ${(f)errs} '```' "" "エラーの全文：study/private/par/merge-$H.log"
    sleep 300; continue
  fi
  ax=$(axioms 2>&1)
  if [[ $(print -r -- $ax | grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$') != 5 ]]; then
    echo "!! 公理 $H"; status "公理の検査に落ちた（まとめ $H）" '```' ${(f)ax} '```'; sleep 300; continue
  fi
  git tag -f verified merge >/dev/null
  tool exists_theorems.lean $ROOT/study/private/snapshots/exists-verified.tsv
  rm -f $P/decl-users-verified.tsv $P/dead-verified.tsv
  tool decl_users.lean $P/decl-users-verified.tsv; tool dead_decls.lean $P/dead-verified.tsv
  [[ -f $P/remote.conf ]] && $RT promote
  python3 -I $P/make_queues.py verified grh-par-merge > $P/queues-verified.log 2>&1
  rm -rf $ROOT/grh-par-verified.new && cp -c -R $M $ROOT/grh-par-verified.new && rm -rf $ROOT/grh-par-verified.old
  [[ -d $ROOT/grh-par-verified ]] && mv $ROOT/grh-par-verified $ROOT/grh-par-verified.old
  mv $ROOT/grh-par-verified.new $ROOT/grh-par-verified && rm -rf $ROOT/grh-par-verified.old
  ex=$(wc -l < $ROOT/study/private/snapshots/exists-verified.tsv | tr -d ' ')
  echo "== $(date '+%m-%d %H:%M') 検査済み $H（New の存在定理 $ex）"
  status "検査済み（全体のビルド、五定理の公理とも通っている）" "- New の、結論が存在の定理：$ex 件" "- 薄い包み（PAR-COMPAT）：$(grep -r 'PAR-COMPAT' src | wc -l | tr -d ' ') 件、引き継ぎの印（HANDOFF）：$(grep -r 'HANDOFF' src | wc -l | tr -d ' ') 件"
done
echo "== STOP を見つけたので終わる"
