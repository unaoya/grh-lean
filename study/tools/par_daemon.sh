#!/bin/zsh
# 並列の作業を、止めずに合わせ続ける。監視のチャットの道具。切り離して動かす：
#   nohup study/tools/par_daemon.sh >> study/private/par/daemon.log 2>&1 &
# 止めるには： touch study/private/par/STOP
# 監視が手で直す時： touch study/private/par/HOLD → BUSY が消えるのを待つ → 直す → rm HOLD; touch RECHECK
# くり返すこと：五つのレーンのブランチに新しいコミットがあれば、まとめ用の写し grh-par-merge の
# ブランチ merge に合わせ、全体のビルドと公理の検査を回す。通ったら、タグ verified を進め、
# 検査済みの写し grh-par-verified（ビルドの成果物つき）を置き換え、持ち場ごとの待ち行列と境界の一覧を
# 作り直す。結果は grh-par-verified/PAR_STATUS.md と study/private/par/PAR_STATUS.md に書く。
# ぶつかった・ビルドが落ちたときは、検査済みは進めず、状態ファイルに原因を書く。
# import の行だけのぶつかりと、動いたモジュールへの古い import は、機械で解く（resolve_import_conflicts.py、
# fix_moved_imports.py。記録は study/private/par/auto-resolve.log）。それ以外のぶつかりは、監視が直す。
# study/private/par/remote.conf があれば、ビルドと検査は借りた機械で回す（par_remote.sh）。合わせるのは手元の git。
set -u
ROOT=${0:A:h:h:h}; P=$ROOT/study/private/par; M=$ROOT/grh-par-merge
typeset -A BR=(a par-a b par-b c par-c d par-d e par-e)
typeset -A TERR=(a 1 b 2 c 5 d 3 e 4)
# 待つ。ただし、監視が直して RECHECK を置いた時と、STOP が置かれた時は、すぐ戻る（10 秒ごとに見る）。
nap() { rm -f $P/BUSY; local t=$1; while (( t > 0 )) && [[ ! -e $P/RECHECK && ! -e $P/STOP ]]; do sleep 10; t=$(( t - 10 )); done; }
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
  rm -f $P/BUSY
  # 監視が、まとめの写しを手で直している間（study/private/par/HOLD が在る間）は、何もしない。
  # 監視は、HOLD を置いてから、BUSY（合流・ビルド・配り直しの最中の印）が消えるのを待って、直す。
  if [[ -e $P/HOLD ]]; then sleep 10; continue; fi
  git fetch -q --all
  n=0; for k in a b c d e; do n=$(( n + $(git rev-list --count merge..$k/${BR[$k]}) )); done
  # 監視がまとめの写しを手で直した時は、study/private/par/RECHECK を置くと、レーンの新しいコミットが無くても検査する
  if [[ -e $P/RECHECK ]]; then rm -f $P/RECHECK; n=$(( n + $(git rev-list --count verified..merge) )); fi
  if (( n == 0 )); then sleep 60; continue; fi
  echo "== $(date '+%m-%d %H:%M') 新しいコミット $n"
  touch $P/BUSY
  [[ -e $P/HOLD ]] && continue   # 置かれた直後なら、譲る
  conflict=""
  for k in a b c d e; do
    git merge -q --no-edit $k/${BR[$k]} >/dev/null 2>&1
    if [[ -n $(git diff --name-only --diff-filter=U) ]]; then
      # import の行だけのぶつかりは、機械で解く（両側の行を合わせ、在るモジュールの行だけ残す）。
      nu=$(git diff --name-only --diff-filter=U | wc -l | tr -d ' ')
      if python3 -I $ROOT/study/tools/resolve_import_conflicts.py $M --apply >> $P/auto-resolve.log 2>&1 && [[ -z $(git diff --name-only --diff-filter=U) ]]; then
        git commit -q --no-edit && echo "   持ち場 ${TERR[$k]}（${BR[$k]}）：import の行のぶつかり $nu ファイルを、機械で解いた"
      else
        conflict="持ち場 ${TERR[$k]}（${BR[$k]}）の合流でぶつかった：$(git diff --name-only --diff-filter=U | tr '\n' ' ')"; git merge --abort; break
      fi
    fi
  done
  # 合流の後、動いたモジュールを、動く前の名前で読んでいる import を、機械で付け替える（候補が一つのものだけ）。
  if [[ -z $conflict ]]; then
    python3 -I $ROOT/study/tools/fix_moved_imports.py $M --apply >> $P/auto-resolve.log 2>&1
    if [[ -n $(git status --porcelain -- src | grep -v '^??') ]]; then
      git add -A src && git commit -q -m "Point imports at modules moved on another lane" && echo "   動いたモジュールの import を、機械で付け替えた（$(git show --stat --format= HEAD | tail -1 | sed 's/^ *//')）"
    fi
  fi
  if [[ -n $conflict ]]; then echo "!! $conflict"; status "合流でぶつかった（監視が直すまで、検査済みは進まない）" "$conflict"; nap 300; continue; fi
  H=$(git rev-parse --short merge); LOG=$P/merge-$H.log
  build > $LOG 2>&1; rc=$?
  if (( rc != 0 )); then
    errs=$(grep -E '^error: src/' $LOG | sed -E 's/^error: (src\/[^:]*):([0-9]+).*$/\1:\2/' | sort -u | head -40)
    echo "!! ビルド失敗 $H"; status "全体のビルドが落ちている（まとめ $H。自分の持ち場のファイルがあれば、先に直す）" '```' ${(f)errs} '```' "" "エラーの全文：study/private/par/merge-$H.log"
    nap 300; continue
  fi
  ax=$(axioms 2>&1)
  if [[ $(print -r -- $ax | grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$') != 5 ]]; then
    echo "!! 公理 $H"; status "公理の検査に落ちた（まとめ $H）" '```' ${(f)ax} '```'; nap 300; continue
  fi
  git tag -f verified $(git rev-parse $H) >/dev/null   # ビルドした版に付ける（枝の先でなく）
  tool exists_theorems.lean $ROOT/study/private/snapshots/exists-verified.tsv
  rm -f $P/decl-users-verified.tsv $P/dead-verified.tsv
  tool decl_users.lean $P/decl-users-verified.tsv; tool dead_decls.lean $P/dead-verified.tsv
  [[ -f $P/remote.conf ]] && $RT promote
  python3 -I $P/make_queues.py verified grh-par-merge > $P/queues-verified.log 2>&1
  rm -rf $ROOT/grh-par-verified.new && cp -c -R $M $ROOT/grh-par-verified.new && rm -rf $ROOT/grh-par-verified.old
  [[ -d $ROOT/grh-par-verified ]] && mv $ROOT/grh-par-verified $ROOT/grh-par-verified.old
  mv $ROOT/grh-par-verified.new $ROOT/grh-par-verified && rm -rf $ROOT/grh-par-verified.old
  # 最後の印からの変更の一覧（メインが、印を待たずに、検査済みの版の変化を追えるように）
  last=$(git tag --sort=-creatordate | grep '^snap-' | head -1)
  { echo "# 最後の印（$last）から、検査済みの版（$H）までの変更"; echo; echo "作り直し：$(date '+%Y-%m-%d %H:%M')。この写し（grh-par-verified）は、全体のビルドと五定理の公理を通った最新の版。印の表（宣言の差分、分析の表）は付いていない。"; echo
    git log --no-merges --date=format:'%m-%d %H:%M' --format='## %h　%cd　%s%n' --stat=120 $last..verified -- src | sed -e 's/^ \(.*\) | /- \1 | /' ; } > $ROOT/grh-par-verified/CHANGES.md 2>/dev/null
  ex=$(wc -l < $ROOT/study/private/snapshots/exists-verified.tsv | tr -d ' ')
  echo "== $(date '+%m-%d %H:%M') 検査済み $H（New の存在定理 $ex）"
  status "検査済み（全体のビルド、五定理の公理とも通っている）" "- New の、結論が存在の定理：$ex 件" "- 薄い包み（PAR-COMPAT）：$(grep -r 'PAR-COMPAT' src | wc -l | tr -d ' ') 件、引き継ぎの印（HANDOFF）：$(grep -r 'HANDOFF' src | wc -l | tr -d ' ') 件"
done
echo "== STOP を見つけたので終わる"
