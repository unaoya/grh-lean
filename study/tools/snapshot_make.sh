#!/bin/zsh
# リファクタリングの区切りに印を付ける（決まりは study/notes/refactor-handoff.md）。監視のチャットの道具。
#   study/tools/snapshot_make.sh <写す元のフォルダ> <コミット> <印の名前> <起点の印の名前> <起点のコミット>
#   例： study/tools/snapshot_make.sh grh-par-merge 7f10136 snap-20261129-2 snap-20261129-1 85a140c
# すること：grh-export/ を、写す元の指定のコミットの写し（.lake つき）に置き換える → lake build →
# 公理の検査 → 宣言の表（study/private/snapshots/decls-<印>.tsv）→ 起点の表との差分
# （grh-export/snapshots/<印>/）→ タグ（写す元、grh-export）。
# 検査に落ちたら、タグを付けずに止まる。SNAPSHOTS.md は、出てきた summary.txt を見て人（監視）が書く。
# study/private/par/remote.conf があれば、ビルドと Lean の道具は借りた機械で回す（par_remote.sh）。手元では
# ビルドしないので、grh-export/ の .lake/build は消しておく（古い成果物を読まないように）。手元の成果物が
# 要る時は、最後に --local-build を付ける（手元で lake build する。時間がかかる）。
set -eu
ROOT=${0:A:h:h:h}; SRC=$1; COMMIT=$2; TAG=$3; BASETAG=$4; BASECOMMIT=$5
SNAP=$ROOT/study/private/snapshots
[[ -f $SNAP/decls-$BASETAG.tsv ]] || { echo "起点の表が無い: $SNAP/decls-$BASETAG.tsv"; exit 1; }
cd $ROOT
rm -rf grh-export.new && cp -c -R $SRC grh-export.new
cd grh-export.new && git reset -q --hard $COMMIT && git clean -qfd -e .lake -e snapshots
RT=$ROOT/study/tools/par_remote.sh
if [[ -f $ROOT/study/private/par/remote.conf && ${6:-} != --local-build ]]; then
  source $ROOT/study/private/par/remote.conf
  rm -rf .lake/build
  build() { $RT build; }
  axioms() { $RT exec lake env lean scripts/PrintAxioms.lean; }
  tool() { $RT exec lake env lean --run ../study/tools/$1 /tmp/snap-${2:t} >/dev/null && ssh -o BatchMode=yes $HOST cat /tmp/snap-${2:t} > $2; }
else
  build() { lake build; }
  axioms() { lake env lean scripts/PrintAxioms.lean; }
  tool() { lake env lean --run ../study/tools/$1 $2; }
fi
build > $SNAP/build-$TAG.log 2>&1 || { echo "ビルド失敗: $SNAP/build-$TAG.log"; exit 2; }
tail -1 $SNAP/build-$TAG.log
axioms > $SNAP/axioms-$TAG.txt 2>&1; cat $SNAP/axioms-$TAG.txt
bad=$(grep -c 'depends on axioms' $SNAP/axioms-$TAG.txt || true); ok=$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' $SNAP/axioms-$TAG.txt || true)
[[ $bad == 5 && $ok == 5 ]] || { echo "公理の検査に落ちた"; exit 3; }
tool snapshot_decls.lean $SNAP/decls-$TAG.tsv
tool exists_theorems.lean $SNAP/exists-$TAG.tsv
[[ -s $SNAP/decls-$TAG.tsv && -s $SNAP/exists-$TAG.tsv ]] || { echo "宣言の表を作れなかった"; exit 5; }
# メインの分析が Lean から取り出す表（study/tools/lean_tables.sh）。借りた機械で作り、snapshots/<印>/tables/ に置く。
# 手元でビルドした時（--local-build）は作らない（メインが、手元の成果物から自分で作れる）。
TABLES=""
if [[ -f $ROOT/study/private/par/remote.conf && ${6:-} != --local-build ]]; then
  $RT exec sh ../study/tools/lean_tables.sh /tmp/tables-$TAG > $SNAP/tables-$TAG.log 2>&1 || { echo "分析の表を作れなかった: $SNAP/tables-$TAG.log"; exit 6; }
  TABLES=$SNAP/tables-$TAG; rm -rf $TABLES; mkdir -p $TABLES
  ssh -o BatchMode=yes $HOST "tar -C /tmp/tables-$TAG -czf - ." | tar -C $TABLES -xzf -
  [[ -s $TABLES/decls.decls.tsv ]] || { echo "分析の表が空"; exit 6; }
fi
cd $ROOT
# 名前空間の付け替え（フォルダを合わせる作業）：起点の印の後に足された対応表 RENAMES_*.tsv が在れば、まとめて、
# 逆向きの対応表を当てた宣言の表（指紋の中の定数名を、元の名前に戻したもの）を取り、それと起点を比べる。
# 名前だけが変わった宣言は、差分に出ず、renamed-by-table.tsv に出る。次の印の起点には、ふつうの表を使う。
NEWTAB=$SNAP/decls-$TAG.tsv; RENAMES=""
for f in grh-export.new/RENAMES_*.tsv(N); do
  git -C grh-export.new cat-file -e $BASECOMMIT:${f:t} 2>/dev/null || RENAMES="$RENAMES $f"
done
if [[ -n $RENAMES ]]; then
  [[ -f $ROOT/study/private/par/remote.conf && ${6:-} != --local-build ]] || { echo "対応表つきの差分は、借りた機械でだけ作れる"; exit 7; }
  { print 'old\tnew'; for f in ${=RENAMES}; do awk -F'\t' 'NR>1 && $1!=$2 {print $1"\t"$2}' $f; done } > $SNAP/renames-$TAG.tsv
  awk -F'\t' 'NR>1 {print $2"\t"$1}' $SNAP/renames-$TAG.tsv > $SNAP/renames-$TAG.inverse.tsv
  scp -q -o BatchMode=yes $SNAP/renames-$TAG.inverse.tsv $HOST:/tmp/renames-$TAG.inverse.tsv
  ( cd grh-export.new && $RT exec lake env lean --run ../study/tools/snapshot_decls.lean /tmp/snap-asold-$TAG.tsv Main /tmp/renames-$TAG.inverse.tsv >/dev/null && ssh -o BatchMode=yes $HOST cat /tmp/snap-asold-$TAG.tsv > $SNAP/decls-$TAG.asold.tsv )
  [[ -s $SNAP/decls-$TAG.asold.tsv ]] || { echo "逆向きの対応表を当てた表を作れなかった"; exit 7; }
  NEWTAB=$SNAP/decls-$TAG.asold.tsv; export SNAPSHOT_RENAMES=$SNAP/renames-$TAG.tsv
fi
python3 -I study/tools/snapshot_diff.py $SNAP/decls-$BASETAG.tsv $NEWTAB grh-export.new/src $SNAP/$TAG grh-export.new $BASECOMMIT $COMMIT
[[ -n $RENAMES ]] && cp $SNAP/renames-$TAG.tsv $SNAP/$TAG/renames.tsv
grep -q '違う、または無い' $SNAP/$TAG/summary.txt && { echo "主定理の型が違う"; exit 4; }
grep -q 'Statements の宣言 5 個のうち、型か値が変わったもの: 0 ' $SNAP/$TAG/summary.txt || { echo "Statements が変わった"; exit 4; }
echo "残りの存在定理: $(wc -l < $SNAP/exists-$TAG.tsv)" | tee -a $SNAP/$TAG/summary.txt
rm -rf grh-export.new/snapshots; mkdir -p grh-export.new/snapshots
cp -R $SNAP/$TAG grh-export.new/snapshots/
[[ -n $TABLES ]] && cp -R $TABLES grh-export.new/snapshots/$TAG/tables
git -C $SRC tag -f $TAG $COMMIT; git -C grh-export.new tag -f $TAG $COMMIT
rm -rf grh-export && mv grh-export.new grh-export
echo "印 $TAG を $COMMIT に付けた。grh-export/ を置き換えた。"
