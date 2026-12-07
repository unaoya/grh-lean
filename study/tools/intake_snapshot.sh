#!/bin/sh
# 印（スナップショット）の取り込みを、一続きで行う。やり忘れと、写しの間のずれを防ぐための道具。
#
# 使い方（リポジトリの直下で）：sh study/tools/intake_snapshot.sh <印> [--build]
# 例：sh study/tools/intake_snapshot.sh snap-20261202-2 --build
#
# 前提：監視が grh-export/ をその印の版に置き換えてある（grh-export は印を持つ git のリポジトリ）。
# すること（上から順に。どこかで失敗したら、そこで止まる）：
#   1. grh-export の今の版が、その印と同じコミットであることを確かめる。
#   2. grh-snapshot を grh-snapshot-prev に退け、grh-export を grh-snapshot に写す。
#   3. 集計を作り直す（rebuild_data.sh。表は grh-snapshot/snapshots/<印>/tables から）。
#   4. 文書（DOCS の TeX）：名前の付け替え（renamed.tsv）、場所の付け替え、\leanhead の場所、冒頭の印の名前。
#   5. 公開用の写し grh-refactored/ を、同じ印から取り出す。CONTENTS の行数と題を合わせ、動いたパスを付け替える。
#   6. 確かめ：(a) grh-snapshot/src と grh-refactored/src が一字も違わないこと（違えば止まる）。
#      (b) 文書が引く名前と場所、(c) 案内の文書、(d) まとまりの順と独立、(e) まとまりの中の読み合い。
#   7. --build を付けると、PDF（latexmk）とサイト（build_site.sh）も作り直す。
# しないこと（手で行う）：モジュールの改名を案内の文書に当てること（対応表が印ごとに違うため）、
#   分けられたファイルを指す文書の中のパスの直し、引き継ぎの文書の「今の状態」以外の直し、コミット、監視への知らせ。
#   終わりに、残っている手作業の候補（文書の中の、もう無いパスなど）を出す。
# grh-snapshot-prev は消さない（場所の付け替えをやり直す時に要る）。確かめが済んだら、手で消す。
set -e
TAG="$1"; BUILD=0; [ "$2" = "--build" ] && BUILD=1
[ -n "$TAG" ] || { echo "使い方：sh study/tools/intake_snapshot.sh <印> [--build]"; exit 2; }
T=study/tools
# 対象の文書は、grhProof.tex（2026-12-07 から。一つにまとめた文書）。
# endgame-grh.tex と mainInequality.tex は、2026-12-07 で更新を止めた（アーカイブ）。mainproof.tex は 2026-12-02 から。
# 古い文書には、名前と場所の付け替えも、もうしない。
# 対象を替える時は、環境変数 INTAKE_DOCS で渡す（ほかの作業が編集している文書を外す、など）
DOCS="${INTAKE_DOCS:-study/notes/grhProof.tex}"
EDDOCS="grh-refactored/README.md grh-refactored/GUIDE.md grh-refactored/INDEX.md grh-refactored/CONTENTS.md"
URL=https://github.com/unaoya/grh-lean/blob/main/grh-refactored/src/
say() { echo; echo "== $*"; }

say "1. grh-export の版を確かめる"
H_TAG=$(git -C grh-export rev-parse "$TAG^{commit}") || { echo "grh-export に印 $TAG が無い"; exit 1; }
H_HEAD=$(git -C grh-export rev-parse HEAD)
[ "$H_TAG" = "$H_HEAD" ] || { echo "grh-export の今の版（$H_HEAD）が、印 $TAG（$H_TAG）と違う。止める"; exit 1; }
[ -d "grh-export/snapshots/$TAG/tables" ] || { echo "grh-export/snapshots/$TAG/tables が無い。止める"; exit 1; }
OLD=$(sed -n 's/^- Snapshot: `\(snap-[0-9-]*\)`.*/\1/p' grh-refactored/REFACTORED.md)
echo "印 $TAG（$(echo "$H_TAG" | cut -c1-8)）。前に取り込んだ印：${OLD:-不明}"
cat "grh-export/snapshots/$TAG/summary.txt" 2>/dev/null | head -8

say "2. grh-export を grh-snapshot に写す"
rm -rf grh-snapshot-prev
[ -d grh-snapshot ] && mv grh-snapshot grh-snapshot-prev
cp -c -R grh-export grh-snapshot

say "3. 集計を作り直す"
sh $T/rebuild_data.sh grh-snapshot grh-snapshot --tables "grh-snapshot/snapshots/$TAG/tables" --html | tail -3 | tee /tmp/intake_rebuild.$$
# 集計の道具が失敗しても先へ進める時は、環境変数 INTAKE_SKIP_REBUILD=1（D を外す書き換えの間は、名前の変わった宣言のせいで、古い集計の道具が失敗する。
# 文書の付け替えと公開用の写しは、集計に依らない。2026-12-05、集計の道具は、書き換えが済んでから直す、と決めた）
grep -q "失敗した道具： なし" /tmp/intake_rebuild.$$ || { rm -f /tmp/intake_rebuild.$$; if [ "${INTAKE_SKIP_REBUILD:-0}" = 1 ]; then echo "集計の道具が失敗した（INTAKE_SKIP_REBUILD=1 なので、先へ進む）"; else echo "集計の道具が失敗した。名前の変わった宣言を、道具と names.json で直してから、やり直す"; exit 1; fi; }
rm -f /tmp/intake_rebuild.$$

say "4. 文書の名前と場所"
REN="grh-snapshot/snapshots/$TAG/renamed.tsv"
[ "$(wc -l < "$REN" | tr -d ' ')" -gt 1 ] && python3 -P -s $T/rename_refs.py "$REN" $DOCS --apply | tail -3
[ -d grh-snapshot-prev ] && python3 -P -s $T/relocate_refs.py grh-snapshot-prev grh-snapshot $DOCS | tail -3
for d in $DOCS; do python3 -P -s $T/fill_leanhead.py grh-snapshot "$d" --refresh | tail -1; done
for d in $DOCS; do LVL=""; [ "$(basename $d)" = mainInequality.tex ] && LVL="--level subsubsection"; python3 -P -s $T/section_files.py "$d" $LVL | tail -1; done
if [ -n "$OLD" ] && [ "$OLD" != "$TAG" ]; then
  for d in $DOCS; do python3 - "$d" "$OLD" "$TAG" <<'PY'
import sys
p, old, new = sys.argv[1:]
L = open(p, encoding="utf-8").read().split("\n")
for i, l in enumerate(L[:120]):
    if old in l and "印" in l:
        L[i] = l.replace(old, new, 1); print(f"{p}：{i+1} 行目の印を {new} に"); break
else:
    print(f"{p}：冒頭に印 {old} が見つからない（手で確かめる）")
open(p, "w", encoding="utf-8").write("\n".join(L))
PY
  done
fi

say "5. 公開用の写し grh-refactored"
zsh $T/publish_refactored.sh grh-export "$TAG" | tail -1
python3 -P -s $T/sync_edition_contents.py grh-refactored grh-snapshot --apply | tail -1
python3 -P -s $T/fix_edition_paths.py grh-refactored $EDDOCS --apply | grep -v "決まらない：" || true

say "6a. grh-snapshot/src と grh-refactored/src が同じか"
if diff -rq grh-snapshot/src grh-refactored/src > /tmp/intake_diff.$$; then echo "同じ（$(find grh-refactored/src -name '*.lean' | wc -l | tr -d ' ') ファイル）"
else head -5 /tmp/intake_diff.$$; rm -f /tmp/intake_diff.$$; echo "コードが違う。止める"; exit 1; fi
rm -f /tmp/intake_diff.$$

say "6b. 文書が引く名前と場所"
python3 -P -s $T/check_doc_refs.py grh-snapshot $DOCS | grep "==\|見出しの名前\|名前空間つき\|候補\|二つ以上" | cut -c1-300
python3 - $DOCS <<'PY'
import os, re, sys
for p in sys.argv[1:]:
    s = open(p, encoding="utf-8").read()
    bad = sorted(m for m in set(re.findall(r"(?:New|Lib)/[A-Za-z0-9_/]+\.lean", s)) if not os.path.exists("grh-snapshot/src/" + m))
    fold = sorted(m for m in set(re.findall(r"\\src\{((?:New|Lib)/[A-Za-z0-9_/]+)\}", s)) if not os.path.exists("grh-snapshot/src/" + m))
    if bad or fold: print(f"  {p}：もう無いパス（手で直す） {bad + fold}")
PY

say "6c. 案内の文書"
python3 -P -s $T/check_edition_docs.py grh-refactored grh-snapshot $EDDOCS --list 12 | grep "==\|無いパス\|載っていない\|一覧" | cut -c1-400

say "6d. まとまりの順と独立"
PYTHONHASHSEED=0 python3 -P -s $T/layout_check.py grh-snapshot study/notes/layout-plan.json --drop-shared-proofs | grep -E "逆向き|独立の違反|どの規則にも" | cut -c1-120

say "6e. まとまりの中の読み合い"
PYTHONHASHSEED=0 python3 -P -s $T/import_use.py grh-snapshot grh-snapshot | tail -n +3 | head -20

python3 - "$TAG" "$H_TAG" "$OLD" <<'PY'
import datetime, re, sys
tag, h, old = sys.argv[1:]
p = "study/notes/refactor-handoff.md"; s = open(p, encoding="utf-8").read()
new = f"- メインが最後に取り込んだ印：`{tag}`（コミット `{h[:7]}`。{datetime.date.today().isoformat()} に取り込んだ。起点は `{old}`）。次の差分の起点は、この印。"
s2, n = re.subn(r"^- メインが最後に取り込んだ印：.*$", new, s, count=1, flags=re.M)
open(p, "w", encoding="utf-8").write(s2)
print("\n引き継ぎの文書の「取り込んだ印」の行を書き換えた" if n else "\n引き継ぎの文書に「取り込んだ印」の行が見つからない")
PY

if [ $BUILD = 1 ]; then
  say "7. PDF とサイト"
  for d in $DOCS; do b=$(basename "$d" .tex); (cd study/notes && latexmk "$b.tex" > /tmp/intake_lmk.$$ 2>&1 </dev/null; echo "$b：latexmk $?、未解決の参照 $(pdftotext "$b.pdf" - | grep -c '??' || true)"); done
  rm -f /tmp/intake_lmk.$$
  sh $T/build_site.sh grh-snapshot $URL | tail -4 | cut -c1-110
fi
say "済んだ。残り：上に出た手作業、（--build を付けていなければ）PDF とサイト、コミット（push はしない）、監視への知らせ、grh-snapshot-prev の削除"
