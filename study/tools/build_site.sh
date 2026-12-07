#!/bin/sh
# study/notes の TeX の文書から、HTML のページ（study/site/）を作り直す。PDF と同じソースから作る。
#
# 使い方（リポジトリの直下で）：sh study/tools/build_site.sh [版] [ソースの URL]
# 例：sh study/tools/build_site.sh grh-snapshot https://github.com/<利用者>/<リポジトリ>/blob/main/grh-refactored/src/
#   版           Lean の宣言の名前を場所に直すのに使う、study/data/<版>/ の名前（既定 grh-snapshot）
#   ソースの URL  宣言の名前と場所のリンクの先（その下に New/…、Lib/… がある所）。省くと、リンクにしない
# 作るもの：study/site/<文書>/（セクションごとのページ。tex_to_html.py）。入口のページ study/site/index.html は手で書いたもので、触らない。
# 公開のサイト（.github/workflows/pages.yml）では、study/site/ の中身が根、その横に report/ と notes/ が並ぶ。
# PDF へのリンクは、その並びに合わせて ../notes/<文書>.pdf にしてある（手元でファイルを開くと、PDF へのリンクだけ切れる）。
# PDF は作らない（PDF は study/notes で latexmk）。文書を直したら、latexmk とこの道具の両方を回す。
ED="${1:-grh-snapshot}"; URL="$2"
T=study/tools; OUT=study/site
mkdir -p "$OUT"
# mainproof は、2026-12-02 で更新を止めた（古い版）。作り直すと、今の版の宣言でリンクを引き直してしまうので、回さない。
# どうしても作り直すときは：sh study/tools/build_site.sh <版> <URL> mainproof
# mainInequality は、部・章・節の三階層の文書（定理の番号は「部.章.番号」）。ほかは二階層
# 2026-12-07：endgame-grh と mainInequality は、一つの文書 grhProof にまとめた。古い二つは、更新を止めた（アーカイブ。作り直さない）。
# grhProof は、古い二つとブロックの id が重なるので、\\bref は自分の中だけで引く（--brefs-self）。
for d in ${3:-grhProof}; do
  LV=0; [ "$d" = mainInequality ] && LV=1; [ "$d" = grhProof ] && LV=1
  SELF=; [ "$d" = grhProof ] && SELF=--brefs-self
  PYTHONHASHSEED=0 python3 -P -s $T/tex_to_html.py study/notes/$d.tex $OUT/$d --edition "$ED" ${URL:+--source-url "$URL"} --pdf ../notes/$d.pdf --home ../ --thm-level $LV $SELF || exit 1
done
echo "作った：$OUT/ の下の、指定した文書（既定は grhProof。入口のページ $OUT/index.html は手で書いたもの。この道具は触らない）"
