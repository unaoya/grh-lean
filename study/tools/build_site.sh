#!/bin/sh
# study/notes の TeX の文書から、HTML のページ（study/site/）を作り直す。PDF と同じソースから作る。
#
# 使い方（リポジトリの直下で）：sh study/tools/build_site.sh [版] [ソースの URL]
# 例：sh study/tools/build_site.sh grh-snapshot https://github.com/<利用者>/<リポジトリ>/blob/main/grh-refactored/src/
#   版           Lean の宣言の名前を場所に直すのに使う、study/data/<版>/ の名前（既定 grh-snapshot）
#   ソースの URL  宣言の名前と場所のリンクの先（その下に New/…、Lib/… がある所）。省くと、リンクにしない
# 作るもの：study/site/<文書>/（セクションごとのページ。tex_to_html.py）と、study/site/index.html（文書の一覧）。
# PDF は作らない（PDF は study/notes で latexmk）。文書を直したら、latexmk とこの道具の両方を回す。
ED="${1:-grh-snapshot}"; URL="$2"
T=study/tools; OUT=study/site
mkdir -p "$OUT"
for d in mainproof endgame-grh; do
  PYTHONHASHSEED=0 python3 -P -s $T/tex_to_html.py study/notes/$d.tex $OUT/$d --edition "$ED" ${URL:+--source-url "$URL"} --pdf ../../notes/$d.pdf || exit 1
done
cat > $OUT/index.html <<'HTML'
<!doctype html>
<html lang="ja"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>grh-lean を読む</title><link rel="stylesheet" href="mainproof/style.css"></head>
<body><div class="wrap"><main>
<h1>grh-lean を読む</h1>
<p class="note">ここにある文章は、すべて Claude（AI）が作成した。人間の著者は、内容をすべて理解・確認しているわけではない。grh-lean の証明は、機械の検査を通っただけで、数学者が通して読んだものではない。ここにある文書は、その Lean のコードを読んで整理した記録で、リーマン予想・一般リーマン予想が証明されたと主張するものではない。</p>
<div class="toc"><ol>
<li><a href="mainproof/index.html">主不等式の証明：テータ持ち上げを中心に</a>（<a href="../notes/mainproof.pdf">PDF</a>）</li>
<li><a href="endgame-grh/index.html">主不等式からリーマン予想まで</a>（<a href="../notes/endgame-grh.pdf">PDF</a>）</li>
<li><a href="../report/index.html">コードの分析：依存の図と数</a></li>
</ol></div>
<p class="crumb">HTML と PDF は、同じ TeX のソース（study/notes）から作っている。定理の番号は、両方で同じである。</p>
</main></div></body></html>
HTML
echo "作った：$OUT/index.html"
