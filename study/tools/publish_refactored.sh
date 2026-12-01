#!/bin/zsh
# 書き換えた版の、印の時点の Lean のコードとビルドに要るファイルだけを、公開用のフォルダ grh-refactored/ に
# 取り出す（外側のリポジトリで追跡する。コミットとプッシュはしない）。
#   study/tools/publish_refactored.sh <書き換えのリポジトリ> <印>     例： … grh-export snap-20261129-8
# 取り出すもの：src/、scripts/、元の grh/ にもある最上位のファイル（ライセンス、lakefile など）。
# 取り出さないもの：作業の記録（NOTES_*、HANDOFF_*、PAR_*、目録など）。これらは整理してから別に公開する。
# 取り出した後、個人が分かる文字列（手元のパス、メールアドレスなど）が無いことを確かめる。あれば止まる。
set -eu
ROOT=${0:A:h:h:h}; REPO=$ROOT/$1; TAG=$2; OUT=$ROOT/grh-refactored
KEEP=(src scripts .gitignore ATTRIBUTION.md CONTENTS.md Challenge.lean GUIDE.md INDEX.md LICENSE NOTICE README.md REFERENCES.md comparator.json lake-manifest.json lakefile.toml lean-toolchain)
H=$(git -C $REPO rev-parse --short "$TAG^{commit}")
rm -rf $OUT && mkdir $OUT && git -C $REPO archive $TAG $KEEP | tar -x -C $OUT
cat > $OUT/REFACTORED.md <<EOT
# Refactored edition (work in progress)

This folder is a snapshot of the refactored edition of the Lean proof in \`../grh/\`.
The refactoring keeps the five main theorems and their axioms unchanged; it rewrites
existence statements into explicit definitions with specification lemmas, removes
declarations the main theorems do not use, and moves declarations to where they belong.

- Snapshot: \`$TAG\` (commit \`$H\` of the working repository, which is not published)
- Checked at this snapshot: full \`lake build\`; the statements of the five main theorems;
  their axioms (\`propext\`, \`Classical.choice\`, \`Quot.sound\`)
- The notes under \`../study/\` describe this snapshot.
- \`README.md\`, \`GUIDE.md\`, \`INDEX.md\` and \`CONTENTS.md\` describe this edition. They are brought up to
  date at each snapshot (\`../study/tools/sync_edition_contents.py\`, \`../study/tools/check_edition_docs.py\`).
EOT
bad=$(grep -rIlE "/Users/|@gmail|@[a-z0-9.-]+\.(com|jp|org)|[0-9]+\.[0-9]+\.[0-9]+\.[0-9]+" $OUT --include='*.md' --include='*.py' --include='*.toml' --include='*.json' | head) || true
bad2=$(grep -rIlE "/Users/|@gmail" $OUT/src | head) || true
[[ -z $bad2 ]] || { echo "個人が分かる文字列が src にある：$bad2"; exit 2; }
[[ -z $bad ]] || echo "確かめる（アドレスらしい文字列）：$bad"
echo "取り出した：$TAG（$H）→ grh-refactored/（$(find $OUT -type f | wc -l | tr -d ' ') ファイル）"
