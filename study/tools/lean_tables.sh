#!/bin/sh
# Lean から取り出す表（宣言の表、choose の表、choose される存在定理の証明が構成的か）を、一つのフォルダに作る。
# ビルド済みの Lake のプロジェクトのフォルダの中で呼ぶ（手元でも、借りた機械でもよい）。ソースは読むだけ。
#
# 使い方：sh <study/tools の場所>/lean_tables.sh <出力のフォルダ>
# 例（手元）：cd grh-snapshot && sh ../study/tools/lean_tables.sh /tmp/tables
# 例（借りた機械。写しのフォルダの中で）：
#   ../study/tools/par_remote.sh exec sh ../study/tools/lean_tables.sh /tmp/tables-<印>
#   のあと、向こうの /tmp/tables-<印> を tar で取り戻して grh-export/snapshots/<印>/tables/ に置く。
# 作るもの（<出力>/ の下）：
#   module-list.txt        src/ の Lib・New の全ファイルと Main・Statements（モジュールの名前）
#   decls.*.tsv            dump_decls.lean の出力（decls.decls.tsv、decls.deps.tsv、decls.modules.tsv など）
#   decls.choose.tsv       choose_uses.lean の出力
#   choose-theorems.txt、choose-defs.txt、choose-witness.tsv   choose_witness.lean の入力と出力
# 取り込む側は、sh study/tools/rebuild_data.sh <版> <版のフォルダ> --tables <このフォルダ> で使う
# （--lean の代わり。版のフォルダにビルドの成果物が要らない）。
set -eu
OUT="$1"; T=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$OUT"
( cd src && find $(ls -d Lib New Foundations NumberTheory Representations AutomorphicTheory GaloisRepresentations KeyTheorems LiftTower MainProof 2>/dev/null) -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort; for m in Main Statements; do if [ -f $m.lean ]; then echo $m; fi; done ) > "$OUT/module-list.txt"
lake env lean --run "$T/dump_decls.lean" "$OUT/module-list.txt" "$OUT/decls"
lake env lean --run "$T/choose_uses.lean" "$OUT/module-list.txt" "$OUT/decls.choose.tsv"
tail -n +2 "$OUT/decls.choose.tsv" | cut -f3 | sort -u > "$OUT/choose-theorems.txt"
tail -n +2 "$OUT/decls.choose.tsv" | cut -f1 | sort -u > "$OUT/choose-defs.txt"
lake env lean --run "$T/choose_witness.lean" "$OUT/module-list.txt" "$OUT/choose-theorems.txt" "$OUT/choose-defs.txt" "$OUT/choose-witness.tsv"
ls "$OUT"
