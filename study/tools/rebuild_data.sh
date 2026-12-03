#!/bin/sh
# 一つの版について、HTML の材料（study/data/<版>/ の集計）を全部作り直す。読むだけ（study/data と study/report にだけ書く）。
#
# 使い方（リポジトリの直下で）：sh study/tools/rebuild_data.sh <版> <版のフォルダ> [--lean | --tables <フォルダ>] [--html]
# 例：sh study/tools/rebuild_data.sh grh-snapshot grh-snapshot --lean --html
#   <版>          study/data/<版>/ の名前（grh、grh-snapshot など）
#   <版のフォルダ>  Lake のプロジェクトのフォルダ（ビルド済みであること）
#   --lean        Lean から取り出す所（宣言の表、choose の表）もやり直す。数分かかる
#   --tables <フォルダ>  Lean から取り出す表を、よそで作ったもの（lean_tables.sh の出力）から取り込む（--lean の代わり。
#                 版のフォルダにビルドの成果物が無いときに使う）
#   --html        最後に study/report/index.html と ref.html を作る
# 失敗した道具は止めずに先へ進み、最後に一覧を出す（記録は study/data/<版>/rebuild.log）。
ED="$1"; DIR="$2"; shift 2
LEAN=0; HTML=0; TABLES=""; prev=""
for a in "$@"; do [ "$a" = "--lean" ] && LEAN=1; [ "$a" = "--html" ] && HTML=1; [ "$prev" = "--tables" ] && TABLES="$a"; prev="$a"; done
T=study/tools; D=study/data/$ED; PRE=$D/decls
mkdir -p "$D"
LOG=$D/rebuild.log; : > "$LOG"; FAIL=""
run() { name="$1"; shift; echo "== $name" >> "$LOG"; if "$@" >> "$LOG" 2>&1; then :; else FAIL="$FAIL $name"; echo "FAILED: $name"; fi; }
# 同点の行の並びが走らせるたびに変わらないように、ハッシュの種を固定する。-I は環境変数を全部無視するので、
# -I の中身のうち -P（作業フォルダを import の道に入れない）と -s（利用者の site を読まない）だけを付け、
# ほかの PYTHON* の変数は消してから、種だけを渡す。
for v in $(env | sed -n 's/^\(PYTHON[A-Z_]*\)=.*/\1/p'); do unset "$v"; done
export PYTHONHASHSEED=0
PY="python3 -P -s"

if [ -n "$TABLES" ]; then
  # Lean の表を、よそで作ったもの（lean_tables.sh の出力）から取り込む。版のフォルダにビルドの成果物は要らない
  C=study/data/choose
  cp "$TABLES"/decls.*.tsv "$D/" && cp "$TABLES/module-list.txt" "$D/module-list.txt" \
    && cp "$TABLES/choose-theorems.txt" $C/theorems-$ED.txt && cp "$TABLES/choose-defs.txt" $C/defs-$ED.txt \
    && cp "$TABLES/choose-witness.tsv" $C/witness-$ED.tsv || FAIL="$FAIL tables"
fi
if [ "$LEAN" = 1 ]; then
  # モジュールの一覧は、版の src/ から作り直す（ファイルが足されたり移ったりするので）
  ( cd "$DIR/src" && find Lib New -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort; echo Main; echo Statements ) > "$D/module-list.txt"
  ( cd "$DIR" && lake env lean --run ../$T/dump_decls.lean ../$D/module-list.txt ../$PRE ) >> "$LOG" 2>&1 || FAIL="$FAIL dump_decls"
  ( cd "$DIR" && lake env lean --run ../$T/choose_uses.lean ../$D/module-list.txt ../$PRE.choose.tsv ) >> "$LOG" 2>&1 || FAIL="$FAIL choose_uses"
  # choose される存在定理の証明が構成的か（定理と定義の名前の一覧は、choose の表から作る）
  C=study/data/choose
  tail -n +2 $PRE.choose.tsv | cut -f3 | sort -u > $C/theorems-$ED.txt
  tail -n +2 $PRE.choose.tsv | cut -f1 | sort -u > $C/defs-$ED.txt
  ( cd "$DIR" && lake env lean --run ../$T/choose_witness.lean ../$D/module-list.txt ../$C/theorems-$ED.txt ../$C/defs-$ED.txt ../$C/witness-$ED.tsv ) >> "$LOG" 2>&1 || FAIL="$FAIL choose_witness"
fi

A1=CyclotomicTower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination
A2=New.Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize
A4=New.Data.sharpnessVacuumScale_spec
UP=New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top,ProductFormula.coordinateMinorNorm_le_of_colengthNorm,MatrixAlgebra.exists_few_translates_finrank_map_ge
LO=New.Data.mul_totalRemainder_le_of_short_target_family

# 宣言の表の集計（接頭辞を受け取る道具）
run summarize_decls $PY $T/summarize_decls.py $PRE $D/summary.md
run cite_counts     $PY $T/cite_counts.py $PRE $D/cites.md $D/topdown.json
run deps_levels     $PY $T/deps_levels.py $PRE $D/deps-levels.md $D/deps-levels.json
run folder_order    $PY $T/folder_order.py $PRE $D/folder-order.md $D/folder-order.json
run lib_users       $PY $T/lib_users.py $ED --out $D/lib-users.md --tsv $D/lib-users.tsv
run folder_matrix   $PY $T/folder_matrix.py $ED --out $D/folder-matrix.md
run graph_new       $PY $T/graph_new.py $PRE $D/new-graph.md
run backrefs        $PY $T/folder_backrefs.py $ED --prefix Lib
run star_structure  $PY $T/star_structure.py $D $DIR/src $D/star-structure.md $D/star-structure.json
run branch_layout   $PY $T/branch_layout.py $D $D/branch-layout.md $D/branch-layout.json
run edge_kinds      $PY $T/edge_kinds.py $D $D/edge-kinds.md $D/edge-kinds.json
run bound_comp      $PY $T/bound_composition.py $D 全部 $UP $LO $D/bound-composition.md
run bound_comp_def  $PY $T/bound_composition.py $D 定義の中の定理を除く $UP $LO $D/bound-composition-def.md
run slice           $PY $T/slice_report.py $D ProductFormula.TwistedLattice ProductFormula.TwistedLattice.CovolumeLe,New.Data.targetIndexNorm,ProductFormula.TwistedLattice.volume New.star_inequality,New.Data.mul_totalRemainder_le_of_short_target_family,New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top $D/slice-twisted-lattice.md
echo "== main-term-frontier" >> "$LOG"
$PY $T/common_frontier.py $D 全部 ThetaLift.ChainConjugateNormBound.weylNormSq_le_exp,New.Data.IsWeakChainDatum.gaugeLe_chain_collisionSum Data.norm_padic_normalizedMainPairReciprocal_le new > $D/main-term-frontier.md 2>> "$LOG" || FAIL="$FAIL main-term-frontier"

# 版の名前を受け取る道具
for t in contract_graph deduction_layer e1_layers e3_parts galois_entry hypothesis_uses jet_estimates_graph jet_to_bounds \
         nf_multi_inputs nf_to_estimate normal_form_users size_vs_div theta_lift upper_to_e3 young_diagram dictionary_structure \
         borders key_map dictionary_parts e3_lib_inputs theta_links; do
  run $t $PY $T/$t.py $ED
done

# 一つの宣言の証明の図と部品（題つき）
HIDE='--hide New.Reduction.Data --hide New.Derivatives.Field --theorems-only'
run e1-proof $PY $T/decl_graph.py $ED $A1 e1-proof --title '① の証明（New の部分）' --min-lines 15 $HIDE
run e1-parts $PY $T/decl_parts.py $ED $A1 e1-parts --title '① アルキメデス的な jet の大きさの部品' --expand norm_jet_le_of_isVacuumCombination norm_jet_translate_le exists_isJetConjugation IsJetConjugation.norm_map_intVacuum_le hasConjugateGrowth_schurCoeffPoly
run e2-proof $PY $T/decl_graph.py $ED $A2 e2-proof --title '② の証明（New の部分）' --min-lines 25 $HIDE
run e2-parts $PY $T/decl_parts.py $ED $A2 e2-parts --title '② 大きさ＝L 値の部品' --expand exists_log_norm_inner_trivialLift_eq exists_norm_map_inner_trivialLift_eq_mul
run e4-proof $PY $T/decl_graph.py $ED $A4 e4-proof --title '④ の証明（New の部分）' --min-lines 30 $HIDE
run e4-parts $PY $T/decl_parts.py $ED $A4 e4-parts --title '④ 鋭さの部品' --expand leastValLE_twelve_of_couplings exists_le_norm_coeff_indicatorDatum
run e2-lib   $PY $T/lib_inputs.py $ED $A2 e2-lib-inputs --prefix AutomorphicTheory.ThetaLift.SiegelWeil NumberTheory.ClassField.HeckeL Lib.DiscreteSeries AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms AutomorphicTheory.ThetaLift.Weil.CompactLift.RallisFormula --title '② が使う L 値・保型形式の Lib の定理'
run nf-one   $PY $T/decl_graph.py $ED CMLattice.exponentAtRoot_spec normal-form-proof --title '一変数の正規形（命題 6）' --min-lines 15
run nf-multi $PY $T/decl_graph.py $ED Parameters.hasNormalForm_atRoot nf-multi --title '一変数から多変数へ（定理 5）' --stop CMLattice.exponentAtRoot_spec --min-lines 15
run count    $PY $T/decl_graph.py $ED Parameters.norm_jet_minorProd_le_of_charges count-proof --title '勘定（正規形 ⇒ jet の付値）' --min-lines 15 --hide New.Reduction.Data --theorems-only
run jetnf    $PY $T/decl_graph.py $ED Parameters.hasNormalForm_jetSeries_atRoot jetseries-nf --title '標準データのテータ級数は正規形を持つ' --stop Parameters.hasNormalForm_atRoot --min-lines 25 --hide New.Reduction.Data --hide New.Derivatives.Field --theorems-only
run dict     $PY $T/decl_graph.py $ED Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul dictionary-proof --title '辞書（標準データのテータ級数 = θ の積 × 整な級数）' --min-lines 25 --hide New.Reduction.Data --hide New.Derivatives.Field --theorems-only

# 四つの評価の、依存グラフの形
echo "== jet-estimates-shape" >> "$LOG"
$PY $T/dg.py $ED shape e1 e2 nf e3 e3p e4 > study/data/jet-estimates-shape-$ED.md 2>> "$LOG" || FAIL="$FAIL jet-estimates-shape"
[ -f study/data/choose/witness-$ED.tsv ] && run choose_summary $PY $T/choose_summary.py $ED

# 根から目標への橋
run up-e1 $PY $T/upper_to_e3.py --edition $ED --roots New.Data.span_setOf_normSqAt_projectedPoincare_le_eq_top --targets $A1 --out upper-to-e1 --title '上界の不等式 A(a) から ①（アルキメデス的な jet の大きさ）へ'
run lo-e1 $PY $T/upper_to_e3.py --edition $ED --roots $LO --targets $A1 --out lower-to-e1 --title '下界 C から ①（アルキメデス的な jet の大きさ）へ'
run lo-e2 $PY $T/upper_to_e3.py --edition $ED --roots $LO --targets $A2 --out lower-to-e2 --title '下界 C から ②（大きさ＝L 値）へ'
run lo-e4 $PY $T/upper_to_e3.py --edition $ED --roots $LO --targets $A4 --out lower-to-e4 --title '下界 C から ④（鋭さ）へ'

# 根の直接の入力と、その下の大きさ（下界 C と、その下の定理）
MK="e1 e2 e4 New.exists_isRegularFamily"
run c-inputs $PY $T/direct_inputs.py $ED $LO --marks $MK --min-closure 500 --out c-inputs
run volratio-inputs $PY $T/direct_inputs.py $ED New.Data.norm_padic_chainVolumeReciprocalAtVacuumPoint_le --marks $MK --min-closure 500 --out volratio-inputs
run single-inputs $PY $T/direct_inputs.py $ED New.Data.normalizedLiftVolumeReciprocal_mul_normDet_sq --marks $MK --min-closure 500 --out single-inputs
run cost-inputs $PY $T/direct_inputs.py $ED New.Data.normalizedLiftVolumeReciprocal_mul_normDet_sq --marks $MK --min-closure 500 --out cost-inputs
run aux-inputs $PY $T/direct_inputs.py $ED New.Data.span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer --marks $MK --min-closure 500 --out aux-inputs

# 主要な量が主張に現れる宣言（量と注記は quantities.json）
run quantities $PY $T/quantity_uses.py $ED
# 概念の位置（対象は JSON。ひねり）
run twist-position $PY $T/concept_position.py $ED --spec $T/twist-position.json
# データ D の成分の使われ方（成分と注記は data-roles.json）
run data-roles $PY $T/decl_usage.py $ED --spec $T/data-roles.json

# 文書と道具の設定が名前で引いている宣言の一覧（監視が、印ごとの差分で、この一覧の宣言の変化を別に出すのに使う）
run cited-decls $PY $T/cited_decls.py $ED study/data/cited-decls.txt study/notes/mainproof.tex study/notes/endgame-grh.tex $T/names.json $T/quantities.json $T/data-roles.json $T/twist-position.json

if [ "$HTML" = 1 ]; then
  run html $PY $T/build_html_combined.py --edition $ED
fi
echo "失敗した道具：${FAIL:- なし}"
