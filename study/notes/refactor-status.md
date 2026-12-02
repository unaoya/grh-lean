# リファクタリングの候補の状態（2026-12-02、印 snap-20261202-8）

読むだけの調査で、ファイルは書き換えていない。読んだのは `study/notes/refactor-ideas.md`、`refactor-handoff.md`、`refactor-survey/index.tsv`、`grh-snapshot/` の SNAPSHOTS.md、印の表、AUDIT_*、NOTES_PAIR.md、src。grep は印 snap-20261202-8 の `grh-snapshot/src` に当てた。`grh-snapshot/snapshots/` には印 8 の表しかないので、それより前の候補は、いまのソースの名前と形で決めた。

## 数のまとめ

候補は 172 行（表 1：39、表 2：88、表 3：45）。

| 状態 | 表 1（89〜） | 表 2（1〜88） | 表 3（案・A〜I） | 計 |
|---|---:|---:|---:|---:|
| 済み | 30 | 16 | 7 | 53 |
| 一部済み | 0 | 3 | 4 | 7 |
| 進行中 | 6 | 0 | 3 | 9 |
| 保留 | 1 | 11 | 10 | 22 |
| 未依頼 | 2 | 38 | 14 | 54 |
| 取り下げ・見送り | 0 | 5 | 2 | 7 |
| ほかの候補に吸収 | 0 | 7 | 3 | 10 |
| 不明 | 0 | 7 | 0 | 7 |
| 候補でない（記録・照合の結果） | 0 | 1 | 2 | 3 |

未依頼の 54 のうち 38 は、文書の直しから出た候補（12-01）。

## 表 1：通し番号 89〜124 と追加

| 番号 | 中身 | 状態 | 印・レーン | 根拠 |
|---|---|---|---|---|
| 89 | 上の列の反復持ち上げの大きさを一つの補題に | 済み | snap-4〜8 | `weylNormSq_chainCombination_le`（UpperBound/Size/ChainSize.lean）が在る |
| 90 | Seesaw・Size・Divisibility を互いに読まない形に | 済み | 同上 | 監視の報告。共通の宣言は NumberTheory/Size などにある |
| 91 | Seesaw の一般論を UpperBound から出す | 済み | 同上 | 監視の報告 |
| 92 | ElementaryDivisors を UpperBound から出す | 済み | 同上 | `New/ElementaryDivisors/` が第一層にある |
| 93 | Divisibility を話ごとに分ける | 済み | 同上 | 監視の報告 |
| 94 | `divisibilityError` = `allowedLoss` | 済み（103 の中） | 同上 | `divisibilityError` は src に 0 件 |
| 95 | N と主な量の計算を NumberTheory へ | 済み | 同上 | `chainSize`・`chainSize_sub_le` は NumberTheory/Size/PrimeSumRemainder.lean にある |
| 96 | ヤング図形の大きさを YoungDiagram へ | 済み | 同上 | `rowSizeSum`・`sum_rowSizeSum_le` は YoungDiagram/RowSize.lean にある |
| 97 | ノルムの含意を一つの補題に | 済み | 同上 | 監視の報告（上限ノルムの定義は置かない） |
| 98 | 主張の言い換えを Lean に（小さくして出し直した版） | 済み | 同上 | 監視の報告。一度取り下げてから出し直した |
| 99 | `#Ḡ e₀ s` の補題を同じノルムどうしに | 済み | 同上 | 監視の報告。`normSqAt_goodProjTranslate_le` は ThetaLift/GoodProjectionLifts.lean にある |
| 100 | A(a)・A(b) を c_B を掛ける前の写像で | 済み | 同上 | `projectedPoincare` についての定理がある。のちに 115 で正規化版を消した |
| 101 | シーソーのフォルダの整理（三段） | 済み | 同上 | 監視の報告 |
| 102 | ひねりの条件を外す（`TameChar` で） | 済み | 同上 | `IsSeesawScale` などが `ϑ : D.TameChar` で書いてある |
| 103 | 割り切れ方のフォルダの整理 | 済み | 同上 | 監視の報告。`lowColumns`・`lowBoxes`・`longRow` は 0 件 |
| 104 | 二つのサブゴールの形を揃える | 済み（107 の第三段） | 同上 | 監視の報告 |
| 105 | #Ḡ も正規化の定数の側へ | 保留（調査と試作まで） | — | `goodProjTranslate` はいまも `(Nat.card D.chosenGL : ℂ) • …`（AutomorphicForm/GoodProjection.lean:62） |
| 106 | 素数の文字を `p` に | 済み | 同上 | 監視の報告 |
| 107 | jet の評価のフォルダの整理 | 済み | 同上 | 監視の報告 |
| 108 | 単因子の定理のフォルダの整理 | 済み | 同上 | `EdgeFactorizationOps` は 0 件（ops を消した） |
| 109 | 指数を素点ごとの述語に、和は主不等式で、符号つきの指数 | 済み | 同上 | `IndexLe` は 0 件。`IndexAtLe`・`SignedIndexAtLe`・`signedIndexAtLe_projectedPoincare` が在る |
| 110 | A(b) から m 重のひねりを外す | 済み | 同上 | UpperBound の中の `MFoldTwist` は 1 件だけ |
| 111 | A(a) の道筋から意味の無い定数を外す | 済み | 同上 | 監視の報告。`chainCombinationLogError_le` などがある |
| 112 | 定理 C の誤差の丸めを外す | 済み | 同上 | 監視の報告 |
| 113 | シーソーの証明の宣言の名前 | 未依頼 | — | `unfoldStageOn`・`unfoldStage`・`cutPoints`・`evaluatedDatum` は名前がそのまま |
| 114 | シーソーの定数を定義でなく仮定に | 済み（実質）。依頼はしていない | snap-8 | `seesawConst` は 0 件（removed.tsv にある）。`IsSeesawScale` を SeesawIdentity.lean:289 で定義。`scaledInclusion`・`projectedPoincare` は `scale : ℂˣ` と `h_scale` を取る。MainInequality.lean:107 で `obtain ⟨scale, h_scale⟩ := seesaw_identity …`。候補の案どおりの形 |
| 115 | c_B を掛けた正規化版の一式を消す | 済み | 同上 | `invGainFactor` は 0 件。`normalizedPoincare` は注釈に 3 件残るだけ |
| 116 | 制限と合成持ち上げの誤差を部品ごとの量に | 済み | 同上 | 監視の報告。`rowSizeSlack` などがある |
| 117 | 一般の定理と D から仮定を確かめる補題に分ける | 済み | 同上 | 監視の報告 |
| 118 | 階数の関係を尺度の条件から切り離す | 済み | 同上 | 監視の報告 |
| 119 | 下界の整理（段 1〜6 と追記の比・出口） | 済み | 同上 | `lRatioProd`・`exchange_theorem` は 0 件。LowerBound の直下に TheoremC など 4 ファイル |
| 120 | 交換の整理（1〜4） | 済み | 同上 | Exchange の配置が新しくなった。SNAPSHOTS.md の申告 |
| 121 | 良いひねりの整理 | 進行中（A。段 1・2 済み、3〜5 まだ） | A | GoodTwists の直下に Statement・RegularFamily・TwistAtOnePrime・LocalExponents。古い FirstOrder・Selmer・LocalLoss が残る |
| 122 | 良いひねりから D を外す | 進行中（A。(a) は途中、(c) はまだ） | A | SNAPSHOTS.md に「122 の (a) の途中」。返事待ちの GOODTWISTS_GENERAL_A.md がある |
| 123 | PoincareMap と Spanning の配置 | 進行中（B。段 3 済み、段 1 途中、2・4・5 まだ） | B | `New/Spanning` に Abstract・EnoughForms・SecondMoment が残る。`New/DiscreteSeries` を新設 |
| 123 追加 | 定理 B を D なしの一般の定理に | 進行中（まだ手を付けていない） | B | `exists_le_finrank_iSup_map_goodPoincare` は変わっていない |
| 123 追加 2 | `New/MainInequality/` を作り、Spanning を無くす | 進行中（まだ手を付けていない） | B | `MainInequality.lean` はまだファイル |
| 124 | JetEstimates を jet そのものの評価だけに | 進行中（E。段 1・3 済み、段 2 は署名の出し直し待ち） | E | JetEstimates の下は Size・Divisibility・Sharpness |
| 丸め（12-02-7 後の知らせ） | 名前の付いた量の中に残る丸め（x^99、x^202 b² など） | 未依頼 | — | refactor-ideas.md 1160 行。依頼はまだ出ていない |

## 表 2：文書の直しから出た候補 1〜88

| 番号 | 中身 | 状態 | 印・レーン | 根拠 |
|---|---|---|---|---|
| 1 | 組を本質と範囲の制限に分ける | 見送り（注釈を書いた） | 組の依頼 9 | NOTES_PAIR.md 9 節。`CriticalPair` は上限を込みのまま、注釈を足した |
| 2 | 空間を取るが符号しか使わない宣言 | 未依頼 | — | 別に相談とした |
| 3 | 定理 ② の c_σ を式に | 保留 | — | handoff 405 行「3 と 6 の c_σ は保留」 |
| 4 | 部品 2 の主張に指標を入れる | 15 に吸収 | — | 主張は `Y := X.conj σ` を名指す（PairLiftConjugateNorm.lean:193） |
| 5 | 行の長さと微分の階数の補題 | 済み | 組の依頼 10 | `isWeightedHomogeneous_schur_at_place` が在る |
| 6 | 出口 1・2 を主定理と同じ形に | 不明 | 交換の依頼 | `SquareLaw` は `(c : ℂ)` を取る。κ と c が別々になったかは読んでいない |
| 7 | 段の定理を述語なしで | 済み | レーン D | `RowColExchangeIdentity` は 0 件。`StandardExchangeAt` は 24 件 |
| 8 | 標準の空間についての注釈 | 未依頼 | — | 記録だけ |
| 9 | 空間を言う書き方を一つに | 60 に吸収 | — | 共通の型の依頼になった |
| 10 | 同じ空間の二通りの式 | 済み（一部だけ確認） | レーン C | `algFormRep` は `(stdSpace E n).formTranslation (κ, e)` の略記 |
| 11 | 名前の無い空間 | 済み | レーン C | `FormW`・`FormX`・`LevelFormX` が在る |
| 12 | 名前と置き場所（単数） | 済み | レーン C | `principalForms` などは 0 件で `PrincipalForm` に。`LevelPlaces`・`inner_eq_petersson` は Lib/Adelic/AutomorphicForms へ |
| 13 | A を定義にし、部品 1 を無くす | 済み | — | `norm_trivialLift_sq_eq_mul_inner` は 0 件。`LValueData.jetScaledPairLift` が在る |
| 14 | 共役なデータを定義に | 済み | — | `LValueData.conj` |
| 15 | 部品 2 の主張で Y を名指す | 済み | — | 同上 |
| 16 | 部品 2 を複素数の等式に | 一部済み | — | 等式と絶対値の系はある。定数 t, l, u, a は `∃` のまま（保留の分） |
| 17 | A（jetScale^J • 持ち上げ）を定義に | 済み | — | `jetScaledPairLift` |
| 18 | 定理 ② を「あって」の無い形に | 保留（c_σ）。r の分は済み | — | `exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize` は `exists_` のまま |
| 19 | 使われない `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff` を消す | 済み | 注釈の掃除 | 0 件 |
| 20 | ひねりの変数 `ϑ` を替える | 未依頼（後回し） | — | `ϑ` は New に 5,286 件 |
| 21 | 指数を数として定義するか | 109 に吸収 | — | 素点ごとの述語で足りる、という結論（INDEX109） |
| 22 | `datum` を型で分けて改名 | 未依頼 | — | `pointDatum` は 2 か所で別の型のまま |
| 23 | `chain` の名前 | 取り下げ（記録だけ） | — | 弱い候補とした |
| 24 | `negWeight` を指標から読む | 未依頼 | — | 構造体の成分のまま |
| 25 | 体積の等式が四つの宣言に | 一部 | — | `…pos_and_…` は消えた。三つは残る |
| 26 | Θ の単射性を補題一つに | 未依頼 | — | 同じ式が 3 か所（TargetLatticeVolume.lean:33、RallisProductDeterminant.lean:72・307） |
| 27 | 同じ形の比の補題が二つ | 119 に吸収 | — | `…_quotientRatio` は 0 件 |
| 28 | `exists_hasSmallRatios_…` は要らない | 済み | — | 0 件 |
| 29 | `covolume_add_index_nonneg` の仮定を弱める | 不明 | — | 宣言は 109 で消えた。後継で仮定が弱まったかは見ていない |
| 30 | 体積の等式の C、e を式に | 未依頼 | — | `exists_inner_chain_eq`・`exists_span_isAuxiliaryForm_eq_top` は存在形のまま |
| 31 | 最高ウェイトの定義 | 未依頼 | — | `highestWeight` は 0 件 |
| 32 | 変数名の重なり（σ、h） | 不明 | — | 見ていない |
| 33 | `columnCount_one` を rfl に | 未依頼 | — | まだ `simp [columnCount, firstRowExcess]` で示している |
| 34 | `weylNormSq_schur_le` の ∃ρ | 未依頼 | — | Lib。第二段 |
| 35 | `SphericalCompat` を定理に | 未依頼 | — | Lib の定義のまま |
| 36 | `exists_isJetConjugation` を式に | 保留 | — | 16・18 と同じ根 |
| 37 | `vacuumScale` を式に | 未依頼 | — | `(P.vacuumBoundConst_spec s).choose` のまま |
| 38 | `seesawConst` を定義に | 114 に吸収 | — | 定数は仮定になった |
| 39 | 交換の定数 K と `C > 0` | 120 に吸収 | — | 120-3（C > 0 を生まれる所で言う）。形は確かめていない |
| 40 | 試験形式の ∃c₀ を式に | 不明 | — | 名前は `…_normalizedPairLift` に変わった。∃ が残るかは見ていない |
| 41 | 補助の形式の ∃e ∃γ | 未依頼 | — | 存在形のまま。`lowerChainIntegralScale` が在る |
| 42 | `isThetaLift` の t′ | 不明 | — | その名前の宣言が見つからない |
| 43 | `spaceY`・`chiM`・`twistFactor` の choose | 未依頼 | — | `chiM`・`twistFactor` は `.choose` のまま |
| 44 | 反復持ち上げのノルムの定数 | 未依頼 | — | — |
| 45 | `Data.weight`・`towerExp` を外の定義に | 保留（レーン C の保留の案） | — | まだ `Data` の成分（AdmissibleData.lean:119・143） |
| 46 | `liftDeterminant` が指標を取る形 | 未依頼 | — | `(ϑ) (j)` のまま |
| 47 | `rowMainLength`・`predictedDivisibility` の定義の形 | 未依頼 | — | どちらも在る |
| 48 | `HasNormalForm` の ∃W | 未依頼 | — | — |
| 49 | ② の定数と n の依存 | 未依頼 | — | — |
| 50 | `ClearsProjection`/`DenominatorLe`、`IsShort` など | 未依頼 | — | 二つとも在る（`IsDenominatorBound` は 0 件） |
| 51 | 例外の素数の 2 を締める | 未依頼 | — | — |
| 52 | 薄い包み・重複 | 一部済み | — | `divisibilityError`・`lowColumns` は済み。`bestGoodTranslateSubset` などは残る |
| 53 | 同じ式が何か所にも | 不明 | — | 数えていない |
| 54 | 変数名・記号の重なり | 不明 | — | 数えていない |
| 55 | 古い docstring | 未（一部） | — | `lift_ofAlgForm_eq_smul` の注釈が「There is a number β」のまま |
| 56 | `IsSchwartzVector` の改名 | 未依頼 | — | 在る |
| 57 | ベッセル周期を Lib の一般形に | 保留（第二段） | — | New/PoincareMap にある |
| 58 | A(a) を格子の言葉で | 未依頼 | — | — |
| 59 | main ≥ 0 を入力として並べる | 未依頼 | — | — |
| 60 | 保型形式の空間の共通の型（いまやる分） | 済み | C ほか | `Space.LevelForm`・`PrincipalForm` など |
| 61 | New を基礎概念と定理に組み替える | 済み（第一段） | 組み替え | New の第一層は Setting〜UpperBound |
| 62 | 消えた述語の名前が補題に残る | 済み | D | `rowColExchangeIdentity_*` は 0 件 |
| 63 | `pairLiftVolumeFactor` の docstring | 済み | — | 体積の因子の説明になっている |
| 64 | `exists_of_same_signs` の位相 a | 未依頼 | — | 在る |
| 65 | `exists_map_inner_…` の定数 | 記録だけ | — | — |
| 66 | 書き換えで弱くなった所は無い | 候補でない | — | 照合の結果 |
| 67 | 共通の型の将来の分 (a)〜(d) | 保留 | — | — |
| 68 | テイラー級数の補題の置き場所 | 保留（第二段） | — | New/ThetaFunction/Vacuum/TightFrames.lean にある |
| 69 | `lift_ofAlgForm_eq_smul` の定数 ≠ 0 | 未依頼 | — | — |
| 70 | C_P から CM 曲線の定数を外す | 未依頼 | — | Setting/CMConstants に置いて対処した |
| 71 | 名前空間とまとまりの食い違い | 未依頼 | — | Exchange の外に `namespace (New.)Exchange` が 4 ファイル |
| 72 | 短い源の形式と loss に名前を付ける | 未依頼 | — | `shortRamified`・`primeSumConstant` は 0 件 |
| 73 | `liftWeight` の注釈の符号 | 未依頼 | — | 注釈は「The weight κ_j(σ) …」のまま |
| 74 | `seesaw_periods` の名前と置き場所 | 未依頼 | — | Lib/Weil/Seesaw.lean のまま |
| 75 | `HasDenominatorsLe` を正規化した直線で | 未依頼 | — | — |
| 76 | 変数 m、`IsJetConjugate` の名前空間 | 未依頼 | — | Lib のファイルで名前空間が `New.Space` のまま |
| 77 | `TwistedLattice` の整の条件を強い形に | 未依頼 | — | — |
| 78 | `coord` の全射 | 未依頼 | — | — |
| 79 | 共役な型の形式を一つに | 取り下げ | — | handoff 492 行。`GridForm`・`ConjFormY` は別のまま |
| 80 | `D.targetDim` という名前 | 保留 | — | abbrev のまま |
| 81 | 定理 B を正規化の定数なしで | 済み | — | `exists_le_finrank_iSup_map_goodPoincare` |
| 82 | dim 𝒯 ≠ 0 を仮定に | 取り下げ（不要） | — | 基礎の定理 `finrank_targetForm_ne_zero` にした |
| 83 | BadTypes などの置き場所 | 123 に吸収 | — | `bad_types_rare` は PoincareMap/NearIsometry にある |
| 84 | 「源の空間 ≠ 0」の補題 | 未依頼 | — | — |
| 85 | `BesselSystem` から `hasLocalBounds` を外す | 未依頼 | — | まだ構造体の欄（BesselBasic.lean:1123） |
| 86 | 下の列の符号とパラメータを単独で定義 | 保留 | — | `signsY := D.gridSigns false 0 0 j` のまま |
| 87 | 三角形をグリッドから切り離す | 保留 | — | — |
| 88 | 案 0（名前と約束を表に出す） | 保留 | — | — |

## 表 3：案 1〜5、A〜I

| 番号 | 中身 | 状態 | 根拠 |
|---|---|---|---|
| 案 1 | choose で作る定義をデータと性質に分ける | 一部済み | `Data.filling` は `where` で作る。`seesawConst` は 114 で仮定に、`divisibilityError` は 94 で消えた。`.choose` は New に 93 件残る（CHOICE_INVENTORY で `.choose` 76 → 32） |
| 案 1 追記 2 | ϖ・λ を定義に（正規形） | 一部済み（不明あり） | `exists_exponent_tsum` は 0 件。`exponentLeadingCoeff` などの定義がある。ϖ の定義は見つからない |
| 案 1 追記 3 | `vacuumScale` を式に | 未依頼 | choose のまま |
| 案 1 追記 4 | `divisibilityError` を `allowedLoss` に | 済み | 94 |
| 案 2 | `finrank_rows_ne_zero` を filling なしで | 吸収（dim 𝒯 > 0 を基礎の定理にした。82 の決定） | `finrank_targetForm_ne_zero` は PoincareMap にある |
| 案 3 | フォルダを層にする | 済み（New の第一段）。Lib は第二段 | New の第一層は新しい配置 |
| 案 4 | 要らない import を外す | 進行中 | 出口のファイルの import の依頼があり、監視が配置の後に lake shake でまとめて行う予定 |
| 案 5 | compact：B の次元の等式 | 取り下げ（compact は対象外） | — |
| A1 | 使われない定理を消す | 済み | snap-20261129-4 |
| A2 | Lib のフォルダの輪（第一段） | 済み | snap-20261129-5 |
| B1 | Lib の移動の第二段 | 保留 | handoff「人の判断を待つ」 |
| B2-1 | s_p と等式を s_fin の隣へ | 済み | `localPrimeSum` は NumberTheory/Size/LocalPrimeSums.lean にある |
| B2-2 | s_fin の定義を見直す | 保留（「今はやらない」） | — |
| B2-3 | `mainAmount` を無くす | 保留 | `mainAmount` が在る（35 件） |
| C1 | `Data` の決まる成分を定義に | 保留（＝ 45） | `towerExp`・`logX`・`weight` はまだ成分 |
| C2 | データを段階に分ける | 未依頼 | — |
| C3 | 式の省略に近い名前を減らす | 未依頼 | `shiftedWeight` などは全部在る |
| C4 | 主不等式を正確な値のデータで | 取り下げ（勧めない） | — |
| C5 | New の置き場所だけの逆向きの依存 | 吸収（組み替え、90〜93） | — |
| C6 | p 進の埋め込みの型が二つ | 保留（D1 の一部） | — |
| C7 | `HeightLe` で h_∞ と h_l を出す | 保留（議論中） | `HeightLe` の形はそのまま |
| D1 | 埋め込み・整・高さの関係を主張に | 未依頼（方針だけ） | — |
| D2 | 「短い行」の述語。余りは引数 | 未依頼（考え方は 111・116 に入った） | — |
| D3 | `spaceX`・`spaceV` を足す | 未依頼 | 0 件 |
| 保留 1 | 短い行が k−1 本か k 本か | 保留 | — |
| 保留 2 | 同じ名前が別のものに | 保留 | — |
| E1 | 同じ量に名前が複数 | 一部済み | 低い列は 103・107 で一つになった。`firstRowExcess`・`heightOneColumns`・`columnCount τ 1` は残る |
| E2 | `twistFactor` の二つの意味 | 未依頼 | `Data.twistFactor` と `DescentPair.twistFactor` が両方ある |
| E3 | 重さとパラメータの表し方 | 未依頼 | — |
| E4 | 真偽値と `Option ℤˣ` で選ぶ | 未依頼 | `(z : Bool)` が 134 件、`Option ℤˣ` が 13 件 |
| E5 | 先頭が `let` の定理 | 未依頼 | 数えていない |
| E6 | 主張に直書きの数 | 一部（111・112・116・117 に吸収） | 残りは表 1 の「丸め」の行 |
| E7 | 下界の対象が上界のフォルダに | 済み（組み替え） | `spaceY` などは ThetaLift・AutomorphicForm にある |
| E8 | 共役の型が二通り | 未依頼 | — |
| E9 | 尺度が自然数・実数・対数で | 保留（C1） | — |
| E10 | ひねりの型が三段 | 未依頼 | — |
| E11 | もう一本の鎖の役割が名前から分からない | 未依頼 | — |
| F1 | 「Rewritten …」の注釈 | 済み | 「Rewritten」と「HANDOFF:」は src に 0 件 |
| F2 | docstring が無い | 品質の調査に吸収 | — |
| F3 | `seal` などの回避策 | 未依頼 | `seal` は New 78・Lib 65 |
| F4 | Lib の宣言が名前空間 `New` に | 保留（第二段） | — |
| F5 | choose で作る定義 | 進行中（存在定理の書き換えの流れ） | CHOICE_INVENTORY |
| F6 | ファイルの大きさ | 候補でない（問題は小さい） | — |
| F7 | 案 2〜4 の残り | 候補でない（参照だけ） | 上の案 2〜4 を見る |
| I | `change` と言い直しの `show` | 進行中（新しく書く証明では使わない。一斉には直していない） | 行頭の `change` 1,105（前は 1,157）、`show` 287（前は 298）、`erw` を含む行 274（前は 279） |

番号の無い依頼（handoff の「依頼」の節）：
- 済み：交換の恒等式の (1)〜(3)、交換の係数 c（`periodExchangeCoefficient`）、一般の事実 3 個（`isForm_neg_iff_and_integral_neg` などは Lib へ）、組（NOTES_PAIR の 1〜10）、形式の空間の名前、定理 ② のうち保留でない分、注釈の掃除、共通の型、代数の二つの模型を一つに、組み替えの第一段。
- 取り下げ：共役な型の形式。
- 交換の (4)(5)（名前と説明文）は、済んだかを確かめていない。

## 洗い出しの候補（index.tsv）の主題ごとのまとめ

index.tsv は 1,485 行（候補は約 800）。各行の宣言の名前を、いまの src と AUDIT_A〜D（品質の所見 8,871 行）に当てた。
- 重なり：同じ宣言に品質の所見がある。同じ問題を指すとは限らない。
- 直した：重なりのうち、AUDIT_STATUS_A で「直した」の行。状態の列が埋まっているのは A だけ。
- 消えた：挙げた宣言の名前が src に一つも無い。
- 残り：宣言は在るが、品質の所見が無い。

| 主題 | 行 | 宣言なし | 消えた | 重なり | うち直した | 残り |
|---|---:|---:|---:|---:|---:|---:|
| T01 データとパラメータ | 37 | 2 | 0 | 20 | 1 | 15 |
| T02 重さ・パラメータ・ヤング図形 | 25 | 1 | 0 | 10 | 0 | 14 |
| T03 主な量と素数の和 | 8 | 0 | 1 | 3 | 0 | 4 |
| T04 上界：大きさ | 15 | 0 | 0 | 13 | 3 | 2 |
| T05 上界：整除性 | 126 | 4 | 7 | 53 | 6 | 62 |
| T06 jet・真空・枠・尺度 | 77 | 0 | 5 | 53 | 5 | 19 |
| T07 ④ と試験形式 | 51 | 2 | 5 | 31 | 6 | 13 |
| T08 上の鎖・シーソー・ポアンカレ写像 | 69 | 1 | 3 | 42 | 8 | 23 |
| T09 下の鎖・三角形・補助の形式 | 77 | 0 | 1 | 57 | 1 | 19 |
| T10 一本の持ち上げ | 140 | 6 | 1 | 105 | 2 | 28 |
| T11 交換・L 値・ひねり | 119 | 8 | 18 | 70 | 1 | 23 |
| T12 p 進・整・高さ・格子 | 42 | 0 | 0 | 19 | 5 | 23 |
| T13 良いひねり：分母と合同 | 88 | 0 | 3 | 70 | 15 | 15 |
| T14 セルマー群・ガロア表現・局所の損失 | 230 | 2 | 6 | 168 | 7 | 54 |
| T15 定理 B：ベッセル関数 | 66 | 4 | 1 | 47 | 0 | 14 |
| T16 定理 B：ポアンカレ級数とモーメント | 145 | 4 | 2 | 124 | 1 | 15 |
| T17 定理 B：素点の理論 | 79 | 1 | 0 | 55 | 0 | 23 |
| T18 全体にわたるもの | 91 | 18 | 6 | 54 | 3 | 13 |
| 計 | 1,485 | 53 | 59 | 994 | 64 | 379 |

- 約 2/3（994 行）の宣言は、今日の品質の調査も見ている。
- 品質の所見が無い「残り」が多いのは T05（62）、T14（54）、T10（28）、T08・T12・T17（各 23）、T11（23）。
- 宣言が消えた行は T11 に多い（18）。交換と L 値の比の整理の結果。
- 道具は `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/overlap.py`（一回限り。study/tools には入れていない）。

## 候補とは別に動いているもの

**品質の所見**：`code-quality.md` の全節を対象に、AUDIT_A〜D が 8,871 行。AUDIT_STATUS_A では、直した 149、未 583、直さない 39、もう当たらない 13。B〜E の状態の表は、状態の列がほぼ空。

**import の整理**：出口のファイルの余分な import を削る依頼が出ている。全体は、配置が落ち着いてから、監視が `lake shake` でまとめて直す（public を普通の import に下げる案も一緒に。人の了承済み）。

**案内のファイル**：GUIDE、CONTENTS、INDEX と、直下の MODULE_MIGRATION.md は、いまの配置に合っていない。配置が落ち着いてから直す（SNAPSHOTS.md の 7）。

**移動の途中の形**：GoodTwists の古い FirstOrder・Selmer・LocalLoss、LowerBound の古い Chain、PoincareMap の古い Terms・RemainingTerms・BesselFunctions、Spanning が残っている。

## 未依頼の候補 54 件の行き先（2026-12-02。人が、この通りでよいと決めた）

仕分けたのは Claude（文書のチャット）。候補の文面（refactor-ideas.md）と、上の表の状態から決めた。ソースを読み直して確かめたものではない。番号は、上の表のもの（「案 1 追記 3」は 37 と同じ中身なので、37 にまとめた）。

### ア．進行中の依頼に足す（7 件）

| 番号 | 中身 | 足す先 |
|---|---|---|
| 26 | Θ の単射性が、名前の無い式で三か所にある。補題一つに | 119 の続き（レーン D） |
| 46 | `liftDeterminant` が、冪 ψ^j を中で取る。指標そのものを引数に | 同上（D） |
| 47 | `predictedDivisibility` を「γ_p·B − 控除」の形で定義する。`rowMainLength` の第 0 行 | 124（E。署名の出し直しと一緒に） |
| 50 | `ClearsProjection` と `DenominatorLe` がほぼ同じ定義。`IsShort` と「短い」が別の物 | 121・122（A） |
| 75 | `HasDenominatorsLe` を、正規化した直線で述べる | 121・122（A） |
| 84 | 「源の空間 ≠ 0」の補題 | 123（B。「目標の次元 > 0」の作業と一緒に） |
| 85 | `BesselSystem` の欄から `hasLocalBounds` を外す | 123（B。欄ごとの表の報告と一緒に） |

### イ．次の依頼の種にする（28 件。いまは出さない）

**イ-1　名前と文字の整理**（配置が落ち着いてから、一つの依頼に。10 件）：113（シーソーの証明の名前）、20（ひねりの変数 `ϑ`）、22（`datum` が五種類の型に）、56（`IsSchwartzVector`）、71（名前空間とまとまりの食い違い）、72（短い源の形式と loss に名前）、C3（式の省略に近い名前）、E2（`twistFactor` の二つの意味）、E10（ひねりの型が三段）、E11（もう一本の鎖の役割）。レベルの素数 `D.N` の名前も、ここに入る。

**イ-2　存在の定数と、丸め**（上界・下界から D を外す依頼と一緒に。9 件）：30・41・44（体積の等式・補助の形式・反復持ち上げの定数を式に）、43（`spaceY`・`chiM`・`twistFactor` を存在から選んでいる）、64（平面を除く補題の位相）、69（`lift_ofAlgForm_eq_smul` の定数 ≠ 0）、51（例外の素数の 2）、58（A(a) を格子の言葉で述べる）、丸め（名前の付いた量の中に残る丸め）。

**イ-3　基礎のフォルダの整理の種**（ThetaFunction・YoungDiagram・AutomorphicForm・ThetaLift を調べる時に。9 件）：2（空間を取るが符号しか使わない宣言）、24（`CriticalPair.negWeight` を指標から読む）、31（最高ウェイトの定義）、33（`columnCount_one` を rfl に）、37（`vacuumScale` を式に。案 1 追記 3 と同じ）、48（`HasNormalForm` の ∃W）、D3（`spaceX`・`spaceV`）、E3（重さとパラメータの表し方）、E4（真偽値と `Option ℤˣ` で選ぶ）。

### ウ．保留に合流させる（9 件。人の判断待ち）

| 番号 | 中身 | どの保留と一緒か |
|---|---|---|
| 34、35、74、76 | Lib の中の宣言（`weylNormSq_schur_le` の ∃ρ、`SphericalCompat`、`seesaw_periods`、名前空間） | Lib の第二段（B1、F4） |
| 49 | ② の定数と n の依存 | c_σ の保留（3、18、36） |
| 77、78、D1 | `TwistedLattice` の整の条件、`coord` の全射、埋め込み・整・高さの関係 | `HeightLe` と指数の定義の議論 |
| E8 | 共役の型が二通り | 共通の型の将来の分（67） |

### エ．品質の調査へ渡して、こちらでは閉じる（4 件）。F3 は、課題として残す

8（標準の空間についての注釈）、55（古い docstring）、73（`liftWeight` の注釈の符号）、E5（先頭が `let` の定理）。どれも、`code-quality.md` の項目に当たる。

**F3（`seal` などの、証明の技術的な回避策）は、閉じない。課題として残す（いずれ）。**人：「いずれ考える、くらいでよい。ただ、課題としては重要」（2026-12-02、監視を通して）。いまの数は、New の `seal` が 79 か所（PoincareMap 28、LowerBound 20、ThetaLift 10、UpperBound 6 ほか。監視が数えた）。ほとんどが、定理の前の `seal Finset.sum in`・`seal Finset.univ in`。レーンには、わざわざ外しに行かせない（その定理を書き換える時に、ついでに試す、まで）。配置が落ち着いた後に、一つずつ外して、ビルドが通るものだけ外す、を機械的に試す案を、監視が持っている。外せなかった所（定義の展開が重い所）の一覧が、その時に出る。

### オ．取り下げる（4 件）

| 番号 | 中身 | 理由 |
|---|---|---|
| 59 | main ≥ 0 を、主不等式の入力として並べる | Lean の注釈と、文書（組み立ての部の入力の章）に、もう書いてある |
| 70 | C_P から CM 曲線の定数を外す | `Setting/CMConstants` に置いて、対処済み |
| C2 | データを段階に分ける | 今日の方針（D は最後だけ。仮定は主題ごとの小さなまとまり）に吸収 |
| D2 | 「短い行」の述語。余りは引数 | 111・116 に入った |

### まとめ

| 行き先 | 件数 |
|---|---:|
| ア．進行中の依頼に足す | 7 |
| イ．次の依頼の種 | 28 |
| ウ．保留に合流 | 9 |
| エ．品質の調査へ | 4 |
| 課題として残す（F3） | 1 |
| オ．取り下げ | 4 |
| （重複：案 1 追記 3 ＝ 37） | 1 |
| 計 | 54 |

洗い出しの残り 379 行（品質の所見が無いもの）は、個別には追わない。主題ごとに、品質の調査の観点に入れてもらう（監視へ）。

## 確かでない所

- 表 1 の 90〜93、97〜99、101、103、104、106、107、111、112、116〜120 は、監視とレーンの申告に、名前と配置の grep を足して「済み」とした。中身（主張の形）は読んでいない。
- 114 は、依頼は出していないのに、印 8 で案どおりの形（`IsSeesawScale` と `scale : ℂˣ` の仮定）になっている。どのレーンの、どの依頼の中で入ったかは分からない。確かめるなら、SNAPSHOTS.md の差分と、レーンの NOTES・REPORT。
- 6、39：交換の出口が κ と c を別々に持つ形になったか、`C > 0` が生まれる所で述べてあるか。`New/Exchange/Squares.lean` と `ExchangeIdentity.lean` の主張を読めば分かる。
- 29：`covolume_add_index_nonneg` の後継（符号つきの指数の版）で、仮定 (b) が弱まったか。`LowerBound/TheoremC.lean` 周りを読めば分かる。
- 40：`exists_isTestForm_le_norm_inner_normalizedPairLift` の ∃c₀ が残っているか。TestFormPairings.lean:714 の主張を読めば分かる。
- 42：「`isThetaLift` の t′」に当たる宣言が見つからない。Lib/Weil/CompactLift/DefiniteThetaLift.lean の `isThetaLift_thetaKernel` の周りを読めば分かる。
- 32、53、54：変数名と式の重なりは数えていない。
- 案 1 追記 2：ϖ を選ぶ定義があるか、正規形の主張が ∃ のままか。ThetaFunction/FormalGroup/Exponent.lean と NormalForm.lean を読めば分かる。
- 交換の依頼の (4)(5)（名前と説明文）：`Exchange/Setup.lean` の冒頭に言葉と文字の表があるか。
- 洗い出しのまとめは、宣言の名前（最後の成分）が合うかだけで数えた。同じ問題かどうかは見ていない。名前の付け替えで消えた宣言は、「消えた」に入るか、ほかの同名の宣言に当たって「重なり」「残り」に入る。index.tsv の場所の列は古い配置（`New/Foundation/…` など）で、場所では照合していない。
