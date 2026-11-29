## grh-snapshot：ガロア表現はどこから入るか

### 主な部品の閉包に入る宣言の数

| 部品 | 宣言 | Lib のガロア表現 | Lib のガロアコホモロジー | New の合同・セルマー | Lib のジーゲル–ヴェイユ | Lib のヘッケの L 関数 |
|---|---:|---:|---:|---:|---:|---:|
| ⓪ 正規形（多変数） | `exists_hasNormalForm` | 0 | 2 | 0 | 0 | 0 |
| ① 大きさ | `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` | 50 | 113 | 0 | 0 | 76 |
| ② 大きさ＝L 値 | `CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize` | 50 | 113 | 0 | 221 | 80 |
| ③ 標準データの jet | `norm_jet_minorProd_jetSeries_le` | 46 | 113 | 0 | 0 | 76 |
| ③ の勘定 | `norm_jet_minorProd_le_of_hasNormalForm` | 0 | 2 | 0 | 0 | 0 |
| ③′ 持ち上げ一本 | `mem_raises_predictedDivisibility` | 50 | 113 | 0 | 0 | 76 |
| ④ 鋭さ | `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff` | 46 | 113 | 0 | 0 | 76 |
| 定理「衝突だけが失う」 | `le_divisibilityBound` | 0 | 2 | 0 | 0 | 0 |
| 合成持ち上げの整除性 | `localSourceModule_spec` | 50 | 114 | 0 | 0 | 78 |
| 合成持ち上げの大きさ | `weylNormSq_compositeLift_le` | 50 | 114 | 0 | 0 | 76 |
| A(a) | `span_short_integralRamified_eq_top` | 50 | 114 | 0 | 99 | 80 |
| A(b) | `indexLe_normalizedPoincare` | 50 | 114 | 0 | 99 | 80 |
| B | `enough_forms` | 50 | 114 | 0 | 171 | 80 |
| 下界 C | `integral_forms_long` | 782 | 161 | 1757 | 691 | 84 |
| 主不等式 | `star_inequality` | 782 | 161 | 1757 | 695 | 84 |

### 下界 C から合同・セルマーへの入口：6 本の辺

| 使う側 | 場所 | 使われる側 | 場所 |
|---|---:|---:|---:|
| `exists_hasSmallRatios_heightLe_liftDeterminant_div` | Determinant.Twist.LongForms | `exists_isRegularFamily` | Congruences.FitTwistsExist |
| `exists_isTestForm_le_norm_inner_trivialLift` | OneLift.HeckeValues.TwistedValueHeights | `isChosen_levelPlaces_chosenPlace` | Congruences.GaloisRepresentations.SelmerHypotheses |
| `isTestForm_trivialLiftClassSum_pointForm` | OneLift.HeckeValues.TwistedValueHeights | `TameChar.tamePart_eq_one_of_isChosen` | Congruences.GaloisRepresentations.SelmerHypotheses |
| `isTestForm_trivialLiftClassSum_pointForm` | OneLift.HeckeValues.TwistedValueHeights | `isChosen_levelPlaces_chosenPlace` | Congruences.GaloisRepresentations.SelmerHypotheses |
| `normSqAt_starProjection_range_goodLift_le` | OneLift.LiftVolumeHeight | `Selmer.frequently_isSplit_notMem_places` | Congruences.GaloisRepresentations.SelmerHypotheses |
| `regularDenominatorBound` | Determinant.Twist.FitTwists | `Selmer.clearingBound` | Congruences.ClearingBound |

- `TameChar.tamePart_eq_one_of_isChosen`：The tame part of a tame character `ϑ` is trivial at every chosen place (`New.Data.IsChosen`).
- `isChosen_levelPlaces_chosenPlace`：Each chosen place of the level places `D.levelPlaces ϑ` is chosen in the sense of `New.Data.IsChosen`.
- `Selmer.clearingBound`：The clearing bound `β_ℓ = loc_ℓ + (1 + 2 t) e'_ℓ + e_ℓ + v_ℓ(N)` per unit of rank of a main summand at `ℓ`, where `N = D.chosenGroupOrder`.
- `Selmer.frequently_isSplit_notMem_places`：Infinitely many places of `E` are split and are, with their conjugates, outside the places of the descent pair `O`.
- `exists_isRegularFamily`：**Twists with few congruences.** All data `D` have a regular family of `m`-fold twists `θ κ`, one for each pair `κ` of a prime `ℓ` and an isomorphism `ℂ ≃ ℚ̄_ℓ`.

閉包が一番大きい入口 `exists_isRegularFamily`（閉包 17100）への C からの道：`integral_forms_long` → `exists_hasSmallRatios_heightLe_liftDeterminant_div` → `exists_isRegularFamily`

合同・セルマーの New のフォルダ（C の閉包の中）：`Congruences.FirstOrder`（509）、`Congruences.Selmer`（472）、`Congruences.Lifting`（458）、`Congruences.GaloisRepresentations`（178）、`Congruences.LocalLoss`（116）、`Congruences.FitTwistsExist`（20）、`Congruences.ClearingBound`（4）

