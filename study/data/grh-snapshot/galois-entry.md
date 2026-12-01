## grh-snapshot：ガロア表現はどこから入るか

### 主な部品の閉包に入る宣言の数

| 部品 | 宣言 | Lib のガロア表現 | Lib のガロアコホモロジー | New の合同・セルマー | Lib のジーゲル–ヴェイユ | Lib のヘッケの L 関数 |
|---|---:|---:|---:|---:|---:|---:|
| ⓪ 正規形（多変数） | `hasNormalForm_atRoot` | 0 | 2 | 0 | 0 | 0 |
| ① 大きさ | `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` | 71 | 120 | 0 | 0 | 76 |
| ② 大きさ＝L 値 | `CriticalPair.exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize` | 71 | 120 | 0 | 220 | 80 |
| ③ 標準データの jet | `norm_jet_minorProd_jetSeries_le` | 66 | 120 | 0 | 0 | 76 |
| ③ の勘定 | `norm_jet_minorProd_le_of_hasNormalForm` | 0 | 2 | 0 | 0 | 0 |
| ③′ 持ち上げ一本 | `mem_raises_predictedDivisibility` | 71 | 120 | 0 | 0 | 76 |
| ④ 鋭さ | `sharpnessVacuumScale_spec` | 66 | 120 | 0 | 0 | 76 |
| 定理「衝突だけが失う」 | `le_divisibilityBound` | 0 | 2 | 0 | 0 | 0 |
| 合成持ち上げの整除性 | `localSourceModule_spec` | 71 | 120 | 0 | 0 | 78 |
| 合成持ち上げの大きさ | `weylNormSq_compositeLift_le` | 71 | 120 | 0 | 0 | 76 |
| A(a) | `span_short_integralRamified_eq_top` | 71 | 120 | 0 | 0 | 78 |
| A(b) | `indexLe_normalizedPoincare` | 71 | 120 | 0 | 0 | 78 |
| B | `exists_le_finrank_iSup_map_goodPoincare` | 67 | 120 | 0 | 180 | 80 |
| 下界 C | `integral_forms_long` | 816 | 186 | 1839 | 710 | 84 |
| 主不等式 | `star_inequality` | 816 | 186 | 1839 | 714 | 84 |

### 下界 C から合同・セルマーへの入口：2 本の辺

| 使う側 | 場所 | 使われる側 | 場所 |
|---|---:|---:|---:|
| `exists_hasSmallRatios_heightLe_liftDeterminant_div` | Determinant.Twist.LongForms | `exists_isRegularFamily` | Congruences.FitTwistsExist |
| `regularDenominatorBound` | Determinant.Twist.Statement | `Selmer.clearingBound` | Congruences.FirstOrder.ClearingBound |

- `Selmer.clearingBound`：The clearing bound `β_ℓ = loc_ℓ + (1 + 2 t) e'_ℓ + e_ℓ + v_ℓ(N)` per unit of rank of a main summand at `ℓ`, where `N = D.chosenGroupOrder`.
- `exists_isRegularFamily`：**Twists with few congruences.** All data `D` have a regular family of `m`-fold twists `θ κ`, one for each pair `κ` of a prime `ℓ` and an isomorphism `ℂ ≃ ℚ̄_ℓ`.

閉包が一番大きい入口 `exists_isRegularFamily`（閉包 17721）への C からの道：`integral_forms_long` → `exists_hasSmallRatios_heightLe_liftDeterminant_div` → `exists_isRegularFamily`

合同・セルマーの New のフォルダ（C の閉包の中）：`Congruences.FirstOrder`（526）、`Congruences.Selmer`（525）、`Congruences.Lifting`（465）、`Congruences.GaloisRepresentations`（194）、`Congruences.LocalLoss`（108）、`Congruences.FitTwistsExist`（20）、`Congruences.Auxiliary`（1）

