# 議論のステップ固有の宣言と共通の土台（grh-compact、見方：定義の中の定理を除く）

生成：`study/tools/step_owners.py`。頂点の表は AI の判断（`study/data/parts/heads-grh-compact.csv`）。数は機械の集計。

主不等式の閉包の New の宣言（頂点を除く）2969：固有 1402、共通の土台 1563、どの頂点からも届かない 4（主不等式の証明が直接使うものなど）。

## 1. 頂点ごとの固有の宣言

| 頂点 | 宣言 | 固有の宣言 |
|---|---|---:|
| ①jetの大きさ | `Parameters.norm_jet_le_of_isAdmissibleComb` | 0 |
| ②L値の大きさ | `Data.Pair.log_norm_map_norm_sq_trivialLift` | 1 |
| ③正規形 | `Parameters.thetaProducts_normal_form` | 3 |
| ③付値≥ | `norm_schurJet_le` | 1 |
| ③持ち上げ一本 | `Parameters.mem_raises_of_standardData` | 0 |
| ④鋭さ | `Data.depth_indicator_jet` | 5 |
| 橋上:シーソー | `Data.seesaw` | 109 |
| 橋下:交換恒等式 | `exchange_theorem` | 41 |
| 橋下:正方形 | `one_square` | 3 |
| 橋下:鎖の分解 | `Data.volume_iota_eq_prod_liftVolume` | 5 |
| 橋下:比較作用素 | `exists_comparison_forms` | 123 |
| 上:大きさ | `Data.weylNormSq_Bmu_le` | 3 |
| 上:整除性 | `Data.exists_indexDvd_Bmu_divisible` | 123 |
| 上:定理A | `Data.short_forms` | 7 |
| B:定理Bと目標≠0 | `Data.enough_forms` | 311 |
| 下:組の比 | `Data.heightLe_inv_ratio` | 19 |
| 下:一本の持ち上げ | `Data.heightLe_liftVolume_ratio` | 8 |
| 下:体積の比 | `Data.heightLe_volume_ratio_sq` | 0 |
| 下:補助の形式 | `Data.crude_rows` | 105 |
| 下:定理C | `Data.integral_forms_long` | 5 |
| 誤差上:単因子 | `TwistingData.hasType_twisted_hecke` | 78 |
| 誤差下:良いひねり | `exists_isFitFamily` | 395 |
| B:定理Bと目標≠0 | `Data.finrank_rows_ne_zero` | 311 |
| ポアンカレ級数 | `Filling.Fits.petersson_poincare` | 2 |
| ベッセル系の存在 | `Data.exists_besselSystem` | 55 |
| ポアンカレ級数 | `Filling.Fits.integral_poincare` | 2 |
（同じラベルの頂点は一つのステップとして数える。固有の数はラベルごと。）

## 2. 共通の土台：使う頂点の組（多い順に 40）

| 使う頂点の組 | 宣言 | 主なフォルダ |
|---|---:|---|
| B:定理Bと目標≠0、ベッセル系の存在 | 213 | RealPlace.LevelGauge 60、RealPlace.LocalTheorem 35、RealPlace.FlatCharts 27 |
| B:定理Bと目標≠0、ポアンカレ級数、橋上:シーソー | 76 | Filling.Setup 33、Filling.LevelBridge 20、Filling.BoxPartition 5 |
| B:定理Bと目標≠0、橋上:シーソー | 75 | Filling.GlobalToLocal 18、Filling.LevelBridge 9、Filling.StandardLevel 9 |
| B:定理Bと目標≠0、ポアンカレ級数、上:定理A、下:定理C、橋上:シーソー | 68 | Filling.Setup 55、Filling.PoincareSeries 9、Filling.EichlerFlag 3 |
| B:定理Bと目標≠0、①jetの大きさ、②L値の大きさ、③持ち上げ一本、③正規形、④鋭さ、ベッセル系の存在、上:大きさ、上:定理A、上:整除性、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 48 | Data.Different 45、Data.WeilDataOfE 2、Curve.PeriodDefs 1 |
| B:定理Bと目標≠0、④鋭さ、ベッセル系の存在、上:大きさ、上:定理A、上:整除性、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 48 | Data.Magnitudes 40、Data.AdmissibleData 8 |
| B:定理Bと目標≠0、下:一本の持ち上げ、下:定理C、下:補助の形式、橋下:比較作用素、橋下:鎖の分解 | 46 | Exchange.SquareLawFourier 11、Exchange.TriangleArrows 9、Exchange.TriangleNorms 8 |
| B:定理Bと目標≠0、下:一本の持ち上げ、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 41 | Selmer.FitTwists 16、Exchange.CharacterLiftNorm 8、Exchange.AlgebraicPartDefs 4 |
| B:定理Bと目標≠0、②L値の大きさ、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、下:補助の形式、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 40 | Rows.StackedDeterminants 21、Exchange.AlgebraicPartDefs 14、Seesaw.IndexTypes 5 |
| B:定理Bと目標≠0、①jetの大きさ、②L値の大きさ、③持ち上げ一本、④鋭さ、ベッセル系の存在、上:大きさ、上:定理A、上:整除性、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 38 | Data.Different 19、Curve.FrameSections 6、Curve.PeriodDefs 6 |
| B:定理Bと目標≠0、ポアンカレ級数 | 38 | Filling.Setup 11、Filling.NearTerms 10、Filling.AmplitudeSums 5 |
| ベッセル系の存在、下:補助の形式 | 32 | DiscreteSeries.TwoFactorSetup 23、DiscreteSeries.GaussianShape 4、DiscreteSeries.MinorExpansion 2 |
| B:定理Bと目標≠0、上:大きさ、上:定理A、上:整除性、下:定理C、橋上:シーソー | 29 | Seesaw.NamesAtSplitLevel 12、Columns.ColumnDefs 7、Exchange.CrudeModularData 6 |
| B:定理Bと目標≠0、ベッセル系の存在、ポアンカレ級数、上:定理A、下:定理C、橋上:シーソー | 27 | Filling.BesselSystem 20、Filling.EichlerFlag 4、DiscreteSeries.BesselExistence 3 |
| B:定理Bと目標≠0、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、下:補助の形式、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 25 | Selmer.FitTwists 12、Rows.StackedDeterminants 8、Heights.Heights 3 |
| B:定理Bと目標≠0、上:定理A、下:一本の持ち上げ、下:体積の比、下:定理C、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解 | 23 | Seesaw.GradingsOfY 14、Trace.GoodIdempotent 4、Exchange.GridParameters 3 |
| 下:組の比、誤差下:良いひねり | 23 | Exchange.TriangleLevelExponent 11、Exchange.AlgebraicPartDefs 4、Selmer.AptTupleDefs 4 |
| B:定理Bと目標≠0、ベッセル系の存在、橋上:シーソー | 22 | RealPlace.LevelGauge 14、RealPlace.Size 5、Filling.BesselSystem 1 |
| B:定理Bと目標≠0、上:大きさ、上:定理A、上:整除性、下:一本の持ち上げ、下:定理C、下:組の比、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 22 | Data.WeilDataOfE 8、Seesaw.IndexTypes 5、Data.ChosenPlaceLevels 4 |
| B:定理Bと目標≠0、②L値の大きさ、④鋭さ、ベッセル系の存在、上:大きさ、上:定理A、上:整除性、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 20 | Data.AdmissibleData 19、Data.Different 1 |
| 上:整除性、誤差上:単因子 | 19 | TwistedHecke.TwistingData 15、Core.ModuleIndex 2、TwistedHecke.Counting 2 |
| 橋下:比較作用素、誤差下:良いひねり | 19 | Rows.RealMatching 9、Rows.StackedDeterminants 5、Rows.Carrier 3 |
| B:定理Bと目標≠0、②L値の大きさ、上:大きさ、上:定理A、上:整除性、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 16 | Seesaw.IndexTypes 14、Data.AdmissibleData 1、Exchange.LValueRatio 1 |
| 下:一本の持ち上げ、橋下:比較作用素 | 16 | Rows.LineCoordinates 9、Rows.ComparisonForms 6、Rows.Separation 1 |
| 下:組の比、橋下:比較作用素 | 16 | Rows.MemberKernels 5、SiegelWeil.AuxPairVanishing 4、SiegelWeil.DescentsVanishPlanes 3 |
| B:定理Bと目標≠0、上:定理A、下:一本の持ち上げ、下:定理C、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解 | 15 | Exchange.GridParameters 6、Trace.GoodIdempotent 3、Seesaw.FramesForY 2 |
| ②L値の大きさ、下:組の比、誤差下:良いひねり | 14 | Exchange.AlgebraicPartDefs 13、Exchange.CharacterLiftNorm 1 |
| B:定理Bと目標≠0、②L値の大きさ、下:一本の持ち上げ、下:組の比、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 13 | Forms.AuxiliaryPair 8、Rows.StackedDeterminants 3、Exchange.CharacterLiftNorm 2 |
| B:定理Bと目標≠0、上:定理A、上:整除性、橋上:シーソー | 13 | Data.WeilDataOfE 5、Seesaw.NamesAtSplitLevel 4、Columns.ChainValuation 2 |
| B:定理Bと目標≠0、ベッセル系の存在、上:大きさ、上:定理A、上:整除性、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 12 | Seesaw.IndexTypes 6、Data.AdmissibleData 5、Data.Magnitudes 1 |
| 上:整除性、橋上:シーソー | 12 | Seesaw.NamesAtSplitLevel 6、Columns.ChainValuation 3、Columns.ColumnDefs 1 |
| B:定理Bと目標≠0、ベッセル系の存在、上:定理A、下:一本の持ち上げ、下:定理C、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 11 | Exchange.GridParameters 8、Seesaw.IndexTypes 2、Data.Magnitudes 1 |
| B:定理Bと目標≠0、下:一本の持ち上げ、下:組の比、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 11 | Forms.AuxiliaryPair 8、Rows.StackedDeterminants 1、Selmer.LevelPlacesChosen 1 |
| B:定理Bと目標≠0、ベッセル系の存在、上:定理A、下:一本の持ち上げ、下:体積の比、下:定理C、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 10 | Exchange.GridParameters 8、Seesaw.IndexTypes 2 |
| B:定理Bと目標≠0、上:定理A、下:一本の持ち上げ、下:体積の比、下:定理C、下:組の比、下:補助の形式、橋上:シーソー、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 10 | Trace.GoodIdempotent 7、Seesaw.IndexTypes 3 |
| B:定理Bと目標≠0、下:一本の持ち上げ、下:定理C、下:組の比、下:補助の形式、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 9 | Seesaw.IndexTypes 7、Data.ChosenPlaceLevels 1、Exchange.TriangleLevelExponent 1 |
| 上:整除性、下:組の比、下:補助の形式、橋上:シーソー、誤差下:良いひねり | 9 | Seesaw.AdmissibleComb 6、Curve.IntegralVacuum 1、Seesaw.IntegralAway 1 |
| B:定理Bと目標≠0、下:一本の持ち上げ、下:定理C、下:補助の形式、橋下:比較作用素、橋下:鎖の分解、誤差下:良いひねり | 8 | Exchange.GridModuli 2、Exchange.TriangleLevelExponent 2、Trace.GoodIdempotent 2 |
| 上:定理A、上:整除性 | 8 | Core.ModuleIndex 2、Curve.LiveSum 2、Columns.ChainValuation 1 |
| B:定理Bと目標≠0、ベッセル系の存在、ポアンカレ級数、橋上:シーソー | 7 | RealPlace.FrameNorm 7 |

## 3. 共通の土台の、使う頂点の数ごとの宣言

| 使う頂点の数 | 宣言 |
|---:|---:|
| 2 | 527 |
| 3 | 172 |
| 4 | 47 |
| 5 | 143 |
| 6 | 130 |
| 7 | 49 |
| 8 | 36 |
| 9 | 69 |
| 10 | 71 |
| 11 | 52 |
| 12 | 37 |
| 13 | 29 |
| 14 | 36 |
| 15 | 57 |
| 16 | 20 |
| 17 | 2 |
| 18 | 38 |
| 19 | 48 |

## 4. 共通の土台の名前ごと（名前は AI の判断）

| 土台 | 宣言 | 主なフォルダ | 使う頂点（宣言の数の多い順） |
|---|---:|---|---|
| ポアンカレ級数とベッセル関数の機構 | 533 | Filling.Setup 107、RealPlace.LevelGauge 74、RealPlace.LocalTheorem 35 | B:定理Bと目標≠0 528、橋上:シーソー 278、ベッセル系の存在 270、ポアンカレ級数 221、上:定理A 98、下:定理C 98 |
| 対象と記号（持ち上げ・ラベル・補助の対・格子の経路） | 304 | Seesaw.IndexTypes 91、Rows.StackedDeterminants 49、Exchange.AlgebraicPartDefs 42 | B:定理Bと目標≠0 260、橋下:比較作用素 243、下:一本の持ち上げ 237、誤差下:良いひねり 233、橋下:鎖の分解 232、下:定理C 220 |
| データ・CM 体・素点 | 296 | Data.Different 78、Data.Magnitudes 76、Data.AdmissibleData 59 | 上:整除性 262、上:定理A 261、B:定理Bと目標≠0 253、上:大きさ 251、下:補助の形式 250、橋上:シーソー 250 |
| シーソーの部品 | 90 | Seesaw.NamesAtSplitLevel 30、Seesaw.GradingsOfY 26、Seesaw.LatticeAndTorsionDefs 10 | 橋上:シーソー 72、B:定理Bと目標≠0 61、下:定理C 58、下:補助の形式 54、上:定理A 53、上:整除性 49 |
| 交換恒等式・鎖・L 値の部品 | 88 | Exchange.TriangleLevelExponent 16、Exchange.SquareLawFourier 15、Exchange.CharacterLiftNorm 12 | 下:一本の持ち上げ 75、橋下:比較作用素 75、B:定理Bと目標≠0 74、橋下:鎖の分解 74、下:定理C 63、下:補助の形式 63 |
| jet の土台：真空・正規形・整除性 | 59 | Curve.ConjugatesOfJets 11、Curve.IntegralVacuum 11、Curve.TightFrameExists 9 | 誤差下:良いひねり 39、上:整除性 34、③持ち上げ一本 33、④鋭さ 32、下:組の比 26、①jetの大きさ 22 |
| 上界の大きさと整除性の部品 | 51 | Columns.ChainValuation 26、TwistedHecke.TwistingData 15、Columns.SizeEstimates 8 | 上:整除性 39、上:定理A 24、B:定理Bと目標≠0 17、誤差上:単因子 17、上:大きさ 14、橋上:シーソー 14 |
| 比較形式の部品 | 47 | Rows.LineCoordinates 13、Rows.RealMatching 9、Rows.ComparisonForms 6 | 橋下:比較作用素 39、下:一本の持ち上げ 25、誤差下:良いひねり 17、下:定理C 8、下:組の比 8、橋下:鎖の分解 6 |
| 離散系列の周期（ラプラス法） | 35 | DiscreteSeries.TwoFactorSetup 23、DiscreteSeries.BesselExistence 5、DiscreteSeries.GaussianShape 4 | ベッセル系の存在 33、下:補助の形式 30、B:定理Bと目標≠0 5、橋上:シーソー 5、ポアンカレ級数 3、上:定理A 3 |
| 補助の対と降下 | 24 | Forms.AuxiliaryPair 16、SiegelWeil.AuxPairVanishing 5、SiegelWeil.DescentsVanishPlanes 3 | 下:組の比 24、橋下:比較作用素 24、B:定理Bと目標≠0 17、下:一本の持ち上げ 17、橋下:鎖の分解 17、誤差下:良いひねり 17 |
| 良い形式とトレース | 12 | Trace.BadShare 5、Trace.LabelRigidity 4、Trace.GoodFormTransfer 3 | 橋下:鎖の分解 12、B:定理Bと目標≠0 11、下:一本の持ち上げ 11、橋下:比較作用素 11、誤差下:良いひねり 10、上:定理A 2 |
| 合同とガロア表現 | 11 | Selmer.AptTupleDefs 4、Selmer.LevelPlacesChosen 3、GaloisRep.LabelUniqueness 2 | 誤差下:良いひねり 11、下:組の比 8、下:一本の持ち上げ 4、B:定理Bと目標≠0 3、橋下:比較作用素 3、橋下:鎖の分解 3 |
| 高さと格子の一般論 | 7 | Heights.Heights 7 | B:定理Bと目標≠0 7、下:一本の持ち上げ 7、下:体積の比 7、下:定理C 7、下:組の比 7、下:補助の形式 7 |
| 主不等式の組み立ての補題 | 6 | Endgame.ShortAndEnough 5、Endgame.PrimeError 1 | 上:定理A 6、下:定理C 5、B:定理Bと目標≠0 2、下:体積の比 2、上:大きさ 1、下:一本の持ち上げ 1 |

## 5. 頂点ごとの固有の宣言の内訳（フォルダ）

| 頂点 | 固有 | 主なフォルダ |
|---|---:|---|
| ②L値の大きさ | 1 | Exchange.AlgebraicPartConjugates 1 |
| ③正規形 | 3 | Curve.ThetaProducts 3 |
| ③付値≥ | 1 | Curve.JetDivisibility 1 |
| ④鋭さ | 5 | Curve.DepthPairs 4、Curve.KatzDivisibility 1 |
| 橋上:シーソー | 109 | Seesaw.EdgePair 33、Seesaw.EqualLinesOrbit 14、Seesaw.AdmissibleEvaluation 8、Seesaw.UnfoldingStages 7 |
| 橋下:交換恒等式 | 41 | Exchange.BlockPartners 8、Exchange.DeterminantVectors 7、Exchange.EqualRankValue 7、Exchange.LowRankIdentity 7 |
| 橋下:正方形 | 3 | Exchange.OneSquare 3 |
| 橋下:鎖の分解 | 5 | Exchange.ChainNorms 1、Exchange.TriangleNorms 1、Rows.RowVolume 1、Seesaw.GradingsOfY 1 |
| 橋下:比較作用素 | 123 | Rows.LineCoordinates 25、Rows.StackedDeterminants 20、Rows.GluedFormTheta 18、Exchange.GridModuli 12 |
| 上:大きさ | 3 | Columns.ColumnDefs 1、Columns.SizeEstimates 1、Seesaw.LiftCharacters 1 |
| 上:整除性 | 123 | Seesaw.NamesAtSplitLevel 37、Columns.JetExponentBound 26、Seesaw.LiftCharacters 14、Exchange.CrudeModularData 13 |
| 上:定理A | 7 | Endgame.ShortAndEnough 4、Columns.ChainValuation 1、Columns.SizeEstimates 1、Core.ModuleIndex 1 |
| B:定理Bと目標≠0 | 311 | Filling.BoxPartition 43、Filling.TopFloor 42、Filling.Setup 27、Filling.NearTerms 20 |
| 下:組の比 | 19 | Rows.HeckeValueHeight 6、Selmer.RankOneDenominator 6、Rows.MonomialCoefficientVector 2、Rows.Separation 2 |
| 下:一本の持ち上げ | 8 | Rows.LiftVolumeHeight 5、Exchange.GridModuli 1、Rows.HeckeValueHeight 1、Selmer.FitTwists 1 |
| 下:補助の形式 | 105 | Exchange.GridMove 49、Seesaw.PairTensorData 17、Exchange.GridFirstColumns 10、Exchange.SquareLawFourier 9 |
| 下:定理C | 5 | Heights.Heights 2、Heights.OneDeterminant 2、Endgame.LongForms 1 |
| 誤差上:単因子 | 78 | TwistedHecke.TwistingData 28、TwistedHecke.RootLemma 12、TwistedHecke.FrobeniusFactors 10、TwistedHecke.Counting 8 |
| 誤差下:良いひねり | 395 | Selmer.Corepresentable 51、Lift.LongGap 35、Lift.ExponentLattices 31、Selmer.AptTupleDefs 28 |
| B:定理Bと目標≠0 | 311 | Filling.BoxPartition 43、Filling.TopFloor 42、Filling.Setup 27、Filling.NearTerms 20 |
| ポアンカレ級数 | 2 | Filling.PoincareSeries 2 |
| ベッセル系の存在 | 55 | DiscreteSeries.BesselExistence 18、RealPlace.ComplexGauge 18、RealPlace.ComplexShells 10、RealPlace.BandLimits 3 |
| ポアンカレ級数 | 2 | Filling.PoincareSeries 2 |

