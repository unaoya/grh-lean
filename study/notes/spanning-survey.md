# 定理 B（`New/Spanning`）の調査

> 文章はすべて Claude が作成した。人間は全部は理解していない。

- 調べた時点：`grh-snapshot`（ソースの更新 2026-12-01 10:57 ごろ、データ `study/data/grh-snapshot/decls.*.tsv` は 2026-12-01 11:29 作成）。`grh-par-*` は読んでいない。
- 確かさの印：**[本文]** 証明の本文を読んだ、**[主張]** Lean の主張と docstring を読んだ、**[注釈]** ファイル冒頭の注釈（`/-! … -/`）だけ、**[グラフ]** 宣言の依存のデータから機械的に出した、**[解釈]** 自分の解釈（確かめていない）。
- 宣言の数：`depgraph.Graph('grh-snapshot')` の頂点（自動生成の補題は親に寄せたもの）を、モジュール名で数えた。生の行（寄せる前）は `decls.decls.tsv` で New.Spanning が 7,622 行、New.Appendix が 589 行。
- 「約 3,600 個」は、`layout-plan.json` の規則 `^(Spanning|Appendix)\.` で数えた数で、**Spanning 3,269 ＋ Appendix 320 ＝ 3,589**（`layout_check.py` の出力とも一致）。以下、「Spanning のまとまり」はこの 3,589 個を指す。
- 行数：`wc -l`。Spanning 94 ファイル（再輸出だけの 3 ファイルを含む）60,546 行、Appendix 9 ファイル 5,271 行、計 65,817 行。

---

## 0. 要点

1. **骨組み**：定理 B（`enough_forms`）は、①線形代数（広がり → 少ない平行移動で張る）に、②**材料 1**（`e₀ P` はほぼ等長）と ③**材料 2**（第二モーメント `Σ_s ‖P* s P‖² ≤ (1+9b⁻⁴) M₂`）と ④目標の次元の上界、を入れて出る。②③ の中身は「ポアンカレ級数の内積の展開（ペーターソンの公式の幾何側）」→「項の分類」→「主項（ビッグセルの項：クルースターマン和 × 無限素点の軌道積分、ジーゲルの公式、片側ポアソン和の篩）」と「残りの項（判別式の得、格子の数え上げ、シューア・テスト、開胞の評価）」。実素点のベッセル関数の構成（離散系列の係数をベッセル部分群で平均し、周期の下界をラプラスの方法で出す。Appendix）が全体の土台。
2. **抽象と具体の分離**：Spanning のまとまりの 3,589 個のうち **3,156 個は、依存の閉包が Spanning/Appendix の外の New に触れない**。「充填の定理」は抽象的な構造体 `New.Filling` の上で述べてあり、データ `New.Data` に結び付けるのは `Unfolding/{FillingData, FillingAdmissible, FrameMass, SeriesPeriod, PoincareSeries}` と `SecondMoment/SpanningTheorem` の、合わせて 433 個だけ。[グラフ]
3. **量**：フォルダ別の宣言数は Unfolding 964、RemainingTerms 669、Frames 639、Bessel 413、Appendix 320、MainTerm 318、Archimedean 145、SecondMoment 121。支配木（`enough_forms` から）で段に分けると、残りの項 744、主項 384、ベッセル関数の構成 487（うち周期の下界 318）、ポアンカレ級数 82、…、どの段にも専属でない共通の土台が 1,626（Setup、Bessel/Basic、Link、Frames の基本など）。
4. **一般のもの**：主張が New の宣言を一つも含まないもの 627 個。閉包が `New.Filling`・`New.Data`・`New.Parameters`・Spanning 外の New に触れないもの 2,005 個（Frames 639、Archimedean 145、Bessel 410、Appendix 282、FewTranslates・PositiveType 41、Discriminants・SiegelLemma 104、OneRealPlace 77 など）。標準の数学として Lib に置けそうなのは、線形代数（FewTranslates、PositiveType）、幾何の数論（Discriminants、SiegelLemma）、実素点の離散系列の解析（Bessel の大半、Appendix）、GL_r(F_q) の型の割合（BadTypes）、数体の和（Frequencies）など。
5. **今の切り方の問題**：フォルダの間に輪がある（Unfolding → Archimedean → Frames → Unfolding、Bessel ⇄ MainTerm、MainTerm ⇄ RemainingTerms ほか）。`Unfolding` は設定・項の分類・切断関数・ポアンカレ級数・データへの特殊化の寄せ集め。`Frames` は名前に反して主項（と実素点の局所評価）の道具で、残りの項は使わない。`Bessel` の半分（開胞の評価）は残りの項だけが使う。`MainTerm/BadTypes` と `RemainingTerms/SquareExpansion` は SecondMoment だけが使う。`Multiplicities/` の 2 ファイルは誰も import しない再輸出。
6. **案**：数学の段に合わせて 8 つ（細かくは 17）に切る：`Abstract`（線形代数と篩の公理）< `BesselFunctions`（＋Appendix）< `LocalDensities`（Frames＋Archimedean）< `Terms`（設定・項の分類・切断関数）< `PoincareSeries` < `RemainingTerms`（開胞を含む）< `MainTerm` < `SecondMoment`。`layout_check.py` で確かめ、**Spanning の中の逆向きの辺は 0**（宣言 2 個 `finHeadWeight`、`isUnimodular_latticeMiddleGram` を局所の層へ移す前提）。外への逆向き（Spanning → LowerBound の 6 本）は今もある。
7. **文書との食い違い**：(i) `mainproof.tex` は材料 1 の中身に「主な項と残りの項の評価」を挙げるが、材料 1（と定理 B (a)）の閉包に主項（篩・ジーゲルの一歩・クルースターマン和）は入らない。主項を使うのは材料 2 だけ。(ii) \ref{sec:thmB} の項目 4 は Frames（二次曲面のプランシュレル、殻ごとの積分）を「残りの項」の局所評価に入れているが、RemainingTerms は Frames を一つも使わない。Frames は主項と実素点の局所評価（ベッセル系の局所の上界）の道具。(iii) 数（(a) が使う Spanning 2,624 個など）と行番号は古い時点のもの。

---

## 1. フォルダとファイルの一覧

列：ファイル、行数、宣言数（自動生成を寄せた後）、何をするか（冒頭の注釈の要約。**[注釈]**、骨組みに出るものは [主張] 以上）、文献（注釈の「Relation to the literature」。「→X」は X を見よという参照だけ、「—」は節が無い）。

### 1.1 `SecondMoment`（5 ファイル、2,966 行、121 個）— 最後の組み立て

| ファイル | 行 | 数 | 中身 | 文献 |
|---|---:|---:|---|---|
| SpanningTheorem | 376 | 22 | 目標の次元の上界 `d_T ≤ #Ḡ·deg·mass_r`、尺度付きポアンカレ写像のブロック、悪い型はまれ、材料 1・2 をデータに当て、`isSpread_goodPoincare` を出す。[本文] | Petersson 1932、Benedetto–Fickus 2003、Muić 2010 |
| FewTranslates | 555 | 33 | HS ノルム、ほぼ等長、広がる；ほぼ等長＋第二モーメント → 広がる；広がる族は少ない個数で張る。純粋な線形代数。[主張] | Welch 1974、Wolsey 1982 |
| Moments | 1,299 | 42 | `HasAmplitudeBlocks`（P* s P のブロック ＝ 振幅の和 / ν）、`r_ψ`（ベッセル部分群の項）、`‖P*P−1‖² ≤ b⁻¹²D_X`、`Σ‖P_s‖² ≤ (1+9b⁻⁴)M₂`、良い形式で `e₀P` がほぼ等長。[一部本文] | Herman 2011、Iwaniec–Li 2007、Michel–Ramakrishnan–Yang 2023 |
| MomentBounds | 521 | 16 | 群全体での第二モーメント：スカラーの剰余類、開いていない元、固定する部分群の極大の選び方で `(1+9b⁻⁴)M₂`。[本文] | — |
| PositiveType | 215 | 8 | 正型の関数と、`det(A₁ᵀπ(s)A₀)=0` となる s の質量の評価（加法指標で数える）。[主張] | →Moments |

### 1.2 `Unfolding`（20 ファイル、14,407 行、964 個）— 設定・項・ポアンカレ級数（寄せ集め）

| ファイル | 行 | 数 | 中身 | 文献 |
|---|---:|---:|---|---|
| Setup | 787 | 152 | 抽象データ `Filling`、標準仮定 `IsAdmissible`、群 `G`・`GFin`・`ResidueGL`、項 `termsOver`、振幅 `amplitude`・`amplitudeSum`、`Agrees`・`IsStable`、`sourceDim`・`besselDegree`・`mainSecondMoment`。 | — |
| AdelicMatrices | 38 | 4 | 有限アデールへの行列の埋め込み。 | — |
| BesselLevelStructure | 1,093 | 83 | レベル部分群、アイヒラー写像、べき単群 𝖴 の強近似、ベッセル関数の 𝖴 での変換。 | →Lib.DiscreteSeries.Bruhat.FloorGroups |
| Box | 318 | 15 | 箱（簡約された点のうち、長さが b^(6n+2) 以下）。 | — |
| ReducedPoints | 825 | 31 | アイヒラー型のべき単元、色分けによる和の評価、簡約された点（1 の分割）。 | — |
| ReducedGroups | 458 | 28 | 有限群 Ū、H̄、R̄ の構造と位数。 | — |
| Packing | 528 | 16 | 類の切断関数の平行移動の和が 1、箱の中の枠の数。 | — |
| CutoffIntegral | 798 | 43 | ベッセル核の連続性、振幅の上界、切断関数の積分 ＝ `unipotentCovolume`。 | — |
| AmplitudeSums | 992 | 38 | ブロックの和の収束、重みの取り替え、ベッセル部分群での変換、`Agrees` でないと 0、s=1 での対角項。 | →Moments、→Sum |
| Terms | 637 | 60 | 二つの旗の共通ベクトル、胞の階数 `HasCellRank`、近い項 `IsNear`、`termDisc` が総正か 0。 | — |
| Link | 1,001 | 78 | 項のリンク、リンク等長 Υ_γ、𝖴 での不変性、`termDisc = 0` の判定。 | — |
| BorderedDeterminant | 786 | 48 | リンクの計量、整な持ち上げ、項のゲージ、残す項 `IsNearRepresentative`。 | — |
| Climbing | 1,277 | 76 | どの項が寄与するか：指標が合う元、出会う素点 `MeetsAt`、`fixer`、開いた元 `IsOpenElement`、スカラーの剰余類。 | Friedberg 1987、Y. Liu 2014、Furusawa–Shalika 2003 |
| TermStructure | 825 | 72 | 項の構造（A⁺+γA⁺、その根基、X₀^γ）、残りの項の集合 `remainingTerms`。 | →Climbing |
| PoincareSeries | 1,047 | 68 | 空間 V が S に合う（`Fits`）、ポアンカレ級数、展開、ペーターソン内積 ＝ 振幅の和 × 体積（`petersson_poincare`）、源の座標。 | 既知（ベッセル部分群に沿うポアンカレ級数と展開）→Lib…FloorGroups |
| BesselFormula | 453 | 27 | ベッセル関数のテンソル積を R(F_∞) の上の一つの積分に。 | →Moments |
| SeriesPeriod | 845 | 44 | `D.poincare` の定義（ベッセル周期を表す元）と、それがベッセル関数のポアンカレ級数に等しいこと。 | 展開は標準 |
| FillingData | 660 | 34 | データ D から充填データ `D.filling` と、各実素点のベッセル系 `D.besselSystem` を作る。 | Petersson 1932、DLMF §10.22、Baruch 2001–04、Comtat ほか 2025 |
| FillingAdmissible | 761 | 27 | `D.filling` が Y₀ に合うこと、標準仮定を満たすこと、源の座標、良い射影。 | — |
| FrameMass | 278 | 20 | 球と枠の質量 `fr_v` と、質量の比の評価。 | — |

### 1.3 `RemainingTerms`（23 ファイル、14,116 行、669 個）— 残りの項

| ファイル | 行 | 数 | 中身 | 文献 |
|---|---:|---:|---|---|
| Sum | 840 | 26 | 大きさ・得・数を合わせる：リンクの違う対は `b^(-kf)𝒟_id`、同じリンクの対は出会う素点のノルムで得。 | Michel–Ramakrishnan–Yang 2023、Kowalski–Saha–Tsimerman 2012、Blomer 2023 |
| SquareExpansion | 728 | 40 | 平方の展開；R̄₀ の近くで `P_s ≈ r_ψ(s)`（`Σ‖P_s−r_ψ(s)‖² ≤ b⁻¹²𝒟_id`）。 | — |
| Size | 810 | 25 | `secondMoment`・`linkSecondMoment` の定義、切断の誤差 `b⁻⁴⁰𝒟_id`、ブロック ≤ ν × 近い代表の大きさの和。 | →Sum |
| Data | 162 | 17 | 項の格子 L_γ、共通の格子 L₁₂、ゲージ、項の大きさ。 | — |
| OrbitSize | 402 | 15 | 軌道の大きさ `orbitBound`、尾と開胞の項。 | — |
| SchurTest | 332 | 15 | シューア・テスト（コーシー＝シュワルツと段階的な積分）。 | — |
| SchurOrbit | 1,064 | 38 | 一つの軌道のシューア・テスト：格子の和 → 核の積分 / 余体積。 | — |
| OneRealPlace | 1,096 | 77 | 一つの実素点でのシューアの重み（負の部分空間への射影の体積比）。 | — |
| Box | 28 | 1 | 箱の可測性。 | — |
| LinkVectors | 288 | 19 | ベクトル z⁺ と Υ_γ⁻¹z⁺。 | — |
| OrthogonalLifts | 528 | 26 | リンクの基底の直交な持ち上げ、二つの等方なリスト。 | — |
| LinkLattice | 907 | 35 | リンクの格子 L¹、L⁺_γ の判別式。 | — |
| Cut | 718 | 31 | リンクの格子から二つのリンクの共通部分へ（切断の代価）。 | — |
| Gain | 971 | 35 | **得**：共通の格子の判別式² ≤ (2/M)^(2c⁺f)・ゲージの積（/出会うノルム²）。 | — |
| FrameCount | 776 | 35 | 近い項の枠：共有する短いベクトル、枠の間の移動。 | →Sum |
| FrameParts | 748 | 42 | 枠の X₀ 部分、移動、格子の持ち上げ。 | — |
| FramesOverLattice | 629 | 26 | 判別式の小さい格子の上の枠を数える（三段）。 | — |
| LatticesOfCorank | 840 | 30 | 余階数を決めた、判別式の小さい格子の和。 | — |
| ColumnLattice | 314 | 17 | 列の格子の余体積 ≥ 1。 | →Sum |
| Count | 228 | 15 | **数**：近い対の和 `Σ disc(L₁₂)^(-k) ≤ τ^(l+2) n_p`。 | — |
| Discriminants | 917 | 60 | 格子の判別式、部分格子の和（Hey の公式の帰結を直接）。 | — |
| SiegelLemma | 780 | 44 | 数体上のジーゲルの補題、部分空間の高さゼータ。 | 既知：Bombieri–Vaaler 1983 |
| Denominators | 10 | 0 | TermStructure の再輸出（Sum が import）。 | — |

### 1.4 `MainTerm`（11 ファイル、7,117 行、318 個）— 主項

| ファイル | 行 | 数 | 中身 | 文献 |
|---|---:|---:|---|---|
| EnergyEstimate | 718 | 17 | 主項の評価 `linkSecondMoment_isOpenElement_le`（ジーゲルの一歩 → 篩 → 定数）。[本文] | Jacquet–Ye 1999、Y. Liu 2014、Siegel 1935 |
| GlobalToLocal | 982 | 41 | 類の和を軌道の和に（ビッグセル）、軌道の和 ＝ T でのクルースターマン和 × 無限素点の軌道積分。 | →EnergyEstimate |
| KloostermanSum | 263 | 13 | 有限素点の軌道積分 ＝ K(M) の体積 × クルースターマン和。 | →EnergyEstimate |
| SiegelTopBound | 1,031 | 31 | 上界としてのジーゲルの公式；最後の成分の密度による類の和の支配。 | →EnergyEstimate |
| GlobalSieve | 1,210 | 65 | 片側ポアソン和、周波数の和、全素点の篩 `sieve`。 | Jacquet 2003・2004、Blomer–Buttcane 2015、Deshouillers–Iwaniec 1982 |
| Frequencies | 314 | 22 | 数体の元についての `Σ ∏_v [ν]_v^(-3) ≤ C^f`。 | — |
| FillingLevel | 689 | 44 | 有限個の素点 T での局所理論の準備、軌道の和 `cosetAmplitude`、`IsFillingData`。 | →EnergyEstimate |
| FixedLines | 954 | 45 | 選んだ素点でベクトルを固定する群は、質量積分が b^(6k) ずつ小さい。 | →EnergyEstimate |
| FiniteSieveSystem | 344 | 9 | 有限素点の篩の系 `sieveSystem_vectorFixerOnPlaces`。 | →EnergyEstimate |
| SieveSystem | 334 | 25 | 篩の系の公理 `SieveSystem`（積、正値性、下半連続）、`headWeight`、`dampedPower`。 | →GlobalSieve |
| BadTypes | 278 | 6 | GL_r(F_q) の良くない型の割合（原始多項式の数え上げ）。 | Green 1955、Dudko 2008、Lidl–Niederreiter 1983 |

### 1.5 `Frames`（18 ファイル、12,668 行、639 個）— 局所の密度（抽象の素点、有限素点）

すべての文献の節は「→MainTerm.EnergyEstimate」か無し。`Lengths` の冒頭に、フォルダの 13 段の案内がある。

| ファイル | 行 | 数 | 中身 |
|---|---:|---:|---|
| Lengths | 649 | 68 | 大きさのフィルトレーション、点での長さ、釣り合った枠（フォルダの案内） |
| Levels | 852 | 72 | 素点のデータ `PlaceData`、階ごとの測度、群の測度、深さ |
| Correlations | 567 | 61 | ゲージ `Gauge`、近い点、部分相関 |
| Densities | 672 | 36 | 形式 `floorForm`＝二つの枠の上の積分、一つ下の階への降下 |
| Depth | 930 | 45 | 深いベクトルはまれ、長い座標は深さを強いる |
| TwoGauges | 441 | 11 | 二点での長さの比較、小行列式と頭 |
| QuadricVolumes | 564 | 25 | 二次曲面と切り口の体積 |
| QuadricPlancherel | 417 | 10 | 二次曲面の上のプランシュレル（パーセヴァル） |
| OneFrame | 833 | 32 | 一つの枠：ハイゼンベルク群に沿った積分 |
| Gains | 1,011 | 21 | 二つの枠の分離、一つの位置での得（周波数・頭・深いベクトル） |
| Shells | 287 | 12 | 殻ごとの和 |
| StandardLevel | 1,159 | 59 | 有限素点の素点のデータとゲージを格子から作る |
| BesselVector | 699 | 41 | 有限素点のベッセル・ベクトル（ベッセル指標の平行移動） |
| FiniteDepth | 629 | 26 | 有限素点での深さ、頭、遠い位置 |
| FiniteShells | 802 | 30 | 有限素点での殻、周波数での減衰、質量 |
| FiberMeasures | 528 | 19 | 標準の形式のファイバー測度、最後の成分による上の二次曲面 |
| TopCorrelation | 792 | 33 | 尺度を付けた軌道積分（有限素点） |
| TopFloor | 836 | 38 | 最後の成分での密度 `lastEntryDensity` |

### 1.6 `Archimedean`（3 ファイル、2,930 行、145 個）— 実素点の局所の密度

| ファイル | 行 | 数 | 中身 | 文献 |
|---|---:|---:|---|---|
| RealPlaceGauge | 1,372 | 78 | ℂ での素点のデータとゲージ、ハール測度との比較 | →Lib.DiscreteSeries.Bruhat.ComplexPlace |
| RealShells | 781 | 40 | 切断したベッセル関数の、殻ごとの積分 | — |
| RealBandLimits | 777 | 27 | 正規化した胞の積分 Ξ、ℂ での局所の上界 `cutBesselLocalCorrelation_spec`（篩が読む `HasLocalBounds`） | FillingData のベッセル系に局所の上界を渡す |

### 1.7 `Bessel`（12 ファイル、6,324 行、413 個）— 実素点のベッセル関数

| ファイル | 行 | 数 | 中身 | 文献 |
|---|---:|---:|---|---|
| Basic | 1,131 | 114 | 長さ `besselLength`、グラム＝シュミット、格子の基底、判別式 `frameDisc`、`IsCutPair`、`HasLocalBounds`、構造体 `BesselSystem` | →FillingData、→CutTailBound |
| Average | 165 | 19 | ベッセル周期の群 R = U ⋊ H、そのハール測度 | 既知 →Lib…UnipotentHaarMeasure |
| LargeFunction | 855 | 54 | 離散系列型のベッセル系、周期が大きい点（停留点）の存在 | →Appendix.Periods |
| CutTailBound | 501 | 28 | 平均の減衰、切断 `besselCut`、L² で近い | Muić 2015、Miličić 1977、Wallach 1992 |
| SchurBound | 349 | 12 | 右微分とシューアの L² 評価 | 既知（Harish-Chandra） |
| Orthonormality | 229 | 7 | ベッセル関数の座標は L²(𝖴∖G₁) で正規直交、切断はスカラー倍 | →CutTailBound |
| FrameDiscriminant | 32 | 1 | 枠の判別式の 𝖴 での不変性 | — |
| GramSection | 704 | 59 | 枠のグラム行列の写像の切断 γ_Z | — |
| MeanValue | 624 | 35 | 二つの枠のグラム行列の上の平均値不等式 | Siegel 1935（ファイバー測度） |
| SobolevBound | 680 | 29 | G₁ の上の展開の評価、ソボレフによる γ_Z での L² 評価 | →FillingData |
| OpenCellBound | 769 | 45 | Ω の点の近くの評価、開胞の評価 `openCellBound_spec` | →FillingData |
| OpenCellPairing | 285 | 10 | 全素点を合わせた開胞での一つの対 | →FillingData |

### 1.8 `Multiplicities`（2 ファイル、18 行、0 個）

`EqualMultiplicities`、`HeckeEigensystems`：`New.Determinant.Multiplicities.*` の再輸出だけ。**どこからも import されていない**（`grep` で確かめた）。

### 1.9 `New/Appendix/DiscreteSeries`（9 ファイル、5,271 行、320 個）— 周期の下界（ラプラスの方法）

| ファイル | 行 | 数 | 中身 | 文献 |
|---|---:|---:|---|---|
| SteepParameters | 119 | 13 | 急な（steep）パラメータ、ラプラスの方法の設定 `IsLaplaceDatum` | →Localization |
| Localization | 757 | 41 | 離散系列の係数の積を、コンパクト部分群の近くに局所化 | Flensted-Jensen の関数 |
| OneMinor | 647 | 35 | 単位元の近くの一つの主小行列式 | →Periods |
| MinorSecondOrder | 634 | 48 | 三つの指数の積の小行列式を二次まで（シュワルツの補題） | →Periods |
| GaussianShape | 417 | 18 | 1 の近くで係数はガウス型 | →Periods |
| Periods | 551 | 22 | ラプラスの方法による周期の下界 `laplace_method` | Nelson–Venkatesh 2021、H. He 2017、B. Sun 2007 |
| Positions | 507 | 48 | 小さいユニタリ群の位置、二つのトレース | — |
| StationaryPosition | 782 | 59 | 停留位置の構成 | — |
| PositionGroup | 857 | 36 | 位置の群、停留位置での周期の下界 | — |

---

## 2. フォルダの間の依存

### 2.1 Spanning の中（宣言の辺の本数）[グラフ]

「A → B（n）」は、A の宣言が B の宣言を使う辺が n 本。

```
Archimedean → Frames 339, Bessel 54, MainTerm 18
Bessel      → Appendix 46, MainTerm 3
Frames      → Bessel 42, Unfolding 8
MainTerm    → Unfolding 1441, Frames 399, Bessel 130, RemainingTerms 1
RemainingTerms → Unfolding 4102, Bessel 333
SecondMoment → Unfolding 853, Bessel 111, RemainingTerms 42, Frames 34, MainTerm 29
Unfolding   → Bessel 776, Archimedean 5, Appendix 2
```

**輪と、逆向きの辺**（フォルダの単位。ファイルの import には輪は無い）：

| 輪 | それを作る辺 |
|---|---|
| Unfolding → Archimedean → Frames → Unfolding | `Data.besselSystem`（FillingData）が `cutBesselLocalCorrelation_spec`（RealBandLimits）を使う；Frames の 8 宣言（FiniteShells、FiniteDepth、StandardLevel）が `finHeadWeight`、`isUnimodular_latticeMiddleGram`（BesselLevelStructure）を使う |
| Bessel ⇄ MainTerm | `HasLocalBounds`（Bessel/Basic）の値が `SieveSystem`・`dampedPower`・`headWeight`（MainTerm/SieveSystem）を使う |
| Archimedean → MainTerm → Unfolding → Archimedean | Archimedean の 18 本は全部 MainTerm/SieveSystem へ；Unfolding → Archimedean は上の `Data.besselSystem` |
| MainTerm ⇄ RemainingTerms | `linkSecondMoment_isOpenElement_le` の主張が `linkSecondMoment`（RemainingTerms/Size の定義）を使う。1 本だけ |

`SieveSystem.lean` は依存が Lib だけで、Bessel・Archimedean・MainTerm から使われる。置き場所が MainTerm なのが輪の原因。

### 2.2 ファイルごとの利用者（主なもの）[グラフ]

- **Frames は RemainingTerms から使われない。**使うのは Archimedean（実素点の局所評価）、MainTerm（有限素点の篩の系、ジーゲルの一歩）、SecondMoment/Moments（有限素点の質量、良い形式の残り）。
- **Bessel の GramSection・MeanValue・SobolevBound・OpenCellBound・OpenCellPairing** は、Bessel の中と、RemainingTerms/Size（`enorm_integral_besselKernel_le`）からだけ使われる。開胞の評価は残りの項の道具。
- **RemainingTerms/SquareExpansion** は SecondMoment（Moments、MomentBounds）だけが使う。**MainTerm/BadTypes** は SpanningTheorem だけ。
- **Unfolding/Setup** は全体の土台（RemainingTerms から 2,830 本、MainTerm から 1,284 本）。**Unfolding/Climbing** は MainTerm・SecondMoment・RemainingTerms から使われる（項の分類）。
- **Appendix** は Bessel/LargeFunction（6 本＋25 本）と Unfolding/FillingData、それと **LowerBound の `Determinant.AuxiliaryForms.DeepLevelVanishing`**（`IsSteep.stationaryPeriodPoint`、`_spec`）から使われる。定理 B 固有ではない。

### 2.3 Spanning の外との関係 [グラフ]

**外から使われている Spanning の宣言**（20 個）：

| 宣言 | ファイル | 使う所 |
|---|---|---|
| `IsSpread.exists_few_le_finrank_iSup_range`、`finrank_biSup_range_le` | SecondMoment/FewTranslates | Reduction.ShortAndEnough |
| `Data.isSpread_goodPoincare`、`Data.goodPoincare` | SecondMoment/SpanningTheorem | Reduction.ShortAndEnough |
| `Data.finrank_targetForm_ne_zero` | SecondMoment/SpanningTheorem | Reduction.ShortAndEnough、**OneLift.ComparisonOperator.GluingMaps** |
| `Data.decreasingPosition_paramW` | SecondMoment/SpanningTheorem | **Congruences.GaloisRepresentations.RowsFromEigensystems** |
| `Data.poincare`、`Data.besselPoint`、`Data.besselForm` | Unfolding/SeriesPeriod | Reduction.ShortAndEnough（シーソー恒等式の定数） |
| `Data.filling` | Unfolding/FillingData | Reduction.ShortAndEnough |
| `Data.sourceFormCoords` | Unfolding/FillingAdmissible | Reduction.ShortAndEnough |
| `Filling.b`、`BesselCoord`、`Classes`、`instNonemptyClasses`、`besselSystem` | Unfolding/Setup | Reduction.ShortAndEnough |
| `BesselSystem.Index`、`BesselSystem.nonempty` | Bessel/Basic | Reduction.ShortAndEnough |
| `IsSteep.stationaryPeriodPoint`、`_spec` | Appendix/PositionGroup | Determinant.AuxiliaryForms.DeepLevelVanishing |

- ポアンカレ写像 `D.poincare` の定義は Spanning（SeriesPeriod）にあり、定理 A（シーソー）も使う。`layout-plan.json` は `UpperBound.Objects.PoincareMap` を AutomorphicForm に置くので、`D.poincare` も同じ所に下ろすのが自然［解釈］。

**Spanning が使う、外の New**（Reduction.Data を除く）：Foundation.Objects（ラベル、パラメータ、`e₀`、`goodTuples`）、Foundation.Fields（選んだ素点、`deltaE`、`WeilData`）、UpperBound.Objects（`SourceForm`、`TargetForm`、`spaceY`、`goodProjTranslate`、`PrincipalForm`）、UpperBound.Seesaw（`poincareAt`、`gradingY`、`IntegralMatrixScaling` の 2 補題）、UpperBound.Size.ShortColumns（`centralRep`）、Derivatives.Vacuum.AdelicRepresentatives（`withNumberedIntegralBasis` ほか一般の補題）、Foundation.Fields.IntegralVectorCounts（`encard_le_of_isIntegral_norm_le`。名前空間は `New.Filling` だが Foundation にある）、そして **LowerBound（Determinant）の 6 本**：

| Spanning の宣言 | 使う LowerBound の宣言 |
|---|---|
| `Data.targetDim_le_card_mul_besselDegree_mul_mass`、`Data.finrank_principalForm_spaceW`（SpanningTheorem） | `Exchange.regularParameterColumns`・`regularParameterDetExp`・`weightsOfRegularParameter_spec`（Determinant.AuxiliaryForms.RegularParameters）、`Data.targetDim_eq_finrank_goodForm_spaceW`（Determinant.Multiplicities.EqualMultiplicities） |
| `Data.besselAveragePoint`、`_spec`（FillingData） | `Data.steepNumbering`、`_spec`（Determinant.AuxiliaryForms.DeepLevelPoincarePeriod） |

`layout_check.py` の既存の案でも「Spanning → LowerBound：6」として出ている。

また、`enough_forms` の証明は UpperBound の `le_finrank_ramifiedSourceForm`（UpperBound/Size/ShortColumns）を直接使う（ShortAndEnough の中。Spanning の外）。

---

## 3. 定理 B の証明の骨組み

記号：Ḡ ＝ `chosenGL`（二つのレベルの素数 p₀、p₁ の上の選んだ素点 w での ∏ GL_r(F_w)）、Cl ＝ 類、Bes ＝ ベッセル関数の座標、D_X ＝ #Cl·#Bes（`sourceDim`）、M₂ ＝ D_X²/(deg·mass_r)（`mainSecondMoment`）、𝒟_id ＝ #R̄₀·D_X（`identitySecondMoment`。R̄₀ はベッセル部分群の簡約の像）、ν ＝ `unipotentCovolume`、b ＝ 大きさのパラメータ、k ＝ dim X₀、f ＝ 無限素点の数、n ＝ ϱ+1。

**振幅の和**（`amplitudeSum`、Unfolding/Setup）[主張]：類 c, c′ と s ∈ Ḡ（ブロック (c,s,c′)）について
  A(c,s,c′) ＝ Σ_{γ ∈ termsOver(c,s,c′)} ∫_{G_∞} β_c(y) β_{c′}(γ⁻¹y) W(y) ⊗ W(γ⁻¹y)^* dy。
ここで γ は有理点で h_c⁻¹γh_{c′} が整かつ簡約が s のもの（**項**）、β_c は類の切断関数、W は無限素点のベッセル関数（`.full`）かその切断（`.cut`）。
**第二モーメント**（`secondMoment`、RemainingTerms/Size）：secondMoment(A, Ω) ＝ Σ_{c,c′} Σ_{s∈Ω} ‖A(c,s,c′)‖²/ν²。

各段の「数」は二つ出す：**閉包**＝その宣言から依存をたどって届く Spanning＋Appendix の宣言の数、**専属**＝`enough_forms` からの支配木でその宣言（またはその段の根）の下にある数（そこを通らないと届かない宣言）。支配木は自前の計算［グラフ］。

### 段 0：定理 B（Spanning の外）

`Data.enough_forms`（Reduction/ShortAndEnough.lean:501）[本文]
  d_T > 0 かつ、t ⊂ Ḡ で #t·dim 𝒜_X^ram ≤ 5 d_T log(1+2b²)、(1−4/b²) d_T ≤ dim Σ_{s∈t} s𝔭(𝒜_X^ram)。
- (a) ＝ `finrank_targetForm_ne_zero`（段 3 の材料 1 から一行）。
- (b) ＝ `exists_le_finrank_iSup_range_normalizedPoincare`：段 1 の広がり ＋ 段 2b（`IsSpread.exists_few_le_finrank_iSup_range`、ε₀ ＝ 1/(8b²)）＋ 分岐した源への制限の損（`le_finrank_ramifiedSourceForm`、UpperBound）。`bestGoodTranslateSubset` で t を選び直す。
- 閉包：Spanning 3,220 ＋ Appendix 305、New 全体 4,989。

### 段 1：データについての広がり

`Data.isSpread_goodPoincare`（SecondMoment/SpanningTheorem.lean:347）[本文]
  族 (good_s ＝ #Ḡ·e₀ s 𝒫 : 𝒜_X → 𝒯)_{s∈Ḡ} は誤差 (3/2)ε₀ で広がる。
- 段 2a に、材料 1（段 3、誤差 5b⁻⁴ ≤ ε₀）と、材料 2 × 次元の上界（段 4・5：d_T·Σ_s‖P_sc* s P_sc‖² ≤ #Ḡ(1+9b⁻⁴)D_X²）を入れる。
- 専属 435（この下に段 3〜12 の大部分がぶら下がる。ただし共通の土台は支配木では根の直下に出る）。

### 段 2：線形代数（データによらない）— FewTranslates [主張]

- 2a `isSpread_of_second_moment`（:324）：有限群 Γ がユニタリに作用し、pr₀ が Γ と可換な直交射影、pr₀B が誤差 ε でほぼ等長、dim(im pr₀)·Σ_s‖B* s B‖² ≤ #Γ(1+ε)(dim S)² なら、(pr₀ s B)_s は誤差 (3/2)ε で広がる。
- 2b `IsSpread.exists_few_le_finrank_iSup_range`（:483）：広がる族から、#t·dim V ≤ (5/2)(1+log(1/(16ε)))dim W 個で (1−16ε)dim W を張る（貪欲法）。
- 知られた言葉：Welch の評価、タイトなフレーム、劣モジュラ被覆の貪欲法（注釈の文献）。
- 閉包 25、ファイル全体 33 個。

### 段 3：材料 1（e₀P はほぼ等長）

`Data.isNearIsometry_e₀_comp_scaledPoincare`（SpanningTheorem:265）[本文]
  ∀U ⊂ ℂ^{Cl×Bes}：‖e₀ P_sc pr_U‖²_HS ≥ dim U − 5b⁻⁴ D_X。
- 証明は 段 6（`hasAmplitudeBlocks_scaledPoincare`）と 段 12（`bad_types_rare`）を、一般の定理 `HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp`（Moments:1276）に入れるだけ [本文]。
- 一般の定理の中身（Moments の後半。[主張]・[注釈] だけ）：
  - `hilbertSchmidtNorm_sub_one_sq_le`：‖P*P − 1‖² ≤ b⁻¹² D_X。証明 [本文]：s ∈ R̄₀ では P_s − r_ψ(s) ＝ (P*P−1)r_ψ(s) なので、`Σ_{s: s_{p₁}∈R̄₀}‖P_s − r_ψ(s)‖² ≤ b⁻¹²𝒟_id`（`secondMoment_compl_besselS_le`、段 8）を #R̄₀ で割る。
  - 良い形式の残り（`re_sum_coeff_mul_trace_besselTranslate_le`、`sum_norm_reducedCharMean_sq_le`、`hilbertSchmidtNorm_asAlgebraHom_comp_sq_le`、`…one_sub_piTensorElem_comp_sq_le`）：中心的な冪等元 x で Re x(1) ≤ b⁻⁸/2 なら Re tr r_ψ(x) ≤ b⁻⁴D_X；誘導された指標の平均 Σ_s|ψ_U^♮(s)|² ≤ 2。有限素点の質量（Frames/FiniteShells）を使う。
- 知られた言葉［解釈］：「ポアンカレ級数のグラム行列はほぼ単位行列」＝ペーターソンの公式の対角項が主で、非対角が小さい。
- **主項（段 10）は使わない**［グラフ］：材料 1 の閉包（Spanning 2,777＋Appendix 305）に `linkSecondMoment_isOpenElement_le`・`sieve` は無い。使うのは段 6・8・9・11・12 と Frames の一部（ベッセル系の局所の上界の構成と、有限素点の質量）。
- 専属 41（`HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp` の下が 29）。

### 段 4：材料 2（第二モーメント）

`Data.sum_hilbertSchmidtNorm_scaledPoincare_sq_le`（SpanningTheorem:278）[本文]
  Σ_{s∈Ḡ} ‖P_sc* s P_sc‖²_HS ≤ (1+9b⁻⁴) M₂。
→ `HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le`（Moments:580）[本文]：s ↦ ‖P_s‖² ＝ secondMoment(A_full, {s}) は正型（`inner_hilbertSchmidtVector_translate`）で、‖P_1‖² ≤ 2D_X（‖P*P−1‖ ≤ ‖1‖/3 から）。
→ `Filling.sum_secondMoment_le`（MomentBounds:445）[本文]。段 7。
- 材料 2 だけが使う Spanning＋Appendix の宣言は 427 個（MainTerm 261、Frames 113、…）[グラフ]。
- 専属 424（`sum_secondMoment_le` 421、うち主項 384）。

### 段 5：目標の次元の上界

`Data.targetDim_le_card_mul_besselDegree_mul_mass`（SpanningTheorem:99）[本文]
  d_T ≤ #Ḡ · deg · mass_r。
- d_T ＝ dim e₀𝒜(W_m)^{J_M}（`targetDim_eq_finrank_goodForm_spaceW`、**Determinant**）≤ dim 𝒜(W_m)^{J_M} ＝ #Ḡ·mass_r·∏_v(形式的次数)（`finrank_principalForm_spaceW`：定値なので類の数 × 重さの次元。類の和 ＝ 質量、ワイルの次元公式。**Determinant.AuxiliaryForms.RegularParameters** を使う）。
- 閉包 Spanning 760（ベッセル系の次数 deg を通じて段 11 を含む）、専属 2。

### 段 6：ポアンカレ級数と展開（ペーターソンの公式）

`Data.hasAmplitudeBlocks_scaledPoincare`（SpanningTheorem:166）[本文]
  ⟨ρ(s) P_sc e_y, P_sc e_x⟩ ＝ A_full(x.1, s, y.1)_{(x.2,y.2)} / ν。
- 入力 `Filling.Fits.petersson_poincare`（Unfolding/PoincareSeries:733）[主張]：⟨k𝒫_{a′}, 𝒫_a⟩ ＝ vol(J)·A(c,s,c′)_{(i,i′)}。展開（unfolding）：ポアンカレ級数 Σ_γ（切断関数 × ベッセル関数）(γg) の内積を、項 γ の和にほどく。
- 入力 `Data.poincare_eq_poincareMap_comp`（SeriesPeriod:839）[主張・注釈]：ベッセル周期を表す元 `D.poincare` が、ベッセル関数のポアンカレ級数に等しい（R(F_∞) の上の積分表示 `BesselFormula`、[R]/J′ が U_c∖R(F_∞) の非交和）。
- 知られた言葉：ポアンカレ級数、展開、ペーターソンの公式（の幾何側）、相対跡公式（ベッセル周期の）。
- 専属 82（`poincare_eq_poincareMap_comp` 46）。支配木で「ポアンカレ級数と展開」とした段の専属は計 124（PoincareSeries 50、SeriesPeriod 43、BesselFormula 26 ほか）。

### 段 7：第二モーメントの分け方（MomentBounds）[本文]

`sum_secondMoment_le`：β(s) ＝ secondMoment(A_full, {s}) が正型で β(1) ≤ 2D_X なら Σ_s β(s) ≤ (1+9b⁻⁴)M₂。
1. p₀ の上の選んだ素点の集合 places と、各素点で固定する枠のベクトル vectors を、b^{6k·#places}·Σ_{s∈fixer} β(s) が最大になるように取る（存在から取る）。
2. places ＝ 全部のとき：`secondMoment_fixer_univ_le` ≤ b^{−6kf} M₂。スカラーの剰余類（ζR̄₀。数が少なく各 ≤ 2D_X）と、その外（段 8 の平方の展開 ＋ `linkSecondMoment_le_of_le_meetNorm`：s はすべての素点で「出会う」）。
3. そうでないとき、w ∉ places を一つ取る。
   - 開いていない元（`IsOpenElement` でない）の割合 ≤ b⁻⁴：`sum_not_isOpenElement_le` ← `sum_leadingMinor_eq_zero_le` ← `card_mul_sum_det_eq_zero_le`（PositiveType）。最大性から、ベクトルの固定群の質量は b^{-6k} 倍以下。
   - 開いた元：`secondMoment_fixer_isOpenElement_le` ≤ (1+4b⁻⁴) b^{−6k·#places} M₂。段 8 ＋ 段 10。
   - M ≤ (1+4x)C + xM から M ≤ (1+9x)C（`le_one_add_nine_mul_of_le_add`）。
- 知られた言葉［解釈］：大きな篩型の「対角＋非対角」、有限群の上の正型関数。
- MomentBounds 16 個、PositiveType 8 個。

### 段 8：平方の展開と R̄₀ の近く（RemainingTerms/SquareExpansion）

- `sqrt_secondMoment_compl_besselS_le`（:589）[本文]：Ω がスカラーの剰余類を避け、同じリンクの項の和 linkSecondMoment ≤ Cν² なら、
  √secondMoment(A_full(ベッセル部分群の外), Ω) ≤ √C + b⁻¹⁵ √𝒟_id。
  Ω の上ではベッセル部分群の外の項 ＝ 残りの項 Γ*（`remainingTerms`）。full と cut の差 ≤ b⁻⁴⁰𝒟_id（`secondMoment_sub_cut_le`）と、段 9 の `secondMoment_remainingTerms_le` を三角不等式で合わせる。
- `secondMoment_compl_besselS_le`（:674）[一部本文]：Ω_i ＝ {s：p_i の上で R̄₀ の元と一致} の上で Σ‖P_s − r_ψ(s)‖² ≤ b⁻¹² 𝒟_id。s は p_i の上の全素点で出会うので、`linkSecondMoment_le_of_le_meetNorm` の z ≥ (M/b)^f。
- 知られた言葉［解釈］：対角項 ＝ ベッセル部分群の項 r_ψ(s)（単位元の寄与）、非対角項の分離。
- 専属 48。

### 段 9：残りの項（RemainingTerms）

`secondMoment_remainingTerms_le`（Sum:686）[主張]
  linkSecondMoment(termDisc≠0, Ω) ≤ wν² なら secondMoment(A_cut(Γ*), Ω) ≤ w + 𝒟_id / b^{kf}。
`linkSecondMoment_le_of_le_meetNorm`（Sum:763）[主張]：Ω の s がすべて出会うノルム ≥ z なら linkSecondMoment ≤ (b^{2f}/z)^k M₂ ν²。
部品 [主張]：
- 9a **一つのブロックの大きさ**：`enorm_amplitudeSum_le_tsum_termSize`、`enorm_amplitudeSum_le_orbitBound`：|A_cut(T,c,s,c′)| ≤ ν Σ_{近い代表 γ} orbitBound(j, maxGauge)。termDisc のノルムが大きい項は開胞の評価（Bessel/OpenCellPairing ← OpenCellBound ← SobolevBound ← MeanValue ← GramSection）、小さい項はシューア・テスト（SchurOrbit ← OneRealPlace、SchurTest）。項の大きさ `termSize` ＝ τ²(D_j/(n_p G^k))^{1/2}。
- 9b **得**：`pairDiscriminant_sq_le`（Gain:876）：(disc L₁₂ · x)² ≤ (2/M)^{2c⁺f} · G_γ G_{γ′}（x は c⁺＝0 で最上の胞なら出会うノルム、そうでなければ 1）。リンクの格子（LinkVectors、OrthogonalLifts、LinkLattice）→ 切断（Cut）→ 指数。
- 9c **数**：`sum_pairDiscriminant_inv_le`（Count:201）：Σ_{c,c′} Σ_{余階数 l の近い対} disc(L₁₂)^{−k} ≤ τ^{l+2} n_p。枠の数え上げ（FrameCount、FrameParts、FramesOverLattice）、余階数ごとの格子の和（LatticesOfCorank ← SiegelLemma、Discriminants）。
- 9d **合わせる**：`sum_termSize_mul_le`、`sum_termSize_mul_not_inSameLinkClass_le`（≤ b^{−kf}𝒟_id）、`sum_termSize_mul_inSameLinkClass_le`（≤ (b^{2f}/z)^k M₂）。
- 知られた言葉：シューア・テスト、ジーゲルの補題（Bombieri–Vaaler）、格子の数え上げ、判別式。［解釈］相対跡公式の幾何側で、退化した胞と非対角の対を合同と数え上げで捨てる部分（Sum の注釈もそう言う）。
- 専属：`enorm_amplitudeSum_mul_le` 368（うち開胞の評価 181、シューアの軌道 133）、`sum_termSize_mul_le` 197（数 185）、`nonempty_linkSplitting` 74、`pairDiscriminant_sq_le` 30、`exists_lifts_linkDiscSq_le` 26。段として計 696（＋段 8 の 48）。

### 段 10：主項（MainTerm ＋ Frames ＋ Archimedean の一部）

`linkSecondMoment_isOpenElement_le`（EnergyEstimate:661）[本文]
  linkSecondMoment(termDisc≠0, {s ∈ fixer(Sg, D) 開いた元}) ≤ (1+b⁻⁴) b^{−6k·#Sg} M₂ ν²。
1. 10a **ビッグセルへの分解**：`exists_amplitudeSum_eq_sum_cosetAmplitude`（GlobalToLocal:387）[主張]：同じリンクの類の和 ＝ Σ_{p ∈ 𝒯^ϱ} cosetAmplitude(w_p σ)（u w_p σ u′⁻¹ の和。𝒯 は有限な成分の集合）。
2. 10b **クルースターマン和**：`IsFillingData.cosetAmplitude_eq_kloostermanSum_smul`（GlobalToLocal:882）[主張]：cosetAmplitude(w_pσ) ＝ Kl_T(x, s) · ∫ W(y)⊗W((w_pσ)⁻¹y)^* dy（T での クルースターマン和 × 無限素点の軌道積分）。KloostermanSum：有限素点の軌道積分 ＝ vol K(M) × クルースターマン和。
3. 10c **ジーゲルの一歩**：`IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le`（EnergyEstimate:506）← `sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity`（SiegelTopBound:908）← `siegel_sum_le_lintegral_sphere`（:800）[主張]：最後の成分 t の項の和を、上界としてのジーゲルの公式で球の上の積分に。結果は (1+b⁻⁶)·c_Siegel·Re Σ_{p,q} R_{pq}·lastEntryDensity/massRatio。
4. 10d **篩**：`Filling.sieve`（GlobalSieve:1149）[主張]：片側のポアソン和を成分ごとに（`densitySum_succ_le_mul_densitySum_add`、`densitySum_le`）、周波数の和（Frequencies）。
5. 10e **局所の系**：無限素点はベッセル系の `HasLocalBounds`（段 11 で作る。Archimedean ← Frames）、有限素点は `sieveSystem_vectorFixerOnPlaces`（FiniteSieveSystem）[主張]：J_j ＝ floorForm（j ≤ ϱ）／lastEntryDensity（j > ϱ）を massRatio で割ったものが SieveSystem で、|J₀| ≤ (1+b⁻⁶)/b^{6k·#Sg}（FixedLines：ベクトルを固定する群は質量積分が b^{6k} ずつ小さい）。Frames の有限素点の部分（StandardLevel、BesselVector、FiniteShells、TopCorrelation、TopFloor、FiberMeasures）。
6. 10f 定数：`sieve_constant_le`。
- 知られた言葉：クルースターマン和、軌道積分、ブリュア分解のビッグセル、ジーゲルの公式（質量公式）、ポアソン和、（スペクトルの）大きな篩、相対跡公式（注釈の文献：Jacquet、Y. Liu、Blomer–Buttcane、Deshouillers–Iwaniec）。
- 専属 384：`sieve` 100、ジーゲルの一歩 66、有限素点の篩の系 44、固定する群 29、…。主項だけが使う Frames は 113 個（材料 2 だけが使うもの）。

### 段 11：実素点のベッセル関数（Bessel ＋ Appendix ＋ Unfolding/FillingData ＋ Archimedean）

`Data.besselSystem`（FillingData:444）[主張・注釈]：実素点 v ごとに、停留点 x での正規化した平均とその切断から作るベッセル系（構造体 `BesselSystem`、Bessel/Basic:1092：連続な W と W♭、既約な型、シューアの評価、切断の台、局所の上界、`IsCutPair`）。
- 平均：W(y) ＝ ∫_R c_λ(x⁻¹ s y) π(s)⁻¹ v ds（c_λ は離散系列の係数。Average、LargeFunction）。
- 周期が大きい点：`IsSteep.stationaryBesselPoint_spec`（LargeFunction:478）[主張] ← `IsLaplaceDatum.laplace_method`（Appendix/Periods）：長さ ≤ b^{5n} の点で、周期の絶対値 ≥ β^{−20(r+k)²}×体積。
- 減衰と切断：`normalizedBesselAverage_spec`（CutTailBound:445）[主張]。シューアの評価：`hasSchurBound_of_convolve_eq`（SchurBound:315）[主張]。
- 局所の上界：`cutBesselLocalCorrelation_spec`（RealBandLimits:713）[主張]。
- 知られた言葉：ベッセル関数（ペーターソンの J-ベッセル核の代わり、と FillingData の注釈）、離散系列の行列係数、形式的次数、Flensted-Jensen の関数、ラプラスの方法、シューアの直交関係。
- 専属：`besselAveragePoint_spec` 265（Appendix がほぼ全部）、`stationaryBesselMatrices_spec` 53、`besselSystem` 168（局所の上界 137）、`instIsAdmissibleEFilling` 49。計 487＋49。

### 段 12：悪い型はまれ

`Data.bad_types_rare`（SpanningTheorem:252）[本文] ← `re_coeff_one_sub_sum_tupleIdem_le`（MainTerm/BadTypes）[主張]：
  e₀ ＝ e_{p₀}⊗e_{p₁}（中心的な冪等元）、Re (1 − e_{p_i})(1) ≤ b⁻⁸/2。
- 知られた言葉：GL_r(F_q) の型、Green の次数公式、プランシュレル測度、原始多項式の数（注釈の文献）。
- BadTypes の 6 個と、SpanningTheorem の `goodIdempotentAbove` ほか数個。

### 段の木（まとめ）

```
enough_forms (段0, Reduction)
├─ isSpread_goodPoincare (段1)
│   ├─ isSpread_of_second_moment (段2a, 線形代数)
│   ├─ 材料1 isNearIsometry_e₀_comp_scaledPoincare (段3)
│   │   ├─ hasAmplitudeBlocks_scaledPoincare (段6: ポアンカレ級数・展開)
│   │   │     └─ D.filling / besselSystem (段11: ベッセル関数, Appendix)
│   │   ├─ bad_types_rare (段12)
│   │   └─ ‖P*P−1‖ ≤ … ← secondMoment_compl_besselS_le (段8) ← 残りの項 (段9)
│   └─ 材料2 × 次元
│       ├─ targetDim_le_… (段5, Determinant を使う)
│       └─ sum_hilbertSchmidtNorm_sq_le → sum_secondMoment_le (段7)
│             ├─ 正型と開いていない元 (PositiveType)
│             ├─ 平方の展開 (段8) ← 残りの項 (段9)
│             └─ 主項 linkSecondMoment_isOpenElement_le (段10)
│                   ├─ ビッグセル・クルースターマン和 (GlobalToLocal)
│                   ├─ ジーゲルの一歩 (SiegelTopBound)
│                   ├─ 篩 (GlobalSieve)
│                   └─ 局所の系: 実素点 (Archimedean←Frames), 有限素点 (FiniteSieveSystem←FixedLines, Frames)
├─ IsSpread.exists_few_le_finrank_iSup_range (段2b)
└─ le_finrank_ramifiedSourceForm (UpperBound)
```

---

## 4. 定理 B に固有でない、一般のもの

### 4.1 数え方 [グラフ]

- **L0**：主張（型）が New の宣言を一つも含まない宣言。627 個（定理 341、定義 266、帰納型 20）。Lib にそのまま置ける候補。
- **L1**：依存の閉包（主張と証明・値の全部）が、Spanning/Appendix の外の New に触れない宣言。3,156 個。
- **L2**：L1 のうち、さらに構造体 `New.Filling`・`New.Data`・`New.Parameters` を閉包に含まない宣言。2,005 個。大域のデータによらない局所の理論や一般論。

| フォルダ | 全部 | L1 | L2 |
|---|---:|---:|---:|
| Frames | 639 | 639 | 639 |
| Archimedean | 145 | 145 | 145 |
| Bessel | 413 | 410 | 410 |
| Appendix | 320 | 282 | 282 |
| SecondMoment | 121 | 73 | 44 |
| MainTerm | 318 | 293 | 84 |
| RemainingTerms | 669 | 598 | 252 |
| Unfolding | 964 | 716 | 149 |
| 計 | 3,589 | 3,156 | 2,005 |

注：L2 は「数学的に一般」を意味しない。Frames は大域のデータによらないが、階・頭・ゲージなど、この証明のために作った局所の理論である。逆に `Discriminants`・`SiegelLemma` は名前空間が `New.Filling` だが L2 に入る（名前空間と中身が合っていない）。

### 4.2 置き場所の候補（ファイルの単位）［解釈。数は 4.1 のデータ］

**Lib に置けそうな標準の数学**（注釈が既知とするもの、または中身が一般のもの）：

| ファイル | 数 | 理由 |
|---|---:|---|
| SecondMoment/FewTranslates | 33 | 有限次元の線形代数（Welch、貪欲法）。全部 L2 |
| SecondMoment/PositiveType | 8 | 有限群の正型関数と行列式の零点の数え上げ。全部 L0 |
| MainTerm/Frequencies | 22 | 数体の元の和の評価（デデキントのゼータ） |
| MainTerm/BadTypes | 6 | GL_r(F_q) の型の割合（Green）。ただし `goodTuples` などが Foundation にあり、それごと動かす必要 |
| RemainingTerms/Discriminants | 60 | 格子の判別式、部分格子のゼータ（Hey の公式の帰結） |
| RemainingTerms/SiegelLemma | 44 | 数体上のジーゲルの補題（Bombieri–Vaaler）。ただし CM 体・5040 乗根の設定で述べてある |
| Unfolding/AdelicMatrices | 4 | 有限アデール上の行列 |
| MainTerm/KloostermanSum | 13 | 有限素点の軌道積分 ＝ クルースターマン和 |
| Bessel/{Average, SchurBound, Orthonormality, CutTailBound} | 66 | 離散系列の係数の平均、シューアの直交関係（Harish-Chandra）、減衰（Miličić） |
| Appendix/DiscreteSeries/*（9 ファイル） | 320 | 離散系列の係数の周期の下界（ラプラスの方法）。LowerBound も使う |
| MainTerm/SieveSystem | 25 | 篩の系の公理（抽象）。輪の原因でもある |

**基礎概念（AutomorphicForm など）に置けそうなもの**：

| ファイル・宣言 | 理由 |
|---|---|
| Unfolding/{PoincareSeries, BesselFormula, SeriesPeriod} | ポアンカレ級数・展開・ペーターソン内積（注釈は既知とする）。`D.poincare` は定理 A も使う |
| SpanningTheorem の `finrank_principalForm_spaceW` | 定値の空間の保型形式の次元（類の数 × 重さの次元） |
| Unfolding/BesselLevelStructure の一般部分（24 個：`besselU_dense`、`frameEichler`、`finHeadWeight` ほか） | べき単群の強近似、アイヒラー写像 |
| Bessel/Basic の `BesselSystem`・`IsCutPair`・`besselLength` | ベッセル関数の一般の言葉（G₁ は Shape をパラメータとする一般の群） |

**散らばった一般の補題**（L2 のうち、ファイルの主題と関係の薄いもの。例）：
SquareExpansion の `sqrt_add_le_sqrt_add_sqrt`・`sum_subgroup_filter`・`le_apply_one_of_inner_eq`・`mulVec_apply_eq_of_eq_zero_of_lt`（8 個）、ReducedPoints の `tsum_le_of_encard_range_le`・`tsum_le_relIndex_pow_mul`（色分けによる和）、TopCorrelation の「局所定数関数の、台がコンパクトな階段関数への延長」、CutoffIntegral の `rowCoords` まわり（13 個）、Link の行列の補題（`rank_conjTranspose_eq`、`colSpan_fromCols` ほか 23 個）。

**定理 B に固有**：Unfolding の Setup・Terms・Link・TermStructure・Climbing・BorderedDeterminant・Box・Packing・ReducedPoints・CutoffIntegral・AmplitudeSums、RemainingTerms の大部分（Data、Size、Gain、Cut、Count、Frames…）、MainTerm の大部分、Frames・Archimedean（局所の理論だが、この証明専用）、SecondMoment の Moments・MomentBounds・SpanningTheorem。

### 4.3 外の一般の補題で、場所の合っていないもの（参考）

Spanning が使う、外の New の一般の補題：`Foundation.Fields.IntegralVectorCounts.encard_le_of_isIntegral_norm_le`（名前空間 `New.Filling`）、`UpperBound.Seesaw.IntegralMatrixScaling` の 2 補題（`New.Filling.isIntMatrix_scaleAt_*`）、`Derivatives.Vacuum.AdelicRepresentatives.withNumberedIntegralBasis`・`finAdeleVectorRepresentative`。

---

## 5. 何が量を取っているか

### 5.1 ファイルの上位 [グラフ・wc]

宣言数：Unfolding/Setup 152、Bessel/Basic 114、Unfolding/BesselLevelStructure 83、Archimedean/RealPlaceGauge 78、Unfolding/Link 78、RemainingTerms/OneRealPlace 77、Unfolding/Climbing 76、Unfolding/TermStructure 72、Frames/Levels 72、Frames/Lengths 68、Unfolding/PoincareSeries 68、MainTerm/GlobalSieve 65。

行数：Archimedean/RealPlaceGauge 1,372、SecondMoment/Moments 1,299、Unfolding/Climbing 1,277、MainTerm/GlobalSieve 1,210、Frames/StandardLevel 1,159、Bessel/Basic 1,131、RemainingTerms/OneRealPlace 1,096、Unfolding/BesselLevelStructure 1,093、RemainingTerms/SchurOrbit 1,064、Unfolding/PoincareSeries 1,047、MainTerm/SiegelTopBound 1,031、Frames/Gains 1,011、Unfolding/Link 1,001。

フォルダの行数：Unfolding 14,407、RemainingTerms 14,116、Frames 12,668、MainTerm 7,117、Bessel 6,324、Appendix 5,271、SecondMoment 2,966、Archimedean 2,930。

### 5.2 段の上位（支配木の専属）[グラフ]

`enough_forms` から届く Spanning のまとまりの宣言は 3,525 個（届かない 64 個は自動生成の `ctorIdx`・`elim` など、と少数の使われていない補題：`Data.card_mul_prod_frameMass_le`、`besselU_dense`、`exists_eichler_classUnipotent`、`IsSteep.stationaryPeriodPoint` まわり（LowerBound が使う）など）。

| 段 | 専属 |
|---|---:|
| 残りの項（段 9） | 696 |
| 主項（段 10） | 384 |
| ベッセル関数：周期の下界（段 11、Appendix を含む） | 318 |
| ベッセル関数：局所の上界（段 11） | 169 |
| ポアンカレ級数と展開（段 6） | 82 |
| Frames の殻の和（実素点・有限素点の両方が使う） | 74 |
| 充填データの標準仮定（段 11） | 49 |
| 平方の展開（段 8） | 48 |
| 材料 1 の残り（段 3） | 41 |
| 切断関数の積分 ＝ ν | 38 |
| どの段にも専属でない（共通の土台） | 1,626 |

共通の土台 1,626 個の内訳（ファイル）：Unfolding/Setup 141、Bessel/Basic 97、Unfolding/BesselLevelStructure 77、Unfolding/Link 74、Frames/Levels 67、Frames/Lengths 65、Frames/Correlations 57、Unfolding/TermStructure 54、Frames/StandardLevel 53、Unfolding/Climbing 52、Unfolding/Terms 50、…。つまり**量の半分近くは、項の言葉（設定・リンク・胞）と局所の素点のデータの言葉**で、特定の段の評価ではない。

材料ごとの閉包（Spanning＋Appendix）：材料 1 は 3,082、材料 2 は 3,458、共通 3,031。材料 2 だけ 427（主項）、材料 1 だけ 51。

### 5.3 案のまとまりごと（6 節の案）

| まとまり | 宣言 | 行 |
|---|---:|---:|
| Abstract | 66 | 1,104 |
| BesselFunctions（Appendix を含む） | 555 | 8,533 |
| LocalDensities（Frames＋Archimedean） | 786 | 15,598 |
| Terms | 742 | 10,363 |
| PoincareSeries | 220 | 4,044 |
| RemainingTerms（開胞を含む） | 847 | 17,178 |
| MainTerm | 287 | 6,505 |
| SecondMoment | 86 | 2,492 |

---

## 6. Spanning の下のフォルダの切り方の案

### 6.1 方針［解釈］

- 数学の段（第 3 節）に名前を合わせる。依存の向き（下から上）に並べ、フォルダの間に輪を作らない。
- 一般のもの（第 4 節）は、まず `Abstract` と `BesselFunctions` の下の層に集め、Lib や基礎概念への移動は別の段で決める。

### 6.2 案（下から上へ）

| 案のフォルダ | 中身（今のファイル） | 数学の段 |
|---|---|---|
| `Spanning/Abstract` | SecondMoment/{FewTranslates, PositiveType}、MainTerm/SieveSystem | 線形代数、有限群の正型関数、篩の系の公理 |
| `Spanning/BesselFunctions` | Bessel/{Basic, Average, LargeFunction, CutTailBound, SchurBound, Orthonormality, FrameDiscriminant}、Appendix/DiscreteSeries/*（下位フォルダ `Periods`） | 段 11（実素点のベッセル関数と、周期の下界） |
| `Spanning/LocalDensities` | 下位に `Places`（Frames の一般の 11 ファイル）、`FinitePlaces`（StandardLevel, BesselVector, FiniteDepth, FiniteShells, TopCorrelation, TopFloor, FiberMeasures）、`RealPlace`（Archimedean の 3 ファイル）。BesselLevelStructure の `finHeadWeight`・`isUnimodular_latticeMiddleGram` をここへ | 局所の密度（主項と、ベッセル系の局所の上界の材料） |
| `Spanning/Terms` | 下位に `Setting`（Setup, AdelicMatrices, BesselLevelStructure, Box）、`Cells`（Terms, Link, BorderedDeterminant）、`Cutoffs`（ReducedPoints, Packing, CutoffIntegral, AmplitudeSums）、`Contributing`（Climbing, TermStructure, ReducedGroups） | 項の言葉：ブロック、振幅、胞、リンク、寄与する項（相対跡公式の幾何側の分類） |
| `Spanning/PoincareSeries` | Unfolding/{PoincareSeries, BesselFormula, SeriesPeriod, FillingData, FillingAdmissible, FrameMass} | 段 6（ポアンカレ級数と展開）と、データ D への特殊化 |
| `Spanning/RemainingTerms` | 下位に `Lattices`（Discriminants, SiegelLemma）、`Data`（Data, OrbitSize）、`OpenCell`（Bessel/{GramSection, MeanValue, SobolevBound, OpenCellBound, OpenCellPairing}）、`Links`（LinkVectors, OrthogonalLifts, LinkLattice, Cut, Gain）、`Count`（FrameCount, FrameParts, FramesOverLattice, LatticesOfCorank, ColumnLattice, Count）、`Schur`（Box, SchurTest, OneRealPlace, SchurOrbit, Size）、上に Sum, SquareExpansion | 段 8・9（平方の展開、得・数・大きさ） |
| `Spanning/MainTerm` | GlobalToLocal, KloostermanSum, FillingLevel, FixedLines, SiegelTopBound, GlobalSieve, Frequencies, FiniteSieveSystem, EnergyEstimate | 段 10 |
| `Spanning/SecondMoment` | Moments, MomentBounds, SpanningTheorem, MainTerm/BadTypes（`GoodTypes` に改名の候補） | 段 1・3・4・5・7・12 の組み立て |

- `Multiplicities/`（再輸出、誰も import しない）は消す候補。`RemainingTerms/Denominators`（再輸出、Sum だけが import）も、Sum が TermStructure を直接 import すれば要らない。
- 段の名前は数学の段に合わせた：今の `Unfolding`（展開）は、実際にはポアンカレ級数の展開そのもの（6 ファイル）より、項の言葉（14 ファイル）が多い。`Frames`（枠）は、局所の密度の理論。`Bessel` の半分は残りの項の開胞の評価。

### 6.3 確かめたこと [グラフ]

`layout-plan.json` の Spanning の行を上の 17 の下位まとまり（Abstract、BesselFunctions、LocalDensities、Terms の 4、PoincareSeries、RemainingTerms の 7、MainTerm、SecondMoment）に置き換え、宣言 2 個（`New.finHeadWeight`、`New.isUnimodular_latticeMiddleGram`）を LocalDensities に移す上書きを付けて `layout_check.py --split --decls` を回した（案の JSON と上書きの TSV は scratchpad に置いた。リポジトリには書いていない）。

- **Spanning の中の逆向きの辺：0**。
- 上書きを付けないと、LocalDensities → Terms（BesselLevelStructure）の 8 本が残る。
- Spanning → LowerBound の 6 本（2.3 節）は、案によらず残る。`targetDim_eq_finrank_goodForm_spaceW`、`regularParameter*`、`steepNumbering` を LowerBound より下に置くか、Spanning を LowerBound の上に置くかの判断が要る。
- 粗い 8 まとまり（RemainingTerms などを分けない）でも逆向きは 0。
- 試して駄目だった切り方：`Unfolding` を Setting／Cutoff／Classes の順にすると、ReducedGroups → Climbing、Packing・ReducedPoints → Terms の逆向きが出る。RemainingTerms で LatticesOfCorank を Lattices に入れると、Data・FrameParts への逆向きが出る（それで上の並びにした）。

### 6.4 今の切り方との比較

| 今 | 案 | 変わること |
|---|---|---|
| SecondMoment（FewTranslates・PositiveType を含む） | Abstract ＋ SecondMoment | 線形代数を下へ。SecondMoment は組み立てだけに |
| Bessel（12） | BesselFunctions（7）＋ RemainingTerms/OpenCell（5） | 開胞の評価を使う所へ |
| Appendix（New 直下） | BesselFunctions/Periods（または Lib・基礎概念） | 使う所の近くへ。LowerBound も使うので、さらに下に置く選択もある |
| Frames ＋ Archimedean | LocalDensities（Places／FinitePlaces／RealPlace） | 一つの理論として。輪が消える |
| Unfolding（20） | Terms（14）＋ PoincareSeries（6） | 寄せ集めを、項の言葉とポアンカレ級数に分ける |
| MainTerm（SieveSystem・BadTypes を含む） | MainTerm（9） | 公理は下へ、型の割合は組み立てへ |
| RemainingTerms（23、SquareExpansion を含む） | RemainingTerms（下位 7） | 得・数・大きさの段が見える |

---

## 7. 文書（`mainproof.tex`）との食い違い

対象：章 `\label{ch:thmB}`（6110–6372 行）と小節 `\label{sec:besselrole}`（3004–3083 行）。読むだけ。

1. **材料 1 の中身**（6245 行「この定理の証明が、定理 B の理論の大部分である（ベッセル関数の存在、ポアンカレ級数の内積の展開、主な項と残りの項の評価）」、6366 行の注意）：材料 1（`isNearIsometry_e₀_comp_scaledPoincare`）の閉包に、主項の `linkSecondMoment_isOpenElement_le`・`sieve`・ジーゲルの一歩は**入らない**［グラフ］。材料 1 が使うのは、ベッセル関数の構成、展開、平方の展開と残りの項（`‖P*P−1‖ ≤ b⁻¹²D_X` のため）、悪い型、有限素点の質量。主項を使うのは材料 2 だけ（材料 2 だけが使う 427 個のうち MainTerm 261、Frames 113）。
   - Lean を直す候補：無し（文書の直し）。ただし、材料 1 が残りの項を使う経路（`hilbertSchmidtNorm_sub_one_sq_le` ← `secondMoment_compl_besselS_le`）は、MomentBounds と共有なので、SecondMoment の組み立てを「R̄₀ の近く」と「群全体」に分けて見せると読みやすい［解釈］。
2. **Frames の役割**（6357 行「残りの項（RemainingTerms、Frames）… 局所の評価は、二次曲面の上のプランシュレル、ハール測度、殻ごとの積分」）：RemainingTerms は Frames の宣言を一つも使わない［グラフ］。Frames は主項（有限素点の篩の系、ジーゲルの一歩の密度）と、実素点の局所の上界（Archimedean。ベッセル系の構造体のフィールドとして材料 1 にも入る）の道具。残りの項の局所の評価は、シューア・テスト（OneRealPlace、SchurOrbit）と開胞の評価（Bessel の後半 5 ファイル）。
3. **展開の説明**（6355 行「各項の振幅は局所の量の積：実素点ではベッセル関数…の積分、有限素点では軌道積分（クルースターマン和）」）：Lean の振幅 `amplitude` は無限素点の積分だけで、有限素点は「h_c⁻¹γh_{c′} が整で簡約が s」という項の条件に入っている［主張］。クルースターマン和が出るのは、主項でビッグセルの項を 𝖴×𝖴 の両側剰余類ごとにまとめたとき（`cosetAmplitude_eq_kloostermanSum_smul`）だけ。
4. **主項の説明**（6356 行）：「開胞（big cell）の項」は、Lean では「s が開いた元（p₀ の上のどこかの素点で、枠のグラム行列の主小行列式がどれも消えない）で、termDisc ≠ 0 の項の、同じリンクごとの和」（`linkSecondMoment_isOpenElement_le` の主張）。その上で、ビッグセルへの分解（`exists_amplitudeSum_eq_sum_cosetAmplitude`）を使う。大筋は合っている。
5. **数**（6182 行「(a) の証明が使う New の宣言は 3,441 個…Spanning の 2,624 個、Appendix の 311 個」）：今の時点では (a)（`finrank_targetForm_ne_zero`）は New 3,617、Spanning 2,779、Appendix 305［グラフ］。文書は印 `snap-20261129-8` の数なので、時点の違い。
6. **行番号**：`\leanhead` の行が今のソースとずれている（例：FewTranslates の `IsSpread` 42→45、`isSpread_of_second_moment` 318→324、`exists_few…` 479→483、SpanningTheorem の `targetDim_le…` 96→99、`isSpread_goodPoincare` 340→347、Setup の `mainSecondMoment` 498→500、SeriesPeriod の `poincare_eq_poincareMap_comp` 836→839）。`fill_leanhead.py --refresh` で直る種類。
7. sec:besselrole：食い違いは見つけていない。「ポアンカレ写像の定義は Spanning（SeriesPeriod）」「`poincareAt` は UpperBound」は今のソースと合う。

---

## 8. 確かめていない所

- 段 2 の二つの抽象的な定理、段 6 の展開（`petersson_poincare`）、段 9 の全部、段 10 の部品（10a〜10e）、段 11 の全部、段 12 の評価、Moments の後半（良い形式の残り）：**主張と docstring だけ読み、証明は読んでいない**。
- 本文を読んだのは：`enough_forms`・`exists_le_finrank_iSup_range_normalizedPoincare`（ShortAndEnough）、SpanningTheorem の全部、Moments の `hilbertSchmidtNorm_sub_one_sq_le`・`hilbertSchmidtNorm_adjoint_comp_sq_le`・`sum_hilbertSchmidtNorm_sq_le`、MomentBounds の `secondMoment_fixer_univ_le`・`secondMoment_fixer_isOpenElement_le`・`sum_not_isOpenElement_le`・`sum_secondMoment_le`、SquareExpansion の `sqrt_secondMoment_compl_besselS_le`（と `secondMoment_compl_besselS_le` の前半）、EnergyEstimate の `linkSecondMoment_isOpenElement_le`。
- 各ファイルの「何をするか」は冒頭の注釈による。注釈と中身が合っているかは見ていない。
- 「知られた言葉」への対応づけ（ペーターソンの公式、相対跡公式、大きな篩など）は、注釈の文献と主張からの解釈。
- 「一般のもの」の L0／L1／L2 は依存からの機械的な分類で、数学的に一般かどうかの判断ではない。4.2 節の表は解釈。
- 支配木は、`enough_forms` を根に、全部の辺（主張・証明・定義の値）で取った。辺の見方（存在を除く、など）を変えると数は変わる。
- 6 節の案は `layout_check.py` で依存の向きだけを確かめた。ビルド（import の組み直し）は試していない。宣言 2 個の移動が import の輪を作らないかは、ファイル単位では見ていない（宣言の辺では輪は無い）。

### 道具化の候補（書き込みの範囲外なので、作っていない）

- 「根からの支配木を取り、指定した宣言の下の専属の数を数える」処理と、「閉包が外の New・特定の構造体に触れない宣言（L1・L2）を数える」処理は、今後も使えそう。`depgraph.py` に `dominators(root)`・`free_of(roots_or_prefixes)` として足し、`dg.py` のサブコマンドにする候補。
