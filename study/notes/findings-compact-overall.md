# 短い版（grh-compact）との比べ：議論を簡略化できる所の候補

調べたのは Claude です（2026-12-03）。読むだけの調査で、Lean では何も試していません。深く読む所は、四つの下調べのエージェント（Opus）に分けて読ませ、その報告をまとめました。作業用のファイルは `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/compact/` にあります（`heads-snap.csv`、`steps-snap.md`／`.tsv`、`lines.py`、下調べのスクリプト）。

## 1. 結論

- **compact は、どの段でも別の議論を使っていません。** 段の分け方、主な補題の列、定数、引く文献が、grh／snapshot と一段ずつ対応します。
  - 例：残りの項 $\le b^{-12}\mathcal D_{\rm id}$、ラプラス法の $\beta^{20(n+m)^2}$、仮定 $10^{30}((n+m)^2\log\beta)^3\le h$、`katz_divisibility_limit`、`exists_anticyclotomic_twist`、`ribet_columns`。
- **宣言の数の差（段ごとに 3〜30 倍）は、ほとんどが (i) 書き方です。**
  - compact は途中の主張に名前を付けません。`let` と長い証明一本に畳み、`grind`・`simp`・`bound` で詰めています。
  - 1 宣言あたりの行は、New で compact 9.0 行、grh 15.8 行です。Lib では compact 6.0 行、grh 14.0 行です。
  - 詰めた証明は、読むのがむしろ難しくなっています。
- **compact の主張は、多くの段で丸めて大域にまとめた形です（(iii)）。** いまの版の方針（丸めない、素数ごと、D を外す、量で書く）から見ると、snapshot の方が先に進んでいます。
- **簡略化の候補（見込みの大きい順）。どれも小さく、局所的です。**
  1. **偽の持ち上げの塔の底（(iv)）。** compact は Lib の補題二つで済ませています。`IsSchwartzBruhat.mem_of_cosets` と `IsValuationPair.exists_isPrimitiveMatrix_mul` で、どちらも snapshot の Lib にすでにあります。いまの版は 148 宣言、compact は 26 宣言です。数十〜100 宣言減る見込みです（推測）。方針とも両立します。
  2. **ラプラス法と停留点の周期（(ii) の可能性。未確認）。** compact は抽象の述語 `IsTwoFactor` とラグランジュの重みを使い、27 宣言です。いまの版は一般の「位置」と `positionGroup` を立てていて、約 250 宣言です。主張と定数は同じです。一般の位置が要るかどうかは確かめていません。
  3. **スカラーを「平方いくつ分の費用」で記録すること（(ii) の小）。** compact の `CostsSquares` は 7 宣言です。いまの版の `HasAbsUpToNormPower`・`turnRatio`・`quotientRatio` の周り（約 60 宣言）の一部を置き換えられます。30〜50 宣言の見込みです（推測）。ただし、局所の形で丸めずに書き直すことが条件です。
  4. **単因子の定理の細部。** 三つあります。
     - 不変な形式 $\kappa$ を、自由加群の上のトレースで作り、「共役の span に入る」と厳密に述べる：20〜50 宣言。
     - ガウスのフィルターを、型クラス一つと代入の補題一つにする：約 10 宣言。
     - 出口を丸めない仮定の列（compact の `HeckeSizes`）にする：10〜20 宣言。これは方針にも合います。
  5. **比較作用素を tight frame で作らず、写像 $gl$ のまま運ぶ（(ii) の小、推測）。** 量は測っていません。
  6. **正規形を支える Lib の CM の整数性の道（(iv)、未確認）。** compact は約 725 行、grh は 3,983 行です。Lib と New を合わせて整理するときの、別の調べの対象です。
- **候補が無い段。** 定理 B とポアンカレ写像、ベッセル系、交換恒等式、合成持ち上げの割り切れ方、jet の鋭さ、良いひねりの族、ガロア表現の存在です。どれも同じ議論で、差は書き方です。シーソー恒等式は深く読んでいません。
- **逆向き（いまの版の方が自然な所）。**
  - 定理 B は一般の線形代数の定理です。compact の抽象定理は、充填データの振幅の和に縛られています。
  - 目標の空間の次元が正なことを、解析を使わずに示しています（良い冪等元が削る次元の評価）。compact と grh は、filling 定理やほぼ等長な写像を使います。
  - 定理 C と良いひねりの族を、素数ごとに丸めずに書いています。
  - `ribet_columns` から D を外しています。閉包は compact 545 宣言、snapshot 315 宣言です。
- **前の調べの訂正。** Lib の Cohomology・PadicComparison が「別の形式化」に見えたのは、名前空間による見かけでした。grh は名前の頭に `New.Variety.` が付きます。これを外すと、compact の名前のうち 705/970（Cohomology）と 385/451（PadicComparison）が grh にもあります。

## 2. 段ごとの対応表

数え方：
- 「固有」は `study/tools/step_owners.py`（見方は「定義の中の定理を除く」）で数えました。頂点から依存をたどり、ほかの頂点に着いたら止めます。そうして届く New の宣言のうち、一つの頂点からしか届かないものです。
- 行は、宣言の行の範囲（`line`〜`end_line`）の和です。docstring は含まない見込みです。
- compact と grh の数は既存の `study/data/parts/steps-*-def.tsv` からです。snapshot は今回、頂点の表を作って走らせました（`heads-snap.csv`）。
- 「閉包」と書いた数は、出口から New の閉包を取ったものです（下調べのエージェントによる）。
- 比は grh／compact です。主張の欄の「同」は、数学の内容が同じという意味です。

| 段 | compact の出口 | grh の出口 | snapshot の出口 | 主張 | 固有の宣言／行：compact｜grh｜snapshot | 比 |
|---|---|---|---|---|---|---:|
| 主不等式 | `star_inequality` | `New.star_inequality` | `New.star_inequality` | 同：$m\cdot\mathrm{rem}\le(\log b)^2\mathcal B$。compact は A と B を一つの定理 `exists_family_covolumeSq_le` で受ける | — | — |
| 定理 A(a) | `Data.short_forms`（A(b) と一緒） | `span_short_integralRamified_eq_top` | `span_setOf_normSqAt_projectedPoincare_le_eq_top` | 同。compact は gain から err を大域で割った、丸めた形：$\|\Theta_1B_s\varphi\|^2\le e^{h_{\rm main}-m\,\mathrm{rem}+\mathcal B\log b}$。snapshot は誤差の量 `compositeLiftLogError` を明示する | 7/77｜8/138｜21/338 | 1.1 |
| 定理 A(b) | 同上（指数 $\le\#t\dim\mathcal B$） | `indexLe_normalizedPoincare` | `targetIndexNorm_projectedPoincare_le` | 同。snapshot は量 `targetIndexNorm`・`colengthNorm` で、素数ごと | （上に含む）｜16/240｜23/296 | — |
| シーソー恒等式 | `Data.seesaw` | `seesaw_identity` | `seesaw_identity` | 同（$\iota(\mathcal P(c\varphi))=B^\Psi\varphi$）。深く読んでいない | 109/1,226｜410/6,882｜475/7,382 | 3.8 |
| 合成持ち上げの大きさ | `weylNormSq_Bmu_le` | `weylNormSq_compositeLift_le` | 同名 | 同。compact は budget に丸め、snapshot は誤差の項を明示する | 3/23｜33/589｜31/500 | 11 |
| 合成持ち上げの割り切れ方 | `exists_indexDvd_Bmu_divisible` | `exists_err_gaugeLe_compositeLift` | `localSourceModule_spec` | 素数ごとには同。定数が違う：compact は err＝3 loss／$4mfb$、snapshot は 2 loss／$2mfb$。grh は $\sum_p$ まで一つの定理にまとめる | 123/1,083｜355/5,689｜402/6,145（閉包 455｜1,551｜1,457） | 2.9 |
| 単因子の定理 | `TwistingData.hasType_twisted_hecke` | `FrobeniusCycle.elementary_divisors` | 同名 | 同。compact の出口は丸めない（型 $(z+\kappa m+y)\#X\#I$、大きさは仮定に並べる）。grh／snapshot は $(3c_{\rm div}+\theta m)\#X\#I$ に丸める | 78/962｜444/6,542｜490/6,817（閉包 102｜487｜498） | 5.7 |
| jet ① 大きさ | `norm_jet_le_of_isAdmissibleComb` | `sqrt_weylNormSq_schurJet_le_of_isVacuumCombination` | 同名 | 同 | 0｜2/63｜2/64 | — |
| jet ② L 値の大きさ | `Pair.log_norm_map_norm_sq_trivialLift` | `exists_…_eq_add_sum_jetSize` | `log_norm_map_norm_sq_normalizedPairLift_sub_eq` | 同（等式） | 1/40｜10/413｜16/509 | 10 |
| jet ③ 正規形 | `thetaProducts_normal_form` | `exists_hasNormalForm` | `hasNormalForm_atRoot` | 違う。compact は弱く、使う所に合わせた形（次数 $\le B$ で零錐の上で整。不分岐で $r=1$ のときだけ $\exp(\kappa\Psi)V$）。grh／snapshot はすべての次数で $F(\varpi z)=W\exp(c_\varpi\sum\lambda\Gamma^{p^j})$ | 3/48｜76/1,282｜87/1,314（閉包 11｜126｜109） | 25 |
| jet ④ 鋭さ | `depth_indicator_jet` | `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff` | `sharpnessVacuumScale_spec` | 同。snapshot は $t$ を定義にしている | 5/152｜209/2,861｜256/3,217（閉包 54｜494｜451） | 42 |
| 定理 B（ポアンカレ写像） | `enough_forms` ← `ramifiedColumns_fill_rows` ← `Filling.Fits.exists_translate_finrank_comap_le` | `enough_forms` | `exists_few_translates_finrank_map_ge`（一般の線形代数）＋ `isNearIsometry_e₀_comp_scaledPoincare`・`targetDim_mul_sum_hilbertSchmidtNorm_sq_le` | 同：$\#t\dim\mathrm{Col}\le5D\log(1+b^2)$、$(1-4/b^2)D\le\dim\sum_s\mathrm{im}$。grh は $\log(1+2b^2)$。snapshot は D を持たない丸めない形：$\#t\dim S\le\tfrac52(1+\log(16\varepsilon)^{-1})\dim T_0$ | B＋ベッセル：366/4,755｜2,092/36,372｜2,681/43,279 | 5.7 |
| ほぼ等長・二次モーメント | 名前を付けない（`finrank_sub_le_re_inner_dyadSum` に直接入れる） | `isNearIsometry_…`、二次モーメント | `HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp`、`sum_hilbertSchmidtNorm_sq_le` | 同じ評価。組み立て方だけが違う | （B に含む） | — |
| ベッセル系・実素点 | `exists_besselSystem`、`IsTwoFactor.laplace_method` | `exists_besselSystem`、`IsStationary.period_lower_bound_of_surjective` | `Data.besselSystem`（定義）、`IsLaplaceDatum.laplace_method`、`IsSteep.stationaryPeriodPoint_spec` | 同じ主張と定数 | ラプラス法の閉包 27/371｜226/3,298｜248/3,496 | 8.4 |
| 目標の空間の次元 $>0$ | `finrank_rows_ne_zero`（filling 定理の背理法） | `finrank_targetForms_ne_zero`（ほぼ等長） | `targetDim_pos`／`finrank_targetForm_ne_zero`（良い冪等元が削る次元 $\le b^{-8}/2$） | 結論は同。snapshot の道は解析を使わない | B に含む｜同｜固有 1 | — |
| 定理 C | `integral_forms_long` | `integral_forms_long` | `integral_forms_long_of_targetIndexNorm_le` | compact と grh は同じ丸めた形：$d(h_{\rm main}-3fa\log^4b)\le V+2\delta$。snapshot は丸めず素数ごと：$d(\mathrm{main}-(m\,\mathrm{liftErr}+\mathrm{chainScalar}))\le c+2\delta+(d-n)(\cdots)$ | 5/81｜12/98｜551/9,142（snapshot は持ち上げ一本の費用を含んで数えた） | — |
| 積公式と高さ | `one_determinant`（共有の部分） | `TwistedLattice.covolume_add_index_nonneg` | `TwistedLattice.norm_padic_mul_det_gram_one_le_of_volume_mul_eq`、`nonneg_of_norm_le_of_sum_mul_log_le` | 同。compact は `HeightLe`（局所と大域が一つ）、snapshot は素数ごと | 共有｜19/243｜13/211 | — |
| 良いひねりの族 | `exists_isFitFamily`（`IsFitFamily`） | `exists_isRegularFamily` | 同名（`HasPrimewiseTwistBounds`） | 中身は同。compact は丸めた大域の形（比の高さ $x^{999}$、$\sum\gamma_\ell\le B_0$）で、セルマー群を法 $\ell^M$ で止める。snapshot は素数ごとの三つの量 $\rho_p,\pi_p,d_p$ を丸めず、和は別の補題にする | 395/4,968｜1,689/29,848｜1,955/31,977 | 4.3 |
| ひねりの定理・リベの方法 | `exists_anticyclotomic_twist`、`denominatorLe_rowBudget`、`ribet_columns` | 同名など | 同名、`denominatorLe_projectionDenominatorValuationBound` | 同 | 閉包：ひねりの定理 54/719｜—｜435/5,947、`ribet_columns` 545｜—｜315（逆転） | 約 8 |
| 持ち上げ一本の費用（比較作用素・偽の持ち上げ・ヘッケ値の比） | `exists_comparison_forms`、`heightLe_liftVolume_ratio`、`heightLe_inv_ratio` | `IsComparisonOperator.exists_normDet_sq_mul_det_eq`、`heightLe_liftDeterminant_ratio`、`heightLe_inv_ratio` | `normDet_sq_mul_det_compression`、`norm_padic_normalizedLiftVolumeReciprocal_le`、`norm_padic_normalizedMainPairReciprocal_le` | 同。compact と grh は `HeightLe` で丸めた形。snapshot は $\iota$ ごとに $\le\exp(d(r\beta+ka+10m\rho))$ | 定理 C だけが使う部分：211/2,594｜846/15,115｜963/15,469 | 4.0 |
| 偽の持ち上げ（塔の底） | `descentsVanish_of_reflectionSum` | `descentsVanish_of_hyperplaneSumsAnnihilate` | 同 | 同じ二択の議論 | 閉包 26/213｜128/1,466｜148/1,601 | 4.9 |
| 鎖の行列式 | `volume_iota_eq_prod_liftVolume` | `exists_chainDeterminant_one_div_eq` | `exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant` | 等式は同。スカラーの記録が違う（compact は `CostsSquares`） | 定理 C だけが使う部分：9/114｜271/4,150｜338/4,623 | 30 |
| 補助の保型形式 | `crude_rows` | `exists_span_isAuxiliaryForm_eq_top` | `span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer` | 同（大きさ $e^{x_1^2b^2}$ 対 $e^{2x_1^2b^2}$ の差など）。snapshot は周期の移しを仮定に分ける | 定理 C だけが使う部分：110/1,255｜656/9,821｜788/10,787 | 6.0 |
| 交換の恒等式 | `exchange_theorem` | `Exchange.exchange_identity` | 同名 | 同：$|c|^2=C\cdot\mathrm{lValueProd}$ | 閉包 45/988｜218/5,624｜335/6,744 | 4.8 |
| 交換の正方形 | `one_square` | `one_square_identity_of_isEdgeFamily` | 同名 | 同（深く読んでいない） | 3/21｜38/835｜47/931 | 13 |
| ガロア表現の存在（Lib：Shimura・Cohomology・PadicComparison・PadicHodge・GaloisRep） | `sphericalCompat_std`、`exists_rep_of_cuspidal_type` | 同名 | 同名 | 同（PEL 型の志村多様体のエタール・コホモロジー、原始比較、二次の降下、球の素点でクリスタリン） | 自動生成を除く宣言：3,932｜5,561｜5,350。ファイルの行：29,318｜97,914｜99,457 | 宣言 1.4、行 3.3 |
| 主不等式の後（判定法、D の存在） | `eventually_primeError_le_rpow`（窓の補題 `IsPolar.exists_window_sub_mul_le`、`exists_data`） | `eventually_primeRemainder_le_rpow`（素数定理） | grh と同じ系統 | 違う道（窓の補題と素数定理）。主不等式の外の、約 40〜60 宣言の古典的な解析的整数論 | 数えていない | — |

注意：
- 頂点の選び方は版ごとに少し違います。例えば snapshot の「持ち上げ一本の費用」は、出口を最後の補題に取ったので、中身が定理 C の 551 に入っています。段をまたいだ合計で比べてください。
- 主不等式の閉包の New の宣言は、compact 2,969、grh 9,692、snapshot 11,271 です。そのうち共通の土台は、compact 1,563、grh 3,119、snapshot 3,219 です。compact は共有の比率が高いので、「固有」だけで比べると compact を小さく見すぎます。

## 3. 深く読んだ段

### 3.1 定理 B とポアンカレ写像（比 5.7）
- **compact の骨組み：** `enough_forms` → `IsSpread`（$\eta=b^{-2}$）→ `exists_few_translates`。中身は `Filling.Fits.exists_translate_finrank_comap_le`（Moments.lean:298）で、次の部品を一つの不等式 `finrank_sub_le_re_inner_dyadSum` にまとめています。
  - 展開（仮定 `hQ`）。
  - ベッセル部分群の項の跡 `re_trace_besselS_le`。
  - 残りの項 `energy_compl_besselS_le`（$\le b^{-12}\mathcal D_{\rm id}$）。
  - リンクの分割 `energy_le_of_linkEnergy_le`（$\le(1+b^{-4})^2w+b^{-12}C$）。
  - 主項 `energy_fixingSet_le`。
  - 正型の和 `sum_le_of_positive_type`（素点の集合 $A$ の上の帰納法）。
- **snapshot の骨組み：** 展開 `petersson_poincare` → 跡の評価 → `secondMoment_compl_besselS_le`（同じ $b^{-12}$）→ リンクごと → `linkSecondMoment_openCell_le` → `sum_secondMoment_le`（最大のものを取る議論）→ ほぼ等長と二次モーメントの二つの出口 → 一般の定理 B。
- **「粗いエネルギー」について：** compact の名前の「粗い」は、別の粗い議論という意味ではありません。引く文献（Michel–Ramakrishnan–Yang、Kowalski–Saha–Tsimerman、Blomer）も定数も同じです。
- **種類：** (i)。対になる補題で比べると、`card_mul_sum_det_le` は 2 宣言／32 行、`card_mul_sum_det_eq_zero_le` は 8 宣言／167 行です。文字数は compact 0.71 MB、snapshot 4.15 MB です。
- **根拠：** compact の Filling/Moments.lean・FillingTheorem.lean・Endgame/ShortAndEnough.lean は、主張と証明の骨組みを読みました。snapshot は主張を読みました。

### 3.2 良いひねりの族とガロア表現の存在（比 4.3、必須）
- **骨組みは両版で同じ四段です。**
  1. 固有系を、ガロア表現の行に直す。compact `RowsExist`、snapshot `exists_isMainSummand_descentPair`。
  2. ひねりの定理。`exists_isPencil` → `exists_anticyclotomic_twist`。
  3. リベの方法。結び付きの補助素点、三角の Taylor–Wiles 素点、アミツァー、クラメル、フィッティング・イデアル、キシン格子による結晶的な損失。
  4. 素数についての和。
- **量の差の場所：**
  - 整な p 進ホッジ：compact 157 宣言、grh 444 宣言。
  - ひねりの定理とリベの方法：compact 215 宣言、grh 441＋473 宣言。
  - 局所の損：grh 108 宣言。
  - 名前で対応の付く宣言だけでも、行は 2 倍違います。
- **種類：** 主に (i) です。
  - (iii) の小：`IsFitFamily` は丸めた大域の形です。セルマー群は法 $\ell^M$ でだけ抑えます。snapshot はすべての大きい係数環 $O'$ で、可除なセルマー群を抑えます。
  - (ii) の軽いもの：L 値の側を、compact は抽象的な不等式 `IsFamily`（素点 $P$ を足すと付値の増えが $\le8c$）で受けます。snapshot はスティッケルベルガーの系（約 130 宣言）で受けます。
- **ガロア表現：** 方針もサブフォルダの構成も一致します。compact の `WachKisin` は、grh の `Kisin`＋`KummerCharts` と中身が同じです。差は書き方で、(iv) ではありません。

### 3.3 単因子の定理（比 5.7）
- **骨組みは一対一で対応します。**
  - Smith 形と近似逆元 `of_pairing`。
  - 両端の分解 `exists_depth_factorization`。
  - 深い形式（零点の重複度の数え上げ）。
  - 近似射影 `exists_projector`。
  - 根の補題（Stepanov、ガウスのフィルター）。
  - 次元の評価（ピエリの錐の体積）。
- **種類：** (i) です。不変形式 $\kappa$ の所だけ (ii) に近い細部の違いがあります。
  - compact：次数の帰納法で、自由加群の上のトレースを使います。主張は「span に入る」という厳密な形です。
  - snapshot：シューア代数で、「法 $J$ で一致」の形です。
- **丸め：** compact の出口の方が丸めていません。いまの版の方針に近い形です。

### 3.4 合成持ち上げの割り切れ方と jet の鋭さ・正規形（比 3〜42）
- **割り切れ方：** 両方とも同じ八段です。印の付いた素数 → `markOperator` → ヘッケ作用素を持ち上げの中へ通す → 隣の点での評価 → jet の指数を gain で押さえる → $Y^m$ の単因子 → $S=Y^m\mathcal A+p^{j_p}\mathcal A$ → $p=N$ は別に扱う。種類は (i) です。
- **鋭さ：** compact の `depth_indicator_jet` は 5 宣言ですが、閉包では 54 宣言です。頼るものは、`exists_isTightFrame`、最大の係数、`HasLargeSplit`、`katz_divisibility_limit`（劣乗法性）、フロベニウスの対です。grh の Sharpness の各ファイル（OneCurve・LeastValuation・Couplings・NearPairs・Cases）と一対一に対応します。種類は (i) です。
- **正規形：** compact は (iii) です（弱い形）。Lib の CM の整数性の道は (iv) の可能性があります（推測）。

### 3.5 定理 C の下界側：持ち上げ一本の費用、鎖、補助の形式、交換（比 4〜30）
- **持ち上げ一本の費用。** compact の列は次のとおりです。
  1. `cosetKernelSum_eq_fNatural`：$|c_\vartheta|^2=C/\Gamma(\vartheta)$。
  2. `comparisonForm`。
  3. `exists_comparison_forms`：$u_\vartheta^*gl_\vartheta=\gamma_\vartheta A$。
  4. `compressedGramOp`。
  5. 行列式の等式。
  6. 固有値（$\sigma$ ごと）と Auerbach 基底（$\iota$ ごと）。
  
  grh と同じ順です。違いは、grh が tight frame で階数 1 の和に書いて作用素にまとめることです（(ii) の小、推測）。
- **偽の持ち上げ。** 平面を一つ足す段は同じ議論です（最大値原理、`hecke_transfer_of_equivariant`）。塔の底は、compact が `exists_annihilator_or_congr_inclMatrix`（10 行）と Lib の `mem_of_cosets`・`eq_sum_cosetIndicator` で済ませます。grh／snapshot は New で `factorialIdele`、`mem_of_nested_cosets`、四つの `exists_isAnnihilatingRow_of_*`、`HasIntegralBlockRatio` を立てています。種類は (iv) です。
- **補助の形式。** compact も離散系列の停留点の周期の下界（ラプラス法）を使っていて、避けてはいません。道は同じ順です：`eq_zero_of_orthogonal_gridLevelForms` → `IsSteep.exists_isTwoFactor_restriction` → `laplace_method`。違いは、compact が `IsTwoFactor` とラグランジュの重み（`exists_lagrange_weights`）で直接作ること、grh が一般の「位置」と群 `positionGroup` を立てること（Positions・PositionGroup・StationaryPosition で 1,978 行）です。(ii) の可能性がありますが、grh の証明は読んでいないので推測です。
- **鎖の行列式。** 等式は同じです。スカラーを compact は `CostsSquares` で記録します（7 宣言／43 行）。
  - 定義：$\theta$ が良い族なら、$\mathrm{HeightLe}\,(2n\,t\,x^{999})\,(|c(\theta_\iota)/c(1)|^{-2})$。
  - 積で費用が足し算になります。
  - 交換の定数一つが、平方一つ分です。
  
  grh／snapshot は `HasAbsUpToNormPower`・`turnRatio`・`quotientRatio` で同じことを書いています。種類は (ii) の小です。
- **交換。** 補題の並びが一対一に対応し、Lib の中心の道具（`centreCoeff`、`freitag`）も同じです。Lib.SiegelWeil.Tower を使う宣言は compact 16、grh 215 です。種類は (i) と Lib の密度です。

## 4. 簡略化の候補の一覧

| 候補 | 種類 | 減る目安 | 障害 | いまの版の方針との両立 |
|---|---|---|---|---|
| 偽の持ち上げの塔の底を、Lib の `IsSchwartzBruhat.mem_of_cosets`・`eq_sum_cosetIndicator` と `exists_isPrimitiveMatrix_mul` の二択の補題一つにする | (iv) | 148 宣言のうち数十〜100 宣言（推測） | compact は `AuxPair`（反射の和）、snapshot は `DescentPair`（超平面の和）で、構造が合わない。FiniteAdelicCosets（45 宣言）に `HasIntegralBlockRatio` が入っている | ◎ 局所の補題で、D を取らない |
| ラプラス法と停留点：`IsTwoFactor` の述語とラグランジュの重みで、制限の点 $\omega$ を直接作る | (ii) の可能性 | 約 250 宣言 → 数十宣言の可能性（推測） | 一般の「位置」が他で要るかを確かめていない。ベッセル系と補助の形式で共有している | ○ D を取らない。定数は同じ |
| スカラーの記録を「平方 $k$ 個分の費用」にする（`CostsSquares` の局所版。例：$\forall p$、$|\iota(c(1)/c(\vartheta))|^2\le p^{\,n\,t\,\mathrm{regularRatioLogBound}(p)}$） | (ii) の小 | 約 60 宣言のうち 30〜50 宣言（推測） | compact の形（`HeightLe`、$x^{999}$、D 全体）はそのままでは合わない | △ 局所に、丸めずに書き直せば合う。snapshot の `auxiliaryScalarLocalExponent` は実質これ |
| 単因子：$\kappa$ を自由加群の上のトレースで作り、span に入る形で述べる | (ii) の細部 | 20〜50 宣言（LeviSchur＋Averaging は 140 宣言） | 証明の細部を読み比べていない | ○ |
| 単因子：ガウスのフィルターを型クラス一つ（`IsRealFiltration`）と代入の補題一つにする | (i)〜(ii) | 約 10 宣言 | なし | ○ 読みやすくなる見込み |
| 単因子：出口を丸めない仮定の列にする（`HeckeSizes`） | 主張の形 | 10〜20 宣言 | 使い手 `three_mul_divisorConstant_le` に響く | ◎ 丸めない |
| 比較作用素を tight frame で作らず、写像 $gl$ のまま運ぶ | (ii) の小（推測） | 測っていない | `IsComparisonOperator` を使う所の整理が要る | ○ |
| 正規形を支える Lib の CM の整数性（局所の高さと Tate の工夫、極限を取らない） | (iv)（推測） | Lib で数千行の可能性 | 議論が本当に違うか未確認 | Lib と New を合わせて整理するときの別の調べ |
| 良いひねり：法 $\ell^M$ で止める／`IsFamily` で受ける | (iii)／(ii) の軽いもの | 数十宣言／30〜60 宣言（推測） | 可除の版の方が自然。群環の元という読める対象を失う | × 勧めない |

- **いまの版の進行中の書き換えとの関係。** 高さと指数の量（`normalizedChainVolumeReciprocal` などの F、`targetIndexNorm`、`coordinateMinorNorm`）と、一般の線形代数の定理 B とは、上の候補のどれもぶつかりません。どれも、その下の補題の作り方の話です。
- **compact の丸めた大域の形は、持ち込みません。** 定理 A、定理 C、`IsFitFamily`、`HeightLe` の形のことです。
- **逆向き（両版に同じ形で現れ、議論の本質である見込みが高い中間の主張）：**
  - ほぼ等長と二次モーメントの評価（$b^{-12}$、$b^{-6k|\Sigma|}$）。
  - 単因子の型。
  - 素数ごとの割り切れ方 $\mathrm{gain}-\mathrm{err}$。
  - 鋭さの不等式。
  - 交換の $|c|^2=C\cdot\mathrm{lValueProd}$。
  - 鎖の分解の等式。
  - ひねりの定理。
  
  どれも二つの独立な書き直しで同じ形です。

## 5. Lib

自動生成を除いた宣言の数（Lib の 2 段目のフォルダ。行は宣言の行の範囲の和）：

| フォルダ | compact | grh | snapshot | 比（compact／grh） | 行：compact／grh |
|---|---:|---:|---:|---:|---|
| Weil | 1,464 | 2,322 | 2,356 | 0.63 | 6,861／27,089 |
| General | 1,788 | 2,269 | 3,131 | 0.79 | 6,989／23,038 |
| Adelic | 1,324 | 2,179 | 2,731 | 0.61 | 5,192／21,855 |
| Shimura | 1,231 | 1,749 | 1,546 | 0.70 | 7,693／25,112 |
| DiscreteSeries | 817 | 1,584 | 1,569 | 0.52 | 4,578／20,629 |
| ClassField | 936 | 1,355 | 1,438 | 0.69 | 5,272／18,370 |
| Cohomology | 970 | 1,219 | 1,247 | 0.80 | 5,650／16,288 |
| PadicHodge | 979 | 1,163 | 1,182 | 0.84 | 4,558／13,247 |
| GaloisRep | 301 | 797 | 754 | 0.38 | 3,462／13,774 |
| SiegelWeil | 170 | 776 | 794 | 0.22 | 1,768／12,590 |
| CM | 237 | 660 | 692 | 0.36 | 1,450／7,273 |
| PadicComparison | 451 | 633 | 621 | 0.71 | 2,923／8,675 |
| GLn | 216 | 481 | 167 | 0.45 | 1,253／6,767 |
| LocalGL | 318 | 377 | 171 | 0.84 | 2,412／6,304 |
| Analytic | 45 | 160 | 160 | 0.28 | 578／3,027 |
| Cyclotomic | 44 | 127 | 129 | 0.35 | 724／2,699 |
| 計 | 11,291 | 17,854 | 18,691 | 0.63 | |

- **使わない部分を持っているからではありません。** `decls.closure.tsv` では、比の小さいフォルダ（SiegelWeil、Analytic、Cyclotomic、CM、GaloisRep、GLn）の宣言の 9 割以上が、両版とも主定理の閉包に入っています。
- **比が小さい理由（一段だけ調べた）：**
  - SiegelWeil（0.22）：交換で使う Tower は、compact 16 宣言、grh 215 宣言です。同じ議論を詰めて書いています（(i)）。
  - CM（0.36）：正規形を支える整数性の道が違う可能性があります（(iv)、推測）。compact は LocalHeight＋FormalGroup で約 725 行、grh は FormalGroup＋Integrality で 3,983 行です。
  - GaloisRep（0.38）：自動生成を含めるとほぼ同じ数です。名前付きの補題の数と行が違うだけです（(i)）。
  - Analytic・Cyclotomic：読んでいません。
- **Cohomology と PadicComparison：** 別の形式化ではありません。前の調べの見かけは、grh の名前空間 `New.Variety.` によるものです。外すと compact の名前の 705/970 と 385/451 が grh にもあります。サブフォルダの構成も一致します（Etale・Hodge・PointClass・ProperBaseChange・SmoothBaseChange・WoodsHole／Primitive・HodgeTate・Crystalline・Descent・Duality・ToricTower）。
- **snapshot の GLn（167）と LocalGL（171）が grh より少ないのは、** 整理の途中で中身を移したためと思われます（推測。確かめていない）。

## 6. 確かでない所

- **1 節の結論：** 四つの下調べの報告をまとめたものです。各報告の読み方は下のとおりです。
- **2 節の表：**
  - 固有の宣言と行は、機械の集計です。snapshot の頂点の選び方は私の判断で、`heads-snap.csv` にあります。
  - 主張の欄は、出口の主張を読んだ下調べによります。シーソー恒等式と交換の正方形は、主張を読んでいません。
  - 主不等式の後の段は、前の調べ（findings-grh-compact.md）の写しで、数えていません。
- **3.1 定理 B：** compact の Moments.lean・FillingTheorem.lean・ShortAndEnough.lean は、主張と証明の骨組みを読みました。そのほかの Filling・DiscreteSeries のファイルは、冒頭の注釈だけです。snapshot は主張を読みました。「同じ議論」という判断は、主張と定数の一致と注釈によるもので、下の層の証明を一つずつ照らし合わせてはいません。
- **3.2 良いひねり：** `exists_isFitFamily` は証明の骨組みを読みました。`denominatorLe_rowBudget` は冒頭を流し読みしました。Lib のガロア表現のフォルダは、冒頭の注釈だけです。grh の `IsRegularFamily` の主張は読んでいません（推測）。
- **3.3・3.4 定理 A 側：** compact は証明の骨組みを読みました（ElementaryDivisors、RootLemma、LocalStatement、ThetaProducts、KatzDivisibility、GluedFormTheta の流し読み）。grh／snapshot はモジュールの注釈と、既存の findings です。Lib の CM の道が別の議論かどうかは推測です。
- **3.5 定理 C の下界側：**
  - compact は、LongForms・RowVolume・LiftVolumeHeight・ComparisonForms・CrudeRows・ExchangeTheorem・CostOfSquares・SiegelWeil の 2 ファイルの、主張と証明を読みました。
  - grh の OneLift と Appendix.DiscreteSeries は、注釈だけです。
  - 比較作用素の違い、ラプラス法の一般の「位置」が要るかどうかは、推測です。
- **4 節の減る数：** すべて推測です。Lean で置き換えを試していません。
- **5 節：** 機械の集計と、冒頭の注釈です。
- **全体：** Lean は動かしていません。ビルドもしていません。主張が同じという判断は、読んだ範囲のもので、型の比較ではありません。
