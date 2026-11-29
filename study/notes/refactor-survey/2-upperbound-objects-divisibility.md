# リファクタリング候補の調査 2：UpperBound/Objects と Divisibility（前回読めなかった範囲）

対象：`grh-snapshot/src/New/UpperBound/` の Objects/（LiftChains、AuxiliaryPair、LiftLawsModuloN、PoincareMap、Columns の 1〜600 行、Rows、RowChain、InsertBlock、CharactersAtLevel）と Divisibility/（HeckeEdges、MarkOperator、MarkedPrimes、ValuationAtNonSplitPrimes、ChainValuation、ChainDatumExpansion、ValuationAtLevel、ColengthAtLevel、SetupAtLevel）。

読み方：各ファイルから証明の本体だけを機械的に落とした写し（docstring・定義の本体・定理の主張は全部残る）を作り、それを最初から最後まで読んだ。証明の本体は、数の出どころを確かめるために 4 か所だけ読んだ（`upIntegralExponent_spec`、`schrodingerOpAt_directDatum_mem_raises`、`gluedDoubleLiftChainFactor_spec`、`gaugeLe_compositeLift_at_N`）。場所は `UpperBound/` からの相対パスと元ファイルの行番号。

確かさの書き方：「確認」＝定義や主張のコードを読んで確かめた。「推測」＝名前・docstring・ほかの場所からの推測で、コードでは確かめていない。

---

## 1. 筋のまとめ

### (a) レベルの素数 N での整除性

登場する場所の集合が二つある。どちらも「N の上の共役の対から一つずつ」取った集合で、`IsSplitLevel P N`（Objects/LiftLawsModuloN.lean:54、4 つの条件：共役が入らない／剰余体が N 元／N が素元／N の上の場所は P とその共役で尽きる）を満たす。

- `Σ_N = D.nonInducedPlaces`（Divisibility/SetupAtLevel.lean:38）：埋め込み `ιₚ : ℂ → ℂ_N` と無限素点 τ が誘導する素点 `inducedPlace τ` の**共役**の集合。
- `D.piNPlaces`（Columns.lean:623、対象外の行）：`π π̄ = N` の π を割る素点の集合。

**局所の道具（LiftLawsModuloN.lean、D に依らない一般論）。** P 上の整数環の mod N 還元 `reduction`、行列の還元 `reductionGL` とその切断 `liftGL`。「印の付いた格子」(L, ε)（ε は L/NL のどの場所でも 0 でないベクトル）を、最後の基底ベクトルが ε を持ち上げる基底で書く。

- `mirabolic`（:214）：最後の列が mod N で最後の基底ベクトルになる整な可逆行列＝(L, ε) の安定化群。
- `diagN n S`（:87）：P∩S の場所で diag(1,…,1,N)、ほかで 1。`diagNInv`（:147）はその S = P 版の逆で、L を L⁺ = L + 𝒪ε/N に移す。
- **直接のデータ** `directDatum`（:272）＝`lastColDatum lastBasisVector`：「整で、最後の列が mod N で最後の基底ベクトル」の指示関数。印付き格子で言えば 1[S L ⊆ L′, S ε = ε′]。L⁺ の基底で書いたものが `lastRowDatum`（:258、最後の**行**）。
- **鏡のデータ** `mirrorDatum`（:278）＝`charDatum lastBasisVector`：整な行列の上で ψ_N(右下の成分)。`psiN y = ψ(−y/N)`（:151）。
- **貼り合わせたデータ** `gluedDatum T R`（:283）：ψ_N((R T) の右下)。`gluedDatum_eq_sum`（:291）で `∑_y lastColDatum y ⊗ charDatum y`。
- **Up 作用素** `upOperator π`（:208）：`π(diagNInv) ∘ ∑_{y：最後の成分が単数} ψ_N(y_last) · π(lastRowColGL y)`。格子を L から L⁺ に替え、最後の成分が単数の原始ベクトルについて ψ_N で和を取る。
- `ramified π`（:230）：各 w ∈ P について、「w 以外で 1 mod N の整な単数スカラー x」により `ψ − xψ` の形に書けるベクトル。
- `LiftLaw π π′ L γ`（:304、Prop の構造体、条件 2 つ）：データに線形な持ち上げ L が (1) 整な可逆行列をデータと二つの表現の間で自由に動かせる、(2) `π′(diagNInv)(L lastRowDatum φ) = γ • L directDatum (π(diagNInv) φ)`。γ は「格子の取り替えの代価」。

`LiftLaw` から、ramified なベクトルの上で次が出る（いずれも等式で、誤差なし）：

1. `mirror_eq_upOperator_direct`（:728）：鏡の持ち上げを diagNInv で動かしたもの＝Up ∘ 直接の持ち上げ。
2. `upOperator_direct`（:780）：Up ∘ 直接 ＝ γ •（直接 ∘ Up）。
3. `sum_charDatum_lastColDatum`（:791）：貼り合わせた二重の持ち上げ＝（原始ベクトルの個数）•（鏡 ∘ 直接）。
4. `glued_eq_direct_direct_upOperator`（:822）：diagNInv ∘ 貼り合わせ二重 ＝（#原始 • γ′γ）•（直接 ∘ 直接 ∘ Up）。
5. `compUpTo_gluedLift_eq_smul`（:909）**「全部の持ち上げが直接になる」**：p 個の貼り合わせ二重持ち上げの合成＝スカラー •（2p 個の直接の持ち上げ）∘ Up^p。スカラーは `∏_{i<p} d i · #原始_i · ∏_{l<2i+2} γ l`。

**大域への当てはめ（SetupAtLevel、ValuationAtLevel）。** `δ_j = D.diagPointN j`（SetupAtLevel:77）は Σ_N のうち π を割る場所で diag(1,…,1,N)。標準格子を「最後の座標が π で割れる」格子 L_j に移す。`formRepAtN j`（:90）は X_j 上の形式を「Σ_N での GL の表現」と見たもの（δ_j で共役）。`liftAtN ϑ j v`（ValuationAtLevel:316）がこの基底で書いた持ち上げで、`liftLaw_liftAtN`（:347）が `LiftLaw` を示す。γ は `upCommutationFactor ϑ j`（:334、持ち上げの指標の diag(1,…,1,N) での値の比）。貼り合わせの方は `liftInPairs_gluedDoubleLiftDatum`（:404）で `gluedFactor ϑ i`（:369）倍の局所の形に直る。レベルとの関係は `atPlaces_conj_mem_mirabolic` と `mem_levelX_of_mem_mirabolic`（SetupAtLevel:203, 230）：`levelX j` の元を δ_j で共役すると Σ_N で mirabolic、逆も（N の上だけに台を持つとき）成り立つ。`mem_ramified_of_mem_ramifiedSourceForms`（:258）が大域の「分岐した源形式」と局所の `ramified` をつなぐ。

**仮定と結論**（`gaugeLe_compositeLift_at_N`、ValuationAtLevel:567）：
- 仮定：Ψ が ϑ の鎖のデータ（`IsChainDatum`）、φ が分岐した源形式（`ramifiedSourceForms`）、かつ φ ∈ `upIntegralForms`（＝`Up^(ϱ+1) φ` が源形式で、L_0 について整。SetupAtLevel:333）。
- 結論：`GaugeLe 1 (N^(2 m f b)) (compositeLift ϑ Ψ φ)`。合成持ち上げの値は N 進で高々 N^(2mfb) を失う。

**N のべきの数え方**（証明を読んで確かめた）：
- 指標の値一つ：`norm_detCharAt_diagN_le`（:66）で、S に共役が入る τ 一つにつき N^(2b)。
- `gluedFactor`：Σ_N の各場所が指標の値をちょうど一つ出すので N^(2fb)（`norm_gluedFactor_le` :376）。二重持ち上げは ϱ+1 = m/2 個あるので、スカラー `gluedDoubleLiftChainFactor` 全体で N^(m f b)（:462。証明では `‖ιₚ(upCommutationFactor)‖ ≤ 1`（`norm_detCharAt_diagN_anti`）と、原始ベクトルの個数は自然数なのでノルム ≤ 1、を使う。「負の付値を持ちうるのは `gluedFactor` だけ」）。
- 直接の持ち上げ一つ：`schrodingerOpAt_directDatum_mem_raises`（:198）で N^(f b)。**本当の指数は `2 f n_{j+1} n_j`**（mod N のフーリエ展開の分母 `absNorm(N)^(card(X_{j+1} × X_j))`）で、証明の最後に `2 f n_m² ≤ f b`（`le_of_hasLogBound`）で f b に丸めている。
- m 個の直接の持ち上げで N^(m f b)。合わせて N^(m f b) · N^(m f b) = N^(2 m f b)。

**余長（ColengthAtLevel）。** 三つの加群 𝒜_ι ⊆ 𝒜^∨、𝒜^L（`integralFormsAt D.SourceForm d` の d = 1、`dualPointN 0`、`diagPointN 0`）を比べる。`colengthDvd_integralFormsAt_diagPointN`（:128）：𝒜^∨ の中の 𝒜^L の余長は N^l を割る。l = `sumDegreeOf (.inr ())`（最後の変数についての次数を、類と Weyl 基底の全部の対で足したもの）。`upOperator_mem_integralFormsAt`（:189）：Up は 𝒜^L を 𝒜^∨ に送る。くり返して `colengthDvd_comap_upOperator_pow`（:217）：Up^i による 𝒜^L の引き戻しの余長は N^(l(i+1)) を割る。結論 `upIntegralExponent_spec`（:247）：e = l·(ϱ+2) について e ≤ m f b D_X、かつ 𝒜′ = `upIntegralForms` の 𝒜_ι での余長は N^e を割る。数の出どころ：`k·l ≤ D_X·f·a`（`mul_sumDegreeOf_le` :71、次数の平均が f a / k）と、大きさの不等式 `(ϱ+2)·a ≤ m·b·k`。

### (b) 例外的な素数と印

- 素数 p の条件（Size/ShortColumns.lean、対象外）：`IsSmallNonsplit p`＝p < x₁ かつ χ_K(p) ≠ 1。`IsExceptional p`＝χ_K(p) = −1、p ≢ ±1 (mod m)、−p の mod q₀ での位数 o₀ が奇数で 𝔯 = `ceilLogLifts p`（m ≤ p^𝔯 となる最小）以下。
- `inducedPlace σ`（MarkedPrimes.lean:57）：無限素点 σ と ιₚ が誘導する p の上の素点。
- **印の付いた集合** `IsMarked Λ`（:62）：Λ は共役と交わらず、Λ の素点はどれも a-素点が誘導する。加えて p が例外的で小さい非分裂（p だけの条件が同じ構造体に入っている）。**満ちた印** `IsFullMark Λ`（:74）：各 a-素点 τ について、誘導する素点かその共役が Λ に入る。`fullMark_spec`（:258）で存在。
- 軌道の性質（`HasExceptionalOrbits` :309、`inducedPlace_eq_or_star_iff` :293）：同じ素点か共役な素点を誘導する無限素点は、−p の名前の素点 `placeOfInt (-p)` のべきで移り合う。奇数べきは共役に移す。素点のノルムは p^o（o は `placeOfInt (-p)` の位数）で m | o。
- **何のために使うか。** 印の素点 𝔩 で、スケールしたヘッケ作用素 `scaledHeckeOperator`（:534）＝`p^(A_𝔩) • T_{𝔩,𝔯}`（A_𝔩 = `heckeScalingExponent 𝔩` = a ×「𝔩 を誘導する a-素点の数」）を源形式に掛ける。二つの事実を組み合わせる：
  1. （MarkOperator、HeckeEdges）この作用素は整な源形式 `integralSourceForms` を保ち、「mod p^{j₀} で、余長 p^i（i ≤ (12 A_𝔩/(m p) + j₀/(m² f))·dim）を除いて全射」（`isOntoUpToColength_scaledHeckeOperator`、MarkOperator.lean:383）。証明の形：a-素点の軌道 `aPlaceOrbit`（:152）からフロベニウスの輪 `markedFrobeniusCycle`（:334）を作り、ヘッケ作用素を「辺」についての和に書き直し（HeckeEdges.lean の `HeckeEdges` と `heckeSplit_apply_rep` :463）、単因子の定理 `FrobeniusCycle.elementary_divisors`（対象外）に帰着する。
  2. （ValuationAtNonSplitPrimes）その像の上では鎖の値の p 進の大きさが良い：`gaugeLe_scaledHeckeOperator_pow`（:1087）＝Y^m v（Y は Λ 全部のスケールしたヘッケ作用素の積、v は整な源形式）に制限した鎖を当てると、ゲージは高々 `p^(∑_{j<m} (#Λ·ν_p + liftLoss Λ j))`。途中の筋：一つの持ち上げとヘッケ多項式の交換（`liftHeckePolynomial_spec` :493）→ 係数の移し替え（`liftTransferCoeff_spec` :582、`scaledLiftTransferCoeff_spec` :681、代価 p^(f𝔯t)）→ 鎖に沿ったくり返し（`chainTransferCoeff_spec` :739、`heckeTransferCoeff_spec` :844、代価を ν_p = `transferExponent p` = 𝔯 f (n_m + 𝔯) に揃える）→ ヘッケ作用素を源から持ち上げのデータの上へ移す（`datumTransfer_spec` :980）→「隣の点で評価した一つの持ち上げ」の評価（`ω_ofSplitPlaces_mem_raises` :308、`p^(∑ A_𝔩 + liftLoss Λ j)`）。
- 満ちた印のとき衝突の和が消える（`IsFullMark.collisionSum_placesInducing_eq_zero` :552）。印の素点を誘導する場所は b-素点でなく、重さが a/x₁（:406, :432）。

### (c) 降下のデータ `DescentPair`、`FitsParams`、`thetaLift`

`DescentPair E r n`（Objects/AuxiliaryPair.lean:172）は `LevelPlaces E` を拡張する。

`LevelPlaces`（Lib、7 フィールド）：`ChosenIndex`、`TwistIndex`（添字の型二つ）、その `Fintype` 二つ、`chosenPlace`、`twistPlace`（場所への写像。docstring では M と Q）、`apart`（互いに違い、共役でもない）。

`DescentPair` 自身の 12 フィールド：

| フィールド | 中身 | 種別 |
|---|---|---|
| `signs : r → ℤˣ` | W の基底の符号 | 選ぶ |
| `W : Space E r signs` | 階数 r のエルミート空間 | 選ぶ |
| `incl : r ↪ n` | W の基底の添字を V = I_n の添字に埋め込む | 選ぶ |
| `numbering : r → ℕ` | W の基底の番号 | **決まる**（`FitsParams.numbering_eq` で l から決まる） |
| `colsPlus, colsMinus : InfinitePlace E → ℕ → ℕ` | k⁺, k⁻（高さ i の列の数） | 選ぶ（ただし `FitsParams` で縛られる） |
| `u1Char : AutChar E` | U(1)(𝔸) の指標 μ | 選ぶ |
| `weight`、`tamePart` | μ の重さと tame 部分 | **決まる**（μ のもの。`hasWeight` が結び付ける） |
| `hasWeight` | μ が上の重さと tame 部分を持つ | 条件 |
| `tame_eq_one` | tame 部分は M, Q の外で自明 | 条件 |
| `rank_lt : card r < card n` | r < n | 条件 |

そこから決まるもの：レベル `descentResidueLevel`（:112、M で `incl` の基底ベクトルを固定、Q で残りの張る空間を保つ）と `levelGroup`（:210）、その指標 `residueLevelChar`／`levelChar`（:235, :266）、V 上の形式 `FormV`（:272、重さは `(columnCount, detExp)`、`columnCount = mixedWeight n k⁺ k⁻`）、∏_M GL_r の作用 `formAction`（:291）、多項式 `tensorPoly`→`fockPoly`（:301, :325）、指標 `charW = υ^{r₋}`、`charV = rankTwist μ n`（:332, :337）、テータ核 `pairThetaKernel`（:341）、有限のデータ `blockDatum`＝Ψ_bl ⊗ vac（:348）、`fockDatum ξ`（:355）、`conjKernel`（:362）、**正規化した降下** `normalizedDescent : FormV → (U(W)(𝔸) 上の関数)`（:371、類についての和）、ヘッケ多項式 `heckePolyOnForms`（:383）、`paramV`（:691、V 上の 2 倍したパラメータ）。

`FitsParams O l`（:704、4 フィールド、全部条件）：
1. `paramsCorrespond`：W 上の l と V 上の `O.paramV` が、重さ r₋ と ⌊n/2⌋ + `O.weight` について対応する（`ParamsCorrespond`＝各無限素点でブロックの規則）。
2. `numbering_eq`：`numbering c` は「同じ符号で、符号·l がより大きい基底の個数」（すべての無限素点 w で同じ値を要求している）。
3. `colsPlus_eq_zero`：i > r₊ なら k⁺(τ, i) = 0。
4. `colsMinus_eq_zero`：i > r₋ なら k⁻(τ, i) = 0。

帰結：最高ベクトルの多項式は小行列式の積 `productOfMinors`（:824, `fockPoly_highestVector` :848）で、joint harmonic（:946）。よって最高ベクトルのフォック・ベクトルは l の型から l′ の型への「辺」（`FitsParams.isEdge` :984）。`normalizedDescent_eq_smul_star_lift_swap`（:1048）：正規化した降下＝`d·[K₀ : K]` 倍の「転置したテータ核による持ち上げの共役」。

`thetaLift` は**このファイルには無い**。`New/Determinant/Norms/AdjointThetaLift.lean:164` にあり、`O.thetaLift hfit : O.W.Form (typeKernel l O.signs) → O.FormV`＝「最高ベクトルのデータ `fockDatum (highestVector …)` によるテータ持ち上げ `formLift` を `toAlgForm` で代数的な形式と読み、レベルの条件の証明を `codRestrict` の中に入れたもの」。引数に `hfit : O.FitsParams l` という証明を取る。

具体的な降下の対は `D.descentPair ϑ j`（Objects/Rows.lean:374）：W = W_j（`signedSpace`）、V = I_{r+t}、`incl = inl`、指標 `liftChar ϑ j`（重さ −w_j）、`colsPlus/colsMinus` は目標のパラメータ ς と w_j から式で決まる。`fitsParams_descentPair`（:907）で 2ς = `paramW` が合う。パラメータの対応は「中心 −w_j のブロックを挿入する」（`CentreSystem`、Objects/InsertBlock.lean）で示す。

### (d) ポアンカレ写像

Objects/PoincareMap.lean。
1. `rieszMap B`（:54）：有限次元の内積空間で、共役線形形式 `B x` を表すベクトルを返す線形写像（リースの表現）。
2. `besselPeriod g t`（:159）：`(φ, y) ↦ ∫_{[R₀]} 𝒲_φ(r) · conj(y(r g)) dr`。φ は源形式（𝒜(X₀)）、y は Y₀ 上の主レベルの形式、g は G₀ の無限成分の点、t は φ の値（Weyl 加群）の上の線形形式、𝒲_φ = `sourceFn t φ`。φ に線形、y に共役線形。
3. `poincareAt g t := rieszMap (besselPeriod g t)`（:192）。特徴づけ `inner_poincareAt`（:201）：`⟨y, 𝒫φ⟩ = ∫_{[R₀]} 𝒲_φ(r) conj(y(r g)) dr`。
4. `integral_mul_poincareAt`（:211）：レベル J の z について `[J_M : J ∩ J_M] ∫ z·𝒫φ = ∑_{γ ∈ J_M/(J∩J_M)} ∫_{[R₀]} 𝒲_φ(r) z(r g γ) dr`。`Form.levelTrace`（:76）で示す。

つまり 𝒫 は「ベッセル周期を内積で表す形式」として**抽象的に**（リースで）定義されていて、ポアンカレ級数の形の式はこのファイルには無い。(g, t) に依る。

### そのほかの筋（担当ファイル）

- **鎖の一般論（LiftChains.lean 前半）。** `chain`（:71）＝最初の j 個の持ち上げの合成。`IsJointlyInvariant`（:179）＝データのテンソルの和がレベルの同時作用で不変。`IsJointlyInvariant.sum_chain_eq_sum_kernelProduct`（:228）「鎖は素の和」：レベルが自由（安定化群 `classAut` が自明）なら、鎖の値は類の組についての `kernelProduct` の和（分母なし）。後半：選んだ場所で 1 に還元するレベルは、階数 ≤ 2 n_m で自由（:540）。
- **鎖のデータの展開（ChainDatumExpansion.lean）。** 貼り合わせたテンソル `gluedTensor Ψ` は、類 y ∈ `GluingClasses` についての二重和で「貼り合わせていない」並進の和に書ける（:356）。これを集めると弱い鎖のデータ `expandedChainDatum Ψ` になり、合成持ち上げ＝制限した鎖（:380）。N の上の真空への射影は貼り合わせを元に戻すので、素のテンソルも不変（:412, :443）。前者は p ≠ N 用、後者は p = N 用。
- **ゲージの一般の評価（ChainValuation.lean）。** `IsWeakChainDatum.gaugeLe_chain`（:258）：各データ（レベルと可換な作用素 t_j で変えたもの）の核がゲージを p^{r_j} 倍以下にするなら、鎖全体は p^{∑ r_j} 倍以下。**これは「仮定の損失 r_j → 結論の損失 ∑ r_j」の形になっていて、読みやすい手本。**
- **Y の側（Rows.lean、RowChain.lean）。** 空間 Y_j（格子つき、`spaceY` :249）、W_j、主レベルの形式 `principalForms`、良い形式 `goodForms`（冪等元 e₀ の像）、持ち上げ `liftY`（RowChain:124）、鎖 ι_μ = `lowerChain`（:182）。像は Y_m 上でレベル `lastLevel`、指標 `lastLevelChar` を持ち（:376）、𝖦 = ∏ GL_r(𝔽_w) と可換（:423）。
- **N の上の指標（CharactersAtLevel.lean）。** 鎖の持ち上げの指標は N の上で不分岐（:47）。π を割る素点でのスケーリングは持ち上げと可換で、データの一つがスケーリングで固定される鎖は分岐した源形式を消す（:141, :166）。

---

## 2. 候補（重要な順）

### A. 数と誤差（F1）

**A1. N 進の損失が段ごとに具体的な式で書かれ、積み上がる** — F1、確認（証明を 4 か所読んだ）
- 場所：Divisibility/ValuationAtLevel.lean:66 `norm_detCharAt_diagN_le`（τ ごとに `N^(2b)`）、:198 `schrodingerOpAt_directDatum_mem_raises`（`N^(f b)`）、:376 `norm_gluedFactor_le`（`N^(2 f b)`）、:460 `gluedDoubleLiftChainFactor_spec`（`N^(m f b)`）、:541 `schrodingerOpAtN_directDatum_mem_raises`（`N^(f b)`）、:567 `gaugeLe_compositeLift_at_N`（`N^(2 m f b)`）。Divisibility/ColengthAtLevel.lean:247（`m f b D_X`）。
- 何が起きているか：`D.N ^ (D.f * D.b)` が 2 回、`D.N ^ (2 * D.f * D.b)`、`D.N ^ (D.m * D.f * D.b)`、`D.N ^ (2 * D.m * D.f * D.b)` と、同じ単位 `f b` が段ごとに掛け算されて現れる。出どころは上の 1(a) のとおりで、直接の持ち上げの本当の指数は `2 f n_{j+1} n_j`、それを証明の最後の `le_of_hasLogBound` で `f b` に丸めている。余長の方も本当の量は `l·(ϱ+2)`（l = `sumDegreeOf`）で、`m f b D_X` は丸めた上界。
- どう直せそうか：(i) 一段の損失に名前を付ける（例 `directLoss j := 2 f n_{j+1} n_j`、`charLoss := 2 b`）。(ii) 鎖の定理は「各段の損失が r_j なら全体は ∑ r_j ＋ スカラーの分」という形にする（`IsWeakChainDatum.gaugeLe_chain` は既にその形）。(iii) `f b` への丸めは最後に一回だけ、別の補題で。こうすると「2 m f b の 2 は、スカラーの分と直接の持ち上げの分」と主張から読める。

**A2. 非分裂の素数での損失：p^(f𝔯t)、ν_p、liftLoss の積み上げ** — F1、確認（主張を読んだ。証明は未読）
- 場所：Divisibility/ValuationAtNonSplitPrimes.lean:644 `pow_mul_pow_choose_two_dvd`（`p^(f r t)`）、:681（`p^(f𝔯t)`）、:739（`p^(e·(f𝔯t))`）、:794 `mul_le_transferExponent`（`j·f𝔯t ≤ ν_p`）、:829 `heckeTransferCoeff`（差の分を p のべきで埋める）、:1004（`∑_{l∈L}(ν_p − A_l) + ∑_{l∈Λ} A_l + liftLoss Λ j`）、:1091（`∑_{j<m}(#Λ·ν_p + liftLoss Λ j)`）。Divisibility/MarkedPrimes.lean:585（`#Λ ν_p + 𝔯 L ≤ loss p / m + #(…)·a/x₁`）。
- 何が起きているか：一つの持ち上げの代価 `z^((t+1)i) q^(i choose 2)`（i ≤ 𝔯）を `p^(f𝔯t)` に丸め、e 段で `p^(e f𝔯t)`、それを j に依らない `ν_p = 𝔯 f (n_m + 𝔯)` に丸める（`heckeTransferCoeff` は差 `ν_p − (j+1)f𝔯t` を ℤ の指数で埋めている）。docstring に出どころはある（「m t ≤ n_m だから」）。
- どう直せそうか：`liftTransferCost p := f * 𝔯 * t` のような名前を付け、`ν_p` との関係を一つの補題に。`heckeTransferCoeff` の埋め草は、結論を「p^((j+1)·cost) 倍」で述べれば要らなくなる（丸めは最後）。

**A3. スケールしたヘッケ作用素の余長の定数** — F1、確認（主張）
- 場所：Divisibility/MarkOperator.lean:59 `isLargeDegree_of_le_card`（`13 ≤ p`、`θ = 1/(m² f)`、docstring に `a^4 ≤ q`、`(N k log q/θ)^5 P^(3r) ≤ a`）、:113 `three_mul_divisorConstant_le`（`3 c ≤ 12 a ℓ/(m p)`）、:383（`(12 A/(m p) + j₀/(m² f))·dim`）。Divisibility/HeckeEdges.lean:773（`(3 c + θ j₀)·dim`）。
- 何が起きているか：HeckeEdges 側は `3·divisorConstant + θ·j₀` という一般の形、MarkOperator 側でそれを `12 A/(m p)`、`1/(m² f)` に具体化している。12 = 3 × 2（N = 2ℓ）× 2 と読めるが、主張からは分からない。
- どう直せそうか：θ と c を引数に残した HeckeEdges の形を主定理にし、具体化（θ := 1/(m² f)、3c ≤ …）は「大きさ」の補題に分ける（今も補題は分かれているので、最終の主張を `3 c + θ j₀` のまま述べればよい）。

**A4. 鎖のデータの大きさ：M^(3 f m n_m²)、N^(f m n_m)、N^(f m n_m/2)、exp(x^60)** — F1、確認（主張）。「余裕が二乗ある」は推測
- 場所：Objects/Columns.lean:995 `IsChainDatum`（`D.M ^ (3 * D.f * D.m * D.n D.m ^ 2)`）、:1036 `IsWeakChainDatum`（`Real.exp (D.x ^ 60)`）、Divisibility/ChainDatumExpansion.lean:202 `card_gluingClasses_le`（`N^(f m n_m / 2)`、ℕ の割り算）、:279 `gluingClassCoeffs_spec`（`N^(f m n_m)`）、:360。
- 何が起きているか：貼り合わせの類の個数は `N^(f m n_m/2)` 以下、展開の係数の ℓ¹ ノルムは `N^(f m n_m)` 以下（係数は 1 の指示関数に見えるので個数と同じはずで、上界が二乗ぶん緩い。証明は読んでいないので推測）。弱い鎖のデータの `exp(x^60)` は `M^(3fmn_m²)·N^(fmn_m)` を丸めたものと思われる（推測）。
- どう直せそうか：`IsWeakChainDatum` の大きさを引数 B にし、`IsChainDatum → IsWeakChainDatum (B := …)` で具体化する。`exp(x^60)` は使う側で一度だけ。

**A5. 階数の上界が三通り** — F1、確認
- 場所：Objects/LiftChains.lean:427 `chosenGroupOrder`（`GL (Fin (D.r * D.t))`）、:483（`card n ≤ D.r * D.t`）、:523（`card n ≤ 4 * D.n D.m`、証明内 `(2 * (4 * D.n D.m)) ^ 2 < levelPrime i`）、:540, :553（`card n ≤ 2 * D.n D.m`）。
- 何が起きているか：「有界な階数」が `r t`、`2 n_m`、`4 n_m` の三つの式で書かれている。:553 は仮定が `2 n_m` で結論が `chosenGroupOrder`（`r t` で定義）なので、`2 n_m ≤ r t` が証明の中にある。
- どう直せそうか：`D.rankBound` のような名前を一つ決め、その大きさの性質（p_i より十分小さい、r t 以下）を別に述べる。

**A6. LiftChains の大きさの定数** — F1、確認
- 場所：Objects/LiftChains.lean:582 `chiMLocal_zpow_ne_one_iff_isChosen`（`|n| ≤ 8 * D.m`、docstring に `q₂ = (q₀ d)^(s+6)`）、:598（`logB / 9`、証明内 `x ^ (33 * (q₀ d))`）、:610 `log_chosenGroupOrder_le`（`≤ D.x ^ 32`）、:628（`32 * logX`）。
- どう直せそうか：`8 m` は「鎖で現れる指標のべきの範囲」に名前を。`x^32` は「階数 r t の GL の位数の対数」の式から来るはずで（推測）、式のまま述べて丸めは後に。

**A7. ブロックの規則の隙間 `500 (n + n′)³`** — F1、確認
- 場所：Objects/InsertBlock.lean:297, :316（`h_gap : 500 * (card n + card n') ^ 3 ≤ h` が二度）。
- 出どころ：`IsBlockRule` の「大きな隙間」（Lib 側の定義、未確認）。
- どう直せそうか：`IsBlockRule` 側の量に名前（例 `blockRuleGap n n′`）を付けて仮定をそれで書く。

**A8. そのほかの具体的な数** — F1、確認
- Objects/Rows.lean:70：`HasLogBound u D.ϱ (logX / 2 + (if u then 2 else -4))`（証明内に `ten_thousand_le_m`）。
- Objects/Rows.lean:170 `latticeScale`：指数 `(D.m - j + 1) / 2`（ℕ の引き算と割り算。docstring「⌈(m−j)/2⌉、j ≥ m で 0」）。
- Objects/AuxiliaryPair.lean:349 `blockDatum`：`O.levelModulus 2`（M²Q。docstring に「MQ で読んでも同じ」とあり、`identityBlockIndicator` :497 は `levelModulus 1`）。2 にする理由は書かれていない。
- Divisibility/ChainValuation.lean:373 `weylNormSq_restrictToY_le`：`exp (x ^ 70 − (∑ branchExponent)·log N)`。
- Divisibility/ColengthAtLevel.lean:236 `upIntegralExponent`：`sumDegreeOf (.inr ()) * (D.ϱ + 1 + 1)`。
- Divisibility/MarkedPrimes.lean:131：`l₀`（27 s より上の最小の 3 のべき）、:123（`2^s = m^22`）。

### B. 存在の主張の置き換え・証明の都合の定義（F7）

**B1. 「定義＋`_spec`」で、定義の docstring が定理の文のまま** — F7、docstring の不一致、確認
- 場所と中身：
  - Divisibility/ValuationAtLevel.lean:454 `gluedDoubleLiftChainFactor`：定義は積の式だが、docstring は「**All lifts become direct.** … There is a scalar c with ‖ιₚ c‖ ≤ N^(m f b) such that …」。`_spec`（:460）がノルムの評価と等式を連言で束ねる。
  - Divisibility/ValuationAtNonSplitPrimes.lean:485 `IsMarked.liftHeckePolynomial`：定義は `∏_{k ≤ t} (1 − q^k z^{n_e} χ X)`、docstring は「There is a polynomial R … such that …」。
  - Divisibility/MarkOperator.lean:152 `aPlaceOrbit`：定義は `(place^o₀)^i * τ`、docstring は「Then some injective family t … consists of exactly …」。
  - Objects/Columns.lean:220 `splitScalarUnit`、:445 `gluedResidueClass`：docstring が存在定理の文。
  - Divisibility/MarkOperator.lean:334 `markedFrobeniusCycle`：docstring が「Then the maps … form a Frobenius cycle」。:360 `markedFrobeniusCycle_spec` は「フィールドが定義どおりの値」という 4 つの連言で、ファイル冒頭の「such a Frobenius cycle exists」という紹介と合わない。
- どう直せそうか：定義の docstring は「何であるか」（式の意味）だけにし、性質は名前の付いた個別の定理に分ける（例：`norm_gluedDoubleLiftChainFactor_le` と `doubleLiftChain_gluedDoubleLiftDatum_eq_smul_chain`）。`let c := … ; A ∧ B` の形をやめる。

**B2. `_spec` が 2〜3 個の別々の主張を連言にしている** — F7、確認
- 場所：ValuationAtNonSplitPrimes.lean:493（R(0)=1 ∧ 球面性 ∧ 交換の式）、:582, :681, :739（球面性 ∧ 移し替えの式。球面性は三回とも同じ形で入っている）、:844 `heckeTransferCoeff_spec`（データが極大コンパクトで固定 ∧ 係数が整 ∧ 移し替え）、:980 `datumTransfer_spec`（(a) 可換、(b) 持ち上げ＝鎖∘ヘッケ、(c) ゲージの評価。`let` が 4 つ）、ColengthAtLevel.lean:247（指数の上界 ∧ 余長）、ValuationAtLevel.lean:113 `inducedBetaDifference_spec`、ChainDatumExpansion.lean:279, :356, :380、MarkedPrimes.lean:360、Objects/LiftLawsModuloN.lean:169, :433, :481、Objects/Columns.lean:228, :401, :450。
- どう直せそうか：「持ち上げは球面的な形式を球面的な形式に送る」を独立の補題にして一度だけ述べる。(a)(b)(c) は別の定理に。

**B3. 選び方が証明の都合で決まっている定義** — F7、確認
- Divisibility/MarkedPrimes.lean:233 `cyclotomicPlaceOrder`、:240 `orderedInducedPrimes`、:253 `fullMark`：満ちた印を「a-素点を円分のラベルで並べ、リストで先に出る方を残す」（`idxOf`）で決める。数学的には「共役の対から一つ選ぶ」だけ。
- :353 `inducingAPlace`：「𝔩 を誘導する a-素点のうちラベル最小、無ければ 1」。
- Divisibility/ValuationAtLevel.lean:102 `inducedBetaRepresentative`：`∑ i ∈ range N, if (i : 剰余) = q β then i else 0`（最小の非負の代表を和で書いたもの）。
- Objects/Columns.lean:392 `integralResidueInput`（整でなければ 0）、:397 `residueTranslation`。
- Objects/LiftLawsModuloN.lean:158 `matrixWithLastRowCol`（最後の成分が単数でなければ 1）、:178 `lastRowColGL`（`liftGL` = `surjInv` を使う）。**`upOperator` の定義（:208）がこの選んだ持ち上げ `lastRowColGL y` に依っている。** mirabolic で不変なベクトルの上では選び方に依らないはずだが（推測）、定義からは読めない。
- Objects/Rows.lean:249 `spaceY`：`if D.m ≤ j then signedSpace … else (存在定理).choose`。:175 `indexEquivY`：j > 0 では `Fintype.equivOfCardEq`（docstring「an arbitrary one」）。:279 `spaceYFiniteChange`。
- Objects/LiftChains.lean:387 `chosenEquiv`：`Nonempty` の `.some`。:186 `classPoints`（`if h : j < m then (c ⟨j,h⟩).out else g j`）。
- Objects/PoincareMap.lean:76 `Form.levelTrace`：剰余類の代表 `q.out` についての和。
- どう直せそうか：選び方に依らない対象（Up、満ちた印の存在）は、まず選び方に依らない形で述べるか、「選ぶもの」を構造体のフィールドとして表に出す（`HeckeEdges` がその形）。`spaceY` は j < m に限った型にするか、`Fin (m+1)` で添字を付ける。

**B4. 明示的な対象をわざわざ `∃` に包み直している** — F7 の逆、確認
- Objects/AuxiliaryPair.lean:962 `FitsParams.exists_isJointHarmonic`：`∃ Φ, (∀ w, IsJointHarmonic … (Φ w)) ∧ fockPoly … = ∏ …`。証人は `productOfMinors`（:824）で、同じ内容が `isJointHarmonic_productOfMinors`（:946）と `fockPoly_highestVector`（:848）に明示的にある。外の利用は OneLift/ComparisonOperator/ProductsSpan.lean:768 の一か所。
- どう直せそうか：`∃` 版をやめ、利用側で二つの明示的な補題を使う。

**B5. 不変性の定義が「すべての線形写像 β で試す」形** — F7、F5、確認
- 場所：Objects/LiftChains.lean:179 `IsJointlyInvariant`。テンソルが不変、を「任意の線形写像 β と係数 L_x について像が同じ」で述べる。一般の `X, s, L` を取るが、担当範囲での利用は全部 `Ψ.support` と `fun x ↦ Ψ x • id`（ChainValuation.lean:167, :225、ChainDatumExpansion.lean:315、Columns.lean:1039）。
- 一方 `(plainTensor Ψ).IsInvariant ϑ`、`(gluedTensor Ψ).IsInvariant ϑ` という直接の形もあり、`isJointlyInvariant_of_plainTensor`（ChainDatumExpansion.lean:313）で橋を渡している。
- どう直せそうか：不変性はテンソルそのものの等式を定義にし、β で試す形は補題にする。

**B6. `IsOntoUpToColength` と `ramified` の中の `∃`** — F7、F2、確認
- Reduction/Lattices/Colength.lean:108（対象外の定義、担当範囲で使用）：`∃ l : ℕ, l ≤ c ∧ ColengthDvd … (p ^ l)`、c は実数。Objects/LiftLawsModuloN.lean:230 `ramified`：各 w について `∃ x`。
- どう直せそうか：余長の指数を関数（最小の l）として取り出すか、`l` を引数に。`ramified` は「w での単数スカラーの平均が 0」という docstring の言い方（:227）に近い定義の方が読める（`ramifiedSourceForms` はその形）。

### C. 構造体（F4）

**C1. `IsMarked` に p だけの条件が入っている** — F4、確認
- 場所：Divisibility/MarkedPrimes.lean:62。4 フィールド：`star_notMem`（Λ の条件）、`subset_inducedPlaces`（Λ の条件）、`isExceptional`（p だけ）、`isSmallNonsplit`（p だけ）。ファイル冒頭の docstring も「the definition also asks that p be exceptional and below x₁」と断っている。
- `IsMarked.not_dvd_M_mul_N`（:380）、`inducedPlace_placeOfInt_neg_mul`（:385）、`natCast_mem_asIdeal` などは p の条件しか使わない（主張から判断）。
- どう直せそうか：`IsServedPrime p`（例外的かつ小さい非分裂）と `IsMarked Λ`（Λ の 2 条件）に分ける。

**C2. `HasExceptionalOrbits` は帰結の束** — F4、F5、確認
- 場所：MarkedPrimes.lean:309。8 フィールド全部が `IsExceptional p` の帰結（`IsExceptional.hasExceptionalOrbits` :337 で作る）。うち 6 つは同じファイルの独立の補題と同じ内容：`odd_o₀`（:120）、`ceilLogLifts_le_l₀`（:133）、`m_dvd_orderOf`（:156）、`q_inducedPlace`（:181）、`inducedPlace_neg_pow_mul`（:226）、`star_ne`（:189）、`eq_or_star_iff`（:293）。使うのは MarkOperator.lean:392 の一か所。
- どう直せそうか：構造体をやめて補題を直接使う。

**C3. `DescentPair` に決まる量が入っている** — F4、確認
- 場所：Objects/AuxiliaryPair.lean:172。内訳は 1(c) の表。`numbering` は `FitsParams.numbering_eq` で l から決まり、`weight`・`tamePart` は `u1Char` のもの。`Rows.descentPair`（Objects/Rows.lean:374）では `colsPlus`、`colsMinus`、`numbering` がすべて (ς, w_j) の式。
- `FitsParams` は「あとから合うことを要求する」形で、(l, 対) を別々に与えて一致を仮定している。
- どう直せそうか：パラメータ l と l′（または挿入するブロック）を先に選び、`numbering`・`colsPlus`・`colsMinus` はそこから定義で出す。`weight`・`tamePart` は指標から取り出す関数に。

**C4. `HeckeEdges` は存在の証人の束** — F4、F7、確認
- 場所：Divisibility/HeckeEdges.lean:294。引数 `k p r K hl`、10 フィールド：選ぶ＝`numbering`、`rep`。条件＝`mk_rep`、`rep_mem_integralAbove`。分解の証人＝`origin`、`rationalPart`、`levelPart`、`originBasisChange`。等式＝`rep_mul_edgeStep_eq`、`rationalPart_inv`。等式の中に `b.out`（剰余類の選んだ代表）が入っている。作り方は `nonempty_heckeEdges`（:339）だけ。
- どう直せそうか：「選ぶもの（番号付け、代表、各剰余類の代表）」と「そこから決まる分解」を分ける。`origin` は代表から決まるので関数として定義できる（推測）。

**C5. 主定理の仮定が 12 個並んでいる** — F4、確認
- 場所：HeckeEdges.lean:773 `isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle`。`hW : W = …`、`T`、`hp_nonunit`、`hTp`、`t : ZMod N ≃ Subtype Q`、`hQ`、`hι`、`h_exponent`、`h_size` など。「輪 T が 𝔩 の上の場所と合っている」という一つの内容。
- どう直せそうか：`T.MatchesPlaces l t` のような述語にまとめる。あるいは `markedFrobeniusCycle` を直接引数にする。

**C6. フィールドの数の一覧（確認）**
- `IsSplitLevel`（LiftLawsModuloN.lean:54）：4（全部条件）。`class` だが、`(hS : IsSplitLevel S N)` と明示の仮定としても使う（Columns.lean:431, :450, :486, :552）。
- `LiftLaw`（:304）：2（全部条件）。引数 L, γ。形は良い。
- `CentreSystem`（InsertBlock.lean:42）：5（全部選ぶ）。`IsSeparated`：4（条件）。`IsParam`：3（条件）。形は良い。
- `IsMarked` 4、`IsFullMark` +1、`HasExceptionalOrbits` 8、`DescentPair` 12（＋`LevelPlaces` 7）、`FitsParams` 4、`HeckeEdges` 10。
- `FrobeniusCycle`（ElementaryDivisors/TwistingData.lean:80、対象外）：MarkOperator.lean:339 での構成では 11（データ 5：`p`、`frobExp`、`embedding`、`isEven`、`sqrtPrime`。条件 6：`prime`、`five_le_P`、`sqrtPrime_sq`、`frobenius_congr`、`isEven_succ`、`card_residueField`）。`sqrtPrime` は補助のデータ、`five_le_P` は大きさの条件。
- `IsChainDatum`、`IsWeakChainDatum`（Columns.lean:995, :1036）：`IsAdmissibleCoeffs` の 3 ＋ 1。

### D. 場合分け（F3）

**D1. `CentreSystem.isUp : Bool` と `gridCentres (z : Bool)`** — F3、確認
- 場所：Objects/InsertBlock.lean:50（`true` が up、`false` が down）、:75 `CountsFor`（`if X.isUp c then … else …`）、:297, :316（`h_down : X.isUp c = false`、`h_up : X.isUp c = true`）。Objects/Parameters.lean:536 `gridCentres (z : Bool)` では添字 `ℕ ⊕ ℕ` の左右でも up/down を表し（`isUp := Sum.isLeft`）、`z.toNat` を長さや stem に足している。Objects/Rows.lean:542 `hasGap_gridParam v false 0 0 0`、:761 `gridCentres τ false`、Objects/RowChain.lean:74 `gridWeight true j`。
- どう直せそうか：`inductive CentreKind | up | down`、格子の種類も `inductive Grid | Y | Ytilde`。`false 0 0 0` のような呼び出しが読めるようになる。

**D2. 符号 η = ±1 で k⁺/k⁻ を選ぶ `if`** — F3、F5、確認
- 場所：Objects/AuxiliaryPair.lean:828, :877, :918, :972（`fun η : ℤˣ ↦ if η = 1 then O.colsPlus w else O.colsMinus w`、4 回）。:728 `fockRowSubst`（`if s a = 1`）、:752（`if c = 1`）。
- どう直せそうか：`O.cols : ℤˣ → …`（または符号の型）を一つ定義し、`colsPlus`、`colsMinus` はその値にする。

**D3. `Bool` の引数** — F3、確認
- Objects/Rows.lean:113 `twistModulus (c : ℕ) (b : Bool := true)`（`true` で ϖ^c Q、`false` で ϖ^c）。:70 `HasLogBound u …`（`u` が上界か下界かを選ぶ）。
- Divisibility/MarkOperator.lean:343 `isEven i := decide (inducedPlace (t i) = l)`（`FrobeniusCycle.isEven : … → Bool`。偶＝𝔩 を誘導、奇＝共役を誘導）。HeckeEdges.lean:518, :575（`if T.isEven s then φ else φ.comp conj`）、:521（`if T.isEven s then (p : ℂ) else 1`）。
- どう直せそうか：「偶／奇」は「𝔩 の側／𝔩̄ の側」という名前の型に。

**D4. 印に関する `if` の重なり** — F3、確認
- 場所：Divisibility/ValuationAtNonSplitPrimes.lean:83 `markedIndices`、:91 `neighborExponent`（1、−1、0）、:100 `neighborCharge`、:1000（`if l ∈ L then g l = 1 else ∃ i ≤ 𝔯, …`）。MarkOperator.lean:209 `embeddingToward`（`if inducedPlace σ = l then Φ σ else (Φ σ).comp conj`）。MarkedPrimes.lean:485。
- 何が起きているか：無限素点 τ は「Λ の素点を誘導／Λ の共役を誘導／どちらでもない」の三つに分かれるが、毎回 `placesInducing Λ`、`placesInducingConj Λ` への所属の `if` で書く。
- どう直せそうか：`D.sideOf Λ τ : Side`（`toward | away | none`）のような型を一つ。

**D5. diag(1,…,1,N) を `if i.isLeft` で書く** — F3、F5、確認
- 場所：Objects/LiftLawsModuloN.lean:88、Objects/Columns.lean:170、Divisibility/SetupAtLevel.lean:101、Divisibility/ChainValuation.lean:308（同じ式 `diagGL fun i ↦ if i.isLeft then 1 else if … ∈ S then .mk0 N … else 1` が 4 回）。
- どう直せそうか：`lastDiag (c)`（最後の成分だけ c の対角行列）を一つ定義。

### E. 同じものの二重の定義・ほぼ同じ補題（F5）

**E1. 鎖の作り方が 7 通り** — F5、確認
- `chain`（LiftChains.lean:71）、`TensorChain.lift (fun i ↦ (k i).lift)`（:82 ほか）、`doubleLiftChain`（:150）、`chainOfTensor`（Columns.lean:1021）、`chainCombination`（:911）、`restrictedChain`（:918）、`compositeLift`（:1027）。
- それに応じて同じ内容の補題が並ぶ：`TensorChain.lift_kernelLift_map_omega`（LiftChains:82）と `chain_equivariant`（:140）。`TensorChain.lift_algFormRep_of_map_eq`（:113）、`tensorChainLift_sub_scaling_eq_zero`（CharactersAtLevel:118）、`tensorChainLift_eq_zero_of_ramified`（:141）、`doubleLiftChain_eq_zero_of_ramified`（:166）。`IsJointlyInvariant.sum_chain_eq_sum_kernelProduct`（LiftChains:228）と `chainCombination_eq_sum`（ChainValuation:166）。`gaugeLe_chainCombination`（ChainValuation:224）と `IsWeakChainDatum.gaugeLe_chain`（:258）。`kernelProduct_induction`（LiftChains:288）と `apply_kernelProduct_le_prod_mul`（:304）。
- どう直せそうか：「データのテンソル → 鎖」を一つの線形写像にし、純テンソル版・二つ組版・Ψ の和の版はその特殊化として一か所で定義する。

**E2. 「ノルムは p^o」「共役と違う」が何度も** — F5、確認
- ノルム：`IsExceptional.q_eq_pow_orderOf`（MarkedPrimes:181）、`HasExceptionalOrbits.q_inducedPlace`（:319）、`IsExceptional.card_residueField`（MarkOperator:302）、`IsMarked.markedHalfDegree_spec`（ValuationAtNonSplitPrimes:464、`q = (p^h)²`）。
- 共役と違う：`IsExceptional.star_ne`（MarkedPrimes:189）、`HasExceptionalOrbits.star_ne`（:324）、`IsMarked.isSplit`（:507）。利用側は `(hl_split : star l ≠ l)` を別の仮定として取り続ける（ValuationAtNonSplitPrimes:496, :585, :684, :742, :846）が、`hl : l ∈ Λ` から出る。
- 奇数べきで共役へ：`inducedPlace_neg_pow_mul_of_odd`（:226）、`HasExceptionalOrbits.inducedPlace_neg_pow_mul`（:321）、`IsMarked.inducedPlace_placeOfInt_neg_mul`（:385）、`IsMarked.neg_pow_mul_mem_placesInducing_iff` と `…Conj_iff`（:391, :398）。
- p は M N を割らない：`IsSmallNonsplit.not_dvd_M_mul_N`（:204）、`IsMarked.not_dvd_M_mul_N`（:380）、`IsMarked.notMem_asIdeal`（ValuationAtNonSplitPrimes:370）。

**E3. 素元であること、を三つの付値の書き方で** — F5、F8、確認
- `v_N_eq_exp_neg_one`（LiftChains:394、`Valued.v (N : LocField w)`）、`intValuation_piN`（:405）、`intValuation_piM`（:414、`w.intValuation`）、`IsMarked.valuation_natCast_eq_exp_neg_one`（MarkedPrimes:498、`l.valuation D.E p`）、`IsSplitLevel.v_natCast`（LiftLawsModuloN:60）。HeckeEdges は `hp : l.valuation E p = exp (-1)` を仮定に取る。

**E4. 「分岐した」が二つ** — F5、F6、確認
- `IsSplitLevel.ramified π`（LiftLawsModuloN.lean:230、局所、`ψ − xψ` の形）と `D.ramifiedSourceForms`（Size/ShortColumns.lean:779、大域、スケーリングのべきの和が 0）。橋は `mem_ramified_of_mem_ramifiedSourceForms`（SetupAtLevel.lean:258）。`gaugeLe_compositeLift_at_N` の仮定は後者、`LiftLaw` の補題は前者。
- どう直せそうか：どちらかを定義、もう一方を同値の補題に（今は片方向の含みだけ）。

**E5. 直接のデータの条件を付値で書いた補題が 5 つ** — F5、確認
- LiftLawsModuloN.lean:339 `reduction_comp_eq_lastBasisVector_iff`、:366 `lastRowDatum_apply`、:377 `directDatum_apply`、SetupAtLevel.lean:120 `directDatum_ne_zero_iff`、:141 `directDatum_conj_ne_zero_iff`。:120 は `D.X j` で述べてあるが内容は `IsSplitLevel` の一般論で、LiftLawsModuloN の方に属する。

**E6. `liftAtN` と `schrodingerOpAtN`** — F5、確認
- ValuationAtLevel.lean:305 `schrodingerOpAtN j Ψ := ω(δ_j, δ_{j+1}) ∘ schrodingerOpAt Ψ`、:316 `liftAtN j v := lift ∘ ω(δ_j, δ_{j+1}) ∘ (v に適用) ∘ schrodingerOpAt`。後者は `lift (schrodingerOpAtN j Ψ v)` と同じもの。`LiftLaw` は `liftAtN` で、最終の定理は `schrodingerOpAtN` で述べる。
- 同様に `schrodingerOpAt_directDatum_mem_raises`（:198、標準格子・基点 1）と `schrodingerOpAtN_directDatum_mem_raises`（:541、L_j・基点 δ_j）が同じ評価 `N^(f b)`。

**E7. 「レベル＋剰余の部分群＋指標」の組が四つ** — F5、確認
- (i) `descentResidueLevel`／`residueLevelChar`／`levelGroup`／`levelChar`／`FormV`（AuxiliaryPair.lean:112〜272）。(ii) `lastResidueLevel`／`lastLevelChar`／`lastLevel`／`lowerChainAtLevel`（RowChain.lean:132〜407）。(iii) `levelY`（Rows.lean:424、⊥）。(iv) `principalForms`（Rows.lean:346、`levelOf D.chosenPlace ⊥` と `MonoidHom.comp 1 …`＝自明な指標を合成の形で書いたもの）と `chosenLevel`（LiftChains.lean:469）。
- `chosenGLRep`（AuxiliaryPair:278）と `principalRep`（Rows:352）も同じ `levelRep` の作り。`LevelPlaces.ChosenGL r`（AuxiliaryPair:90）と `D.chosenGL`（LabelsAndIndexTypes.lean:334）は同じ群の二つの名前。
- Q での放物型の向きも二通り：`rangeParabolic u`（AuxiliaryPair:117、「残りの基底の張る空間を保つ」「opposite parabolic」）と `parabolic (blockNumber m)`（RowChain:138、「block upper triangular」）。

**E8. 同じ式のくり返し** — F5、確認
- Objects/AuxiliaryPair.lean：重さ `-((Fintype.card n / 2 : ℕ) + O.weight w)` が 6 回（:874, :878, :919, :949, :966, :973）、`fun _ ↦ negCount O.signs` が 7 回以上。符号も場所で変わる（`FitsParams` :708 は `+ O.weight`、joint harmonic は `-(… + O.weight w)`、`Rows.descentPair` は `weight := -liftWeight`）。
- `mixedWeight n O.colsPlus O.colsMinus` と `O.columnCount`（同じもの、:225）が混ざる（:325, :355, :363 は展開した形、:802 以降は `columnCount`）。
- `levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)` と `O.levelGroup`（同じもの、:210）が混ざる（:266, :280 は展開した形）。
- Objects/RowChain.lean：`∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex, …` が 10 回以上。`LevelReductionsY`（Rows:435）と同じ型を展開して書いた所もある（RowChain:134）。
- Divisibility/ValuationAtNonSplitPrimes.lean：`algFormRep D.columnCount (D.lastEntry e)` が 20 回以上、`(D.liftKernel ϑ e).lift (D.translateDatum x e)` も同様。`IsWeakChainDatum ϑ Ψ`、`hQ`、`hΛ`、`hl`、`hl_split` の 5 つ組の仮定が 7 つの定理で同じ。
- どう直せそうか：`O.weightV w`、`D.heckeAt l e i`、`D.liftBy ϑ x e` のような略記と、`variable` での共通の仮定。

**E9. 小さな重複** — F5、確認
- RowChain.lean:96 `isArrow_datumY`（連言）と :109, :117（その左右の成分）。
- RowChain.lean:142 `mem_lastResidueLevel` と :150 `eq_one_of_mem_lastResidueLevel`（その左側）。
- RowChain.lean:246 `formRep_lowerChainUpTo_eq_lowerChainUpTo_smul`（j ≤ m）と :327 `algFormRep_lowerChain`（j = m、代数的な形式として）。`lowerChainUpTo`／`lowerChain`／`lowerChainAtLevel` の三つ。
- LiftLawsModuloN.lean:728, :751, :780（鏡＝Up∘直接、鏡＝γ•直接∘Up、Up∘直接＝γ•直接∘Up。三つ目は前の二つを等号でつないだもの）。
- AuxiliaryPair.lean:217 `residueBlockDatum`、:497 `identityBlockIndicator`、:520 `residueBlockDatum_eq_sum`：同じ条件（M で包含の行列）を三回書いている。
- AuxiliaryPair.lean:463〜488：`twistResidue_inl/inr`、`reduceFamily_twistResidueLift`、`reduceAt_twistResidueLift_inl/inr` の 5 つ（`rfl` か 2 行）。

### F. 名前と記号（F6）

**F1. `Λ`** — F6、確認：LiftLawsModuloN.lean:91 では `[Λ : IsSplitLevel P N]`（型クラスのインスタンスの名前。`Λ.reduction`、`Λ.diagNInv`、`Λ.mirabolic`）。MarkedPrimes 以降では `Λ : Finset (FinPlace D.E)`（印の付いた素点の集合）。同じクラスのインスタンスは Columns.lean では `h`、`hP`、`hS`、`_h`。ValuationAtLevel.lean は両方を扱うファイルで、たまたま `Λ` は出ないが `IsSplitLevel` のものは `(P := D.nonInducedPlaces)` で渡している。

**F2. 「印（marked）」が三つの意味** — F6、確認：(i) 印の付いた格子 (L, ε)（LiftLawsModuloN.lean:10。N での話）。(ii) 印の付いた素点の集合 Λ（MarkedPrimes.lean。p ≠ N での話）。(iii) 印の付いた添字 `markedIndices`（ValuationAtNonSplitPrimes.lean:83、J(𝔩) ⊆ 基底の添字）。互いに関係がない。

**F3. 「chosen」** — F6、確認：`LevelPlaces.chosenPlace`（フィールド、M の場所）、`D.chosenPlace`（関数）、`D.ChosenPlace i`（型）、`D.IsChosen`、`chosenLevel`、`chosenGroupOrder`、`chosenGL`／`ChosenGL`、`chosenIdele`、`chosenEquiv`（これは `Nonempty.some` で「選んだ全単射」）。一方 docstring では「a chosen element of K₀」「chosen representatives」「the chosen embedding ιₚ」「chosen joint harmonics」「a chosen scaling」と、「任意に一つ選んだ」の意味でも使う。固有名としての「選ばれた場所」（piM を割る場所）と区別が付かない。

**F4. `M`、`N`、`P`、`Q`** — F6、確認
- M：場所の集合（AuxiliaryPair の docstring「places of M」「M²Q」）／`D.M = p₀p₁ : ℕ`／「M the principal level」（ValuationAtLevel.lean:555）／加群 `M : Type*`（LiftChains.lean:61）／行列 `M`（SetupAtLevel.lean:120、RowChain.lean:189）／格子 𝖬_j。
- N：レベルの素数 `D.N`／フロベニウスの輪の文字数 `N`（MarkOperator.lean:59、HeckeEdges.lean:502、同じ docstring の中で「N a (P^(-2r) + …)」）／添字の型 `N : Type`（AuxiliaryPair.lean:1099）／`N : E`（PoincareMap.lean:128）。
- P：`P : Parameters`／`P : Finset (FinPlace E)`（IsSplitLevel）／`P = p^frobExp`（MarkOperator の docstring）／性質 `P j g v`（LiftChains.lean:288）。Columns.lean:68 では `{P S : Finset …}` と `Parameters` の P が同じファイルに出る。
- Q：ϑ の場所の集合 `ϑ.Q`／述語 `Q : D.Φ → Prop`（HeckeEdges.lean:615, :775）／命題 `Q`（LiftLawsModuloN.lean:350）。

**F5. `r`、`n`、`k`、`t`、`h`、`π`、`Φ`、`ψ/Ψ`、`ω`、`θ/ϑ`** — F6、確認
- r：`D.r`（W の階数）／ヘッケの指数 `r`（HeckeEdges の `blockScaling E q p r`）／指数の列 `r j`（ChainValuation.lean:227）／𝔯 = `ceilLogLifts`／添字の型 `r`（AuxiliaryPair）／係数 `r`（ChainDatumExpansion の docstring）。
- n：`D.n j`（階数）／型 `n`。AuxiliaryPair では前半が「r が W、n が V」、後半の節（:434）は「n が W、n′ が V」と断って入れ替わる。
- k：`D.k`／核の列 `k j`（LiftChains）／整な行列 `k`／指数 `k`（`detCharAt χ k`）／k⁺, k⁻。
- t：`D.t`／線形形式 `t`（PoincareMap）／作用素の列 `t j`（ChainValuation）／場所の列 `t i`（MarkOperator）／並進 `t`（ChainDatumExpansion）／テンソル `t`（LiftChains）。
- h：隙間 h = `D.gap`（Rows、InsertBlock）／`markedHalfDegree`（ValuationAtNonSplitPrimes:641）／列の高さ h／インスタンスの名前 `h`。Rows.lean:380 では高さを表す束縛変数に `gap` という名前を使っている（docstring が「the bound variable `gap` below」と断っている）。
- π：`D.piN`／表現 `π : Rep`（LiftLawsModuloN、AuxiliaryPair:278）。ValuationAtLevel.lean の docstring は「primes dividing π」と `formRepAtN` の両方を使う。
- Φ：`D.Φ`（無限素点の型）／`Φ σ`（CM 型の選ぶ埋め込み）／データ `Φ : ∀ j, S j`（LiftChains、ChainValuation）／joint harmonic `Φ w`（AuxiliaryPair:964）。
- Ψ：鎖のデータ（並進の組の上の有限台の関数）／Σ_N での行列の関数（ValuationAtLevel.lean:306）／ブロックのデータ Ψ_bl、Ψ¹。ψ：tame 指標 ψ_w／加法的指標 ψ_N／ベクトル ψ。
- ω：ヴェイユ作用／`D.chiMLocal`（Rows.lean:417 の docstring「ω_w^j ψ_w」）。
- ϑ（tame 指標・ひねり）と θ（実数、MarkOperator.lean:64）。`ϑ : D.TameChar` と `ϑ : D.Twist` がファイルで違う（`ϑ.toTameChar` の変換が入る：ValuationAtNonSplitPrimes.lean:488, :950）。

**F6. 「レベル」** — F6、確認：レベルの素数 N（「the level N」）／部分群（`levelX`、`levelGroup`、`chosenLevel`、`lastLevel`、`levelY`）／「level places」（M と Q）／`IsSplitLevel`（場所の集合の性質）／「the principal level M」／「the level `ϑ.normQ` of the twist」（ValuationAtNonSplitPrimes.lean:367。Rows では「modulus Q」、ほかでは「the norm of ϑ.Q」）。

**F7. 接尾辞 `N` と場所の集合の名前** — F6、確認
- `liftAtN`、`schrodingerOpAtN`、`formRepAtN`、`liftCharAtN` の「AtN」は「Σ_N で」。`diagN n S`、`diagNInv` は「diag(…,N)」。`diagPointN j` は「`diagPoint j` を S = piNPlaces で」、`dualPointN` も同様。`piNPlaces` は「π（piN）を割る場所」。
- `nonInducedPlaces`：名前は「誘導されない」だが中身は「誘導された素点の共役」。docstring の記号は Σ_N。
- 二つの半分 Σ_N と piNPlaces が同時に現れ（Columns.lean の `P` と `S`、ValuationAtLevel.lean:369 `gluedFactor` は `Σ_N \ piNPlaces` と `piNPlaces` に分ける）、どちらの基底で書いているかが式から読みにくい。

**F8. 添字のずれと指標の名前** — F6、確認
- `liftKernel ϑ j` は X_j → X_{j+1} で指標は `chainChar ϑ (j+1)`。RowChain では `liftY ϑ j` を「Lift j + 1」と呼ぶ。CharactersAtLevel.lean:43 は「ν_j は、j ≥ 1 について X_{j−1} → X_j の持ち上げの指標」。
- `liftChar ϑ j`（降下の対、「μ_j⁰ϑ」）、`chainChar ϑ j`（「μ_j⁰ϑ^j」）、`untwistedLiftChar`、`liftTamePart ϑ j`、`chainTamePart ϑ j := liftTamePart (ϑ.pow (j+1)) (j+1)`（Rows.lean:455）。「lift」と「chain」の使い分けの規則が名前から読めない。
- `piM` を「π̄₀π̄₁」、`piMBar` を「π₀π₁」と書く（Rows.lean:13）。名前の Bar と記号の横棒が逆。

**F9. ファイル名・名前空間・節の名前** — F6、確認
- `AuxiliaryPair.lean` の中身は `DescentPair`。「auxiliary pair」という語は本文に無く、節の名前 `AuxDatumLaw` に残るだけ。
- `Rows.lean` は「Y_j と W_j の空間」、`Columns.lean` は「鎖のレベル・データ・合成持ち上げ」と N での貼り合わせ、`RowChain.lean` は Y の側の鎖。X の側＝Columns、Y/W の側＝Rows という対応は冒頭の docstring にしか無い。`Rows.lean` の先頭は `Shape.besselIndexEquiv`。
- HeckeEdges.lean は全体が `namespace New.Columns`（`valuationRingAt`、`localGL`、`blockScaling`、`HeckeEdges` など、列とは関係のない一般論も）。節の名前は `TwistedHeckeType`。
- LiftChains.lean の後半（:357〜）は「選んだ場所・群の位数・自由なレベル・指標の位数・大きさの評価」で、鎖とは別の話。
- Columns.lean:92〜 は `Seesaw.poleColumn` など `Seesaw` の名前空間のものを定義。
- ChainDatumExpansion.lean の節の名前 `GoodDatumDefs`（Columns.lean）と「chain datum」。

**F10. 「lift」「kernel」「weight」「numbering」「rep」** — F6、確認
- lift：テータ持ち上げ（`liftKernel`、`liftY`、`thetaLift`）／剰余から整数への持ち上げ（`liftFn`、`liftGL`、`liftResidue`、`twistResidueLift`、`firstBlockLift`、`integralMatrixLift`、`conjugatedMatrixLift`）／`TensorChain.lift`。
- kernel：`Kernel`（テータ核）／`typeKernel`（離散系列の核）／`conjKernel`／「cusp kernel」／`LinearMap.ker`。
- weight：`DescentPair.weight`（指標の重さ）／`D.weight`（κ）／最高ウェイト (κ, e)／`gridWeight`／「b the weight」（ValuationAtLevel の docstring。`D.b` は「`D.weight` が bPlaces で取る値」＝ColengthAtLevel.lean:244）／`ParamsCorrespond` の「weights」（γ, γ′）／`tableauWeight`／`staircaseWeight`。
- numbering：`DescentPair.numbering : r → ℕ`／`HeckeEdges.numbering : n ≃ Fin k`／`basisNumber`／`blockNumber`。
- rep：`HeckeEdges.rep`（代表）／`chosenGLRep`、`principalRep`、`formRepAtN`（表現）。
- raises：`Kernel.raises d d′ c` は「ゲージを高々 c 倍にする」。c > 1 の損失（`N^(f b)`）にも c < 1 の利得（`p^(-divisibilityBound)`、ValuationAtNonSplitPrimes.lean:72）にも使う。`liftLoss` も負になりうる式（`𝔯·∑lowColumns − divisibilityBound`）。

**F11. 降下と持ち上げの向き** — F6、確認：`normalizedDescent`（V → W、AuxiliaryPair.lean:371）、`thetaLift`（W → V、別フォルダ）、`conjKernel`、`lift … .swap`。`normalizedDescent_eq_smul_star_lift_swap`（:1048）が関係を言うが、「降下＝持ち上げの随伴」という一言が定義の側に無く、`thetaLift` が別のフォルダ（Determinant/Norms）にあるので、このファイルだけ読むと対になる写像が見えない。

**F12. `paramW` と `paramY 0`** — F6、推測：PoincareMap.lean の `principalForms (D.spaceY 0)` は型 `typeKernel D.paramW s`（Rows.lean:346）、`integral_mul_poincareAt`（:215）の z は `star (typeKernel (D.paramY 0) (D.signsY 0))`。Y₀ の上の同じパラメータに二つの名前があるように見える（等しいことは確かめていない）。

### G. 数の型（F8）

**G1. 損失の指数が ℕ・ℤ・ℝ を行き来する** — F8、確認
- `heckeScalingExponent : ℕ`、`transferExponent : ℕ`、`liftLoss : ℝ`、`loss : ℝ`、`divisibilityBound : ℝ`。ValuationAtNonSplitPrimes.lean:313 は `p ^ (∑ l ∈ Λ, heckeScalingExponent l + liftLoss Λ j)`（実数べき）、:1004 は `(D.transferExponent p - heckeScalingExponent l.val : ℝ)`、:829 は `(p : ℂ) ^ ((transferExponent : ℤ) - (… : ℕ))`（整数べき）、:661 `heckeTransferQuotient` は ℕ の割り算、:948 は `p ^ A / p ^ ν`（複素数の割り算）。
- ValuationAtLevel.lean は `D.N ^ (D.f * D.b)`（自然数べきを実数に）だが、証明では `rpow` に直して足している（:608）。
- どう直せそうか：損失は「指数」（実数か整数）として持ち、`p ^ ·` は最後に一度。`raises` を指数で述べる版を作る。

**G2. 「p のべきを失う」の表し方が四通り** — F8、確認：`‖ιₚ c‖ ≤ N ^ k`（実数のノルム）／`v x ≤ exp (-1)`（`WithZero` の付値）／`GaugeLe d c φ`・`raises d d′ c`（ゲージ、実数）／`ColengthDvd M N (p ^ l)`・`IsOntoUpToColength … (c : ℝ)`（余長）。`IsOntoUpToColength` は実数 c と自然数 l を `∃ l ≤ c` でつなぐ。

**G3. 切り捨ての引き算・割り算** — F8、確認：`(D.m - j + 1) / 2`（Rows.lean:170）、`D.t / 2`・`D.r / 2`（ℤ、Rows.lean:381, :812）、`.toNat`（「正の部分」、Rows.lean:380〜384）、`targetParameter τ (gap - 1)`（ℕ の引き算、gap = 0 のとき添字 0）、`Fintype.card n / 2 : ℕ`（AuxiliaryPair.lean:708）、`orderOf … / 2`（`markedHalfDegree`、ValuationAtNonSplitPrimes.lean:460）、`D.f * D.m * D.n D.m / 2`（ChainDatumExpansion.lean:202）、`card n' - card n`（InsertBlock.lean:278）。
- Rows.lean:805 の docstring は「u = m − j + w_j − (r − 1)/2」、:821 は「u = m − j + w_j − ⌊r/2⌋」、式は `D.r / 2`。r が奇数なら同じだが、docstring 同士が違う書き方。

**G4. ZMod N の値を局所体で読む** — F8、確認：`residueOverN y := adeleOfLocal P fun w ↦ (y w).val / N`（LiftLawsModuloN.lean:66）、`reduction_eq_iff`（:109、`(x − (c w).val)/N` が整）。`residueEquiv`（:95）で剰余体と `ZMod N` を同一視。

**G5. 係数の型** — F8、確認：`gluedFactor : ℂˣ`、`upCommutationFactor : ℂˣ`、`gluedDoubleLiftChainFactor : ℂ`（`#(primitiveVectors) •` の nsmul を含む）。`chainTransferCoeff : embValRing`、`heckeTransferCoeff : ℂ`（整であることは j < m のときだけ別の主張）。

### H. そのほか

**H1. 添字が ℕ 全体で、m より先はごみ** — 読みにくい構造、確認
- `Translations := ∀ j : ℕ, …`、`chain`、`classPoints`、`kernelProduct`、`IsJointlyInvariant`（`∀ j ≥ m, a j = 1`）、`spaceY j`（j ≥ m は標準）、`indexEquivY`、`LiftLaw` の鎖（LiftLawsModuloN.lean:855）。「`j < m` のとき」という仮定が多くの主張に付く。
- 二重持ち上げの添字が `2 * i + 1 + 1`、`2 * (i + 1)`、`2 * i + 2`、`2 * (D.ϱ + 1)`、`D.m` と書き分けられ、`restrictToYOfEq`（Columns.lean:1009）や `compUpTo (M := fun i ↦ π (2 * i))`（LiftLawsModuloN.lean:911）のような橋が要る。m/2 は `D.ϱ + 1`、ϱ+2 は `D.ϱ + 1 + 1`。
- どう直せそうか：m = 2(ϱ+1) を定義の側で固定し、鎖を「二重持ち上げ ϱ+1 個」として型で持つ。

**H2. 一般論と D の話が同じファイルにある** — 確認
- LiftChains.lean（前半は一般の塔、後半は D の選んだ場所と大きさ）、Columns.lean の 1〜600 行（`IsSplitLevel` の一般論。LiftLawsModuloN.lean の続き）、HeckeEdges.lean の前半（格子と辺の一般論）、SetupAtLevel.lean:120（一般論の補題が D の名前空間に）。MarkOperator.lean:59, :113 は一般の `FrobeniusCycle T` と D を混ぜた主張。

**H3. docstring と中身が合わない所** — 確認（「Rewritten from」は除く）
- Divisibility/ColengthAtLevel.lean:14「The case of monomials, which is not used later, comes first as a model」：そのような内容は無い。:32〜36 に空の `namespace New … end New` が残っている。
- Divisibility/ChainValuation.lean:11「and describes the values of source forms」：`section SourceValues`（:409〜419）は空。
- B1 に挙げた、定理の文が付いた定義。
- Objects/AuxiliaryPair.lean:409 `rankDiff (_ : DescentPair E r n)`：引数を使わない（型だけで決まる）。
- Objects/AuxiliaryPair.lean:411 `liftHeckeRoot`：docstring「q^{1−n+r/2} υ(ϖ_w)^{r−2r₋}」、定義 `(O.charW.frobValue r w * q^(rankDiff − 1))⁻¹`。q の指数 r/2 が `frobValue` に入っているかどうかは未確認（推測：入っている）。
- Objects/LiftChains.lean:423 `chosenGroupOrder` の docstring「GL (r t) … for the rank r = D.r and t = D.t = 5 r」：定義は `GL (Fin (D.r * D.t))`。「D.t = 5 r」の r が何かは読み取れなかった。
- Divisibility/ValuationAtLevel.lean:555：docstring に「M the principal level」が出るが、主張に M は現れない（`IsChainDatum` の中）。
- Objects/Rows.lean:805 と :821（G3 に書いた）。

**H4. 証明が定義の中に入っている** — 確認：`heckePolyOnForms`（AuxiliaryPair.lean:383、`restrict` の証明）、`thetaLift`（`codRestrict` の証明）、`scaledHeckeOperator`（MarkedPrimes.lean:534）、`besselPeriod`（PoincareMap.lean:159、可積分性と線形性）、`liftKernel`（Columns.lean:885、`by obtain … exact`）、`markedFrobeniusCycle`（MarkOperator.lean:334）。「保つ」「可積分」を先に補題にして、定義は式だけに。

**H5. 順序に依る積** — 確認：`datumTransfer`（ValuationAtNonSplitPrimes.lean:954）と最終の定理（:1092）は `List Λ` の積、`Λ.attach.toList`（順序は選択）。作用素が可換なら `Finset.noncommProd` か、可換性の補題と `∏`。

**H6. F2（名無しの定数の `∃`）はこの範囲にはほとんど無い** — 確認：定数は `gluedFactor`、`upCommutationFactor`、`liftTransferCoeff` などと名前が付いている（その代わりに B1・B2 の形になっている）。`LiftLaw` の γ は引数。残る `∃` は構成の存在（`exists_space_isStd_of_le_and_gram_eq_of_lt` Rows.lean:186、`exists_mul_dualPointN_mem_integralAbove` ColengthAtLevel.lean:117、`IsMarked.exists_eq_mul_neighborDiagonal_mul` ValuationAtNonSplitPrimes.lean:183、`exists_edgeStep_eq`・`exists_schur_eq_symPowMatrix`・`exists_weylIndex_equiv`・`exists_schur_eq_map` HeckeEdges.lean:255, :594, :615, :656、`exists_GL_smul_lastBasisVector` LiftLawsModuloN.lean:606）。HeckeEdges の三つの `exists_…`（基底の対応 ψ、J、行列 m）は、同じ対応を別々に `∃` している可能性がある（推測）。

---

## 3. ファイルごとの読んだ範囲

| ファイル | 読んだ範囲 |
|---|---|
| Objects/LiftChains.lean | 全部の定義と主張を読んだ（証明は `classAut_eq_bot_of_le_levelOf_chosenPlace` と二つのインスタンスのみ） |
| Objects/AuxiliaryPair.lean | 全部の定義と主張を読んだ |
| Objects/LiftLawsModuloN.lean | 全部の定義と主張を読んだ |
| Objects/PoincareMap.lean | 全部の定義と主張を読んだ |
| Objects/Columns.lean 1〜600 行 | 全部の定義と主張を読んだ。600 行以降は `levelX`、`liftKernel`、`Translations`、`translateDatum`、`chainCombination`、`restrictedChain`、`gluedDoubleLiftDatum`、`IsChainDatum`、`compositeLift`、`IsWeakChainDatum` の定義だけ確認 |
| Objects/Rows.lean | 全部の定義と主張を読んだ |
| Objects/RowChain.lean | 全部の定義と主張を読んだ |
| Objects/InsertBlock.lean | 全部の定義と主張を読んだ |
| Objects/CharactersAtLevel.lean | 全部の定義と主張を読んだ |
| Divisibility/HeckeEdges.lean | 全部の定義と主張を読んだ |
| Divisibility/MarkOperator.lean | 全部の定義と主張を読んだ |
| Divisibility/MarkedPrimes.lean | 全部の定義と主張を読んだ |
| Divisibility/ValuationAtNonSplitPrimes.lean | 全部の定義と主張を読んだ |
| Divisibility/ChainValuation.lean | 全部の定義と主張を読んだ |
| Divisibility/ChainDatumExpansion.lean | 全部の定義と主張を読んだ |
| Divisibility/ValuationAtLevel.lean | 全部の定義と主張を読んだ。証明は `schrodingerOpAt_directDatum_mem_raises`、`gluedDoubleLiftChainFactor_spec`、`gaugeLe_compositeLift_at_N` |
| Divisibility/ColengthAtLevel.lean | 全部の定義と主張を読んだ。証明は `upIntegralExponent_spec` |
| Divisibility/SetupAtLevel.lean | 全部の定義と主張を読んだ |

確かめていないこと（本文で「推測」「未確認」とした所のまとめ）：
- 上の 4 つ以外の証明の本体。したがって A2〜A6 の数の出どころは docstring と主張からの読み取り。
- A4 の「ℓ¹ ノルムの上界が個数の上界の二乗ぶん緩い」「exp(x^60) の出どころ」。
- B3 の「Up は mirabolic で不変なベクトルの上で持ち上げの選び方に依らない」。
- C4 の「`origin` は代表から関数として決まる」。
- F12 の「`paramW` と `paramY 0` が等しい」。
- H3 の `liftHeckeRoot` の docstring と定義の一致、`chosenGroupOrder` の docstring の意味。
- 担当外の定義（`IsExceptional`、`loss`、`transferExponent`、`divisibilityBound`、`Kernel.raises`、`GaugeLe`、`ColengthDvd`、`IsOntoUpToColength`、`IsAdmissibleCoeffs`、`LevelPlaces`、`FrobeniusCycle` の冒頭、`gridCentres`、`thetaLift`）は定義の本文だけ読んだ。`IsBlockRule`、`ParamsCorrespond`、`IsJointHarmonic`、`IsEdge`、`IsArrow`、`Kernel` 構造体、`FrobeniusCycle.elementary_divisors` は読んでいない。
