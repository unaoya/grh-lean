# UpperBound/Kernels と UpperBound/ElementaryDivisors のリファクタリング候補（調査報告 2）

対象は `/Users/sugakubunka/LEAN_Projects/grh-lean/grh-snapshot/src/New/UpperBound/` の `Kernels/`（3 ファイル）と `ElementaryDivisors/`（10 ファイル）。ソースは書き換えていません。場所はすべて `UpperBound/` からの相対パスと、元ファイルの行番号です。

読み方：13 ファイルすべてについて、モジュールの docstring、すべての定義・構造体（本体まで）、すべての定理・補題の docstring と主張（結論まで）を読みました。証明の本体は、Kernels の 2 ファイル（`DefiniteKernelSize`、`ThetaLiftGauge`）と `JetConjugatesAndBounds` の前半は全部、そのほかは下に「証明を見た」と書いた所だけです。「確かさ」は各候補の末尾に書きました。

---

## 1. 筋のまとめ

### 1.1 ElementaryDivisors：主定理が言うこと

**主定理** `New.FrobeniusCycle.elementary_divisors`（ElementaryDivisors/ElementaryDivisorTheorem.lean:1206）。

- 舞台：`W` は剰余体が `q = P^N` 元の局所環、`O` は標数 0 の付値整域で素数 `p` が単元でないもの。`T : FrobeniusCycle N W O` は「フロベニウスの輪」（下）。`X` は有限集合（格子の軌道の代表）、`𝓔 : EdgeCoordinates W O k r X H` は「`x ∈ X` に入る辺」の座標（辺は `X × (GL_k(W) / parahoric)` で番号づけ）。
- 作用素：`T.edgeHeckeOperator n J 𝓔`（:782）は関数 `F : X → O^I`（`I ≃ 単項式 × H`）に対し、`x` での値を「`x` に入る辺 `e` すべてについて、始点 `origin e` での値を `(ρ(g_e) · p^depth · ρ(g'_b))ᵀ ⊗ transition e` で運んだものの和」にする。`ρ = T.letterRep n` は `GL_k(W)` の、各文字で次数 `n` の形式への表現。
- 主張：`Y ∘ f = f ∘ A`（`A` は上の作用素、`f : (X → O^I) → M` は線形）で、大きさの条件 `IsLargeDegree k n r θ`（`0 < r ≤ k/2`、`0 < θ ≤ 1`、`n^4 ≤ q`、`(N k log q / θ)^5 P^{3r} ≤ n`）があれば、`Y` は `L = im f` を保ち、任意の `m` について `Y L + p^m L` の `L` での余長は `p^l` を割る。ここで `l ≤ (3 c_div + θ m) · |X| · |I|`、`c_div = T.divisorConstant k n r = N n (P^{-2r} + r²/(kP))`。
- 読み方：`A` の単因子の指数は、割合 `θ` の例外を除いて、平均で `3 c_div`（次元あたり）以下。例外の `θ` 割は `p^m` で打ち切られるので `θ m` だけ払う。「余長が割る」（`New.ColengthDvd`、Reduction/Lattices/Colength.lean:38）は、`O` が離散でなくても使える長さの代用。長さでの言い換えが `elementary_divisors_length`（:1272）。

**証明全体のどこで使われるか**（ここは担当外なので、モジュール docstring と grep で確かめただけ）：
- Divisibility/HeckeEdges.lean:868 が、印のついた素点 `l`（`p` の上）での正規化したヘッケ作用素 `scaledHeckeOperator` を辺のヘッケ作用素と同一視して、この定理を当てる。
- Divisibility/MarkOperator.lean:64, :434 が、`k = D.k`、`n = D.a`、`r = D.ceilLogLifts p`、`θ = 1/(m² f)` で `IsLargeDegree` を確かめ（仮定は `13 ≤ p < x₁` など）、`3 c_div ≤ 12 a ℓ / (m p)`（:116）に直す。
- Divisibility/LocalDivisibility.lean:333–342 が、`IsOntoUpToColength.prod` で素点ごとの結果を掛け合わせる。前回の報告の候補 25 にある `12 * heckeScalingExponent l / (m p) + 1/(m² f) * collisionExponent p` の二つの項は、それぞれこの定理の `3 c_div` と `θ m` の姿。
- MarkOperator のモジュール docstring によれば、使い道は「例外的な素数 `p`（`IsExceptional`、`x₁` 未満、虚二次体で分解しない）で、a-場所の相手がまた a-場所になるとき、テータ持ち上げ一回につきヘッケ作用素を一回使って整除性を保つ。その費用（余長）が小さい」こと。フロベニウスの輪は、`l` かその共役を誘導する a-場所が `-p^{o₀}` の作用で一つの軌道になることから作る。

### 1.2 「フロベニウスの輪」「欠損」「Pieri の錐」

**フロベニウスの輪**（`New.FrobeniusCycle N W R`、ElementaryDivisors/TwistingData.lean:80）。素数 `p`、指数 `frobExp`（`P = p^frobExp`）、`ℤ/N` で番号づけた環準同型 `embedding s : W → R`（「文字」）、各文字の偶奇 `isEven s`、`R` の中の `√p`（`sqrtPrime`）。条件は `embedding (s+1) ≡ (embedding s)^P mod p`、偶奇が交互、`W` の剰余体が `P^N` 元、`P ≥ 5`。`g ∈ GL_k(W)` は、変数 `x_{b,s}`（`b < k`、`s ∈ ℤ/N`）の多項式に、偶数の文字では `ι_s(g)`、奇数の文字では `ι_s(g^{-T})` で作用する（`letterMatrix`、`polyAction`、係数ベクトルへの作用が `letterRep`）。つまり「フロベニウスでねじった `Sym^n(std) ⊗ Sym^n(std^∨) ⊗ …` を輪に並べた表現」。

**深さ**（`depth`、TwistingData.lean:159）。ブロックの切れ目 `r` に対し、変数 `(b,s)` が「深い」のは、`s` が偶数で `r ≤ b`、または `s` が奇数で `b < r`。単項式の深さは深い変数についての次数。辺に合わせた基底では、辺の「中間の格子」（halfway lattice）の基底が `w^{-depth β} z^β`（`w = √p`）になる（Edges.lean の `depthScaling`）。

**欠損**（defect。`defectWeight`、TwistingData.lean:170）。根 `(a, a')` と文字 `i` を決めると、変数に実数の重みがつく：文字 `s` の二つの変数 `Y_s = rootVar a a' s`、`X_s = rootVar a' a s`（偶数の文字では `Y_s=(a',s)`、`X_s=(a,s)`。奇数で逆）に `±P^{(s-i) mod N}/(q-1)`、さらに `Y_i` に `+1`。単項式の欠損はこの重みつき次数。`permStep` で書くと、`β = ±(P ν(·,s+1) − ν(·,s))` のとき欠損は `β(Y_i) − (ν(a,i) − ν(a',i))`（`defectWeight_dotProduct_permStep`、DefectCount.lean:572）。

**根の補題**（`defect_nonpos_of_extreme_term`、RootLemma.lean:946）。`SL₂(W)` を行・列 `a, a'` に置いたものによるすべての平行移動の中で「`w` 進の位数 ＋ 重み」が最小の項は、欠損 `≤ 0`。証明は、補助の一変数多項式の次数（無限遠での展開）と、`q` 個の有限点 `t = ι_i(r)` での零点の位数（有限点での展開）をくらべる（`stepanov_count`）。

**Pieri の錐**（`pieriCone v P`、PieriCone.lean:68）。`ν : Fin k × ℤ/N → ℝ` で、偶数の文字 `j` では `P ν(b+1, j+1) ≤ ν(b, j)`、奇数では `ν(b+1, j) ≤ P ν(b, j+1)`（＝ `ν` と「`P` 倍してずらした `ν`」の交錯の片側）。`permStep v P 1` で写した先では「すべての単純根 `(b,b+1)`・すべての文字で欠損 `≤ 0`」（`defectCone a 0`）と同じ（`permStep_mem_defectCone_iff`、DefectCount.lean:1003）。体積：スラブ（各文字で次数が `[D_s − 1, D_s]` の非負ベクトル）の中で錐が占める割合は `∏_{l<k} (q−1)/(q^{l+1}−1)`、つまり旗の個数の逆数（`prod_mul_volume_real_inter_degreeSlab`、PieriCone.lean:518）。

**欠損の数え上げ**（DefectCount.lean:1041 `index_mul_finrank_defectConditions_le`）。「ブロック対角の平行移動がすべて、根 `(a,a+1)` の欠損 `> 3t` の項を持たない」形式の空間 `defectConditions n a a' ⊥ (3t)` の次元 × パラホリックの指数 ≤ `(1+θ)` × 単項式の個数。作り方：変数に `x^m`（`m = q^j`）を代入して束ね（`powerPacking`）、高さ最小の項を旗の代表での平行移動から取り（根の補題で他の単純根の欠損 `≤ 0`）、整数ベクトルでずらして Pieri の錐に入れ、格子点の数 → 体積、にする。

### 1.3 主定理の証明の組み立て（ElementaryDivisorTheorem.lean のモジュール docstring と主張から）

`A` は、`b`（辺と双対の辺のペアリングの重み、`IsEdgePairing`）を掛けたベクトルの上で
`M ⊆ M_all ⊆ M_edge --Add--> 𝒩 ⊆ M°`
と分解する（`IsEdgePairing.edgeHeckeOperator_regroup`、:842）。`M` は格子の上の整な関数、`M_all` は「辺の関数で始点だけで決まるもの」（`originFunctions`）、`Add = pairingMap` は辺の上の値を双対の辺の関数とペアにして足す写像。

1. 両端 `M ⊆ M_all` の余長は小さい：`det d ∣ w^{|X|·⌊c_div·#単項式⌋}`（`IsLargeDegree.exists_basis_det_dvd`、:921）。もとは Edges.lean:565 と Depth.lean:803 `sum_finrank_deepForms_le`（「すべての平行移動が深さ `≥ δ` の項しか持たない形式」`deepForms` の次元の和 ≤ `c_div` × 単項式の個数）。これを辺と双対の辺で二回使い、`w² = p` なので合わせて `p^{c_div·…}`（**3 c_div の 1 つ分**）。
2. `Add` には近似の逆 `Inv = nearInverse u Av b' R'` がある：`Add·Inv ≡ p^{2Nc₀}` mod `w^c`（`IsEdgeCondition.pow_dvd_mul_sub_smul_one`、:993）。`Av`（平均、AveragingMap.lean:633 `defectAverage`）は「値が欠損の条件を満たし、`allEdgesForms` とのペアリングでは `p^{Nc₀}` 倍と mod `w^c` で同じ」行列。`c₀ = multinomialExponent k = k² log_p q`、`c = congruencePrecision k = 5Nc₀`。`p^{2Nc₀}` を次元の数だけ払うのが **3 c_div の残り 2 つ分**（`N c₀ ≤ c_div`、:565）。
3. 条件を満たす値は剰余体で `S = defectConditions … ⊥ (3c*)` に落ち、`dim S ×` 辺の数 `≤ (1+θ) ×` 単項式の数（1.2 の数え上げ）。中山の補題で、`Add(M_all)` と高々 `θ·dim` 個の追加の生成元で `p^{2Nc₀}𝒩` を張る（:1046）。追加の生成元 1 個につき `p^m` を払うのが **θ m**。
4. 余長は鎖に沿って掛かる（`colengthDvd_mul_mul_of_smul_top_le`、:236）。組み立ては :1116。（証明を見た：:1066–1100、:1131–1181）

`Av` の作り方（AveragingMap、InvariantAverage、FrobeniusFactors）：文字ごとに「一般の `k×k` 行列」の写し（copy）を一つ取り、写し `s−d` の成分の `P^d` 乗が文字 `s` に作用するように代入する（`substitutionOperator`。mod `p` ではねじれが成分ごとの冪になる）。各写しで、Levi 部分群の共役で不変で「行の重みが大きい単項式」で消える線形形式 `I`（`invariantAverage`、Schur 代数のトレースの差で作る）を当てる。行の重み（`copyWeight`）と欠損は `c* = 3kc` の誤差で一致する（`abs_defect_sub_copyWeight_le`、FrobeniusFactors.lean:740）。

### 1.4 Kernels：jet の共役と ① の関係

study/notes の記号では **① ＝ `New.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`**（Kernels/JetConjugatesAndBounds.lean:885、jet のアルキメデス評価）で、これは Kernels の中にあります。**jet の共役は ① の入力そのもの**です（証明を見た：:630–670、:751–787）。

- `IsJetConjugation V σ t b L`（:82）：`K` 上の `ℂ` の自己同型 `σ` に対し、`𝒮 V` の `σ`-半線形写像 `L`。有限部分 `V.finitePart` の上で、(i) `x` による有限の平行移動を `b x` によるものに移し、(ii) `L f` の尺度 `t` での jet が、`f` の尺度 `P.jetScale s` での jet の `σ`-共役（場所は `placePerm s σ` で入れ替え）、(iii) `|t|² = 1/Ω`。存在が `exists_isJetConjugation`（:153）。
- ① への道：`σ(jet_Q(f))` を「`L f` の値 × 真空 `exp(−|y|²/2)` × `Q` の共役」のガウス積分に書く（`map_jet_eq_integral`、:594）。`L(ϱ(x)ω(g) intVacuum)` の値は一様に `exp(P.constantBound · (q₁ n + 1)²)` 以下（`IsJetConjugation.norm_map_intVacuum_le`、:454。格子の詰め込みによる `norm_omega_vac_le` :394 を使う）。`Q` の増大度の仮定 `HasConjugateGrowth σ Q T L w A`（:542）と合わせて Cauchy の評価（`norm_jet_translate_le`、:623）。真空の平行移動の一次結合（`IsVacuumCombination`）に延ばしたのが `norm_jet_le_of_isVacuumCombination`（:739）。`Q` を Schur 行列の成分（`schurCoeffPoly`）にしたものが ①。
- 尺度の `|t|² = 1/Ω` が、① の `log(‖σ c‖²/Ω)` に出てくる `Ω = P.bigOmega s` の出どころ。
- `exists_map_schrodingerOp`（:263）は別の用途（`L(Ψ ⊗ vac) = c·ω(u)((σ∘Ψ) ⊗ vac)`）で、OneLift/HeckeValues/CharacterLift.lean:770–775 が使う。
- `DefiniteKernelSize.lean` は、定値の核 `modKernelStdSpace` を「一つの定数 `modKernelScale` を掛ければ、`p` で整（:165）、共役の大きさが `exp(x₁)·A·B` 以下（:286。`norm_jet_le_of_isVacuumCombination` を次数 `d` の斉次多項式に当てる）」にまとめる。使う側は OneLift/ComparisonOperator/FirstFactors.lean と Congruences/Selmer/ClassSums.lean。
- `ThetaLiftGauge.lean` は `p` 進の側：標準データの jet の評価（③ `norm_jet_minorProd_jetSeries_le` など）を、テータ核が `p` 進ゲージを何倍にするか（`Kernel.raises`）に言い換える。①とは別の系統。

---

## 2. 候補（重要と思う順）

### A. 数学の対象が、証明の都合の形で定義されている（F7・F4）

**1. 一つの存在定理を「5 つの定義 ＋ `_spec`」にばらしてあり、定義が証明 `h_large` を引数に取る**（F7、F4）
- 場所：ElementaryDivisors/ElementaryDivisorTheorem.lean:693 `edgeRightIndex`、:698 `edgeLeftIndex`、:703 `edgeIntegralConditions`、:710 `edgeResidueConditions`、:716 `edgeAveragingMatrix`、:722 `edgeConditionData_spec`、:621 `IsEdgeCondition`
- 何が起きているか：`edgeRightIndex (h_large : T.IsLargeDegree k n r θ) : Fin k := ⟨r, …⟩` は、`r < k` を示すためだけに大きさの条件全体を引数に取る。`edgeIntegralConditions h_large` などもそれを引きずる。`IsEdgeCondition T r c θ b C S Av` は 6 フィールドの述語（下の候補 2）で、インスタンスは `edgeConditionData_spec` の一つだけ。docstring は `edgeRightIndex` の上に、もとの存在定理の主張（「Then there are a module C …, a matrix Av …, a space S …」）が丸ごと残っている。残りの 4 つは「edgeLeftIndex from `exists_isEdgeCondition`.」だけ。
- どう直せそうか：辺の根を `(a, a+1)`（`a + 1 < k`）で持つ小さい型を一つ作り（候補 20）、`C := defectConditions n a (a+1) (w^c) (3c*)`、`S := 同じものの剰余体版`、`Av := defectAverage …` を「根と精度 `c` から決まるもの」として定義する。`h_large` は定理の仮定にだけ置く。
- 確かさ：コードを読んで確かめた。

**2. `IsEdgeCondition` は 6 フィールド。うち 1 つは結論の不等式、パラメータ `θ` はそこにしか現れない**（F4）
- 場所：ElementaryDivisorTheorem.lean:621–644
- 内訳：パラメータ 8 個（`T r c θ b C S Av`）。フィールド 6 個はすべて命題：`allEdgesForms_le`（`M ≤ C`）、`pow_smul_mem`（`w^c • h ∈ C`）、`average_mem`（`Av h ∈ C`）、`pow_dvd_pairing_average`（`Av` はペアリングで `p^{Nc₀}` 倍）、`residue_mem`（`w^{c-1} • h ∈ C ⇒ h mod 𝔪 ∈ S`）、`index_mul_finrank_le`（`指数 · dim S ≤ (1+θ) · #単項式`）。
- 何が起きているか：`C` についての 3 条件、`Av` についての 2 条件、`S` についての 2 条件（うち 1 つは数え上げの**結論**）が一つに束ねてある。:993 `pow_dvd_mul_sub_smul_one` の docstring 自身が「Only one of their properties is used, which involves neither `C`, `S` nor `θ`」と書いている。`c - 1` は切り捨ての引き算で、`0 < c` は別に要る。
- どう直せそうか：(i)「mod `w^c` の合同条件 `C` とその剰余 `S`」(ii)「`Av` は `C` への近似の射影」(iii)「`S` は小さい」の三つの主張に分ける。(ii) は `defectAverage_spec`（AveragingMap.lean:654）、(iii) は `index_mul_finrank_defectConditions_le` がすでにその形なので、束ね直しをやめて直接使える。
- 確かさ：コードを読んで確かめた。

**3. 「どれか一つ」の選択を、三重リストの辞書式順序の最小元にしてある**（F7）
- 場所：ElementaryDivisors/AveragingMap.lean:163 `exceptionalExponents`、:199 `blockExponentKey : … → List (List (List ℕ))`、:214 `firstExceptionalExponent`、:223 `firstExceptionalExponent_spec`。ElementaryDivisors/DefectCount.lean:303 `packingKey`、:326 `packingTerms`、:347 `firstPackingTerm`、:356 `packingRemainder`、:361 `firstPackingTerm_spec`
- 何が起きているか：もとの主張は「`z ∤ (tensorDualExcept l j f).coeff α` なら、ある `ν` があって `ν.curry j = α ∧ z ∤ f.coeff ν ∧ ∀ i ≠ j, l i (…) ≠ 0`」。それを、指数を `List (List (List ℕ))` に並べて線形順序を入れ、`min'` で「最初の」`ν` を取る定義に置き換えている。順序にも「最初」にも数学的な意味はない。DefectCount の側も同じ形で、`packingRemainder m δ α := α - m • exponentOf δ`（切り捨ての引き算）まで定義になっている。
- どう直せそうか：`∃ ν` の補題に戻す。数学として残るのは「係数が割り切れないなら、寄与する項が一つはある」だけ。
- 確かさ：定義と主張を読んで確かめた。

**4. `_spec` で束ねた連言と、定義に埋めた証明**（F7）
- 場所と中身（すべて主張を読んだ）：
  - ElementaryDivisors/DefectCount.lean:603 `defectShiftInteger`、:608 `defectConeShift`、:614 `defectConeShift_spec`：結論は 4 連言 `σ ∈ defectCone a (-1) ∧ 0 ≤ σ ∧ (∀ x, σ x = (defectShiftInteger a x : ℝ)) ∧ ∀ s, ∑ b, σ (b,s) ≤ P^{2(a+1)} − 1`。「整数ベクトルである」を言うために同じベクトルを ℤ 値でもう一度定義している。
  - DefectCount.lean:843 `defectSlabDegrees`、:847 `_spec`：`let D := …` で始まり、`D s ∈ [1, n + 4tP^{2a'}]` と次元の不等式の連言。
  - ElementaryDivisors/AveragingMap.lean:633 `defectAverage (a r) (hℓ : ℓ + ℓ = N) (h_size : … < T.P ^ ℓ) (c)`：行列の定義が証明 2 つを引数に取る（`invariantAverage` が `hW : D + k ≤ Nat.card (ResidueField W)` を取るため。InvariantAverage.lean:974）。`hW` は `largeWeightRep`（:731）が「Schur 代数が `U₊` を保つ」ことの証明に使うだけ。
  - ElementaryDivisors/Edges.lean:400 `edgePairingWeights : (… → O) × (… → O)`、:410 `_spec`：`IsEdgePairing (….1) (….2)`。
  - ElementaryDivisors/InvariantAverage.lean:127 `adjointWeight`（`if ∑ γ < p^f then p^(…- c.factorization p) * Ring.inverse (ordCompl[p] c) else 0`）、:140 `adjointWeight_spec`（`let η := …` ＋ 2 連言）。数学の中身は「`p^{mf} / 多項係数`」。
  - ElementaryDivisors/Depth.lean:80 `evenLetterOffset`、:85 `_spec`（`… / 2 = b ∧ isEven (…)`）。:313 `shallowTranslation` は `GL` の元をタクティクのブロックで定義（`by let A := …; exact ⟨1 + A, 1 - A, …⟩`）。:391 `interpolationGraph`、:415 `interpolationMatrix`、:421 `nonzeroColumnPolynomial`、:480 `zeroColumnPolynomial`、:521 `entryDotPolynomial`、:561 `deepPowerPolynomial` と、それぞれの `_spec`。
  - ElementaryDivisors/PieriCone.lean:171 `signedStepShift`、:175 `triangularStep`、:179 `permStepDetFactor`、:183 `permStepDetFactor_spec`。数学の中身は「`det(permStep v P σ) = (σ によらない定数) × det(1 − σ̄/P^{m+1})`」で、定数の値は使われない。
  - Kernels/JetConjugatesAndBounds.lean:303 `archSquaredLength := ⌊‖W.archCoords γ‖²⌋`、:314 `_spec`。数学の中身は「長さの二乗は整数」。
  - Kernels/DefiniteKernelSize.lean:371 `modKernelScale_spec : modKernelScale … ≠ 0 ∧ IsModKernelScale …`（候補 6）。
- どう直せそうか：定数や補助の多項式の**値**が後で使われないもの（`permStepDetFactor`、Depth の補間多項式、`archSquaredLength`、`evenLetterOffset`）は、存在の主張のままの方が「何が言いたいか」が読める。値が意味を持つもの（`defectConeShift`、`defectSlabDegrees`、`adjointWeight`、`modKernelScale`）は定義を残し、連言を名前のついた補題に分ける。証明を引数に取る定義は、仮定を `Fact` か定理側に移す。
- 確かさ：コードを読んで確かめた。「値が使われない」は主張と grep（`packingRemainder`・`deepOrder`・`defectShiftInteger` などは定義ファイルの外に出ない）から。Depth の補間多項式が外で使われないことは grep では確かめていない（Depth.lean の中だけで閉じていることは主定理 :661 の形から推測）。

**5. `allEdgesForms` と `originFunctions` は「分母を払えば」を `∃ m` で書いた定義**（F7）
- 場所：ElementaryDivisors/Edges.lean:335 `allEdgesForms`、:460 `originFunctions`
- 何が起きているか：`allEdgesForms` の台は `{v | ∃ m h, w^m • v = Δ *ᵥ h ∧ ∀ g β, w^m ∣ (Δ *ᵥ ρ(g) *ᵥ h) β}`。数学では「`v = w^{-m} Δ h` で、すべての辺の中間の格子に入る形式」＝ 格子の共通部分。`originFunctions` も `∃ m φ, w^m • ψ = edgeRestriction *ᵥ φ`（像の飽和）。使う側の docstring はこの `∃ m h` を毎回文章でくり返している（Edges.lean:696–702、:735–745、AveragingMap.lean:564–566）。
- どう直せそうか：`O` の商体（または `O[1/w]`）の中で格子として定義し、`allEdgesForms = ⋂_g (ρ(g)^{-1} の中間の格子)`、`originFunctions = (像 ⊗ K) ∩ O^E`（飽和）と書く。あるいは少なくとも「`w` 冪で飽和」を一つの定義にして二か所で使う。
- 確かさ：定義を読んで確かめた。直し方が証明にどれだけ響くかは見ていない。

**6. `IsModKernelScale` は `∃ c` の中身を構造体にしたもの。フィールドは補題の主張の写し**（F4、F5、F7）
- 場所：Kernels/DefiniteKernelSize.lean:333–359 `IsModKernelScale`、:165 `norm_modKernelScale_mul_modKernelStdSpace_le_one`、:286 `norm_modKernelScale_mul_modKernelStdSpace_le`、:371 `modKernelScale_spec`
- 内訳：パラメータ `(L N) D d c`。フィールド 2 個、どちらも結論の不等式（`‖ιₚ (c * kernel)‖ ≤ 1`、`‖σ (c * kernel)‖ ≤ exp D.x₁ * A * B`）で、仮定の列（各 10 行ほど）は :165 と :286 の補題と一字一句同じ。インスタンスは `c = modKernelScale L N D d` だけ。使う側（FirstFactors.lean:704、ClassSums.lean:261）は `obtain ⟨hc₀, K₀⟩ := modKernelScale_spec …` で取り出すだけ。
- どう直せそうか：構造体と `_spec` をやめ、二つの補題を直接使う。「何を選び（`modKernelScale`：`(M²)^{2f|N×L|} · vacuumScale^{|N×L|} · (M² d_K jetScale)^d`）、何が決まるか（整性と大きさ）」は、定義と補題二つで読める。
- 確かさ：コードを読んで確かめた。

**7. `exists_isJetConjugation` は `∃ t b L`。`b` が空間 `V` によらないことが主張から消えている**（F2、F7）
- 場所：Kernels/JetConjugatesAndBounds.lean:153 `exists_isJetConjugation`、:82 `IsJetConjugation`、:263 `exists_map_schrodingerOp`、:454 `norm_map_intVacuum_le`
- 何が起きているか：証明（:157–210、読んだ）では、有限アデール `B σ` は `P.exists_isJetConjugate_translates s` から**すべての `V` に共通**に取れ、指標の法則 `σ(selfDualAddChar z) = selfDualAddChar(b b̄ z)` は階数 1 の空間から来る。しかし主張は `V` ごとに `∃ (t) (b) (L), IsJetConjugation V σ t b L` で、`t`・`b`・`L` が `σ` と `V` にどう依存するかが読めない。使う 2 か所（:636、CharacterLift.lean:770）は毎回 `obtain` する。`IsJetConjugation` の 3 フィールドのうち `norm_scale_sq : ‖t‖² = (bigOmega s)⁻¹` は `L` と無関係の「尺度の大きさ」。また `exists_map_schrodingerOp` は `∃ c ≠ 0, ∃ u`（`L vac = c • ω(u) vac`）で、`norm_map_intVacuum_le` の証明（:463–481）がその `c` を取り直して `‖σ(vacuumScale^n) · c‖ ≤ exp(C q₁²)^n` を中で示している。この「`c` の大きさ」は主張としてはどこにも出ない。
- どう直せそうか：`σ ↦ b_σ`（共通のアデール）、`σ ↦ t_σ`（共役の尺度）を先に名前のある量として出し、`L` は「jet の共役で決まる写像」として一意性つきで述べる（`finitePart` の上では jet が元を決める：`eq_zero_of_map_eq_zero` :225）。`c` の大きさは補題にする。
- 確かさ：コードを読んで確かめた（証明も読んだ）。`t` が `V` によらないかどうかは、証明からは分からなかった（`hσ σ` から `V` ごとに取っている）。

**8. `Kernel.raises` は「上げる」という名前だが、中身は「`max c 0` 倍以下」。`max` は `0` を元にするための細工**（F6、F7）
- 場所：Kernels/ThetaLiftGauge.lean:77 `New.Kernel.raises (d d' c)`
- 何が起きているか：`Φ ∈ k.raises d d' c ⇔ ∀ g h ξ, gauge(h d')(jetMap(ω(g,h)Φ) ξ) ≤ max c 0 * gauge(g d)(ξ)`。docstring が「The factor is `max c 0` so that `0` is a member for every real `c`」と書いている通り、加法的部分モノイドにするための形。使う側の主張には `raises 1 1 (p ^ (-(…)))`（:347、1 より小さい＝下げる）、`raises 1 1 1`（:374、上げない）が出る。:233–247 の証明中も `max B 0` を持ち回る。
- どう直せそうか：「ゲージの作用素ノルムが `c` 以下」という述語（`c ≥ 0` を仮定に）にして、名前を `gaugeNormLe` のようにする。部分モノイドであることが要る所（和で閉じる）は補題で。
- 確かさ：コードを読んで確かめた。ほかのフォルダでの `raises` の使われ方（Divisibility の 4 ファイルなど）は見ていない。

### B. 数が直に書かれている（F1）。出どころつき

**9. 欠損の閾値が `c*`、`3c*`、`2c* P^ℓ`、`3j`、`3t`、`4t` と段ごとに書かれている**（F1）
- 場所：TwistingData.lean:71 `defectThreshold k c := 3 * k * c`。FrobeniusFactors.lean:740（`… ≤ defectThreshold k c`）。AveragingMap.lean:436（同）、:482–496（`3 * defectThreshold k c < 欠損 → 2 * defectThreshold k c * P^ℓ < 行の重み`、`2 c* P^ℓ < 行の重み → c* < 欠損`）、:537・:573・:638（`IsAverage … (2 * defectThreshold k c * T.P ^ ℓ)`）、:660（`defectConditions … (3 * defectThreshold k c)`）。Edges.lean:666・:706（`3 * j ≤ 欠損 ⇒ w^j ∣ …`）、:727（`allEdgesForms ≤ defectConditions … (3 * defectThreshold k c)`）、:750。DefectCount.lean:427（`≤ m * (h + 2 * (k + 1))`）、:712–719（仮定 `3 * t`、結論 `defectCone a (4 * t)`、`2 * (k+1) ≤ t`）、:770、:851、:1043–1044。ElementaryDivisorTheorem.lean:706–713、:582。
- 出どころ（証明を見た：FrobeniusFactors.lean:747–786）：
  - `c* = 3kc`：行の重みと欠損の差は実は `2c + 2` 以下（`ε = ±1/2` で `|E − D| ≤ 2c+1`、`|Δ − E| ≤ 1`）。それを `k ≥ 2`、`c ≥ 1` から `3kc` に丸めている。コメントに「`2 c + 2 ≤ 3 k c` because `k ≥ 2` and `c ≥ 1`」。`k` が入る数学的な理由はない。
  - `3c*`、`2c*P^ℓ`、`c*`：「欠損 `> 3c*` ⇒ 行の重み `> 2c*P^ℓ`（悪い単項式）⇒ 欠損 `> c*`」という二段。一段ごとに誤差 `c*` を引く（AveragingMap.lean:482 の主張そのもの）。
  - Edges の `3 j`：根の補題の系「項の位数＋深さ ≥ `v₀` ＋ 欠損/3」（RootLemma.lean:995 `mem_gaussFiltration_sub_defect_div_three`）の 3。重みの増分を `[1/2, 1]` に収めるため（深さの増分 1 から欠損重みの 1/3 を引く。`defectWeight_sub_mem_Icc` の `[0, 3/2]` ÷ 3 ＝ `[0, 1/2]`）。主張からの読み取りで、:1003–1054 の証明は読んでいない。
  - DefectCount の `3t → 4t`：束ねた多項式の欠損は `m(3t + 2(k+1))` 以下（剰余の指数 `residueExponent` の分が `2(k+1)`。`abs_weight_defectWeight_le` の「欠損 ≤ 2 × 次数」から）。`2(k+1) ≤ t` なので `4tm`。
- どう直せそうか：(i) FrobeniusFactors と AveragingMap の主張を「誤差 `E` 以内で一致」（`E = 2c+2`）の形にし、`3kc` への丸めは最後の一か所で。(ii) AveragingMap.lean:482 は「誤差 `E` で一致するなら、閾値 `h + E` と `h − E` の間に挟める」という一般の形にできる。(iii) DefectCount は「仮定の閾値 `h` → 結論の閾値 `h + 2(k+1)`」の形（:427 がすでにそう）を最後まで通し、`3t`・`4t` は主定理で代入する。
- 確かさ：`3kc` の出どころは証明を読んで確かめた。ほかは主張の形からの読み取り。

**10. `N * n * k * (ℓ + 2)` が損失・仮定・次数の三役で 10 回以上書かれ、積の順序が途中で変わる**（F1）
- 場所：FrobeniusFactors.lean:366（結論 `… - N * n * k * (ℓ + 2) * u`）、:669（`N * n * k * (ℓ + 2) / (2 * T.P ^ ℓ)`）、:741（仮定 `N * n * k * (ℓ + 2) ≤ T.P ^ ℓ`）、:800（次数 `≤ N * n * k * (ℓ + 2) * T.P ^ ℓ`）。AveragingMap.lean:417、:437、:484、:535、:570、:574、:624–625（仮定 `N * k * (ℓ + 2) * n + n + k < T.P ^ ℓ`、結論 `N * n * k * (ℓ + 2) * T.P ^ ℓ + k < T.P ^ N`）、:634、:656。ElementaryDivisorTheorem.lean:500。
- 出どころ（主張から）：`substitutionOperator_mem`（:357）の損失。文字が `N` 個、各文字で次数 `n`、余因子行列で `k` 倍、積の長さ `ℓ+1` で `(m+1)u`（`reverse_prod_map_range_mem` :314 の `(m+1) * u`、`m = ℓ+1`）。`u = 1/(2P^ℓ)` を入れると損失 `≤ 1/2` になるための仮定が `N n k (ℓ+2) ≤ P^ℓ`。次数の上界は同じ数 × `P^ℓ`（成分が `P^d` 乗、`d ≤ ℓ`）。
- どう直せそうか：`T.substitutionLoss k n ℓ := N * n * k * (ℓ + 2)` のような名前を一つ付け、「損失」「次数 ＝ 損失 × `P^ℓ`」「仮定 ＝ 損失 ≤ `P^ℓ`」を名前で書く。AveragingMap.lean:624 の仮定は積の順序を揃える。
- 確かさ：主張を読んで確かめた。出どころの内訳は主張の形からの読み取り。

**11. 主定理の大きさの条件と定数：`n^4 ≤ q`、`(N k log q/θ)^5 P^{3r} ≤ n`、`5 N c₀`、`3 c_div`**（F1）
- 場所：ElementaryDivisorTheorem.lean:386–398 `IsLargeDegree`、:413 `congruencePrecision k := 5 * (N * T.multinomialExponent k)`、:429（`≤ 3/2 * k^2 * log q`）、:442（`≤ 15/2 * k^2 * N * log q`）、:470（`(N k)^5 ≤ n`）、:485（`27 ≤ log q`）、:500、:543（`c₀ P^{2r} ≤ n`）、:566（`N c₀ ≤ c_div`）、:582（`8 N k c* P^{2r} ≤ θ n`）、:1126・:1214・:1280（`3 * T.divisorConstant k n r + θ * m`）。Depth.lean:724 `divisorConstant := N * n * (1 / P^(2r) + r^2 / (k * P))`。Edges.lean:362 `multinomialExponent k := k^2 * (frobExp * N)`、:373（`p ^ (N * c₀)`）。
- 出どころ（証明を見た：ElementaryDivisorTheorem.lean:1066–1100、:1131–1181）：
  - `3 c_div`：1.3 の通り、1（両端の `det d`、`w² = p` で二つ合わせて `c_div`）＋ 2（`p^{2Nc₀}` を次元ごとに。`2Nc₀ ≤ 2c_div`）。
  - `2Nc₀`：`Add·Inv` で `b b' = p^{Nc₀}` が一回、`Av` が `p^{Nc₀}` 倍なのでもう一回。
  - `5Nc₀`：中山の補題に `p^{2Nc₀} · w ∣ w^{c−1}` が要る。`p^{2Nc₀} = w^{4Nc₀}` なので `4Nc₀ + 2 ≤ c`。`Nc₀ ≥ 2`（:417）から `5Nc₀` で足りる。
  - `c₀ = k² log_p q`：次数 `< q`、`k²` 個の部分の多項係数の `p` 進付値の上界（Edges.lean:357 の docstring）。
  - `c_div` の二つの項：深い変数の費用 `1/P^{2r}`（`2r ≤ b`）と `1/P`（`b < 2r`）を足して `n/k` を掛けたもの（Depth.lean:778 `sum_deepIndicator_div_le` の `N (k/P^{2r} + r²/P)`、:738 の平均 `n/k`）。
  - `8 N k c* P^{2r} ≤ θ n`：DefectCount.lean:1043 の仮定 `8 N k t P^{2a'} ≤ θ n` に `t = c*` を入れたもの。そちらの出どころは「スラブの次数が `n` から `n + k + 1 + 4t(P^{2a'} − 1)` に増え、体積比 `(1 + …/n)^{kN}` を `1 + θ` 以下にする」（:843、:851 の主張から。:1045–1088 の証明は読んでいない）。
  - `n^4 ≤ q` と 5 乗、`P^{3r}`：:500（`P^ℓ = √q ≥ n²`）、:543、:582 を同時に満たすための丸め。5 乗と `3r` の個々の出どころは読み取れなかった（:470–610 の証明は読んでいない）。
- どう直せそうか：`IsLargeDegree` のフィールドを、実際に使われる三つの不等式（:500、:566、:582 の結論）に置き換えるか、少なくともその三つを「`IsLargeDegree` から出るもの」として並べた補題にする。主定理の結論は「両端の費用 `c_end`、近似の逆の費用 `c₂ = 2Nc₀`、例外の割合 `θ`」を引数にした形（:1116 の証明の中の `Fintype.card V * D + (c₂ * … + m * #s)` がその形）で述べ、`3 c_div` への丸めは系にする。
- 確かさ：`3 c_div`、`2Nc₀`、`5Nc₀` は証明を読んで確かめた。ほかは主張と docstring から。

**12. フロベニウスの輪の定義に `5 ≤ p ^ frobExp` が入っている**（F1、F4）
- 場所：TwistingData.lean:94 `five_le_P`。使う所：:363 `five_mul_P_pow_le_q`、:367、RootLemma.lean:492 `frobPower_mul_slope_le`（`P_s · slope ≤ 1/5`）、:502（`2 ≤ q P_s · slope`）、TwistingData.lean:378（`[0, 3/2]`）、:396（`∑ P^… ≤ 2(q − 1)`）
- 出どころ（docstring から）：根の補題で、重みの増分が `[1/2, 1]`、`5 P_s ≤ q` から `P_s ρ ≤ 1/5`、`P_s ≥ 5` から `q P_s ρ ≥ 2`。`3/2`、`2(q−1)` も `P ≥ 5` の丸め。
- 何が起きているか：対象の定義（何を選ぶか）に、ある補題の評価に要る大きさの条件が入っている。
- どう直せそうか：`five_le_P` を構造体から出し、根の補題の仮定（または `Fact`）にする。
- 確かさ：定義と主張を読んで確かめた。

**13. 一般の補題に `1/20` が直に書かれている。`[1/2, 1]`、`+ 2` も同じ系統**（F1）
- 場所：RootLemma.lean:163–168 `algHom_sub_mem_of_mem_gaussFiltration`（仮定 `ψ X_i − χ X_i ∈ G (c i + 20⁻¹)`、結論 `ψ f − χ f ∈ G (t + 20⁻¹)`）、:565–572（`b + 20⁻¹`）、:701–705（`c z + 20⁻¹ ≤ … + 2`）、:471–473 `HasBoundedIncrements`（`Set.Icc 2⁻¹ 1`）、:948、:604–606（水準 `+ 2`）
- 出どころ：`+2` は `p = w²` の水準（`frobeniusError` は `p` の倍数）。`[1/2, 1]` は候補 9 の「深さ − 欠損/3」。`1/20` は「交差項が水準を真に上げる」ための余裕で、`1/5`（候補 12）などから取れる値のはずだが、主張からは読み取れなかった。
- どう直せそうか：:163 は任意の `ε ≥ 0` について成り立つ形のはず（フィルトレーションの補題なので）。`ε` を引数にして、`1/20` は使う側で入れる。
- 確かさ：主張を読んで確かめた。「任意の `ε` で成り立つ」は主張の形からの推測（証明 :169–194 は読んでいない）。

**14. Kernels の大きさ：`P.constantBound * (P.q₁ s * card n + 1)^2` が 6 か所に書き下されている**（F1）
- 場所：JetConjugatesAndBounds.lean:396（`exp ((2 * P.d + 6) * (P.q₁ s * card n + 1) ^ 2)`）、:460、:628、:706（`jetSizeBound` の定義の中）、:714。DefiniteKernelSize.lean:261、:265、:314
- 出どころ（証明を読んだ：:394–442、:454–497）：次元 `dim = 2 n ·`（無限素点の数）`≤ 2 q₁ n`。詰め込みの評価 `3^{dim} e^{dim}` と平方完成 `exp(√d (dim+1)²)`、合わせて `√d(δ+1)² + 3δ ≤ 2(2d+6)(M+1)²`（:379）。そこに真空の共役の定数 `C = vacuumBoundConst` を足したものが `constantBound`（`C + (2d+6) +` 非負の項）。
- どう直せそうか：`P.vacuumSizeExponent s n := P.constantBound * (P.q₁ s * card n + 1)^2` のように名前を付け、`jetSizeBound` はそれを使って定義する。`norm_omega_vac_le` の `(2d+6)` は「真空の値の一様な上界」という名前のある量にする。
- 確かさ：コードを読んで確かめた。

**15. `HasConjugateGrowth` の定義に `(2 * L + 2)` が入っている**（F1、F7）
- 場所：JetConjugatesAndBounds.lean:542–545。`∑ ‖σ (z i)‖² ≤ T * (2 * L + 2) * R → ‖σ (eval z Q)‖ ≤ A * exp (w + L * R)`
- 出どころ（証明を読んだ：:640–660）：ガウス積分で `R = |y|²/(2L+2)` と置くと、多項式の増大 `exp(LR)` と真空 `exp(−|y|²/2)` の積が `exp(−R)` になり、積分が `(2L+2)^{次元}` になる。つまり `2L+2` は Cauchy の評価での半径の選び方。
- 何が起きているか：6 つの引数 `σ Q T L w A` を持つ述語で、docstring は「`Q` が次数 `L` の斉次なら、`A exp w` が `T^{L/2} ‖(σQ)(y)‖ exp(−L|y|²/(2L+2))` の上界」と言い換えている。定義が、積分の計算がちょうど閉じる形で決まっている。使う側（DefiniteKernelSize.lean:231 `hasConjugateGrowth_of_isHomogeneous`、:837 `hasConjugateGrowth_schurCoeffPoly`）は、多重円板の上界をこの形に直す作業をしている。
- どう直せそうか：`Q` の「共役の Fock ノルム型の大きさ」`sup_y ‖(σQ)(y)‖ exp(−a|y|²)` を量として定義し、① を「その量 × `(1/a')^{次元}`」の形で述べる。`2L+2` は ① の証明の中で選ぶ。
- 確かさ：コードを読んで確かめた。

**16. DefiniteKernelSize：多重円板の半径 `D.M ^ 4`、上界 `exp D.x₁`、`card ≤ D.gap`、`d ≤ D.M`**（F1）
- 場所：DefiniteKernelSize.lean:218（`… * (2 * d + 2) ≤ (D.M ^ 4) ^ 2`）、:233、:259–263、:290–297、:346–359
- 出どころ（証明を読んだ）：`M^4` は `T(2d+2) ≤ (M^4)²`（`T = ‖σ(M² d_K)‖²/Ω`、`d ≤ M`）で、最後は `D.le_of_hasLogBound`（データの対数の大きさの仮定）に投げている。`exp x₁` は三つの因子（払った分母 `(M²)^{2f|N×L|}`、`𝔪` を法とする行列の個数、`jetSizeBound` の指数）をまとめて吸収したもので、これも `D.le_of_hasLogBound`。`D.gap`・`D.M` はその評価が通るための範囲。
- 何が起きているか：結論 `exp D.x₁ * A * B` からは、三つの因子のどれが効いているのかが読めない。`le_of_hasLogBound` の中身はこのフォルダからは見えない。
- どう直せそうか：:286 を「`(M²)^{…} · #行列 · jetSizeBound … · A · B` 以下」（仮定は `HasConjugateGrowth` だけ）と、「その定数は `exp x₁` 以下」（:258 がすでにそれ）の二つに分けたまま使う側に見せる。
- 確かさ：コードを読んで確かめた。

**17. ThetaLiftGauge：`f * N^3 * (1 + log_p (max L 1))`、`(N * P.d) ^ boxes`、`N ^ (2 f |n|)`**（F1）
- 場所：ThetaLiftGauge.lean:347–349（`p ^ (-(predictedDivisibility … - card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max (boxes κ N) 1 : ℕ))))`）、:310（`(‖ιₚ c‖ / ‖ιₚ (star δ * P.d)‖) ^ boxes κ (card n')`）、:373（`d * (N * P.d) ^ boxes κ (card n') ∣ M`）、:431・:471（`N ^ (2 * numInfPlaces * card n)`）
- 出どころ：:347 の誤差項は ③ `norm_jet_minorProd_jetSeries_le`（Derivatives 側）の結論をそのまま写したもの（証明 :350–358 は `simpa … using`）。`(N d_K)^{boxes}` は、標準データの水準 `δ` につき微分 1 回ごとに `δ̄ d_K` で割れること（:329 `norm_jet_jetSeries_le_pow`）。`N^{2f|n|}` は `(N)` のノルムの `|n|` 乗（:401、フーリエ反転の分母）。
- どう直せそうか：:339 は「③ の誤差を `e` と置けば、`raises 1 1 (p^{-(D − e)})`」の形にする（誤差の式を ③ と二か所で持たない）。
- 確かさ：コードを読んで確かめた。③ の本体は読んでいない。

**18. Depth の費用 `P ^ (deepIndicator * if 2r ≤ b then 2r else 1)` が 10 か所に書き下されている**（F1、F5）
- 場所：Depth.lean:109 `deepOrder`（定義）、:119、:563・:588（`let j := …`）、:667、:702、:780、:785–786、:812
- 何が起きているか：`deepOrder r v` という名前があるのに、主定理 `exists_le_weight_of_mem_deepForms`（:661）の結論は `T.deepIndicator r v / T.P ^ (if 2 * r ≤ v.1 then 2 * r else 1)` と書き下してあり、`1 / deepOrder` の和であることが読めない（深くない変数で `0` になる所だけ違う）。:394・:543・:583 は `(deepOrder r v : ℝ)⁻¹`。
- 出どころ（docstring から）：共通零点の数え上げで、変数 `v` に与える次数。積が `q^{r(m+1)}`（点の個数）以下になるように選ぶ（:114）。
- どう直せそうか：「深い変数の費用」`deepCost r v : ℝ`（深くなければ 0）を一つ定義して、:661、:778、`divisorConstant` をそれで書く。
- 確かさ：コードを読んで確かめた。

### C. 構造体と述語（F4）

**19. `FrobeniusCycle`：フィールド 11 個**（F4）
- 場所：TwistingData.lean:80–102
- 内訳：選ぶもの 5（`p`、`frobExp`、`embedding`、`isEven`、`sqrtPrime`）。条件 6（`prime`、`five_le_P`、`sqrtPrime_sq`、`frobenius_congr`、`isEven_succ`、`card_residueField`）。
- 何が起きているか：(i) `isEven : ZMod N → Bool` は `isEven_succ` により `isEven 0` の一つの値で決まり、`N` が偶数であることも従う（ElementaryDivisorTheorem.lean:401、:408 が後から導く）。(ii) `five_le_P` は候補 12。(iii) `sqrtPrime` は `R` の元の選択で、フィルトレーション（`adicFiltration T.sqrtPrime`）にしか使われない。標数 `p` の体に写すと `0` になる（DefectCount.lean:447 の docstring「`T.sqrtPrime = 0`」）。(iv) `card_residueField` は `W` の性質で、`embedding` とは独立。
- どう直せそうか：「輪」（`p`、`P`、`embedding`、合同）と「偶奇」（`ℤ/N → ℤ/2` の全射、または `N = 2ℓ` と最初の文字の偶奇）と「`√p`」を分ける。`map`（:120）で `R` を取り替えるときに動くのは `embedding` と `sqrtPrime` だけ。
- 確かさ：コードを読んで確かめた。(iii) の「フィルトレーションにしか使われない」は主張を全部読んだ範囲での観察。

**20. 根 `(a, a')` と切れ目 `r` の渡し方が 5 通り**（F4、F6）
- 場所：(i) `(a a' : Fin k)` ＋ `ha : a ≠ a'`（RootLemma.lean:946）。(ii) `RootAt`（:216、`letter`・`fst`・`snd`・`ne` の 4 フィールド）。(iii) `ha : (a : ℕ) + 1 = (a' : ℕ)`（FrobeniusFactors.lean:412、:664、:740、DefectCount.lean:711）。(iv) `{a r : Fin k}` ＋ `ha : a < r`（Edges.lean:662、:703、:726、:747）または `ha : a + 1 = r.val`（AveragingMap.lean:437 ほか）。ここでは `r` が**添字**で、`T.depth k n r`・`twoBlock k r` には ℕ に落として渡る。(v) `r : ℕ`（ブロックの大きさ。Depth、ElementaryDivisorTheorem）と `edgeLeftIndex`・`edgeRightIndex`。ほかに `defectCone a h`（DefectCount.lean:134）は `a` だけ取り、`(b, b+1)` を中で回す。`deepIndicator a'`（FrobeniusFactors.lean:415）は切れ目に `a'` を使う。
- 何が起きているか：数学では「単純根 `(a, a+1)` と、その根で切った二ブロックの Levi」の一組。それが、補題ごとに別の引数と別の仮定で表されている。Edges の `a < r` は「`a` が第一ブロック、`r` が第二ブロック」という一般の形だが、使われるのは `a + 1 = r` だけ（ElementaryDivisorTheorem.lean:698–700）。
- どう直せそうか：`SimpleRoot k`（`a : Fin k` と `a + 1 < k`）のような型を一つ置き、`.fst`、`.snd`、`.cut`（＝ `a+1`）、`.levi` を導く。`RootAt` は「根 ＋ 文字」として残す。
- 確かさ：コードを読んで確かめた。

**21. `IsLargeDegree`：6 フィールド。正しさの条件と大きさの条件が混ざる**（F4）
- 場所：ElementaryDivisorTheorem.lean:386–398
- 内訳：すべて条件。形の条件 4（`block_pos`、`two_mul_block_le`、`proportion_pos`、`proportion_le_one`）、大きさ 2（`degree_pow_le`、`le_degree`）。大きさの 2 つは候補 11。
- 確かさ：コードを読んで確かめた。

**22. `EdgeCoordinates`：6 フィールド。docstring の半分は構造体に入っていない対象の説明**（F4）
- 場所：ElementaryDivisorTheorem.lean:349–367
- 内訳：選ぶもの 4（`origin`、`originBasisChange`、`terminusBasisChange`、`transition`）。条件 2（`mk_terminusBasisChange_inv`、`eq_of_origin_eq`）。
- 何が起きているか：docstring は「`p` は一意化元、群 `Γ` が自由に作用、`δ ∈ Γ`、`δ⁻¹ = originBasisChange e * diag(p⁻¹,…,1,…) * terminusBasisChange b`」と状況を説明し、最後に「Only coordinates are recorded: `p`, `Γ` and `δ` are no part of the structure」。構造体だけ読むと、4 つの関数の間の関係は 2 条件しかなく、「辺」であることは `edgeHeckeOperator` の式（:782）を読んで初めて分かる。主定理の中では辺の集合が `X × ParahoricCosets`、`H × Ed`、`E` の三通りに現れる。
- どう直せそうか：担当外の Divisibility/HeckeEdges.lean が実際の `Γ`・`δ` を持っているはずなので、そこで「辺のグラフ」を対象として定義し、`EdgeCoordinates` はその座標表示として導く。少なくとも `eq_of_origin_eq` を「辺 ↦（始点、始点での剰余類）が単射」と読める形にする（:1187 がそれを全射として導いている）。
- 確かさ：構造体と主張は読んで確かめた。HeckeEdges 側は見ていない（推測）。

**23. `IsEdgePairing (b b')`：`b'` は `b` から決まる**（F4）
- 場所：Edges.lean:368–373
- 内訳：2 フィールド。`adjoint`（`ρ(g)` と `ρ(gᵀ)` が `b` で随伴）、`mul_eq_pow`（`b β * b' β = p^(N c₀)`）。
- 何が起きているか：整域では `b' = p^{Nc₀}/b`。`b'` は `nearInverse`（「`b'` を掛けて戻す」）のために持っている証明用のデータ。インスタンスは `edgePairingWeights` 一つ（:400）で、`b' β = ∏_s 多項係数`、`b β = ∏_s p^{…} · adjointWeight`。数学的には `b` は「`n!^N/β!` で正規化した双対基底とのペアリング」で、`dividedPowerCoeff`（:152、同じ多項係数の積）と同じ量だが、つながりは主張に出ない（候補 30）。
- どう直せそうか：`b' := 多項係数の積` を主にして `b := p^{Nc₀} / b'` と定義し、述語は `adjoint` だけにする。
- 確かさ：コードを読んで確かめた。

**24. `IsAverage`：パラメータ 7 個、フィールド 3 個**（F4）
- 場所：InvariantAverage.lean:296–309
- 内訳：パラメータ `τ ι ρ t c D I`。フィールドはすべて条件：`map_conjSubst`（不変）、`map_monomial_eq_zero`（悪い単項式で消える）、`sub_evalAtOne_mem`（次数 `≤ D` で、共役の悪い係数が `J` に入るなら `I ψ ≡ c ψ(1)` mod `J`。`J` は全称）。
- 何が起きているか：三つ目は「`I` は、悪い単項式を法として `c ·`（`1` での値）」という一つの数学的な主張だが、`∀ J` と `∀ a ∈ levi` の入れ子で書かれている。`c`（＝ `p^{k² f}`）と `D`（次数の上界）は述語の引数。`evalAtOne c` はスカラー `c` を汎関数に埋めた定義（:208）。インスタンスは `invariantAverage_spec`（:988）一つ。
- どう直せそうか：「悪い単項式の張る部分空間の、Levi 共役で安定な包」`Bad` を定義し、三つ目を `I − c·ev₁ ∈ (Bad の零化)` の形に。
- 確かさ：コードを読んで確かめた。

### D. 同じものが二度（F5）

**25. 単項式・形式・作用の表し方が二系統ずつある**（F5、F8）
- 場所：TwistingData.lean:63 `Exponents N k n := ZMod N → Monomials (Fin k) n` と `Fin k × ZMod N →₀ ℕ`（`exponentOf β` で移る）。:137 `polyAction`（多項式への作用）と :146 `letterRep`（係数ベクトルへの作用）、一致が :321 `polyAction_polyOfCoeffs`。
- 何が起きているか：欠損は `(exponentOf β).weight (T.defectWeight i a r)`（Edges、AveragingMap）、`weight (T.defectWeight i a a') α`（RootLemma、DefectCount。`α : … →₀ ℕ`）、`T.defectWeight i b b' ⬝ᵥ β`（DefectCount.lean:137。`β : … → ℝ`）の三通りに書かれ、`defect` という定義はない。docstring は毎回「the defect … is the weighted degree for `T.defectWeight`」と説明し直している（FrobeniusFactors.lean:659–661、:731–733、Edges.lean:656–658、:700–702、:741–744、DefectCount.lean:126–129、:566–569、:696–699、:747–750、:829–832、:1028–1032）。根の補題は多項式の側（`polyAction`、`gaussFiltration`）、辺と平均は係数ベクトルの側（`letterRep`）。
- どう直せそうか：`T.defect i a a' : (Fin k × ZMod N → ℝ) →ₗ[ℝ] ℝ` を定義し、`Exponents` と `Finsupp` からの読み替えを一か所に置く。
- 確かさ：コードを読んで確かめた。

**26. `depthScaling`（`w^depth`）、`depthPower`（`p^depth`）、`diagonal_pow_depth`（`t^depth`）**（F5）
- 場所：Edges.lean:251 `depthScaling`、:263 `depthScaling_eq_kroneckerPi`。ElementaryDivisorTheorem.lean:772 `depthPower`。TwistingData.lean:290 `diagonal_pow_depth`
- 何が起きているか：同じ対角行列を `t = w`、`t = p` で別々に定義。`depthPower = depthScaling²` は :811 の docstring に「So `D ^ 2 = T.depthPower k n r`」と文章で書いてあるだけ。`T.depth k n r` は `k`・`n` を明示の引数に取る（`β` の型から決まる）。
- どう直せそうか：`depthDiag (t : R)` 一つにする。
- 確かさ：コードを読んで確かめた。

**27. 根の補題が三つの形、「欠損が大きい ⇒ 割り切れる」が五段**（F5）
- 場所：RootLemma.lean:877 `HasBoundedIncrements.weight_zeroOrder_mul_card_le`（`RootAt` 版、結論 `ν q ≤ q ν'`）、:946 `defect_nonpos_of_extreme_term`（同じ主張を `a a' i` で。仮定 `hc` は `HasBoundedIncrements` を書き下したもの）、:1060 `weight_defectWeight_nonpos_of_least`（標数 `p` の体、増分 1）。続きが :995 `mem_gaussFiltration_sub_defect_div_three` → Edges.lean:662 `pow_add_dvd_of_le_defect` → :703 `pow_dvd_letterRep_mulVec_of_mem_allEdgesForms` → :726 `allEdgesForms_le_defectConditions` → :746 `IsEdgePairing.pow_dvd_pairing_letterRep`。
- 何が起きているか：それぞれ必要な段だが、仮定（`a ≠ a'`、増分、`∀ g ∈ rootSL …`）と docstring（`X_s`、`Y_s` の説明）を毎回くり返す。`RootAt` の束ね（`D.varX`、`D.varY`、`D.card`）と、束ねない `T.rootVar a a' s` が混ざる。`D.card` は `T.q` の別名（:253「as a constant whose casts `simp` keeps」）。
- どう直せそうか：外に見せる根の補題は :946 一つにし、`RootAt` は RootLemma.lean の中の道具に閉じる。
- 確かさ：主張を読んで確かめた。

**28. `IsVacuumCombination` は `IsAdmissibleCombination … (A := univ) (n := 0) (d := 0) (p := True)` と同じもの**（F5、F3）
- 場所：JetConjugatesAndBounds.lean:675 `IsVacuumCombination`、:684。ThetaLiftGauge.lean:486、:519、:537、:550
- 何が起きているか：`IsAdmissibleCombination f A q d p B x`（Seesaw 側の定義）は、台 `A`、整性の素数 `q`、分母 `d`、「大きさの条件を課すか」の命題フラグ `p : Prop`（`True`/`False` を渡す。:440 では `False 0`、:492 では `True`）、大きさ `B` を一度に持つ。Kernels では `univ`・`0`・`0`・`True` を入れた形が 4 つの補題に出て、それを `IsVacuumCombination` に移す補題が別にある。:495 のコメント「`q = 0`: no prime is coprime to `0`, so integrality asks for nothing」。:486・:519・:537・:550 は、ほぼ同じ主張（`∑ ‖σΨ‖ ≤ B` 版、`‖σΨ‖ ≤ M` 版、その `IsVacuumCombination` 版、指示関数版）。
- どう直せそうか：`IsAdmissibleCombination` を「台」「整性」「大きさ」の三つの述語に分ければ、`IsVacuumCombination` は「大きさ」そのものになり、:486–550 は一本とその系になる。
- 確かさ：Kernels 側は読んで確かめた。`IsAdmissibleCombination` の定義本体（Seesaw/AdmissibleCombinations.lean）は見ていない（引数の意味は :680–683 の docstring から）。

**29. `omega_mem_raises_of_schurJet_le` と `…_of_jet_minorProd_le` は仮定 15 行が同じ**（F5）
- 場所：ThetaLiftGauge.lean:190–207、:264–281。:302 と :339 はどちらも `ω (1, 1 * 1 * 1) Φ = Φ` と書き直して `x = d = y = 1` で当てる（:313、:353）。
- 何が起きているか：「`d` が `p` の上で対角行列 `u τ`」「`x`、`y` が `p` の上で整」「`Ψ` が標準」の設定が二つの主張で丸ごとくり返される。違いは `h_bound` の中身（jet 行列の成分か、小行列式の積に沿う jet か）だけ。
- どう直せそうか：「`p` で対角化された平行移動」の設定を一つの述語にまとめる。`x = d = y = 1` の場合を先に述べて一般の場合を系にするか、その逆かを一方向に。
- 確かさ：コードを読んで確かめた。

**30. `monomialLattice`、`dividedPowerLattice`、`dividedPowerCoeff` は定義だけで使われていない。docstring は「安定」と言う**（F5、docstring と中身）
- 場所：Edges.lean:152 `dividedPowerCoeff`、:157、:169 `monomialLattice`、:176 `dividedPowerLattice`。モジュール docstring :20–21「the spans `H ⊇ H°` …; both are stable under `GL_k(W)`」
- 何が起きているか：`grep` では `monomialLattice`・`dividedPowerLattice` は `New`・`Lib` 全体で Edges.lean の定義と docstring にしか現れない。安定性の補題はない（近いのは :233 `polyAction_map_monomial`）。一方 `edgeHeckeOperator` の docstring（ElementaryDivisorTheorem.lean:776）は「the values of `F` are coefficients in the basis `(n! ^ N / β!) z ^ β`」と、この格子の言葉で説明している。
- どう直せそうか：使うなら `edgeHeckeOperator` と `IsEdgePairing` をこの二つの格子で述べる（候補 23）。使わないなら消して docstring を直す。
- 確かさ：grep で確かめた。

**31. `q` の書き方が 4 通り**（F5、F8）
- 場所：`T.q : ℕ`（TwistingData.lean:116）、`(T.P : ℝ) ^ N`（DefectCount.lean:973、:1018、PieriCone.lean:521）、`Nat.card (ResidueField W)`（InvariantAverage.lean:337、:663、RootLemma.lean:67）、`D.card`（RootLemma.lean:253）、`T.p ^ (T.frobExp * N)`（Edges.lean:357 の docstring、:403 の `T.frobExp * N`）。`log_p q` は `T.frobExp * N` と書かれる。
- 確かさ：コードを読んで確かめた。

**32. `p_dvd_letterMatrix_of_mem_parahoric` が 3 本**（F5、F3）
- 場所：TwistingData.lean:249（偶数）、:260（奇数）、:271（まとめ。仮定が `h_even : isEven s = true → τ i < τ j`、`h_odd : isEven s = false → τ j < τ i`）
- どう直せそうか：偶奇を「向き」の型にして、`τ` の順序を向きで反転する一つの主張に。
- 確かさ：主張を読んで確かめた。

### E. 場合分け・符号・Bool（F3）

**33. 偶奇が `Bool`、符号が `if … then 1 else -1`、深い変数が `ℕ` の 0/1**（F3、F8）
- 場所：TwistingData.lean:88 `isEven : ZMod N → Bool`、:67 `twoBlock k r b : ℕ := if b < r then 0 else 1`、:155 `deepIndicator : ℕ := if isEven x.2 ↔ r ≤ x.1 then 1 else 0`、:163 `rootVar := (if isEven s then a' else a, s)`、:131 `letterMatrix`（`if isEven s then ↑g else g⁻¹.1ᵀ`）。PieriCone.lean:50 `v : T → Bool`、:58（`if v x.2 then (1 : ℝ) else -1`）、:71。FrobeniusFactors.lean:79 `parityCofactor`、:340・:362・:414（`(if T.isEven s then 1 else -1) * …`）。RootLemma.lean:249 `sign : ℤ`（`-1`・`1`・`0` の三値）、:273 `crossSign : R`、:404 `moveSign : ℤ`、:400（`if isEven D.letter then -r else r`）。DefectCount.lean:451（`height y = if isEven y.2 then y.1 else -y.1`、仮定として 2 回）。Depth.lean:59 `deepIndicator_eq_zero_or_eq_one`、:279（`if isEven v.2 then 1 else -1`）
- 何が起きているか：数学では「文字 `s` が標準表現か双対表現か」という一つの区別。それが Bool、±1（ℤ・ℝ・`R`）、0/1（ℕ）、`if` での添字の入れ替えに形を変えて現れ、「偶数なら＋、`a'` 側、`r ≤ b` が深い」という規約を docstring が毎回書き直している。`deepIndicator` は冪の指数にも（`w ^ deepIndicator`）、積の長さにも（`ℓ + deepIndicator`、FrobeniusFactors.lean:87）、重みにも使うので ℕ になっている。
- どう直せそうか：`Parity`（`std`/`dual`）の型と、`Parity.sign : ℤˣ`、「深い」の述語 `IsDeep r (b, s) : Prop`（＋ decidable）を置く。`twoBlock` は `Fin 2` か Bool の述語へ。Iwahori は `parahoric W Fin.val`（DefectCount.lean:67 の注記）ではなく名前を付ける。
- 確かさ：コードを読んで確かめた。

**34. 位置の番号 `Fin r × Fin (m + 1)` が二種類の位置を一つに押し込んでいる**（F3）
- 場所：Depth.lean:262 `entryRow`、:266 `entryCol`（`if t.2 = 0 then t.1 + r else k - t.2`）、:524（`if t.2 = 0 then zeroColumnPolynomial … else nonzeroColumnPolynomial …`）、:429（`hl : l ≠ 0`）
- 何が起きているか：`k = 2r + m` の行列の右上ブロックのうち、「`(a, a+r)` の対角の位置」（`l = 0`）と「最後の `m` 列」（`l ≥ 1`）を `Fin (m+1)` の `0` とそれ以外で区別。扱いは全く別（:421 と :480）。
- どう直せそうか：`Fin r ⊕ (Fin r × Fin m)` にする。
- 確かさ：コードを読んで確かめた。

**35. 切り捨ての引き算と `max`**（F3）
- 場所：ElementaryDivisorTheorem.lean:640（`w ^ (c - 1)`）、Edges.lean:137（`w ^ (m - d)`）、InvariantAverage.lean:131（`card σ * f - c.factorization p`）、DefectCount.lean:211（`k - (∑ …) / m`）、:357（`α - m • exponentOf δ`）、RootLemma.lean:104（`adicFiltration w t := {x | w ^ ⌈t⌉₊ ∣ x}`。`t < 0` は `0` に切り上げ）、ThetaLiftGauge.lean:80（`max c 0`）、:349（`max (boxes κ N) 1`）
- 確かさ：コードを読んで確かめた。

### F. 名前と記号（F6）

**36. 一文字の名前が、同じフォルダの中で別の意味に使われている**（F6）
- `P`：`Parameters`（Kernels 全体）／フロベニウスの輪の素数冪 `T.P`（ElementaryDivisors 全体）／実数 `P`（PieriCone.lean:50、:137）／可逆行列 `P : GL I O`（Edges.lean:80、:543）／部分加群 `P`（Colength）。
- `T`：`FrobeniusCycle`／文字の型 `T : Type`（PieriCone.lean:50）／実数 `T`（`HasConjugateGrowth σ Q T L w A`）／`leviTensor` の docstring の `T`（InvariantAverage.lean:477）。
- `N`：文字の数／添字の型 `N`（DefiniteKernelSize.lean:46）／水準の自然数 `N`（ThetaLiftGauge.lean:369、:428）／`let N := card n'`（:346）／部分加群 `N`（InvariantAverage.lean:694）。
- `L`：添字の型（DefiniteKernelSize）／半線形写像（JetConjugatesAndBounds.lean:84）／増大度 `L : ℕ`（:542）、`L : ℕ+`（:840）／体 `L`（Depth.lean:144）／添字の型 `L`（ElementaryDivisorTheorem.lean:261）／Levi（docstring）／格子／`let L : ℝ`（損失、FrobeniusFactors.lean:754）。
- `h`：形式の係数ベクトル（Edges、AveragingMap）／`GL_k(W)` の元（FrobeniusFactors。モジュール docstring に「Here `h` is a matrix in `GL_k(W)`, not a form」と断り書き）／欠損の閾値 `h : ℝ`（TwistingData.lean:189、DefectCount.lean:134）／`Gf` の点（Kernels）。
- `r`：ブロックの大きさ `ℕ`／添字 `r : Fin k`（Edges.lean:651、AveragingMap）／`W` の元（RootLemma.lean:399）／係数 `r x`（JetConjugatesAndBounds.lean:677）。
- `τ`：添字の札 `Fin k → ℕ`／無限素点／深さの閾値 `τ : ℕ`（Depth.lean:135–147、:645、:661 の `T.deepForms k n r τ`）／置換（PieriCone.lean:76）／自己同型（DefiniteKernelSize.lean:292）。深さの閾値は `d`（TwistingData.lean:195）、`δ`（Depth.lean:805 の docstring、Edges.lean:575）、`τ` の三通り。
- `d`：次数／対角のアデール点（ThetaLiftGauge.lean:197 `x d y`）／分母の自然数（:369）／行列 `d`（Edges.lean:571）／`P.d`（素数）／`raises d d' c` の基点。
- `c`：合同の精度（`w^c`）／変数の重み `c : … → ℝ`（RootLemma）／尺度 `c : ℂ`／定数 `c ≠ 0`／`c*`、`c₀`、`c₂`、`c_div`。
- `D`：`Data P`／`RootAt`／次数の上界 `D : ℕ`（InvariantAverage）／スラブの次数 `D : T → ℝ`（PieriCone）／`let D := dim + 1`（JetConjugatesAndBounds.lean:403）／`⌊c_div · …⌋₊`（ElementaryDivisorTheorem.lean:1140）／docstring の対角行列（:807）。
- `b`：ペアリングの重み／添字 `b : Fin k`／アデール `b`／指標 `b`／水準 `b : ℝ`（RootLemma.lean:567）／剰余類 `b`（`EdgeCoordinates`）。
- `w`：`√p`（docstring）／有限素点／増大の指数 `w : ℝ`／重み `w`。
- 確かさ：コードを読んで確かめた。

**37. 「weight」が 10 通り以上**（F6）
- 場所：`defectWeight`（変数の実数の重み）、`indexWeight`・`scaledIndexWeight`・`entryWeight`・`copyWeight`（FrobeniusFactors.lean:112–136）、`rootVector` による「row weight / column weight」（InvariantAverage）、`largeWeightSubmodule`、`adjointWeight`・`IsAdjointWeight`（多項係数の商で、対角の双線形形式の値。変数の重みではない）、`edgePairingWeights`（同じく形式の値）、`diagonalWeight`（ThetaLiftGauge.lean:124。`p` 進ノルムの積）、`poleOrder`・`zeroOrder`（RootLemma.lean:262、:269。docstring は「The weights …」）、`AutChar.HasWeight`、`IsLiftWeight`、`diagramWeight`（行の長さ）、`Finsupp.weight`。ほかに「depth」「height」（DefectCount.lean:451、RootLemma.lean:1062 の変数名）「level」「slope」「cost」（Depth.lean:528）「order」。
- 何が起きているか：前回の報告の候補（weight の多義）の続き。ElementaryDivisors の中だけでも、変数への線形な重み（defect、height、depth、index/entry/copy）と、単項式ごとのスカラー（adjoint、edgePairing）が同じ語。`copyWeight`（:120、定義が 5 行の式）と `entryWeight`（:134）は同じ重みの「写しごとの式」と「変数ごとの式」（一致が :583）。
- どう直せそうか：変数への線形な重みは「…Weight」、単項式ごとの値は「…Gram」「…Norm」などに分ける。`copyWeight` は `weight (entryWeight …)` を定義にして、写しごとの式を補題にする。
- 確かさ：コードを読んで確かめた。

**38. 同じ二変数に `X_s, Y_s` と `u_s, ū_s`。同じ添字集合 `ℤ/N` に「文字」と「写し」**（F6）
- 場所：`rootVar a a' s`（TwistingData.lean:163）が、RootLemma では `Y_s`（`varY := rootVar fst snd`、:234。`varX := rootVar snd fst`、:231）、TwistingData.lean:167 と Edges.lean:655–658 では `u_s`（`ū_s` が相手）。変数の添字は `Fin k × ZMod N`（`(b, s)`）、写しの成分は `ZMod N × Fin k × Fin k`（`(j, b, c)`）、`Exponents` は `ZMod N → …` と、文字の位置が前後する。「letter」（形式の変数の組）と「copy」（一般行列の写し）は同じ `ZMod N` で、`i + ℓ`（FrobeniusFactors.lean:413、:745、AveragingMap.lean:445 の `j + ℓ`）だけずれて対応する。
- 確かさ：コードを読んで確かめた。

**39. 名前が中身と合っていないもの**（F6）
- `stepanov_count`（RootLemma.lean:65）：中身は「`q` 個の剰余類すべてで `E` 位の零点 ⇒ `E q ≤ deg`」という次数と零点の比較。docstring は「Stepanov's count」。
- `New.Rows` 名前空間（DefiniteKernelSize.lean:41）：行（rows）とは関係のない、定値の核の整性と大きさ。`New.Parameters.` 名前空間に jet の補題（`P` は暗黙）。`New.Average`、`New.FrobeniusCycle`、`New`（素）が ElementaryDivisors の中で混ざる。
- `ThetaLiftGauge.lean`：前半（`raises`、`p` 進ゲージ）と後半（:388 以降、「`𝔪` を法とする関数から作るデータ」。整性と大きさの両方）は別の話題。後半は `DefiniteKernelSize.lean` の入力。
- `defectConditions`（部分加群）、`IsEdgeCondition`（述語）、`edgeIntegralConditions`・`edgeResidueConditions`（部分加群）、`translatesIn`（一般形）、`deepForms`：どれも「平行移動の係数が、ある単項式の集合でイデアルに入る」形式の加群だが、名前に共通点がない。
- `evalAtOne c`：「`1` での値」ではなく「`c` ×（`1` での値）」。
- `edgeRestriction`（Edges.lean:452）：「制限」だが、始点の関数を辺に**引き戻す**行列（`Δ ρ(g_e)` を掛ける）。`pairingMap` の docstring は `Add`、`nearInverse` は `Inv`、`defectAverage` は `Av` と、docstring の中の名前とコードの名前が別。
- `divisorConstant`：「単因子の定数」ではなく、深い形式の次元の和の上界（`c_div`）。
- `IsLargeDegree`：次数 `n` が大きい条件と、`n` が小さい条件（`n^4 ≤ q`）の両方。
- 確かさ：コードを読んで確かめた。

**40. `σ` の型が 4 通り**（F6、F8）
- 場所：`σ : ℂ → ℂ`（`HasConjugateGrowth`、JetConjugatesAndBounds.lean:542）、`σ : ℂ ≃+* ℂ`（:745、:838、DefiniteKernelSize 全体）、`σ : Gal(ℂ/K P)`（:83、:624）、`σ : ℂ →+* ℂ`（:103）。`norm_jet_le_of_isVacuumCombination` は `ℂ ≃+* ℂ` を受けて、中で `P.normPreservingAut σ`（`K` 上で同じノルムを与える自己同型）に取り替える（:753–754）。
- 何が起きているか：共役は本来 `K` 上の自己同型でしか jet と整合しない（`IsJetConjugation`）。大きさの主張は全自己同型で述べたいので、ノルムを保つ取り替えを挟む。この取り替えは主張には現れない。
- 確かさ：コードを読んで確かめた（:751–757）。`normPreservingAut` の定義は見ていない。

### G. 数の型（F8）

**41. 重みと閾値が ℕ・ℤ・ℝ を行き来する**（F8）
- 場所：`rootVector : ℤ`（FrobeniusFactors.lean:107）→ `indexWeight : ℝ`（:112）。行の重みは `(α.weight (…) : ℤ) / (T.P : ℝ) ^ ℓ`（AveragingMap.lean:444）。閾値 `defectThreshold : ℕ` は、`defectConditions … (h : ℝ)` には ℝ として、`IsAverage … (t : ℤ)` には `2 * defectThreshold k c * T.P ^ ℓ : ℤ` として渡る（:538、:492）。`t : ℝ`（DefectCount.lean:712）と `t : ℕ`（:765、:848、:1042）。`deepIndicator : ℕ`、`depth : ℕ`、`defectWeight : ℝ`、`sign : ℤ`、`crossSign : R`、`poleOrder : ℕ`、`slope : ℝ`。`divisorConstant : ℝ` は `⌊… ⌋₊` で ℕ に（ElementaryDivisorTheorem.lean:931）。主定理の `l : ℕ` と上界 `(3 c_div + θ m) * … : ℝ`。
- 確かさ：コードを読んで確かめた。

**42. 体積が `volume`（ENNReal）、`volume.real`、`‖·‖ₑ` の三通り。個数が `Fintype.card` と `Nat.card`**（F8）
- 場所：PieriCone.lean:232–233（`volume … = ENNReal.ofReal |det|⁻¹ * volume …`）、:386、:460、:521（`volume.real`）。DefectCount.lean:905–906、:942–943（`volume … ≤ ‖D ^ n / n !‖ₑ`、`‖B ^ k / k !‖ₑ ^ N`）、:852（`volume.real`）。主定理は `Nat.card X * Nat.card I`（ElementaryDivisorTheorem.lean:1214）、その手前の補題は `Fintype.card V * Fintype.card (Exponents N k n)`（:1126）。指数は `(parahoric …).index : ℕ` を ℝ に（:643）、`relIndex`（DefectCount.lean:771）。
- 確かさ：コードを読んで確かめた。

### H. 名無しの定数（F2）

**43. 基底 `Q`・左逆 `R`・`d` が、三つの主張で別々に `∃` される**（F2）
- 場所：Edges.lean:79 `exists_mul_inv_eq_mul_diagonal`（`∃ Q R P t`）、:565 `exists_originFunctions_factorization_det_dvd`（`∃ Q R d`、4 連言）、:629 `mulVec_mulVec_eq_self_of_mem_originFunctions`（`Q R d` を仮定で受ける）。ElementaryDivisorTheorem.lean:68 `exists_elementary_divisors_mod_summand`（`∃ U t`）、:921 `IsLargeDegree.exists_basis_det_dvd`（`∃ Q R d`、4 連言。`Q.range = originFunctions` に強めたもの）、:1046（`∃ s : Finset`）。:1146–1151 で辺と双対の辺について 2 回 `obtain`。
- 何が起きているか：数学では「`M_all`（始点だけで決まる関数）は自由な直和因子で、`M ⊆ M_all` の指数は `w^l` を割る」という一つの事実。`Q` は `M_all` の基底、`R` は射影、`d` は包含の行列。これが `∃ Q R d, … ∧ R * Q = 1 ∧ Q * d = edgeRestriction ∧ d.det ∣ …` と行列の言葉で二度述べられ、間を :629 がつなぐ。
- どう直せそうか：「`originFunctions` は直和因子」「`ColengthDvd (originFunctions) (range edgeRestriction) (w^l)`」の二つの主張にする（`ColengthDvd` は基底なしで述べられる）。
- 確かさ：主張を読んで確かめた。

**44. `exists_depthScaling_mul_letterRep_eq : ∃ A, Δ ρ(u) = A Δ`**（F2）
- 場所：Edges.lean:272
- 何が起きているか：「パラホリックが中間の格子を保つ」を、`∃ A` で述べている。`A = Δ ρ(u) Δ⁻¹` は決まっている（`O` で `w` が零因子でなければ一意）。
- 確かさ：主張を読んで確かめた。

### I. docstring と中身が合っていない所

**45. 定義の docstring に、もとの存在定理の主張が残っている**
- PieriCone.lean:165–172 `signedStepShift`：docstring は「Let `P > 1`. The step map … Up to a constant that does not depend on `σ`, its determinant is `detOneSubPerm …`」（定理の主張）。定義は `permStep v 1 1 - permStep v 0 1`（`P` も `σ` も出ない）。
- DefectCount.lean:599–604 `defectShiftInteger`：「There is an integral vector `σ ≥ 0` of degree at most … that lies in `T.defectCone a (-1)`」。定義は `if isEven x.2 ∧ x.1 ≤ a then (P² − 1) (P²)^{a − x.1} else 0`。
- DefectCount.lean:823–843 `defectSlabDegrees`：20 行の定理の主張。定義は `n + k + 1 + ∑ b, (4t • defectConeShift a) (b, s)`。モジュール docstring :33–35 も、この定義を「the dimension of the forms of bounded defect is at most …」と定理として紹介している。
- ElementaryDivisorTheorem.lean:676–693 `edgeRightIndex`：17 行の定理の主張。定義は `⟨r, _⟩ : Fin k`。
- ElementaryDivisorTheorem.lean:29 と :1115：`New.FrobeniusCycle.edgeConditionData` を参照しているが、その名前の宣言はない（あるのは `edgeConditionData_spec`）。PieriCone.lean:174–182 の `exists_det_permStep_eq`、DefectCount.lean:613 の `exists_mem_defectCone_sum_le`、ElementaryDivisorTheorem.lean:697–721 の `exists_isEdgeCondition` も、今はない宣言の名前。
- Depth.lean:389–390 `interpolationGraph`（「Graph of the low-cost polynomials that represent a dot product at every entry point」）、:413、:419、:478、:519、:559：何の多項式かは、もとの定理の名前からしか分からない。
- 確かさ：コードを読んで確かめた。「今はない」は ElementaryDivisors の中の grep による。

**46. `norm_jet_translate_le` の使われない仮定**
- 場所：JetConjugatesAndBounds.lean:625 `(_hA : 0 ≤ A)`。`norm_jet_le_of_isVacuumCombination`（:747）は `hA` を受けてそのまま渡す。DefiniteKernelSize.lean:311 は、そのために `hB₀ : 0 ≤ B` を作っている。
- 確かさ：コードを読んで確かめた。

**47. `elementary_divisors_length` は使われていない**
- 場所：ElementaryDivisorTheorem.lean:1272。`grep` では `New`・`Lib` 全体でこのファイルにしか現れない。モジュール docstring が「the statement in lengths」として紹介しているので、読む人のための言い換えとして置いてあるとみられる。消す候補ではなく、「主定理の読み方」として先頭に置く候補。
- 確かさ：grep で確かめた。

### J. そのほか、読みにくい構造

**48. 辺の関数の添字が `(H × Ed) × L`、`(H × X) × Exponents`、`X → I → O` の間を `regroup` で行き来する**
- 場所：ElementaryDivisorTheorem.lean:264 `regroup`、:276 `edgewise`、:300 `pairingMap`、:307 `nearInverse`、:842–852（主張の中に `Prod.map id Prod.fst`、`𝓔.terminusBasisChange ∘ Prod.snd ∘ Prod.snd`、`Prod.map id 𝓔.origin`、`fun e : H × X × ParahoricCosets W k r ↦ transposeGL (𝓔.originBasisChange e.2)`）、:1121–1124（`src src' : H × Ed → V`、`g g' : H × Ed → GL`）
- 何が起きているか：「辺の上の、`O^H ⊗`（形式）に値を取る関数」という一つの対象が、添字の積の順序を変えた三つの型で書かれ、`H` が「辺」の側に吸収されている（`H × Ed` を辺の集合として扱う。:1124 の `h_card : card (H × Ed) = card V * index`）。`V` は主定理では `H × X`。
- どう直せそうか：`EdgeFn Ed H := Ed → (H → Exponents → O)` のように値の型を先に決め、`H` を辺に混ぜない。
- 確かさ：主張を読んで確かめた。

**49. `valuedIn X C`、`translatesIn`、`ColengthDvd`、`IsOntoUpToColength`：主定理の結論が二重の言い換えを経る**
- 場所：ElementaryDivisorTheorem.lean:110 `valuedIn`、:1213 `IsOntoUpToColength (T.p : O) f.range m Y (…)`
- 何が起きているか：主定理の結論は `IsOntoUpToColength p L m Y c`（＝ `Y L ≤ L ∧ ∃ l ≤ c, ColengthDvd L (Y L ⊔ p^m L) (p^l)`）、さらに `ColengthDvd` は「どんな有限族も、行列式が `z` を割る正方行列で `N` に入る」。docstring の「the colength of `Y L + p^m L` in `L` divides `p^l`」から Lean の主張までが遠い。これは担当外（Reduction/Lattices/Colength.lean）の定義なので、候補としては「主定理の docstring に `IsOntoUpToColength` を開いた形を書く」か「`elementary_divisors_length` を読む人向けの正面に置く」（候補 47）。
- 確かさ：定義は Colength.lean:38、:108 を読んで確かめた。

**50. Kernels の三つのファイルの長い docstring と、設定のくり返し**
- 場所：ThetaLiftGauge.lean:176–189、:249–263、:292–301、:331–338、:360–365（毎回「Take the theta kernel of scale …, at any level `K`, of the standard definite spaces of ranks `n`, `n'` …」）。JetConjugatesAndBounds.lean:865–884（① の docstring 20 行）。ElementaryDivisors/DefectCount.lean:690–709、:741–763、:823–841、:1022–1039（フロベニウスの輪・作用・欠損の定義を毎回 10 行以上で言い直す）、FrobeniusFactors.lean:651–663、:721–739、Depth.lean:526–538、:566–578、:596–605、:623–643。
- 何が起きているか：対象に名前（`defect`、根、`Av` の設定）がないので、主張ごとに文章で定義し直している。主張の固有の部分は末尾の 2〜3 行。
- どう直せそうか：候補 20・25・33 の定義を入れれば、docstring は固有の部分だけにできる。
- 確かさ：コードを読んで確かめた。

**51. `positiveStepSet` は 4 つの引数 `D σ τ Y` を持つ証明用の集合**
- 場所：PieriCone.lean:76–81。現れるのは途中の補題 :230 `volume_positiveStepSet` と :332 `sum_indicator_positiveStepSet` の主張だけで、最後の体積の定理（:383、:518）の主張には出ない（そこに出るのは `pieriCone`、`degreeSlab`、`permStep`、`detOneSubPerm`）。
- 何が起きているか：「二通りに数える」（:332）ための集合で、`σ = 1, Y = Ω` と `τ = 1, Y = univ` の二つの場合しか使わない。定義を読んでも体積の定理の意味にはつながらない。
- どう直せそうか：`private` にするか、二つの場合を別の名前に。
- 確かさ：主張を読んで確かめた（外で使われないことは PieriCone.lean と DefectCount.lean の主張の範囲で）。

---

## 3. ファイルごとの読んだ範囲

| ファイル | 行数 | 読んだ範囲 |
|---|---|---|
| Kernels/DefiniteKernelSize.lean | 379 | **全部**（主張も証明も） |
| Kernels/ThetaLiftGauge.lean | 566 | **全部**（主張も証明も） |
| Kernels/JetConjugatesAndBounds.lean | 905 | 主張と docstring は**全部**。証明は :1–564、:630–670、:751–787 を読んだ。残り（:565–629 の一部、:671–750、:788–905 の証明）は読んでいない |
| ElementaryDivisors/TwistingData.lean | 449 | 定義・主張・docstring は**全部**。証明は読んでいない |
| ElementaryDivisors/RootLemma.lean | 1073 | 定義・主張・docstring は**全部**。証明は読んでいない |
| ElementaryDivisors/Depth.lean | 847 | 定義・主張・docstring は**全部**（`shallowTranslation` の定義本体を含む）。証明は読んでいない |
| ElementaryDivisors/PieriCone.lean | 550 | 定義・主張・docstring は**全部**。証明は読んでいない |
| ElementaryDivisors/InvariantAverage.lean | 1015 | 定義・主張・docstring は**全部**。証明は読んでいない |
| ElementaryDivisors/FrobeniusFactors.lean | 825 | 定義・主張・docstring は**全部**。証明は :747–786（`abs_defect_sub_copyWeight_le`）だけ |
| ElementaryDivisors/Edges.lean | 766 | 定義・主張・docstring は**全部**（`allEdgesForms`・`originFunctions` の定義本体を含む）。証明は読んでいない |
| ElementaryDivisors/AveragingMap.lean | 692 | 定義・主張・docstring は**全部**。証明は読んでいない |
| ElementaryDivisors/DefectCount.lean | 1091 | 定義・主張・docstring は**全部**。証明は読んでいない |
| ElementaryDivisors/ElementaryDivisorTheorem.lean | 1292 | 定義・主張・docstring は**全部**。証明は :1066–1100、:1131–1181 だけ |

読み方についての注意：
- 主張は、証明の本体を取り除く小さいスクリプト（宣言の先頭から `:= by` または `:=` の行までを残す）を通して読みました。`instance`・`def`・`structure`・`abbrev` は本体まで残る設定です。主張が途中で切れていないことは、各ファイルで結論の行（`… := by`）まで出ていることを見て確かめましたが、スクリプトの取りこぼし（一行で書かれた短い補題の証明が残る／消える）は主張の読みに影響しない範囲です。
- 担当外で見たもの：Reduction/Lattices/Colength.lean の `ColengthDvd`・`IsOntoUpToColength` の定義、Divisibility/HeckeEdges.lean と Divisibility/MarkOperator.lean のモジュール docstring と `isLargeDegree_of_le_card` の主張、study/notes/findings-divisibilityError-experiment.md の記号表（① の指す宣言）。
- 確かめていないこと：`IsAdmissibleCombination`・`normPreservingAut`・`le_of_hasLogBound`・③ の本体。Divisibility 側での主定理の使われ方の細部（「例外的な素数」の扱いは MarkOperator のモジュール docstring の記述をそのまま引いた）。ElementaryDivisors の大部分の証明（したがって「この数はここから来る」のうち、証明を見たと書いていないものは、主張と docstring からの読み取り）。
