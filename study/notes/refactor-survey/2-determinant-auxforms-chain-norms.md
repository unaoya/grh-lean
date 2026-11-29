# リファクタリング候補の調査 2：Determinant/AuxiliaryForms・Chain（SquareLaw、TriangleLifts、TriangleNorms）・Norms

対象は `grh-snapshot/src/New/Determinant/` の 16 ファイル（約 11,400 行）。場所は `Determinant/` からの相対パスと行番号で書く。
読み方：全ファイルについて、定義・構造体の全文と、定理・補題の docstring と主張（型）を結論まで読んだ。証明の本体は、数の出どころと定数の中身を確かめる所だけ読んだ（どこを読んだかは各候補の「確かさ」に書く）。
担当外で定義だけ確認したもの：`UpperBound/Objects/Parameters.lean`（`GridIndex`、`gridSigns`、`gridParam`、`gridWeight`、`gridDiagEquiv`）、`Chain/Moduli.lean`（`lRatioProd`、`HasAbsUpToNormPower`、`IsRamifiedRatio`、`quotientRatio`）、`Twist/LongForms.lean`（`IsAuxiliaryForm`、`exists_span_isAuxiliaryForm_eq_top`、`integral_forms_long`）、`Exchange/OneSquare.lean` の `one_square_identity_of_isEdgeFamily` の主張、Lib の `cosetTerm`・`vacuumCoeff`・`rallisSeries`・`IsSharp`。

---

## 1. 筋のまとめ

### (a) 二つの格子、道、曲がり角、周期の三つ組 — 補助の形式ができるまで

**節点と空間**（`AuxiliaryForms/PathData.lean`、`UpperBound/Objects/Parameters.lean`）

- 節点は三つ組 `(z, a, b) : Bool × ℕ × ℕ`。`z = false` が `Y^a_b`、`z = true` が `Ỹ^b_a`（添字が入れ替わる）。
- 添字集合 `GridIndex z i j` は「土台 `r + z` 個」に「長さ `t + z` の塊を `i` 個」「長さ `t − z` の塊を `j` 個」足したもの。つまり階数は
  - `Y^i_j`：`r + i·t + j·t`
  - `Ỹ^j_i`：`r + 1 + i·(t+1) + j·(t−1)`（`card_gridIndex`）
- 負の符号は土台にしかなく、個数は `(m − j + z) / 2`（`negCount_gridSigns`）。だから `j = m` の行（`Y^i_m`、`Ỹ^m_i`）は全部正定値で、これが「最後の道」。出発点 `Y_m = (false,0,m)` と `Ỹ^m_0 = (true,0,m)` も正定値。

**Ỹ の塊が t−1 と t+1 で、Y_0 に直線を足す理由**（階数の計算は `card_gridIndex` から自分で確かめた。「理由」という言い方は私の読み取り）

- 対角線上で `rank Ỹ^j_j = r + 1 + j(t+1) + j(t−1) = (r + 2jt) + 1 = rank Y^j_j + 1`。つまりどの `j` でも `Ỹ^j_j = Y^j_j ⊕ (符号 (−1)^j の直線)`（`gridSpace_diag`、PathData:260）。周期はいつも「階数 n の群 ⊂ 階数 n+1 の群」に沿った積分 `diagonalPeriodForm` になる。
- 対角線の一つ隣では `rank Ỹ^{j+1}_j = r + 1 + j(t+1) + (j+1)(t−1) = r + (2j+1)t = rank Y^{j+1}_j`。二つの空間が一致する（`gridSpace_subdiagEquiv`、DiagonalTurns:64）。ここが対角線上の曲がり角でシーソーを掛ける共通の空間 `S`。
- `j = 0` で直線を足す（`gridSpace` の `| 0, true, 0, 0 => (spaceY 0).sum (signedSpace 1)`）のは、上の「+1」の出発点。端の `(m, m)` では `GL(n+1) ⊃ GL(n)` の分岐則（`IsBranchingPairing`、パラメータが交互に並ぶ `gridParam_interlace`）で周期が有限和になり、端の `(0, 0)` では「`Y_0 ⊕ 直線` の深いレベルの形式を `U(Y_0)` に制限すると `Y_0` のレベル `J_M` の形式を全部検出する」（`gridRestrictionPoint_spec`）が使える。
- `Ỹ` の階数は全部偶数、`Y` は `i + j` の偶奇で変わる（`card_gridIndex_mod_two`）。`gridParam true` は全成分に `+1` がつく。

**法と水準**

- `ϖ = D.piM`、`b = D.natB`、`Q` は捻り `ϑ` の素点の積。`gridModulus ϑ = 𝔪 = ϖ^b Q`。第一列だけは `triangleModulus z ϑ`：`Y` 側 `𝔪₀ = ϖ Q`、`Ỹ` 側 `𝔟 = ϖ^b`。
- `nodeLevel`：`Y_b = (false, 0, b)` では自明（＝ `J(𝔪)`）、ほかは「`𝔟` を法として 1」。

**道と曲がり角**（`GridPaths.lean`、添字だけの組合せ論）

- `TwoGridPath m`：`(m,0)` から `(0,m)` へ「上か左」に進み、対角線を `(l,l)` で一度だけ横切る道。記録の仕方は「両半分とも `(0,m)` から `(l,l)` へ `down`／`right` で進む `GridPath`」。`half false` は `Y` 側（逆向きに読む）、`half true` は `Ỹ` 側（添字を入れ替えて読む）。
- `first m`：`(0,0)` を通る（両半分が第一列を下る）。`last m`：`(m,m)` を通る（両半分が行 `m` を進む）。
- `Turn Γ (i,j) Γ'`：節点 `(i,j)` を `(i+1,j+1)` に取り替える。対角線の外（`inner`）と上（`diagonal`）の二種類。`turn_induction`：`m²` 個の正方形を一つずつ、最後の道から最初の道へ戻る帰納法。

**道のデータと周期**（`PathData.lean`）

- `EdgeTuple ϑ`：節点の対ごとに `𝔪` を法とする行列一つ。`formMap S z p`：道 `p` に沿って、`down` は転置持ち上げ `transposedMove`、`right` は持ち上げ `liftMove`（有限部分のデータは行列 `S e` の指示関数）を合成したもの。
- `IsPathDatum N w Ψ`：`Ψ : EdgeTuple ϑ → ℂ` が (0) 辺 `w` の行列だけに依る、(i) 許容される族 `g` の作用で `edgeCharProd g w` 倍を除いて不変、(ii) 縦の辺（指標に捻りが乗る辺）の行列が左逆を持たなければ 0、(iii) 値が高々 `N` 個の 1 の冪根の和。
- `PeriodTriple = (ϑ, y', φ)`：捻り、`Y_m` 上の共役形式、`Ỹ^m_0` 上の形式。
- `gridPeriod Γ Ψ g x = ∑_{S} Ψ_ϑ(S) · diagonalPeriodForm(Γ の Y 側に沿った y' の像, Γ の Ỹ 側に沿った φ の像)`。
- `IsProportional Γ Ψ Ξ`（`Ψ ∝ Ξ`）：各実点 `g` で、`gridPeriod Γ Ψ g x = β · Ξ x` となる `β` が**三つ組 `x` に依らずに**ある。

**最初の道**（`GridFirstColumns.lean`、`FirstPath.lean`、`DeepLevel*.lean`）

1. `Θ^♭ = transposedChain 1 true 0`：`Ỹ^m_0` のレベル `𝔟` の形式を `Ỹ^0_0` のレベル `𝔟` の形式へ。全射（`gridLevelForms_eq_map_transposedChain`、FirstPath:235）。証明は三角形 `z = true` の鎖の単射性（`eq_zero_of_weightedChain_triangleLift_eq_zero`）から。
2. `res^♭ = flatRestriction g = diagonalPeterssonFunctional g ∘ flatChainMap`：`φ` を「`y ↦ ∫_{U(Y_0)} ȳ(h) (Θ^♭φ)(h g)`」を Petersson 積で表す `Y_0` 上のレベル `J_M` の形式に送る。`g = gridRestrictionPoint` で全射（`flatRestriction_range_eq_top`、FirstPath:367）。その中身が `DeepLevelVanishing` の消滅判定（深いレベルの Poincaré 級数、尖点での評価、急なパラメータ `IsSteep` から停留点 `ω`）。
3. `∫_{[U(Y_m)]} y' · Θ_ϑ(r φ) = diagonalPeriodForm ϑ g (transposedChain ϑ false 0 y') (Θ^♭ φ) = firstPathFactor · gridPeriod (first m) firstPathDatum g (ϑ, y', φ)`（FirstPath:391, 427、GridFirstColumns:805）。`firstPathDatum = Ψ⁰` は、点データの積 `Ψ¹`（各辺の行列が標準の包含に還元されることの指示関数）を水準の剰余類で平均したもの。

**曲がり角**（`Turns.lean`、`DiagonalTurns.lean`）

- `TransfersPeriods Γ' Γ k c`：`Γ'` 上の道のデータ `Ψ'`（冪根の数の上界 `N`）から `Γ` 上の道のデータ `Ψ`（上界 `k·N`）ができて、`Ψ ∝ Ξ` なら `Ψ' ∝ Ξ / c`。
- 対角線の外：`Ψ = turned`（`Ψ'` の「相手」`matchOf`）。四角形の法則（下の (b)）で和が `κ / c ϑ` 倍になる。`k = 1`。
- 対角線の上：シーソーで周期を共通の空間 `S = Y^{j+1}_j` 上の積分 `columnPeriod` に移し、直線のテータ核を反転（`columnLineFactor_spec`：`‖c‖² · #(𝔪 を法とする列ベクトル) = 1` の因子と加法指標によるフーリエ変換）、四角形の法則、もう一度シーソー（`rowPeriod`）。`k = vectorCountBound`。
- どちらも `c ϑ ≠ 0` で `‖c ϑ‖² = C · (Nm Q)^k · turnRatio i j ϑ²`（`HasAbsUpToNormPower`）。`turnRatio i j ϑ = lRatioProd (μ_{i+1} μ_{j+1}) t (ϑ^{j+1})`、つまり `∏_{1≤s≤t} |L^{MQ}(s, (νϑ^{j+1})⁻¹) / L^M(s, ν⁻¹)|`。
- 合成（`exists_transfersPeriods_first_last`、DiagonalTurns:680）：`TransfersPeriods (first) (last) (vectorCountBound^{m²}) c`、`|c| ~ ∏_{i,j<m} turnRatio i j`。

**最後の道**（`LastPath.lean`、`SpanningForms.lean`）

- 全部正定値なので形式は代数的形式 `LastPathForm z j = AlgForm …`、持ち上げは `chain (lastPathKernel ϑ z) …`。
- `lastPathPeriod Ψ y = Ξ`：`∑_S Ψ(S) · classIntegral( h ↦ lastPathPairing( y false の m 回持ち上げの h での値, y true の m 回持ち上げの diag(h, u^m) での値 ) )`。有限和。`lastPathPairing` は整数行列 `lastPathBranching`（分岐則）による双線形形式。
- `isProportional_lastPathPeriod`（LastPath:1149）：**どんな** `Ψ` でも `Ψ ∝ Ξ(Ψ ϑ)(y, φ) / triangleGLCard false ϑ m`。
- `Ξ` の分母：`N = lastPathPeriodDenominator ≤ exp(x^99 b²)` を掛けると `Nm Q` と素な素数で整（SpanningForms:244）。`Ξ` の大きさ：自明な捻りで `‖σ Ξ‖ ≤ exp(x^200 b²) √B_false √B_true`（SpanningForms:357）。

**補助の形式**

- 合わせると `stdLevelIndex(levelY ϑ m) · ∫ y' · Θ_ϑ(r φ) = β · Ξ_ϑ(y', φ) / c ϑ`（SpanningForms:432）。`y'` にデルタ形式 `δ_x(v)` を入れると、`(c ϑ / c 1) · Θ_ϑ(r φ)` の点 `x` での値が双対の対 `dualPairing` を通じて `β · Ξ` で読める（:672）。
- そこから (a) `Nm Q` と素な素数で `(c ϑ / c 1) • Θ_ϑ(s • r φ)` が整、(b) 自明な捻りで共役の二乗ノルムが `exp(2 x^201 b²) · B` 以下（:703）。`Ỹ^m_0` の短い形式（`IsShort (exp (x^99 b²))`）が `gridLevelForms m` を張り（:789）、`r` が全射なので、`Y_0` のレベル `J_M` の形式全体が「持ち上げが整で短い」形式で張られる（`exists_span_short_lifts_eq_top`、:819）。
- `Twist/LongForms.lean` で目標の形式に射影して `IsAuxiliaryForm γ y`（`γ ϑ = c ϑ / c 1`、`‖γ ϑ‖ = (Nm Q)^{e/2} ∏_{i,j<m} turnRatio i j ϑ`）。
- **定理 C での使い道**（`integral_forms_long` の証明を読んだ）：与えられた `y_1…y_n`（`n ≥ (1 − 4/b²) d`）を補助の形式 `z_1…z_{n'}` で基底に延ばす。必要なのは、(1) `γ ϑ • Θ_ϑ z_i` が `Nm Q` と素な素数で整、(2) `Θ_1 z_i` の共役の二乗ノルム ≤ `exp(2 x₁² b²)`、(3) `|γ(ξ_ι)|⁻²` の高さ ≤ `b`（`2 m² t x₁ ≤ b`）。延ばす費用は `n'(2 x₁² b² + b) ≤ d·b`。`TwistedLattice.covolume_add_index_nonneg` に入れて結論。

### (b) 四角形の法則と三角形

**四角形の法則の正確な形**（`Chain/SquareLaw.lean`:62）

`SquareLaw χ σ c L L'`（`R` 有限環、`σ : b ⊕ a ≃ n`、`L : Matrix a n R → ℂ`、`L' : Matrix n b R → ℂ`）は三つの条件：

1. `L (k x) = χ(det k) L x`（`k ∈ GL_a`）
2. `L' (y k) = χ(det k) L' y`（`k ∈ GL_b`）
3. **対応する（matched）関数の対 `(Φ, Ψ)` すべてについて** `∑_y Ψ y · L' y = c · ∑_x Φ x · L x`

`AreMatched ⊤ σ χ Φ Ψ` は：`Φ` は `γ⁻¹` の後ろの `a` 行（`invLastRows σ γ`）の形の行列の外で 0、`Ψ` は `γ` の前の `b` 列（`firstCols σ γ`）の外で 0、そして `Φ(invLastRows γ) = χ(det γ) Ψ(firstCols γ)`（`γ ∈ GL_n`）。

つまり「四角形が定数倍を除いて可換」というのは**写像としての可換ではなく**、「有限部分のデータ（行列の関数）を対応するものに取り替えると、行列についての和が `c` 倍で一致する」という主張。

**格子での形**（`exists_squareLaw_grid_hasAbsUpToNormPower`、Turns:733）

`a, b < m`、格子 `z` について、`∃ κ : ℂ`（0 でもよい、捻りに依らない）、`∃ σ`（添字の全単射）、`∃ c : MFoldTwist → ℂˣ` で

- `HasAbsUpToNormPower c (if z then turnRatio b a else turnRatio a b)`
- すべての `ϑ`、`(a, b+1)` の形式 `f`、`(a+1, b)` 上の線形汎関数 `l` について
  `SquareLaw (edgeChar(columnEdge) · edgeChar(rowEdge))⁻¹ σ (κ / c ϑ) L L'`、
  `L x = l(transposedMove x₂ (liftMove x₁ f))`（`(a+1,b+1)` 経由）、`L' y = l(liftMove y₂ (transposedMove y₁ f))`（`(a,b)` 経由）。

**定数の絶対値が L 値の比になる仕組み**

1. `Exchange/OneSquare.lean`:994 `one_square_identity_of_isEdgeFamily` が `∃ C κ, ∀ i, ∃ c ≠ 0, ‖c‖² = C · lValueProd (𝔪 i).places (ν i) t ∧ …` を出す（主張だけ確認）。`lValueProd` は L 値の積。
2. `Chain/Moduli.lean` の `CriticalPair.lValueProd_mul_inv_eq`：`lValueProd(M ∪ Q, (νϑ)⁻¹, z) = lValueProd(M, ν, z) · (Nm Q)^{z²} · lRatioProd ν z ϑ²`。
3. だから `‖c ϑ‖² = (C · lValueProd(M, ν, t)) · (Nm Q)^{t²} · lRatioProd(ν, t, ϑ^n)²`、つまり `HasAbsUpToNormPower c (lRatioProd …)`。`ν = squarePair.character = μ_{a+1} μ_{b+1}`、`n = b+1`（`Y`）または `a+1`（`Ỹ`）。

**三角形**（`TriangleLifts.lean`、`TriangleNorms.lean`）

- 三角形の位置 `(i, n)` の空間は `gridSpace i z 0 n`（**行の番号 `i` は `gridSpace` の「ずらし」`o`**）。`triangleLift z ϑ i n : (i,n) → (i,n+1)` は点データ `pointDatum`（包含行列の指示関数、法は `triangleModulus`）による持ち上げ。`triangleNegEquiv` は `(0,0)` の形式を `(i,0)` へ等長に写す（空間の符号を `i` 回反転）。下向きの矢 `d`：`(i, n+1) → (i+1, n)` は「左の対」に沿った転置持ち上げ。
- `TriangleNorms.lean` は抽象化：空間 `F i n`、矢 `a t i n`、`d t i n`、重み `w t n`、等長 `j i : V → F i 0`、関係 `M c f`（「`c` の絶対値は `f`」）、`L r k`。
  - `SquareCommutes i n β`：`w_n · a∘d = (w_{n+2} / conj β) · d∘a`（こちらは**写像として**定数倍で可換）。
  - `SquareAdjoint i n κ`、`IsTriangle`（4 条件）、`HasSquareModuli`（4 条件）。
  - 結論 `IsTriangle.exists_inner_weightedChain_eq`（:489）：`i + n = m` のとき `⟨X x, X(s y)⟩ = κ_t · (w_0 w_1^n / w_n) · ⟨x, s(S_i ⋯ S_{m−1} y)⟩`、`M κ (∏_{i<r<k≤m} L r k)`。`S t i` は行 `i` の最初の矢のグラム作用素。
- 具体化は `ChainNorms.lean`:664（担当外、該当行だけ確認）：`HasSquareModuli D.m (triangleGLCard z) HasAbsUpToNormPower quotientRatio …`（`z = false`）。`quotientRatio i j ϑ = lRatioProd (μ_j / μ_i) t (ϑ^{j−i})`。`z = true` は `IsTriangle` だけ（単射性だけ使う）。
- `SquareLaw.sum_eq_nextDatum`（SquareLaw:189）が「四角形の法則 → 点データと `nextDatum` についての等式（群の位数つき）」、`squareLawFourierFactor_spec`（:521）がそのフーリエ変換版（定数 `γ`、`‖γ‖² · #R^{#T(#T+2#N)} = 1`）。三角形の `SquareCommutes` の重み `w = triangleGLCard`（`GL` の位数）はここから来る（`ChainNorms` 側の証明は読んでいないので、この一文は名前と主張からの読み取り）。

**L 値の比が二系統ある**：鎖のノルム側は `quotientRatio i j`（`1 ≤ i < j ≤ m`、指標 `μ_j/μ_i`、捻り `ϑ^{j−i}`）、補助の形式側は `turnRatio i j`（`0 ≤ i, j < m`、指標 `μ_{i+1}μ_{j+1}`、捻り `ϑ^{j+1}`）。どちらも `lRatioProd (·) t (·)`。

### (c) 一本の持ち上げのノルム（`Norms/AdjointThetaLift.lean`、`VectorKernel.lean`）

- `DescentPair O`：空間 `W`（階数 `r`）と正定値の `V = I_n`（階数 `r + t`）。`O.thetaLift hfit : W の形式 → O.FormV`（`V` 上の代数的形式）は、最高ウェイトベクトルのデータ `O.fockDatum(highestVector)` による `formLift` を `toAlgForm` で読んだもの（:164）。
- `VectorKernel`：`θ_W(g, h) = O.vectorKernel g h`（ウェイト表現に値をとる核。`⟨ζ, θ_W(g,h)⟩ = fockDatum(ζ̄)` のテータ核）。`thetaLift y = ∫ y(g) θ_W(g, ·) dg`（:395）。随伴は類の和 `normalizedDescent`（`inner_thetaLift`、:301）。
- 有限部分のデータ `blockFn`（:445）：`π_M Q` を法とする `n × r` 行列の関数。選んだ素点では「包含行列の指示関数」、`Q` の素点では `ψ_w(det(行 O.incl の塊))`。`‖blockFn‖² = #∏_{w∈Q}GL_r(k_w) · (Nm Q)^{t r}`（:489）。レベル `J_M` について「鋭い」（`IsSharp`）。
- **Rallis の級数**
  - `vacuumCoeff M b g = (b(det g) · finMultiplier(g)^M)⁻¹`（`mc(γ)`、真空ベクトルの行列係数が `g` で変わる倍率）。
  - `cosetTerm M b A y' y γ = mc(g_γ) · ⟨y', g_γ · y⟩`。`γ` は「有限点 `Gf`」を「`π_M Q` とその共役の外で整な点」で割った剰余類、`g_γ = cosetRep γ` は選んだ代表。
  - `rallisTerm ϑ j V y' y γ = cosetTerm(r+t, charV, …) / #((r+t)×r 行列 mod π_M Q)`（:731）。
  - `liftSeries = rallisSeries (r+t) charV … : y ↦ (g ↦ ∑_γ mc(g_γ) y(g g_γ))`、`rallisOperator ϑ j V`（:791）はそれを `principalForms V` 上の線形作用素にしたもの `R`。`⟨x, R y⟩ = ∑_γ cosetTerm`。
- **定数の中身**（主張を順に読んだ）
  1. `exists_hasSum_rallisTerm_inner_singleLift`（:930）：`∃ A ≠ 0, ⟨Θx, Θy⟩ = ∑_γ A · gramFactor · rallisTerm`。`A = singleLiftRallisFactor j C = C · dim(ウェイト表現)`、`C` は Lib の Rallis 内積公式から来る名無しの定数。
  2. `gramFactor = [K₀ : levelGroup_V] · #∏_{w∈Q}GL_r(k_w) · (Nm Q)^{t r} / #∏_{w∈M}GL_r(k_w)`（:617）。
  3. `gramFactor / #行列 = chosenFactor · twistFactor`（`gramFactor_div_card`、:669）。
     - `twistFactor = c_Q = (Nm Q)^{r t} ∏_{w∈Q} ∏_{i=t+1}^{t+r} (1 − q_w^{−i})`
     - `chosenFactor = ∏_{w∈M} ∏_{i=t+1}^{t+r}(1 − q_w^{−i}) / #GL_r(k_w)`
  4. `c = singleLiftGramFactor j A = A · chosenFactor`（捻りに依らない）。
  5. `exists_adjoint_singleLift_comp_eq`（:1029）：`∃ c ≠ 0, ∀ ϑ, Θ* ∘ Θ = (c · twistFactor) • rallisOperator`。
  
  まとめると `c_j = C（Rallis 公式の定数）× dim（ウェイト表現）× chosenFactor（選んだ素点の因子）`、`c_Q = twistFactor`（捻りの素点の因子）、`R = ∑_γ mc(γ) γ`。

---

## 2. 候補（重要な順）

### 候補 1［F2・F5］同じ定数 `c : MFoldTwist → ℂˣ` と `Ψ`、`β` が、段ごとに別々の `∃` で出し直されている

- 場所：
  - `AuxiliaryForms/Turns.lean`:733 `exists_squareLaw_grid_hasAbsUpToNormPower`（`∃ κ σ c`）
  - `Turns.lean`:963 `exists_transfersPeriods_off_diagonal`（`∃ c`）
  - `DiagonalTurns.lean`:616 `exists_transfersPeriods_diagonal`、:658 `exists_transfersPeriods_of_turn`、:680 `exists_transfersPeriods_first_last`（`∃ c`）
  - `SpanningForms.lean`:432 `exists_integral_lowerChainUpTo_eq_lastPathPeriod`（`∃ c, … ∃ Ψ, … ∃ β`）
  - `SpanningForms.lean`:672 `exists_dualPairing_eq_mul_lastPathPeriod`（同じ `∃ c, ∃ Ψ, ∃ β`）
  - `SpanningForms.lean`:703 `exists_lowerChain_integral_and_weylNormSq_le`（`∃ c, ∃ s`）
  - `SpanningForms.lean`:819 `exists_span_short_lifts_eq_top`（`∃ c`）
  - `Twist/LongForms.lean`:63 `exists_span_isAuxiliaryForm_eq_top`（`∃ e γ`、`γ = c ϑ / c 1`）
- 何が起きているか：四つの主張が同じ前置き
  `∃ c : D.MFoldTwist → ℂˣ, D.HasAbsUpToNormPower (fun ϑ ↦ c ϑ) (∏ i ∈ range D.m, ∏ j ∈ range D.m, D.turnRatio i j) ∧ …`
  で始まる。数学では「曲がり角 `(i,j)` の定数 `c_{ij}(ϑ)`、その積 `c(ϑ)`、最後の道のデータ `Ψ_ϑ`」は一度決めたら同じもの。Lean では毎回 `obtain` で取り直すので、主張だけ読むと「同じ `c` か」が分からない。`HasAbsUpToNormPower` 自体も `∃ C k` で、`C`、`k` に名前がない。
- どう直せそうか：`turnConstant D i j : MFoldTwist → ℂˣ`（選択でよい）と `firstToLastConstant D := ∏ turnConstant`、`lastPathDatum D ϑ : EdgeTuple ϑ → ℂ`（`firstPathDatum` を `turned` で `m²` 回動かしたもの。`turned` は既に明示的な構成）を定義にして、主張を「`lastPathDatum` は道のデータ」「`firstToLastConstant` の絶対値」「周期の等式」に分ける。`TransfersPeriods` の中の `∃ Ψ`（Turns:821）も `turned` を指す形にできる。
- 確かさ：主張はコードで確かめた。「`Ψ` を定義にできる」は `isPathDatum_turned`（Turns:536）が `let Ψ := c.turned ε ψ Ψ'` と明示しているのを見ての判断。対角線上の場合に `ε`（`σ`）と `ψ` をどう選ぶかは証明を読んでいない。

### 候補 2［F1］`x^98 → x^99 → x^200 → x^201 → x^202 → 2 x₁²` の積み上げ（SpanningForms から LongForms へ）

- 場所と数（`AuxiliaryForms/SpanningForms.lean`）：
  - :174 `lastPathPairingDenominator_spec`：`log N ≤ D.x ^ 98 * D.b ^ 2`
  - :244 `lastPathPeriodDenominator_spec`：`N ≤ exp (D.x ^ 99 * D.b ^ 2)`
  - :307 `card_stdClasses_lastPathLevel_le`：`≤ exp (D.x ^ 99 * D.b ^ 2)`
  - :322 `sqrt_weylNormSq_lastPathKernel_le`：`≤ exp (D.x ^ 99 * D.b ^ 2) * √…`
  - :789 `span_isShort_eq_top_gridLevelForms`：`IsShort (exp (D.x ^ 99 * D.b ^ 2))`
  - :357 `norm_lastPathPeriod_le`：`≤ exp (D.x ^ 200 * D.b ^ 2) * √(B false) * √(B true)`
  - :489 `dualHook_mul_exp_le`：`dualHook * exp (x^99 b²) * exp (x^200 b²) ≤ exp (x^201 b²)`
  - :703 `exists_lowerChain_integral_and_weylNormSq_le`：`≤ exp (2 * D.x ^ 201 * D.b ^ 2) * B`
  - :819 `exists_span_short_lifts_eq_top`：`≤ exp (D.x ^ 202 * D.b ^ 2)`
  - `Twist/LongForms.lean`:47 `IsAuxiliaryForm`：`≤ exp (2 * D.x₁ ^ 2 * D.b ^ 2)`（`x^99 + x^202 b² ≤ 2 x₁² b²`）
- 数の出どころ（証明を読んで確かめた）：
  - 98：`∑_τ m · |L τ| · (natB · log M + log q₁)`、`|L τ| ≤ natB · r⁴ + ⌈20 b⌉`（分岐の指標の指数）。
  - 99：`log M_pair + 2 m · log d`、`d = liftDenominator`。
  - 200：項の数 `L · G^m · G^{m+1}`（`G = exp(x^99 b²)` は類数の上界、`2m+1` 個の水準）、各項 `C · G^m · G^m`（`G` は核一回のノルムの上界、`C = ((natB r⁴)^(natB r⁴))^3` は分岐の対の上界）、`L ≤ lastPathBound · edgeMatrixCountBound^{2m}`。
  - 201：`dualHook · N · ‖Ξ‖`。`2 · 201`：ノルムを二乗するから。202：`2 x^201 b² + x^99 b²`（短い形式の `B = exp(x^99 b²)`）。
  - **どの不等式も最後は `D.le_of_hasLogBound` 一発**で、98・99・200・201・202 という指数そのものは余裕を持たせた選択。意味のある中身は上の式の左辺。
- 何が起きているか：同じ `exp (D.x ^ 99 * D.b ^ 2)` が五か所に、意味の違う量（分母、類数、核のノルム、短さ）の上界として書かれている。段が進むたびに指数が一つずつ上がる。`norm_lastPathPeriod_le` は「仮定が `B` なら結論は定数 × `√B`」の形に既になっているが、定数が数で書かれている。
- どう直せそうか：(1) `lastPathClassBound`、`lastPathKernelNormBound`、`shortFormBound` など意味ごとに名前を付ける（値は同じでよい）。(2) `norm_lastPathPeriod_le` を「項の数 × 一項の上界」（上の左辺）で述べ、数との比較 `≤ exp(x^200 b²)` を別の補題にする。(3) `IsAuxiliaryForm` の `exp(2 x₁² b²)` は引数にする（定理 C 側で必要なのは「完成の費用 `n'(…)` が `d·b` 以下」だけ）。
- 確かさ：コードを読んで確かめた（:184–231、:255–302、:364–419、:719–783、:827–839 の証明）。

### 候補 3［F3・F6］旗 `z : Bool` が格子を選び、さらに算術・添字の入れ替え・縦横の判定に使われている

- 場所と引用：
  - `PathData.lean`:189 `abbrev GridNode : Type := Bool × ℕ × ℕ`（`(false,a,b) = Y^a_b`、`(true,a,b) = Ỹ^b_a`）
  - `Parameters.lean`:56 `GridIndex`：`Fin (D.t + z.toNat)`、`Fin (D.t - z.toNat)`、`BlockIndex D.RowIndex Unit z.toNat`
  - `PathData.lean`:80, 87 `triangleTwist`、`triangleExponent`：`| false => … | true => …`
  - `PathData.lean`:174 `gridChar ϑ c l n`：`bif c then ϑ.pow (l + 1) else TameChar.one`、`upsilonU1 ^ ((card n + (!c).toNat) / 2)`。`c` は「縦の辺か」。
  - `PathData.lean`:468 `abbrev IsVerticalEdge (p q : GridNode) : Prop := p.1 ↔ p.2.1 ≠ q.2.1`
  - `PathData.lean`:473 `edgeChar`：`if e.1.2.1 = e.2.2.1 then e.1.2.2 else e.1.2.1`
  - `PathData.lean`:196 `nodeLevel`：`if !p.1 ∧ p.2.1 = 0 then ⊥ else …`
  - `PathData.lean`:323, 334：`transposedMove` の指標は `gridChar ϑ (!z) b`、`liftMove` は `gridChar ϑ z a`（`z` が「縦か」の旗に流用される）
  - `Turns.lean`:737, 966：`if z then D.turnRatio b a else D.turnRatio a b`
  - `GridPaths.lean`:227：`Turn Γ (bif z then (b, a) else (a, b)) …`
  - `LastPath.lean`:386：`D.gap - D.t - z.toNat`、:956：`range (D.m + (!z).toNat)`
  - `LastPath.lean`:1151、`SpanningForms.lean`:443, 568, 682：`fun z : Bool ↦ z.rec y φ`（二つの形式の組）
  - `TriangleLifts.lean`:263 `triangleBaseLevel`：`| false => D.chosenLevel | true => principalLevel …`
  - Bool の旗はほかに：`gridKernel z i j : Bool → …`（`true` = 負のパラメータ）、`IsEdgeFamily … d Φ`、`gridHarmonic o d c l z a b i j`（Bool が三つ、ℕ が六つ）。
- 何が起きているか：一つの `Bool` が (1) 格子 Y／Ỹ、(2) 辺が縦か横か、(3) パラメータを負にするか、(4) 0/1 の数、の四役。`D.gridHarmonic 0 false (!z) b z a b a (b + 1)` のような呼び出しは、どの引数が何か読めない。`Y^a_b` と `Ỹ^b_a` の添字の入れ替えは docstring で毎回断っている。
- どう直せそうか：`inductive Grid | Y | Ytilde`、`inductive EdgeDir | vertical | horizontal`（`vertical` = 指標に捻りが乗る）、節点は `structure GridNode where grid; a; b`。「縦か」は `Grid → Move → EdgeDir` の関数にする（`Y` では転置持ち上げが縦、`Ỹ` では持ち上げが縦）。`z.rec y φ` は `structure OuterForms where onY; onYtilde`。`turnRatio` の `if z` は「正方形の座標を Y の向きで言う関数」にまとめる。
- 確かさ：コードを読んで確かめた。

### 候補 4［F4］`HasDeepLevelSizes`：8 個の不等式の束。パラメータ 5 個のうち 4 個は使う所で式が決まっている

- 場所：`AuxiliaryForms/DeepLevelVanishing.lean`:131。使用は :759（`gridRestrictionPoint_spec` の証明）だけ（このファイルの中では。ほかのファイルは grep していない）。
- 内訳：引数 `(D) (n) (A L N : ℕ) (β m : ℝ)`。フィールド 8 個は全部条件（不等式）：
  `8 * (card n + 1) ^ 2 < A`、`N < A`、`2 * D.f * (card n + 1) + 2 ≤ A`、`D.M * cuspConst … ^ 2 ≤ β`、`2000 * (card n + L + 1) ^ 6 ≤ β`、`D.f ≤ β`、`β ^ (20 * A * (D.f + 1)) ≤ m`、`∀ w, m ^ (3 * card n + 2) ≤ ‖Φ w D.gridLevelGen.val‖`。
- 使う所の値（:755–759、読んで確かめた）：`A = D.r ^ 4`、`L = ⌈20 * D.b⌉₊`、`N = 20 * (card (Y 0 ⊕ Unit) + card (Y 0)) ^ 2`、`β = √D.M ^ ⌈D.x⌉₊`、`m = β ^ (20 * A * (D.f + 1))`（`pow_le := le_rfl`）。
- 何が起きているか：選ぶものは実質ない（全部 `D` から決まる）。`m` は `β` と `A` から決まる量なのに独立な引数。`m` という名前は持ち上げの本数 `D.m` と衝突する（docstring が「The radius `m` is a real number, not the number `D.m` of lifts」と断っている）。同じ 8 条件が `peterssonRestrictPoint_spec`（:649）ではばらばらの仮定 `h_rank … h_level` として**もう一度**書かれている。
- どう直せそうか：`m` を `deepRadius β A f := β ^ (20 * A * (f + 1))` にして引数から外す。`peterssonRestrictPoint_spec` は `h_size : HasDeepLevelSizes …` を取る。数の役割（`A`：減衰の指数、`N`：局所の対の下界 `β^{-N}` の指数、`β`：定数を全部押さえる量）は docstring にあるので、フィールド名に移す。
- 確かさ：コードを読んで確かめた。

### 候補 5［F1］消滅判定（DeepLevel 二ファイル）に直書きされた数

- 場所と数：
  - `DeepLevelVanishing.lean`:131 上の 8 条件（`8`、`2000`、`^6`、`20`、`3 card n + 2`）
  - :175 `pow_places_le_div`：`(8 * (2000 * (card n + L + 1) ^ 6) ^ (2 * card n ^ 2) * 2 ^ (2 * A)) ^ D.f ≤ m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ D.f`
  - :234 `integral_typeKernelMajorant_le`：同じ右辺 `m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ D.f` がもう一度
  - :86, 236, 263 ほか：`HasLargeGap (4 * A)`（`V` 側）と `HasLargeGap (2 * A)`（`V ⊕ ⟨1⟩` 側）がくり返し
  - :308, 513：`‖y x‖ ≤ S / 2`、しきい値 `(m⁻¹ ^ 2 / (D.M * cuspConst … ^ 2)) ^ card n` が三か所（:202, 316, 533）
  - :448 `norm_dsKernel_mul_pow_le`：`16 ≤ β`、`(2 * β) ^ (3 * A)`、`16 ^ A`
  - `DeepLevelPoincarePeriod.lean`:207 `sliceConst`：`(2 * (‖α‖ * ‖ω‖) ^ 2) ^ A * (16 ^ A * vol)`
  - :630 `tsum_div_norm_pow_le_of_separated`：`10 ≤ d`、`≤ 10 / d`、`finrank + 2 ≤ A`
  - :665 `norm_poincare_period_sub_le`：`2 * numInfPlaces * (card n + 1) + 2 ≤ A`、`8 * (card n + 1) ^ 2 < A`、`d ^ 2 ≤ R * firstMinimum`、誤差 `vol * sliceConst * S * (10 / d)`
  - `HasPrimitiveRoot5040`（1 の 5040 乗根）、`HasLargeGap A` = 「差が `500 n³ + A` 以上」
  - `DeepLevelVanishing.lean`:714–717, 787–793：`5 * D.logX + 3`、`D.r ^ 7`、`10 ^ 30 * (… * log β) ^ 3 ≤ r ^ 7`、`(6 * liftWeight 0 w) ^ (2 * (2 * ϱ + 2) + 2)`
- 出どころ（読み取れた分）：`2 f (n+1) + 2` は `V ⊕ ⟨1⟩` の実次元 + 2（詰め込みの補題の `finrank + 2 ≤ A`）。`8 (n+1)²` は行列係数の減衰の可積分性の条件。`4A` と `2A` は「`V` 側は減衰の半分を残す（`typeKernelMajorant` の `(2/‖u‖)^(2A)`）」ため。`S / 2` は「上界を半分にする」議論で、半分であること自体に意味はない（1 未満の定数なら何でもよい）。`10 / d` は詰め込みの補題の定数。
- 何が起きているか：仮定の大きさの条件と結論の誤差が、全部具体的な数の式。同じ式（しきい値、右辺）が複数の主張にそのまま写されている。
- どう直せそうか：しきい値 `cuspThreshold D n m`、積分の上界 `majorantIntegralBound β m A N f` を定義にする。`norm_poincare_period_sub_le` は既に「分離 `d` なら誤差 `10/d`」の形なので、これを手本に `S/2` の二つの補題も「誤差 ≤ `ε · S`、`ε < 1`」の形にできる。
- 確かさ：主張はコードで確かめた。出どころは docstring と主張の形からの読み取り（証明は :740–803 以外読んでいない）。

### 候補 6［F7・F6］定義に、もとの存在定理の docstring がそのまま付いている（名前は量、説明は定理）

- 場所：
  - `RegularParameters.lean`:171–175 `regularParameterMinimum`：docstring は「If every `l w` is a parameter of gap `c` …, then `l` is twice the Harish-Chandra parameter of some weight」。中身は `(insert 0 (univ.image fun i ↦ l w i / 2 + card n / 2)).min'`（整数の最小値）。
  - `LastPath.lean`:138–144 `interlacingWeightDifference`：docstring は水平の帯を取り除く定理の説明。中身は二つのウェイトの成分の差。
  - `LastPath.lean`:923–936 `lastPathPeriodTermCount`：docstring 14 行は `Ξ` が有界な項の和だという定理。中身は `N * (tuplesOn ϑ (last).edges).card`。
  - `GridFirstColumns.lean`:191–200 `diagonalPeterssonFunctional`：docstring は「There is a linear map `periodRepr` … such that …」。
  - `DeepLevelPoincarePeriod.lean`:107–117 `steepNumbering`：docstring は急であるという定理。中身は番号付け `finSumFinEquiv.trans …`。
  - `FirstPath.lean`:347–352 `flatRestriction`：docstring は「satisfies `IsFlatRestriction g`」。
  - `SquareLaw.lean`:240–243 `firstColumnTransition`。
  - `DeepLevelVanishing.lean`:641–649 `peterssonRestrictPoint_spec`（定義 `peterssonRestrictPoint` は符号の等式に沿った型の移し替え `h_signs ▸ ω` だけ。:636）
- 何が起きているか：定義を見ても「これは何という量か」が docstring から分からず、定理の内容は `_spec` 側に移っている（`_spec` 側の docstring は「Specification of the expression from …」の一行）。
- どう直せそうか：定義の docstring は量の説明だけにし、定理の説明を `_spec` に移す。`peterssonRestrictPoint` は定義をやめ、`gridSigns_true_zero` に沿った同一視を空間の側（`gridSpace` の `reindex`）に寄せる。
- 確かさ：コードを読んで確かめた。

### 候補 7［F7］存在の主張を「`P` への続き」の形に置き換えてある（`∀ P, (∀ q r, … → P) → P`）

- 場所：`AuxiliaryForms/GridPaths.lean`:316 `Turn.corner_of_lt`、:339 `Turn.corner_of_gt`、:358 `Turn.diagonal_cases`。
- 引用：
  `lemma Turn.corner_of_lt … (hij : i < j) (P : Prop) (h : ∀ (q : GridPath 0 m i (j + 1)) (r : GridPath (i + 1) j Γ.diagonalIndex Γ.diagonalIndex), Γ.half false = q.down.right.append r → Γ' = ⟨…⟩ → P) : P`
- 何が起きているか：数学の主張は「`i < j` なら、曲がり角は `Y` 側の半分で起き、`q`、`r` が存在して …」。それを `∃` を避けるために消去の形で書いてある（docstring の「Rewritten from `…exists_corner_of_lt`」から）。読む人には結論が `P` としか見えない。
- どう直せそうか：`Turn` の帰納型を「どの半分で・どの `q`、`r` で」を持つデータ（`structure InnerTurn`／`DiagonalTurn`）にして、`Turn.cases` に相当する場合分けを一つにする。あるいは素直に `∃ q r, …` に戻す（存在の数を減らすことが目的ではないので）。
- 確かさ：コードを読んで確かめた。

### 候補 8［F7］「次の曲がり角」を `Option` と走査で定義し、起きない場合は元の道を返す

- 場所：`GridPaths.lean`:138 `downPrefix : … → Option (GridPath …)`、:150 `turnCorner : … → Option ((ℕ × ℕ) × GridPath …)`、:159 `cornerSquare`、:163 `cornerPath`、:167 `corner_spec`（三つの場合の選言、それぞれが 3〜4 個の連言）、:374 `nextTurnSquare`、:382 `nextTurnPath`（`| _, _ => Γ`）、:393 `nextTurn_spec`。
- 何が起きているか：数学は「最後の道でなければ曲がれる角がある」（存在）。それを「`Y` 側を先に、末尾から走査して最初に見つかる角」という決定的な手続きにしてある。`cornerSquare` と `cornerPath` は同じ `turnCorner` の第一・第二成分。`corner_spec` は `p.cornerSquare = some (i, j) ∧ p.cornerPath = some (…) ∧ p = …` の形で、手続きの戻り値についての主張になっている。`turn_induction`（:424）で使うのは「どれか一つ曲がれる」だけ。
- どう直せそうか：`exists_turn : Γ ≠ last m → ∃ s Γ', Γ.Turn s Γ'` に戻すか、少なくとも `cornerSquare`／`cornerPath` を一つにし、`corner_spec` を「角がある／末尾が down／行 `b₀` の上」の三分類の帰納型にする。
- 確かさ：コードを読んで確かめた。

### 候補 9［F4］`Corner`（9 フィールド）と `IsTurn`（8 フィールド）：二つの使い道でどちらも `(z, a, b)` か `j` から全部決まる

- 場所：`AuxiliaryForms/Turns.lean`:75 `structure Corner (D) (B T : Type)`、:126 `structure IsTurn`。具体例は :850 `innerCorner z a b`、`DiagonalTurns.lean`:172 `diagonalCorner j` の二つだけ。
- 内訳：
  - `Corner`：節点 6 個（`low`、`lowExt`、`fst`、`snd`、`high`、`highExt`）と全単射 3 個（`sndEquiv`、`lowEquiv`、`highEquiv`）。全部「選ぶもの」の形だが、`innerCorner` では `lowExt = low`、`highExt = high`、`T = Empty`、全単射は恒等。`diagonalCorner` では全部 `j` から決まる。
  - `IsTurn`：全部条件。`fst_ne_snd`、`ne_low_and_ne_lowExt`（リスト `[c.fst, c.snd, c.high, c.highExt]` についての全称）、`endpoints_notMem`、`vertical`（選言）、`edgeChar_fst`、`edgeChar_snd`、`apply_highExt`、`updateLow_spec`（`let g' := c.updateLow g k; IsAdmissibleFamily g' ∧ g' c.low = k ∧ g' c.lowExt = … ∧ ∀ q, …` の四連言。うち後ろ三つは `updateLow` の定義から出るはず）。
- 何が起きているか：対角線の内と上を一つの証明で扱うための抽象。数学の絵（正方形の四隅と、対角線上では直線）は docstring の `V'`、`Ṽ'`、`W₁`、`W₂`、`V`、`Ṽ` で説明されるが、フィールド名は `low`／`fst`／`snd`／`high`。`updateLow_spec` は「`V'` は内側の節点だから、そこでは何でも作用できる」という意味だが、定義 `updateLow` の性質の束になっている。
- どう直せそうか：`Corner` を `inductive TurnSite | inner (z a b) | diagonal (j)` から六つの節点を計算する関数に替える。`IsTurn` の `updateLow_spec` は「`c.low` と `c.lowExt` は `IsAdmissibleFamily` の条件に `lowExt = low ⊕ 1` の形でしか現れない」という一文にする。
- 確かさ：コードを読んで確かめた。「後ろ三つは定義から出る」は `updateLow` の定義（:118、`update (update g c.lowExt …) c.low k`）と `ne_low_and_ne_lowExt` からの判断で、`low ≠ lowExt` が要る（`innerCorner` では `low = lowExt` なので、その場合は `blockInlGL (sumEmpty) k = k` に頼る）。

### 候補 10［F4］`IsBranchingPairing`：述語の中に結論の不等式と存在が入っている

- 場所：`AuxiliaryForms/LastPath.lean`:226。存在は :269 `exists_isBranchingPairing`、選択は :483 `lastPathBranching := (…).choose`。
- 内訳（3 フィールド）：
  1. `equivariant_spec`：`let N := branchingLineExponent κ e l; (∀ S R … 同変性) ∧ ∀ τ, (N τ).natAbs ≤ boxes κ (card n') + (e τ).natAbs`（同変性と、指数 `N` の上界が一つのフィールド）
  2. `norm_le`：`∀ M, boxes κ (card n') ≤ M → … ‖v' ⬝ᵥ B *ᵥ v‖ ≤ ((M ^ M) ^ 3 : ℕ) * √… * √…`
  3. `exists_integral_eq`：`∀ g, ∃ c, ∀ V η φ u K, ∫ … = c / stdLevelIndex K * classIntegral …`
- 何が起きているか：「分岐の対」の定義が、(1) 不変性という性質、(2) 大きさの上界 `(M^M)^3`、(3) 周期を計算するという定理、の束。`branchingLineExponent`（:211）は与えられた `(κ', e')` ではなく `regularParameterColumns l`、`regularParameterDetExp l`（`l` から作り直した標準のウェイト）で定義されていて、述語の引数 `e'` と見かけ上つながらない。同じ三つが `LastPath.lean`:522 `lastPathBranchingExponent_spec`、:543 `norm_dotProduct_lastPathBranching_mulVec_le`、:556 `exists_integral_eq_lastPathPairing` として `lastPathBranching` についてもう一度全文で書かれている。
- どう直せそうか：`B` を「分岐の行列 × 双対」の合成として定義し（`exists_isBranchingPairing` の docstring が「branching matrix of `exists_branching_matrix` followed by the duality」と言っている）、三つの性質は別々の定理にする。`(M^M)^3` は `branchingNormBound M` と名前を付ける。`c`（実点 `g` ごとの定数）にも名前を付ける。
- 確かさ：コードを読んで確かめた。「合成として定義できる」は docstring からの推測。

### 候補 11［F5］同じ内容が「束ねた `_spec`」と「ばらした補題」の両方にある

- 場所：
  - `LastPath.lean`:395 `lastPathWeights_spec`（三連言）と :448 `isLiftWeight_lastPathColumns`、:455 `gridWeight_eq_lastPathDetExp`、:461 `isHCParam_lastPathColumns`（それぞれの成分）
  - `LastPath.lean`:492 `isBranchingPairing_lastPathBranching` と :522、:543、:556（候補 10）
  - `TriangleLifts.lean`:546 `exists_hasSum_inner_triangleFirstLift`（(a)(b) の束）と :464 `mem_triangleBase_of_inner_eq_inner_triangleFirstLift`、:491 `eq_zero_of_triangleFirstLift_eq_zero`、:510 `exists_hasSum_triangleRallisTerm`
  - `TriangleNorms.lean`:292 `chainAdjoint_spec` と :314 `exists_chainAdjoint`、:328 `chainCommutes_spec` と :343 `exists_chainCommutes`、:351 `HasSquareModuli.chainCommutes_spec` と :371 `HasSquareModuli.exists_chainCommutes`、さらに :385 `exists_chainCommutes_and_chainAdjoint`（合計 7 本で二つの事実）
  - `DeepLevelVanishing.lean`:596 `eq_zero_of_petersson_translate_eq_zero` と :649 `peterssonRestrictPoint_spec`（同じ定理。後者は符号の型を移し替え、8 条件をばらしたもの）と :733 `gridRestrictionPoint_spec`、`FirstPath.lean`:303 `eq_zero_of_gridRestrictionPoint_diagonalPeriodForm_eq_zero`（同じ主張を Petersson 積で書いたものと `diagonalPeriodForm` で書いたもの）
- どう直せそうか：束ねた方かばらした方のどちらかを消す。`TriangleNorms` は `chainSquareProduct c n`（:275、`∏ k ∈ range n, c k`）を使う `_spec` 版だけにして、`∃` 版は呼び出し側で作る。
- 確かさ：主張を読み比べて確かめた。

### 候補 12［F5・F2］一本の持ち上げのグラム形式が四通りの規格化で述べられ、定数が「引数つきの定義」になっている

- 場所（`Norms/AdjointThetaLift.lean`）：
  - :930 `exists_hasSum_rallisTerm_inner_singleLift`：`∃ A ≠ 0, … A * gramFactor * rallisTerm …`
  - :979 `singleLiftGramFactor_spec`：仮定 `h_gram` が上の定理の結論そのもの（6 行）、結論は `c * twistFactor * cosetTerm …`
  - :1014 `exists_hasSum_inner_singleLift`：`∃ c ≠ 0, … c * twistFactor * cosetTerm …`
  - :1029 `exists_adjoint_singleLift_comp_eq`：`∃ c ≠ 0, ∀ ϑ, Θ* ∘ Θ = (c * twistFactor) • rallisOperator`
  - :919 `def singleLiftRallisFactor (j) (C : ℂ) : ℂ := C * card (WeylIndex …)`、:974 `def singleLiftGramFactor (j) (A : ℂ) : ℂ := A * (D.descentPair .one j).chosenFactor`
  - :596 `blockMass`、:617 `gramFactor`、:629 `twistFactor`、:637 `chosenFactor`、:621 `stdLevelIndex_mul_blockMass`、:669 `gramFactor_div_card`
- 何が起きているか：定数 `c_j` の中身は「`C` × 次元 × `chosenFactor`」と分かっている（筋のまとめ (c)）のに、`C` が `∃` なので `singleLiftRallisFactor j C`、`singleLiftGramFactor j A` という「名無しの定数を受け取る定義」になっている。`chosenFactor` は捻りに依らないのに `descentPair .one j` と自明な捻りを経由して書く。`blockMass` は `blockFn_normSq` の右辺を書き写して割ったもの。
- どう直せそうか：Lib 側の Rallis 公式の定数に名前（`rallisConstant`）を付け、`liftGramConstant D j := rallisConstant … * dim * chosenFactor` を定義にする。主張は `Θ* Θ = (liftGramConstant j * twistFactor ϑ) • rallisOperator ϑ j` の一本と、項ごとの `HasSum` 版一本にする。`chosenFactor` は `Data` の定義にして `descentPair` を通さない。
- 確かさ：主張はコードで確かめた。`C` の出どころが Lib のどの定理かは追っていない。

### 候補 13［F5・F6］「節点の形式」「節点の核」が格子用と三角形用で二組ある。三角形の行番号は `gridSpace` の「ずらし」

- 場所：
  - `PathData.lean`:162 `gridKernel z i j := kernelPair (gridParam z 0 i j) (gridSigns z 0 i j)`、:167 `GridForm z a b := (gridSpace 0 z a b).Form (gridKernel z a b true)`
  - `TriangleLifts.lean`:226 `TriangleForm z i n := (gridSpace i z 0 n).Form (typeKernel (gridParam z i 0 n) …)`、:591 `triangleKernel z i n b := kernelPair (gridParam z i 0 n) (gridSigns z i 0 n) b`
  - `PathData.lean`:291 `pointTransposedLift`（`triangleGLCard` 倍つき）、:323 `transposedMove`、:334 `liftMove`；`TriangleLifts.lean`:240 `triangleLift`、:622 `triangleTransposedLift`、:631 `triangleReversedLift`、:640 `triangleDatumLift`（:647 `triangleLift_eq_triangleDatumLift`）
- 何が起きているか：`gridSpace o z i j` の第一引数 `o`（ずらし）が、三角形では**行の番号** `i` として使われる（`gridSpace i z 0 n`）。`gridParam z o i j` は引数の順が違う（`z` が先）。「格子は `o = 0`、三角形は `i = 0`」と docstring にあるが、`GridForm z 0 n`（負のパラメータ＝ `Y` では共役形式）と `TriangleForm z 0 n`（正のパラメータ）は同じ空間 `gridSpace 0 z 0 n` の上の互いに共役な型で、名前からは関係が見えない。`FirstPath.lean`:175 `integral_transposedChain_mul_weightedChain` が両者を積分で結ぶ。持ち上げは「法」「有限データ」「向き」の組合せで 7 つの定義。
- どう直せそうか：節点の型を `structure Node where offset; grid; a; b` にして `Form (node) (conj : Bool→名前つき)` を一つにする。持ち上げは「辺 + 有限データ」を引数にとる一つの定義（`triangleDatumLift` が既にその形）にして、点データ版・一点版はその特殊化と明示する。
- 確かさ：コードを読んで確かめた。

### 候補 14［F5］同じ式が同じファイルで二度定義されている：`oppositeChar` と `leftPairChar`

- 場所：`Chain/TriangleLifts.lean`:162 `abbrev oppositeChar (α) (M) := (α M)⁻¹ * upsilonU1 ^ card M`、:597 `abbrev leftPairChar (M) := (D.gridChar ϑ (!z) (0 + i) M)⁻¹ * upsilonU1 ^ card M`。
- 何が起きているか：`leftPairChar z ϑ i = oppositeChar (gridChar ϑ (!z) (0 + i))`。式を書き直してあるので、「左の対の指標は、第一の持ち上げの指標の反対側の指標」という関係（`exists_inner_modLift_eq_inner_modTransposedLift` :172 を使うための形）が定義から読めない。
- どう直せそうか：`leftPairChar := oppositeChar (gridChar ϑ (!z) i)`。
- 確かさ：コードを読んで確かめた。

### 候補 15［F5］Rallis の項が二つの名前で定義されている。「階数 `2r < r + t`」の補題も二つ

- 場所：`Chain/TriangleLifts.lean`:446 `triangleRallisTerm`、`Norms/AdjointThetaLift.lean`:731 `rallisTerm`。どちらも `cosetTerm (階数) (指標) (法の素点の外) x y γ / card (行列 → 剰余環)`。:437 `TriangleCoset` と AdjointThetaLift の `Gf D.E D.RowIndex ⧸ localLevel …`（こちらは型に名前がなく、5 か所に全文で書かれる）。`TriangleLifts.lean`:455 `two_mul_card_gridIndex_zero_lt`、`AdjointThetaLift.lean`:746 `two_mul_card_rowIndex_lt`。`TriangleLifts.lean`:405 `isSharp_pointDatum`（質量 `1 / #行列 / triangleGLCard`）と `AdjointThetaLift.lean`:603 `isSharp_blockDatum`（質量 `blockMass`）。
- 何が起きているか：同じ Rallis 内積公式を、鎖（三角形の第一の持ち上げ、点データ）と一本の持ち上げ（ブロックデータ）で別々に具体化している。項の形・剰余類の型・収束範囲の補題がそれぞれ二つ。
- どう直せそうか：`rallisTerm (rank) (char) (modulus)` を一つにし、`RallisCoset (modulus)` に名前を付ける。「鋭いデータ `Ψ` の質量」を `Ψ` の関数 `sharpMass Ψ` にして、点データとブロックデータはその値の計算にする。
- 確かさ：定義を読み比べて確かめた。二つの `card (…)` が同じ数かどうかは確かめていない（`D.Y 1` と `GridIndex z 0 1`、`RowIndex` と `GridIndex z 0 0`）。

### 候補 16［F6］`card (D.Y 1)` を「`V_j` の階数 `r + t`」として使う

- 場所：`Norms/AdjointThetaLift.lean`:734, 736, 743, 776, 799, 824, 920, 990, 1019（`cosetTerm (card (D.Y 1)) …`、`card (D.Y 1 × D.RowIndex → …)`、`WeylIndex (D.Y 1) …`）。
- 何が起きているか：`V_j` の添字集合は `j` に依らず `RowIndex ⊕ Fin t` と同じ大きさで、それを「`Y_1` の添字集合」で代用している。docstring は毎回「the rank `r + t = card (D.Y 1)` of `V_j`」と断る。
- どう直せそうか：`abbrev D.liftRank : ℕ := D.r + D.t` か `D.VIndex` を使う。
- 確かさ：コードを読んで確かめた。

### 候補 17［F6］`m`、`β`、`N`、`z`、`S`、`c`、`L`、`w`、`t` が場所ごとに別の意味

- 場所と意味（確かめたもの）：
  - `m`：持ち上げの本数 `D.m`／実数の半径（`HasDeepLevelSizes`）／添字の型（`one_square_identity` の `(m : Type)`）／三角形の大きさ（`IsTriangle m`）
  - `β`：比例の定数（`IsProportional`、PathData:796）／定数を押さえる実数（`HasDeepLevelSizes`）／正方形の可換の定数（`SquareCommutes`、TriangleNorms:152）／線形写像（`sum_lastPathPairing_omega_invariant`、LastPath:776）／パラメータの上界（`RegularParameters`:43）
  - `N`：冪根の数の上界（`IsPathDatum N`）／分母（`lastPathPeriodDenominator_spec` の `let N`）／分岐の指数（`let N := branchingLineExponent`）／局所の対の指数（`HasDeepLevelSizes`）／添字の型（`TriangleLifts` の `{N N' : Type}`）／階数（`diagramWeight (fun _ ↦ N)`）
  - `z`：格子の旗／実点（`columnPeriod … (z : GInf …)`、DiagonalTurns:212）／複素数（`IsSumOfRootsOfUnity N z`）／L 値の点（`lRatioProd` の `∏ z ∈ Icc 1 s`、`CriticalPair.z`）／三角形の元（`SquareAdjoint` の `z : F i (n+2)`）
  - `S`：行列の組（`EdgeTuple`）／空間（`Space E N s`、「`S = Y^{j+1}_j`」）／形式の上界（`‖F g‖ ≤ S`）／環（`IsBranchingPairing` の `(S R : Type)`）／グラム作用素（`S : I → ℕ → End ℂ U`）
  - `c`：定数／`Corner`（`c : D.Corner B T`）／縦横の旗（`gridChar ϑ c l n`）／隙間（`HasGap c`）
  - `L`：四角形の関数（`SquareLaw … L L'`）／パラメータの上界／項の数（`let L := lastPathPeriodTermCount`）／絶対値の表（`HasSquareModuli … L`）
  - `w`：辺の集合（`IsPathDatum N w`）／無限素点／有限素点／重み（`IsTriangle m w`）／整数ベクトル
  - `t`：`D.t`／パラメータ（`a t i n`）／符号／実数の下界（`ht : 0 < t`）
  - `d`：次元（LongForms）／`liftDenominator`／分離の距離／下向きの矢／`P.d`（素数）／`IsEdgeFamily` の旗
- どう直せそうか：少なくとも `HasDeepLevelSizes` の `m`、`columnPeriod` の `z`、`IsPathDatum` の `w`、`gridChar` の `c` を改名する。
- 確かさ：コードを読んで確かめた。

### 候補 18［F6］「triangle」「vertical」「first/last」「period」「principal」「level」の語の使い方

- 何が起きているか：
  - **triangle**：`triangleModulus`、`triangleGLCard`、`triangleTwist`、`triangleExponent`、`reduceToTriangle`（PathData:80–125）は「格子の第一列の法」の意味で `AuxiliaryForms` 全体で使われる。一方 `TriangleForm z i n`、`triangleLift`、`IsTriangle` は「ずらし `i` と列 `n` の三角形」。第一列は三角形の行 0 だが、名前からは「格子の話に三角形が出てくる」ように見える。`triangleLevelFactor`（GridFirstColumns:90）は「`𝔪₀` と `𝔪` の剰余環の位数の比の冪」。
  - **vertical**：絵の縦横ではなく「指標に捻りが乗る辺」（PathData:466）。`Y` では `columnEdge`、`Ỹ` では `rowEdge` が縦。`GridPath` の構成子は `down`／`right`、docstring の道は「up or left」、辺の名前は `columnEdge`／`rowEdge`。同じ一歩に四つの言い方。
  - **period**：`gridPeriod`（積分の重みつき和）、`diagonalPeriodForm`（双線形形式）、`columnPeriod`／`rowPeriod`（`S` 上の積分）、`lastPathPeriod`（有限和 `Ξ`）、`lastPathPeriodTermCount`（項の数）、`lastPathPeriodDenominator`（自然数）、`PeriodTriple`（周期の引数）。
  - **principal**：`principalForms`（レベル `J_M` の形式）、`principalLevel n a`（`a` を法として 1）、`gridLevelForms i`（`principalLevel … gridLevelGen` の形式）、「deep level」。`chosenLevel` = `J_M` = `levelOf chosenPlace ⊥`。
  - **`Y_m` の水準が二つ**：`lastPathLevel ϑ false 0` = `J(𝔪)`（`nodeLevel` が自明、LastPath:626）と `levelY ϑ m` = `J(𝔪₀)`（SpanningForms:548 の `lastPathDelta`、:440 の `stdLevelIndex (D.levelY ϑ D.m)`）。`FixedByOuterLevels`（LastPath:674）は前者、デルタ形式は後者で作って `fixedByOuterLevels_lastPathConjDelta`（SpanningForms:567）で橋を掛ける。`isProportional_lastPathPeriod` の割り算は `triangleGLCard false ϑ m`（`𝔪₀` の `GL` の位数）。
  - **flat**：`IsFlatRestriction`、`flatRestriction`、`flatChainMap` は `res^♭`、`Θ^♭`。`Θ^♭` 自体の名前は `transposedChain 1 true 0`。
  - **名前空間**：`New.Exchange.` に `HasDeepLevelSizes`、`poincareKernel`、`translatedCoeff`、`IsBranchingPairing`、`columnGaps`、`regularParameterColumns`、`IsTriangle` など、交換と関係のないものが入っている。
- どう直せそうか：`triangleModulus` → `firstColumnModulus`、`IsVerticalEdge` → `CarriesTwist`、`lastPathPeriod` → `lastPathSum`、`Θ^♭` に `abbrev flatLift := transposedChain 1 true 0`。
- 確かさ：コードを読んで確かめた。

### 候補 19［F4・F6］`TransfersPeriods` と `IsProportional`：定義の中の `∃`、向きが逆の二つの主張の束

- 場所：`Turns.lean`:817 `TransfersPeriods`、`PathData.lean`:794 `IsProportional`。
- 引用：
  `def TransfersPeriods (Γ' Γ) (k : MFoldTwist → ℕ) (c : MFoldTwist → ℂˣ) : Prop := ∀ N Ψ', (∀ ϑ, IsPathDatum (N ϑ) Γ'.edges (Ψ' ϑ)) → ∃ Ψ, (∀ ϑ, IsPathDatum (k ϑ * N ϑ) Γ.edges (Ψ ϑ)) ∧ ∀ Ξ, IsProportional Γ Ψ Ξ → IsProportional Γ' Ψ' fun x ↦ Ξ x / c x.1`
- 何が起きているか：「データは前へ（`Γ' → Γ`）、比例は後ろへ（`Γ → Γ'`）」の二つを一つの述語にしてある。本当の中身は「`gridPeriod Γ' Ψ' g x = (g だけに依る定数) · gridPeriod Γ Ψ g' x / c ϑ`」という周期の等式のはずだが（`sum_formMap_eq_of_squareLaw`、`columnPeriod_eq_mul_rowPeriod` がその形）、述語はそれを「任意の `Ξ` への比例の移り」に弱めている。対角線上では実点 `g` の属する群が `Γ'` と `Γ` で違う（`U(Ỹ^j_j)` と `U(Ỹ^{j+1}_{j+1})`）ので等式で書きにくい、という事情が `IsProportional` の `∀ g, ∃ β` に隠れている。
- どう直せそうか：`Ψ` を `turned` で名指しし、「比例の移り」は補題として残す。`IsProportional` の `β` を `g` の関数として取り出せるなら（`gridPeriod` が `Ξ` の何倍か）、`periodRatio Γ Ψ Ξ g` のような形にする。
- 確かさ：定義はコードで確かめた。「等式で書ける」は補題の主張の形からの推測。

### 候補 20［F7］`transposedChain` は範囲外で 0、`singleLift` は範囲外で 0、`rallisSeries` は収束しなければ 0、`matchOf` は `extend`

- 場所：
  - `PathData.lean`:301 `transposedChain`：`if b < D.m then … else if h : D.m = b then by subst h; exact LinearMap.id else 0`（docstring「zero by convention for `b > m`」）
  - `AdjointThetaLift.lean`:260 `singleLift`：`if hj : j ∈ D.LiftIndex then … else 0`
  - Lib の `rallisSeries`（`∑'`、「The value is `0` where the terms are not summable」）を使う `liftSeries`（AdjointThetaLift:742）、`rallisOperator`（:791、定義がタクティクのブロックで、線形性の証明が定義の中にある）
  - `SquareLaw.lean`:234 `matchOf χ e Ψ := extend (invLastRows e) (fun γ ↦ χ γ.val.det * Ψ (firstCols e γ)) 0`（docstring「for a chosen `γ`. The choice is immaterial if …」）
  - `GridPaths.lean`:57 `column (hb : b ≤ m)`：`Nat.decreasingInduction` で定義
- どう直せそうか：`transposedChain` は `(b : Fin (m+1))` か `(hb : b ≤ m)` を取る（`GridPath.column hb` と同じ引数）。`singleLift` は `(j : D.LiftIndex)` を取る（使う所は全部 `{j : D.LiftIndex}`）。`matchOf` は「`Ψ` が右から `χ⁻¹ ∘ det` で変換する」ことを仮定に持つ商の上の関数として定義する。
- 確かさ：コードを読んで確かめた。

### 候補 21［F7］`lastPathColumns` と `lastPathDetExp`：定義から「何のウェイトか」が読めない

- 場所：`LastPath.lean`:384
  `def lastPathColumns : D.Φ → ℕ → ℕ := columnsFromHalves (fun _ ↦ (Set.range fun j ↦ card (D.LastPathIndex z j)).indicator fun _ ↦ D.gap - D.t - z.toNat) (D.gridWeight z 0 (D.LastPathIndex z 1)) (-D.gridParam z 0 0 D.m)`、:391 `lastPathDetExp`。もとは `RegularParameters.lean`:96 `columnGaps`（整列したリストの上の再帰、`(x - g).toNat`、`Function.update f (xs.length + 1) …`）、:138 `columnsFromHalves`、:174 `regularParameterMinimum`。
- 何が起きているか：数学は「最後の道の節点 `(z, j, m)` のパラメータ `−gridParam z 0 j m` に対応するヤング図形（高さごとの列の本数）と行列式の冪。`j` が進むごとに、階数 `card (LastPathIndex z j)` の高さに `gap − t − z` 本の列が足される」。定義は「出発点のパラメータの半分を整列して隙間を数え、階数の集合の指示関数で上の高さの本数をあらかじめ入れておく」。`lastPathWeights_spec`（:395）の三連言を読まないと意味が分からない。
- どう直せそうか：`lastPathColumns z τ h := if h が階数 card(LastPathIndex z j) のどれか then gap − t − z else （出発点の図形の h 列目）` と、出発点の図形 `Y_m`／`Ỹ^m_0` のウェイト（`columnsY` が既にある。SpanningForms:478）に分ける。`regularParameterColumns` は「隙間のあるパラメータ ↦ ヤング図形」という一つの関数として `HCParam` の側に置く。
- 確かさ：定義はコードで確かめた。「`j` ごとに列が足される」は定義と `lastPathWeights_spec` の主張からの読み取り（証明は読んでいない）。

### 候補 22［F5］有限データについての線形性（「一点の指示関数についての和」）が 5 回述べられる

- 場所：`DiagonalTurns.lean`:404 `modKernel_eq_sum_single`、`TriangleLifts.lean`:99 `Exchange.modTransposedLift_eq_sum`、:656 `triangleTransposedLift_eq_sum`、:665 `triangleReversedLift_eq_sum`、`GridFirstColumns.lean`:489 `pointTransposedLift_eq_sum`。和の分解も `PathData.lean`:568 `sum_tuplesOn_insert`、`GridFirstColumns.lean`:400 `sum_tuplesOn_union`、`Turns.lean`:264 `sum_tuplesOn_oldEdges`、:280 `sum_tuplesOn_newEdges`、`SquareLaw.lean`:91–108 `sum_eq_sum_fromRows`／`fromCols`／`fromBlocks`。
- どう直せそうか：`modKernel`（核）が `Ψ` について線形であること一つを Lib 側に置き、持ち上げはそこから。`modLift S T α Φ : (行列 → ℂ) →ₗ (Form → Form)` と線形写像にしてしまえば補題が要らない。
- 確かさ：主張を読み比べて確かめた。

### 候補 23［F1］個数の上界 `edgeMatrixCountBound`、`vectorCountBound`、`lastPathBound`

- 場所：`PathData.lean`:485 `edgeMatrixCountBound := card R ^ (2 * D.n D.m) ^ 2`、:489 `vectorCountBound := card R ^ (2 * D.n D.m)`、`SpanningForms.lean`:67 `lastPathBound ϑ := vectorCountBound ϑ ^ D.m ^ 2 * edgeMatrixCountBound ϑ ^ (2 * D.m)`。使用：`GridFirstColumns.lean`:709, 724（`edgeMatrixCountBound ϑ ^ (2 * D.m)`）、`DiagonalTurns.lean`:619, 660, 683（`vectorCountBound`、`^ D.m ^ 2`）、`LastPath.lean`:955。
- 出どころ：`2 n_m` は道の上の節点の階数の上界（`card_lastPathIndex_le`）。`(2 n_m)²` は辺の行列の成分の数の上界。`2m` は道の辺の数（`card_tuplesOn_edges_le`）、`m²` は曲がり角の数。
- 何が起きているか：`IsPathDatum N` の `N`（値に現れる冪根の数）を段ごとに `k · N` と更新していく。実際の個数ではなく一様な上界にしてあるので、`TransfersPeriods … 1 c` を `.mono` で `vectorCountBound` に上げる（DiagonalTurns:660 の主張）。`N` を使うのは `norm_lastPathPeriod_le` の項の数の勘定だけ（整性の側 `lastPathPeriodDenominator_spec` は任意の `n` で成り立つ）。
- どう直せそうか：`IsPathDatum` から (iii) を外して `HasRootCount N Ψ` を別の述語にし、整性の側は「値が代数的整数」だけを使う形にする。個数は「辺ごとの行列の数の積」で正確に書ける。
- 確かさ：定義と主張はコードで確かめた。「整性の側は任意の `n`」は :248 の `{n : ℕ}` から。

### 候補 24［F1］`liftDenominator`、`⌈20 b⌉`、`natB · r⁴`、`(M^M)^3`、`r^7` など、最後の道の大きさの数

- 場所：
  - `SpanningForms.lean`:76 `liftDenominator := (D.M ^ D.natB) ^ (2 * numInfPlaces * (2 * D.n D.m * (2 * D.n D.m))) * (D.M ^ D.natB * P.d) ^ (D.natB * D.r ^ 4)`
  - :162 `lastPathPairingDenominator := ∏ τ, (D.M ^ D.natB * D.q₁) ^ (D.m * (lastPathBranchingExponent τ).natAbs)`
  - :234 `lastPathPeriodDenominator := lastPathPairingDenominator * (liftDenominator ^ D.m * liftDenominator ^ D.m)`
  - `LastPath.lean`:598 `natAbs_lastPathDetExp_le`：`≤ ⌈20 * D.b⌉₊`、:605 `boxes_lastPathColumns_le_natB_mul`：`≤ D.natB * D.r ^ 4`、:592 `card_lastPathIndex_le`：`≤ 2 * D.n D.m`
  - :247 `((M ^ M) ^ 3 : ℕ)`、:662 `thetaKernel … (1 * P.jetScale D.towerExp)`、:685 `P.vacuumScale D.towerExp ^ card (…)`
- 出どころ（docstring から）：`liftDenominator` の第一因子は「辺のデータを標準のデータに直す」ぶん（`M^b` を成分の数 × `2f` 回）、第二因子は「図形の箱一つごとに `M^b · d`」。`lastPathPairingDenominator` は反転のスカラー `u = \bar t / t` の行列式の冪を消すぶん（`M^b q₁` を `m · |N τ|` 回）。
- 何が起きているか：ここは定義になっていて名前もある。ただ `2 * D.n D.m` と `D.natB * D.r ^ 4` という「上界」が定義の中に入っているので、分母が本当の値ではなく上界で作られている。
- どう直せそうか：`lastPathRankBound := 2 * D.n D.m`、`lastPathBoxBound := D.natB * D.r ^ 4` と名前を付けて、`liftDenominator` をその関数にする。`1 * P.jetScale …` の `1 *` は消す。
- 確かさ：定義はコードで確かめた。因子の意味は docstring から。

### 候補 25［F8］ℕ・ℤ・ℝ・ℂ・ℂˣ の行き来

- 場所と内容：
  - `triangleGLCard : ℕ`（PathData:184）を `(… : ℂ) •` で使う（:292）。`levelIndex : ℂ`（:206、`((nodeLevel …).index : ℂ)`）。`triangleLevelFactor : ℂ`、`firstPathFactor : ℂ`。`triangleGLCard_eq_mul_levelIndex`（GridFirstColumns:98）は ℕ と ℂ の間の等式。
  - 分母：`lastPathPairingDenominator_spec` は `log N ≤ x^98 b²`、`lastPathPeriodDenominator_spec` は `N ≤ exp (x^99 b²)`（同じ種類の主張が対数と指数の二様式）。
  - 大きさ：`weylNormSq`（二乗ノルム）で仮定し `√(weylNormSq …)` で結論（SpanningForms:322, 357）、次の段は `weylNormSq ≤ exp(2 x^201 b²) * B`（二乗）、`IsShort B`。`B : Bool → ℝ`。
  - 絶対値：`turnRatio : ℝ`、`c : MFoldTwist → ℂˣ`、`HasAbsUpToNormPower (fun ϑ ↦ c ϑ) …`（`ℂˣ → ℂ` の変換のために毎回ラムダ）、`‖c‖ ^ 2 = C * (normQ : ℝ) ^ k * f ^ 2`（`k : ℤ`）、あとで `(normQ : ℝ) ^ (e / 2 : ℝ)`（実数乗）。
  - 位数：`Nat.card` と `Fintype.card` と `card` が混在（AdjointThetaLift:597–640、`blockMass`・`gramFactor`・`twistFactor`・`chosenFactor` は ℂ）。SquareLaw:457 は `‖γ‖ ^ 2 = card R ^ (…)`、:527 は `‖γ‖ ^ 2 * card R ^ (…) = 1`。
  - `D.b : ℝ` と `D.natB : ℕ` と `⌈20 * D.b⌉₊`。`D.x : ℝ` と `⌈D.x⌉₊`。
  - `DeepLevelPoincarePeriod.lean`:76 `L + N = ↑(N + N ⊓ D.k - 1 - 2 * ν y - (N - D.k) % 2)`（ℕ の切り捨て引き算を ℤ に持ち上げた等式）。`RegularParameters`：`l w i / 2`（ℤ の割り算）、`(x - g).toNat`。`gridChar`：`(card n + (!c).toNat) / 2`（ℕ の割り算で床と天井）。
  - `LastPath.lean`:242 `(N τ).natAbs ≤ boxes κ … + (e τ).natAbs`。
- どう直せそうか：位数は ℕ の定義＋ `ℂ` への係数は使う所で、に統一。大きさは「二乗ノルム」か「ノルム」のどちらかに統一。`HasAbsUpToNormPower` は `c : MFoldTwist → ℂ` と `∀ ϑ, c ϑ ≠ 0` に分けるか、`ℂˣ` 用の版を置く。
- 確かさ：コードを読んで確かめた。

### 候補 26［F4］`IsPathDatum`、`IsAdmissibleFamily`、`EdgeTuple`：全域の関数で「辺の上のデータ」を表す

- 場所：`PathData.lean`:460 `EdgeTuple ϑ := ∀ e : GridNode × GridNode, Matrix (NodeIndex e.2) (NodeIndex e.1) R`、:464 `NodeFamily`、:479 `tuplesOn w := univ.image (updateFinset 0 w)`、:498 `IsAdmissibleFamily`、:516 `IsPathDatum`。
- 内訳：`IsPathDatum N w Ψ` は 4 フィールド、全部条件（`dependsOn`、`invariant`、`hasLeftInv`、`isSumOfRootsOfUnity`）。`N` は上界で引数。`IsAdmissibleFamily g` は 2 条件：両端で水準に入る、すべての `a` で `g (true, a, a) = blockInlGL (gridDiagEquiv a) (g (false, a, a))`。
- 何が起きているか：行列の組は「すべての節点の対（無限個）」の上の関数で、道の辺の外は 0 か無視。`Ψ` も全域の関数で `DependsOn Ψ w` を条件にする。`IsAdmissibleFamily` の第二条件は道が通らない対角線の節点 `(a, a)` 全部に課される（道が通るのは一つだけ）。これは「道を取り替えても同じ述語を使う」ための形で、数学の「道の節点ごとの群の元、対角線の節点では `g ⊕ 1`」とはずれる。
- どう直せそうか：道 `Γ` ごとの型 `Γ.EdgeData ϑ := ∀ e : Γ.edges, Matrix …` にすると `DependsOn` が要らなくなる。その代わり曲がり角での取り替え（`oldTuple`／`newTuple`）は型の間の写像になる。費用は大きいので、少なくとも docstring に「全域にしてある理由」を書く。
- 確かさ：コードを読んで確かめた。

### 候補 27［F4］`HasSquareModuli`：抽象的な関係 `M` の公理と、正方形についての主張が同じ構造体

- 場所：`Chain/TriangleNorms.lean`:181。4 フィールド：`modulus_one : M 1 1`、`modulus_mul`（`M` が積で閉じる）、`exists_modulus_commutes`（`∃ β, M β (L (i + 1) (i + 1 + n + 1)) ∧ SquareCommutes …`）、`square_adjoint`（`∃ κ, M κ 1 ∧ SquareAdjoint …`）。`IsTriangle`（:168）は 4 フィールド：`square_commutes`（`∃ β`）、`first_adjoint`、`comp_mem_range`、`eq_zero_of_first`。
- 何が起きているか：`M` は使う所では `HasAbsUpToNormPower`、`L` は `quotientRatio`（ChainNorms:664）。抽象化の引数が `m w M L a d j` の 7 個。`IsTriangle.square_commutes` と `HasSquareModuli.exists_modulus_commutes` は同じ `SquareCommutes` を二度（絶対値なしと絶対値つき）要求する。添字 `L (i + 1) (i + 1 + n + 1)` は「区間 `[i+1, i+n]` に最大の元を足す」の言い換えで、docstring（:20–21）にしか説明がない。
- どう直せそうか：`M` の二つの公理は `class`／別の構造体（「絶対値の乗法的な記述」）に分ける。正方形の定数 `β i n : I → ℂ` を構造体のデータにして（`∃` をやめる）、`IsTriangle` の `square_commutes` はそこから出す。
- 確かさ：コードを読んで確かめた。

### 候補 28［F2］`TriangleNorms` の定数：`chainSquareProduct`、`weightedChainStepFactor` は積に名前を付けただけ

- 場所：`TriangleNorms.lean`:275 `def chainSquareProduct (c : ℕ → I → ℂ) (n) := ∏ k ∈ range n, c k`、:476 `def weightedChainStepFactor (adjoint commutation tail row : I → ℂ) := adjoint * commutation * tail * row`、:278 `private lemma exists_squareFactorFamily`（`∀ k < n, ∃ c, R k c` から族を選ぶ）。
- 何が起きているか：正方形の定数が `∃` なので、行に沿って掛け合わせる前に族を選ぶ補題が要る。`weightedChainStepFactor` は四つの引数の積で、名前が中身（何の四つか）を型で伝えない。最終結果（:489）の `κ` は結局 `∃`。重みの因子 `w t 0 * w t 1 ^ n / w t n`、`w t (n + 1) / (w t 1 * w t 0 * conj (β t))` は式のまま 6 か所に現れる。
- どう直せそうか：候補 27 のとおり正方形の定数をデータにすれば、`chainConstant i n := ∏ …` が定義になり、`weightFactor w n := w 0 * w 1 ^ n / w n` も定義にできる。
- 確かさ：コードを読んで確かめた。

### 候補 29［F5］W の対（`DescentPair`）版と `Data` 版で同じ補題が二本ずつ

- 場所（`Norms/AdjointThetaLift.lean`）：:180 `ofAlgForm_thetaLift`・:189 `coe_thetaLift`／:882 `ofAlgForm_singleLift`、:301 `inner_thetaLift`／:832 `inner_singleLift`・:843 `coe_adjoint_singleLift`、:395 `thetaLift_eq_integral`／:862 `singleLift_eq_integral`、:199 `thetaLift_formRep`／:1080 `singleLift_principalRep`、:225 `hasHeckePolynomial_thetaLift`／:1044 `hasLiftHeckePolynomial_singleLift`。`VectorKernel.lean`:108 `vectorKernel_equivariant`、:138 `vectorKernel_rational_mul`、:145 `vectorKernel_mul_level`（後の二つは最初の特殊化）。
- 何が起きているか：`singleLift` が `thetaLift` の制限（かつ範囲外で 0）なので、`Data` 版は `simp [singleLift_apply]` 相当の言い換え（証明は 2〜3 行）。
- どう直せそうか：`singleLift` を `(j : LiftIndex)` で定義して `abbrev` にすれば `Data` 版の多くは不要。
- 確かさ：主張を読み比べて確かめた。証明の長さは抜き出しの行数から。

### 候補 30［F5］`IsFlatRestriction` は実例が一つの述語。`diagonalPeterssonFunctional_spec` と同じ文

- 場所：`FirstPath.lean`:333 `IsFlatRestriction g r`、:357 `flatRestriction_spec`、`GridFirstColumns.lean`:220 `diagonalPeterssonFunctional_spec`。
- 何が起きているか：`IsFlatRestriction g r` の本文（`∀ φ ϑ, ∀ y ∈ levelSpace … (levelY ϑ 0), petersson y (r φ) = diagonalPeriodForm ϑ … (conjForm … y) (transposedChain 1 true 0 φ)`）は、`diagonalPeterssonFunctional_spec` の結論に `Θ^♭` を合成しただけ。`levelY ϑ 0` は定義により `levelOf (D.levelPlaces ϑ).placeAt ⊥` で、後者は `spec` 側の書き方。述語を満たすものは `flatRestriction g` しか作られず、`IsFlatRestriction.integral_lowerChainUpTo`（:391）、`.integral_eq_firstPathPeriod`（:427）は `r` を一般にして述べるが、使うのは `flatRestriction` だけ（SpanningForms:438 の `let r := D.flatRestriction D.gridRestrictionPoint`）。
- どう直せそうか：述語をやめ、`flatRestriction g` についての補題にする。
- 確かさ：定義と主張を読み比べて確かめた。「使うのは一つだけ」は担当ファイルの中での話。

### 候補 31［F5］対角線上の道 `downPath`／`rightPath` と `Turn.diagonal`、`Corner.oldEdges`／`newEdges` と `TwoGridPath.edges`

- 場所：`DiagonalTurns.lean`:184 `downPath q := ⟨j, fun b ↦ (q b).down⟩`、:188 `rightPath q := ⟨j + 1, fun b ↦ (q b).right⟩`、`GridPaths.lean`:230 `Turn.diagonal`（同じ二つの式が構成子の中に直に書かれる）、:361–362 `Turn.diagonal_cases`（もう一度）。`Turns.lean`:103, 107 `oldEdges`／`newEdges`、:891, 899 `edges_eq_oldEdges_innerCorner`／`edges_update_eq_newEdges_innerCorner`、`DiagonalTurns.lean`:193, 199 `edges_downPath`／`edges_rightPath`。
- どう直せそうか：`downPath`／`rightPath` を `GridPaths.lean` に移して `Turn.diagonal` で使う。内側の曲がり角にも `TwoGridPath.withCorner z q r`／`withTurnedCorner z q r` を定義して、`Function.update Γ.half z (q.right.down.append r)` の直書き（GridPaths:228, 321, 344、Turns:901, 970）を置き換える。
- 確かさ：コードを読んで確かめた。

### 候補 32［そのほか］フォルダの間の依存がたがいに入り組んでいる

- 場所（import 行）：`AuxiliaryForms/PathData.lean` → `Chain/SquareLaw.lean`、`Twist/FitTwists.lean`。`Chain/TriangleLifts.lean` → `AuxiliaryForms/PathData.lean`。`AuxiliaryForms/Turns.lean` → `Chain/Moduli.lean`、`Exchange/OneSquare.lean`。`AuxiliaryForms/GridFirstColumns.lean` → `Chain/Moduli.lean`。`AuxiliaryForms/FirstPath.lean` → `Chain/ChainNorms.lean`。
- 何が起きているか：`Chain`（鎖のノルム）と `AuxiliaryForms`（補助の形式）は数学では別の筋だが、共通の土台（格子の法、節点の空間、指標 `gridChar`、`triangleGLCard`、`pointTransposedLift`、有限環の上の四角形の法則）が `AuxiliaryForms/PathData.lean` と `Chain/SquareLaw.lean` に分かれて置かれている。`PathData.lean` は「法と水準」「空間と持ち上げ」「1 の冪根の和」「道のデータと周期」の四つの話題で 800 行。`DeepLevelPoincarePeriod.lean` は冒頭で「Separately」と断って、急なパラメータ（:56–165）と Poincaré 級数（:167–792）という無関係な二つを含む。`RegularParameters.lean` はヤング図形の話で、補助の形式とは `LastPath` を通してしか関係しない。
- どう直せそうか：共通部分（`gridModulus`〜`liftMove`、`SquareLaw`、`IsSumOfRootsOfUnity`）を `Determinant/Grid/` のような一つの場所に出す。`steepNumbering` は `Appendix/DiscreteSeries` 側か `UpperBound/Objects/Parameters` 側へ。
- 確かさ：import 行と見出しを読んで確かめた。

### 候補 33［docstring と中身］合っていない所

- `RegularParameters.lean`:18 見出しが `New.Exchange.weightsOfRegularParameter` を挙げるが、その名前の宣言はない（あるのは `weightsOfRegularParameter_spec` と三つの定義。grep で確かめた）。:177, 181, 185 の docstring も同じ名前を参照。
- `LastPath.lean`:27 見出し「`New.Data.lastPathPeriodTermCount`: for a path datum, `Ξ` is a sum of a controlled number of terms」— この名前は自然数の定義（候補 6）。
- `LastPath.lean`:219–225 `IsBranchingPairing` の docstring は「`(κ', e')` is a weight of the smaller group `GL n` with doubled parameter `-l`」と言うが、構造体はそれを仮定に持たない（`hl`、`hl'` は `exists_isBranchingPairing` の仮定）。
- `AdjointThetaLift.lean`:789 `rallisOperator` の docstring は「Rewritten to put the lift series itself in the underlying function field …」と書き換えの説明で、作用素が何か（`y ↦ ∑_γ mc(γ) γ y`）は :738 `liftSeries` の方に書いてある。
- `TriangleLifts.lean`:330–341 に `D.GridIndex z 0 (0 + 1)`、`(0 + i)` という式が型の中に残っている（:406, 432 も）。意味は `1`、`i`。
- `Turns.lean`:12 見出し「the characters of the edges are built from `D.untwistedLiftChar j`, of weight `-D.liftWeight j`」は正しいが、`gridChar` の定義（PathData:174）は `D.liftChar … (l + 1)` で、番号が 1 ずれることは `gridChar` の docstring にしかない。
- `PathData.lean`:299 `transposedChain` の docstring「the identity for `b = m`」の実装は `subst h; exact LinearMap.id`（タクティクによる型の移し替え）。
- `SquareLaw.lean`:62 `structure SquareLaw … where` には `: Prop` がない（`IsPathDatum`、`IsTurn`、`IsTriangle` などは `: Prop`）。フィールドは全部命題。宇宙が `Type` になっているかどうかは確かめていない。
- 確かさ：それぞれコードを読んで確かめた（最後の一点を除く）。

### 候補 34［F7］`diagonalPeterssonFunctional`、`gridStationaryPoints`：定義の中に証明用の `have` と型クラスの局所的な証明

- 場所：`GridFirstColumns.lean`:200–217（`have he_cusp`、`have he_star`、`letI : IsSmoothRep ρ := ⟨…⟩`、`letI : Module.Finite …`、最後は `LinearMap.applyₗ 1 ∘ₗ LinearMap.adjoint.toLinearMap ∘ₛₗ conjPeriod.domRestrict₁₂ …`）、`DeepLevelVanishing.lean`:708–718（`have h_steep`、`have rank_ub : D.HasLogUpper … (5 * D.logX + 3)`、`(h := D.r ^ 7)`）。
- 何が起きているか：数学は「有限次元の空間の上の線形汎関数は内積で表せる（リース）」と「急なパラメータの対には停留点がある」。定義は随伴作用素を `1` に当てるという実装で書かれ、有限次元性と滑らかさの証明が定義に入っている。`gridStationaryPoints` は停留点の構成に渡す大きさの証明（`r^7`、`5 logX + 3`）を定義の中に持つ。
- どう直せそうか：`Module.Finite (levelSpace ρ chosenLevel)` をインスタンスにして、`rieszRepresentative` を一般の補題として使う。`gridStationaryPoints` の大きさの証明は補題に出す。
- 確かさ：コードを読んで確かめた。

### 候補 35［F7］対角線の同一視 `gridDiagEquiv`、`subdiagEquiv`：符号を保つ全単射を「番号順に対応」で選ぶ

- 場所：`PathData.lean`:272 `orderedSubdiagonalMatching`（定義がタクティクのブロック、存在の証明 `exists_equiv_comp_eq_of_negCount_eq` を `orderedSignMatching` に渡す）、`DiagonalTurns.lean`:53 `subdiagEquiv`、`Parameters.lean`:266 `gridDiagEquiv`（`j = 0` は恒等、`j + 1` は `orderedDiagonalMatching`）。
- 何が起きているか：`Ỹ^j_j = Y^j_j ⊕ 直線` と `Ỹ^{j+1}_j = Y^{j+1}_j` は、符号つきの基底の番号の付け替えで実現される。付け替えは「同じ符号の添字を番号順に」で、塊の構造（`Ỹ` の `t+1` と `t−1` の塊が `Y` の `t` の塊二つにどう対応するか）とは関係がない。`gridSigns_subdiagEquiv`（DiagonalTurns:59）の主張には `(D.subdiagEquiv j).symm.symm` が残っている。
- どう直せそうか：符号は土台にしかない（`gridSigns` の定義）ので、「土台は恒等、塊は `(t+1) + (t−1) = t + t` の明示的な全単射」と書ける。そうすると `gridSpace_diag` が塊の言葉で読める。
- 確かさ：定義はコードで確かめた。「明示的に書ける」は `gridSigns` の定義と階数の計算からの判断で、パラメータ（`gridParam`）まで合うかは確かめていない（空間は符号だけで決まるので、同一視には要らないはず）。

### 候補 36［F4］`squarePair`：`CriticalPair` の 9 フィールドのうち選ぶのは指標と `z = t` だけ

- 場所：`Turns.lean`:628。フィールド：`character`（`μ_{a+1} μ_{b+1}`）、`negWeight`（`liftWeight (b+1) + liftWeight (a+1)`）、`tamePart`（`chiMLocal ^ (a + 1 + (b + 1))`）、`z := D.t`、証明 5 個（`hasWeight`、`tamePart_eq_one`、`z_mem`、`le_negWeight`、`negWeight_le`）。
- 何が起きているか：`negWeight` と `tamePart` は `character` から決まる量。`turnRatio`（:621）は `squarePair` を通さず `lRatioProd (μ_{i+1} * μ_{j+1}) D.t (ϑ.pow (j + 1))` と直に書かれ、`isRamifiedRatio_turnRatio`（:651）で結び付ける。`ChainNorms` 側の `quotientPair`／`quotientRatio` と同じ形の対がもう一組ある。
- どう直せそうか：`turnRatio i j ϑ := (squarePair hi hj).ratioProd (ϑ.pow (j+1))` のように対から定義する。`quotientRatio` と共通の `CriticalPair.ratioProd` を置く。
- 確かさ：コードを読んで確かめた（`CriticalPair` の定義自体は担当外で、フィールドの数は `squarePair` の構成から数えた）。

### 候補 37［F1］四角形の法則のフーリエ版の指数、直線の反転の因子

- 場所：`SquareLaw.lean`:457 `‖γ‖ ^ 2 = card R ^ (card T * (card T + card N * 2))`、:527 `‖γ‖ ^ 2 * card R ^ (card T * (card T + card N * 2)) = 1`、`DiagonalTurns.lean`:437 `‖D.columnLineFactor j ϑ‖ ^ 2 * card (D.GridIndex false (j + 1) j → R) = 1`、`SquareLaw.lean`:84 `nextDatum` の `/ Fintype.card (Matrix n b R)`。
- 出どころ：`nextDatumFourierFactor`（:440）= `T × T` 行列のガウス和 `matrixFourier ψ (χ ∘ det) 1`（絶対値の二乗 `#R^{#T²}`）× 自由な `N × T` ブロックの数 `#R^{#N #T}`。二乗して `#R^{#T² + 2 #N #T}`。
- 何が起きているか：指数が式で直書き。二つの `_spec` で「`= #R^…`」と「`· #R^… = 1`」の二様式（逆数だから）。
- どう直せそうか：`matrixGaussSum ψ χ T` を定義にして `‖·‖² = #R^{#T²}` を一つの補題にし、因子はその積として読めるようにする。
- 確かさ：定義と主張はコードで確かめた。`#R^{#T²}` がガウス和の絶対値だというのは定義の形からの読み取り。

### 候補 38［F7］`firstPathDatum`：剰余類の代表を選んで平均する

- 場所：`GridFirstColumns.lean`:649 `LevelCosets ϑ := ∀ p : Bool × Fin D.m, GL … ⧸ nodeLevel …`、:654 `LevelCosets.out`（`(x …).out`、範囲外は 1）、:660 `LevelCosets.family`（`(true,0,0)` を `(false,0,0)` の `⊕ 1` に上書き）、:666 `firstPathDatum`。
- 何が起きているか：`Ψ⁰ = ∑_{剰余類の族 x} edgeCharProd(x) · Ψ¹(x · S)`。`Ψ¹` が水準で不変（`firstPointDatum_invariant`）なので代表の取り方に依らないが、定義は `Quotient.out` を使う。docstring が「The coset at `Ỹ^0_0` does not act, so each translate is counted a constant number of times」と断るとおり、`(true, 0, 0)` の剰余類は和に入っているが作用しない（数え過ぎを `card_levelCosets_eq` で勘定に入れる）。
- どう直せそうか：`Ψ⁰ := (1/#水準) ∑_{g : 許容される族（道の節点だけ）} edgeCharProd g · Ψ¹(g · S)` と群の上の平均で書けば代表が要らない（定数は変わる）。添字を `(true, 0, 0)` を除いた節点にすれば数え過ぎも消える。
- 確かさ：コードを読んで確かめた。

### 候補 39［F2］`∃ c`：実点ごと・節点ごとの名無しの定数（個別）

候補 1、12 のほかに：

- `LastPath.lean`:1069 `exists_gridPathMap_eq_ofAlgForm_smul_lastPathChain`：`∃ c : ℂ, ∀ ϑ S F, (formMap …).val = ofAlgForm … ((c * levelIndex ϑ z j D.m / levelIndex ϑ z 0 D.m) • lastPathChain S z j F)`。`c` は `(z, j)` ごとの定数（解析的な持ち上げと代数的な持ち上げの比）。
- `LastPath.lean`:255 `IsBranchingPairing.exists_integral_eq`、:556：`∀ g, ∃ c`。
- `PathData.lean`:796 `IsProportional`：`∀ g, ∃ β`。
- `DiagonalTurns.lean`:355, 388：`∃ β : ℂ, ∀ x, columnPeriod … = β * Ξ x`（`z`、`p` ごと）。
- `TriangleLifts.lean`:172 `exists_inner_modLift_eq_inner_modTransposedLift`：`∃ Ψ'`（随伴の有限データ）。:510, 546：`∃ C : ℂ`（三角形の第一の持ち上げの Rallis 定数。`AdjointThetaLift` の `A` と同じ出どころのはず）。
- `TriangleNorms.lean`:170 `IsTriangle.square_commutes`：`∃ β`、:489：`∃ κ`。
- `Chain/Moduli.lean`:128 `HasAbsUpToNormPower`：`∃ C k`。
- `SpanningForms.lean`:470 `dualPairing := (exists_isDualPairing_of_isHCParam …).choose`、`LastPath.lean`:483 `lastPathBranching := (…).choose`。
- どう直せそうか：`algebraicLiftRatio D z j`、`branchingPeriodConstant g` などと名前を付ける。`Ψ'` は `fourierDatum`（TriangleLifts:674、`matrixFourier primAddChar (star Ψ)`）が既に定義されているので、それで述べられるかを確かめる。
- 確かさ：主張はコードで確かめた。「同じ出どころのはず」「`fourierDatum` で述べられるか」は推測。

### 候補 40［F6］`Turn`（帰納型、道の組合せ論）と `Corner.IsTurn`（構造体、群の作用の条件）

- 場所：`GridPaths.lean`:221 `inductive Turn : TwoGridPath m → ℕ × ℕ → TwoGridPath m → Prop`、`Turns.lean`:126 `structure IsTurn (ϑ) (w) : Prop`。
- 何が起きているか：どちらも「曲がり角」だが、前者は道の対の関係、後者は「六つの節点の組が、残りの辺 `w` について曲がり角として振る舞う」。`isTurn_innerCorner`（Turns:866）と `isTurn_diagonalCorner`（DiagonalTurns:471）が橋。`Turn` の座標は `(i, j)`（絵の座標）、`innerCorner z a b` は記録の座標（`Ỹ` では入れ替わる）。
- どう直せそうか：`IsTurn` を `Corner.IsExchangeable` のような名前にする。
- 確かさ：コードを読んで確かめた。

### 候補 41［F3］`gridSpace` の場合分けと「ずらし」

- 場所：`PathData.lean`:152
  ```
  def gridSpace : ∀ (o : ℕ) (z : Bool) (i j : ℕ), Space …
    | 0, true, 0, 0 => ((D.spaceY 0).sum (signedSpace D.E 1)).reindex …
    | 0, false, 0, j => D.spaceY j
    | o + 1, z, 0, 0 => (gridSpace o z 0 0).neg
    | o, z, i, j => signedSpace D.E (D.gridSigns z o i j)
  ```
- 何が起きているか：四つの場合。`Y_j`（選んだ枠つきの空間 `spaceY j`）、`Y_0 ⊕ 直線`、「`(0,0)` の符号反転を `o` 回」、それ以外は標準の対角形の空間。`o ≥ 1` で `(i, j) ≠ (0, 0)` のときは `signedSpace`（`o` は符号 `gridSigns z o i j` だけに効く）。三角形の行 `i ≥ 1` の空間 `gridSpace i z 0 n`（`n ≥ 1`）は標準の空間で、`(i, 0)` だけが `Y_0` の符号反転。`isStd_gridSpace_last`（LastPath:573）の証明は「`D.m` を後者の形に書いて場合分けを決める」。
- どう直せそうか：「格子の空間」（`o = 0`）と「三角形の空間」を別の定義にする。三角形は `triangleSpace z i n`、`(i, 0)` は `(Y_0 または Y_0 ⊕ 直線)` の `i` 回の反転、と書く。
- 確かさ：コードを読んで確かめた。

### 候補 42［F1］`lastPathPeriodTermCount_spec` の項の数

- 場所：`LastPath.lean`:954–957
  `L ≤ N * edgeMatrixCountBound ϑ ^ (2 * D.m) ∧ lastPathPeriod Ψ y ∈ (L * ∏ z : Bool, ∏ j ∈ range (D.m + (!z).toNat), Nat.card (StdClasses (lastPathLevel ϑ z j))) • {a : ℂ | ‖σ (M * a)‖ ≤ R}`
- 何が起きているか：「`Ξ` は、上界 `R` を満たす数の、（項の数）個の和」を集合のスカラー倍 `n • A` で述べる。項の数は `N ×（組の数）×（2m+1 個の水準の類数の積）`。`range (D.m + (!z).toNat)` は「`Y` 側は `j ≤ m`、`Ỹ` 側は `j < m`」。仮定は `IsReached`（任意の述語）についての三つ（`h_step`、`h_start`、`h_bound`）で、整性（`σ = ιₚ`、`R = 1`）と大きさ（`σ ∈ Aut ℂ`）の両方に使う一般形。
- どう直せそうか：主張を二つに分ける：(1) `Ξ = ∑_{S} ∑_{類の組} Ψ(S) · (対の値)` という有限和の表示（等式）、(2) 各項が `IsReached` を満たすベクトルの対であること。そうすれば「項の数」は和の添字集合の大きさとして読める。
- 確かさ：主張はコードで確かめた。等式の形に書けるかは証明（88 行）を読んでいないので推測。

### 候補 43［F6］`nextDatum`、`pointDatum`、`swapFirstTwo`、`blockInlGL` の置き場所と名前

- 場所：`SquareLaw.lean`:75 `pointDatum`（包含行列 `(1; 0)` の指示関数）、:82 `nextDatum p`（`(η s; 0 1)` で `p(−η) / #行列`）、:87 `swapFirstTwo`、:224 `blockInlGL`。
- 何が起きているか：`nextDatum` は「三角形で一つ下の行の点データに対応するデータ」という役割の名前で、中身（ブロック上三角の形の行列の上の関数）は名前から分からない。`blockInlGL`（`g ↦ g ⊕ 1`）は四角形の法則と関係なく `PathData.IsAdmissibleFamily` で使われる（`PathData` が `SquareLaw` を import する理由の一つ）。`SquareLaw` の添字は `σ : b ⊕ a ≃ n`、Turns では `ε : low ⊕ high ≃ fst ⊕ B`、`σ : GridIndex z a b ⊕ GridIndex z (a+1) (b+1) ≃ …`（同じものが `e`、`σ`、`ε`）。
- どう直せそうか：`blockInlGL` を Lib の行列の所へ。添字の全単射の記号を一つに。
- 確かさ：コードを読んで確かめた。

### 候補 44［F8・F1］`abs_targetParameter_sub_lowestKType_le_and_eq` の主張

- 場所：`DeepLevelPoincarePeriod.lean`:67。
  `let L : ℤ := 2 * D.targetParameter τ (ν y) + z.toNat - 2 * (D.gridParam z 0 0 0 τ).lowestKType y; let N : ℕ := D.r + z.toNat; |L| ≤ N ∧ (ν y + 1 < D.k → L + N = ↑(N + N ⊓ D.k - 1 - 2 * ν y - (N - D.k) % 2))`
- 何が起きているか：最低 K 型の最高ウェイトとパラメータの差の公式。仮定 `h_entry` が「符号は `entrySign 0 0 (ν x + 1 - D.k)`、パラメータは `2 * targetParameter + z`」という、`gridSigns`・`gridParam` の定義の言い換え。結論は切り捨て引き算と `% 2` の入った式。名前が「絶対値が以下、かつ等しい」で中身を言っていない。
- どう直せそうか：`lowestKType` の成分の公式を「近い成分（`i + 1 < k`）」「遠い成分」に分けた二つの補題にし、`(N − k) % 2` を `m` の偶奇（`r + 1 − k = m`）で書く。
- 確かさ：主張はコードで確かめた。`r + 1 − k = m` は `Parameters.lean`:223 のコメントから。

### 候補 45［F7］`IsLastColumn`：定義がすべての `k`、`u` についての全称

- 場所：`DeepLevelPoincarePeriod.lean`:313
  `def IsLastColumn V γ y : Prop := ∀ (k : G E s) (u : G E (s ⊕ᵥ 1)), ((V.sum …).move u).vecAtPoint y = (u⁻¹ * γ * inlLine E s k).adeleMatrix *ᵥ Pi.single (.inr ()) 1`
- 何が起きているか：数学は「有理ベクトル `y` は `γ` の最後の列 `γ ẽ`」。定義は「どの点 `u` の座標でも、どの `k` を右から掛けても」という、使う形（剰余類の代表と中心の取り替えに強い形）。`γ` は有理点に限らない一般の adele 点で述べてある。`rationalLineLastColumn`（:328）が有理点 `γ` の実際の最後の列で、`_spec` が橋。
- どう直せそうか：定義は `y = γ ẽ`（有理点について）にして、全称の形は補題にする。
- 確かさ：コードを読んで確かめた。

### 候補 46［F5］`triangleBaseLevel`／`triangleBase` と `chosenLevel`／`principalForms`／`gridLevelForms`

- 場所：`TriangleLifts.lean`:263 `triangleBaseLevel`（`false => chosenLevel`、`true => principalLevel … gridLevelGen`）、:269 `triangleBase z := levelSpace (triangleRep z 0 0) (triangleBaseLevel z)`。`PathData.lean`:210 `gridLevelForms i`。`principalForms`（担当外）。
- 何が起きているか：`triangleBase false` は `principalForms (spaceY 0)` と、`triangleBase true` は `gridLevelForms 0` の共役側と同じ水準の空間（型は `TriangleForm` と `GridForm` で違う）。`FirstPath.lean`:209 `eq_zero_of_weightedChain_triangleLift_eq_zero {y : D.triangleBase true}` と :235 `gridLevelForms_eq_map_transposedChain` が随伴で結ぶ。同じ「`Y_0`（または `Ỹ^0_0`）の決まった水準の形式」に三つの名前。
- 確かさ：定義を読み比べて確かめた。`triangleBase false` と `principalForms` が定義として一致するかは確かめていない。

### 候補 47［F6］`formMap`、`lastPathChain`、`transposedChain`、`weightedChain`、`lowerChainUpTo`、`lowerChain`、`lowerChainAtLevel`：「鎖」が 7 種類

- 場所：`PathData.lean`:662 `GridPath.formMap`（解析的、一点のデータ）、:301 `transposedChain`（点データ、位数つき）、`LastPath.lean`:691 `lastPathChain`（代数的）、`TriangleNorms.lean`:195 `weightedChain`（抽象）、`UpperBound/Objects/RowChain.lean` の `lowerChainUpTo`／`lowerChain`／`lowerChainAtLevel`（担当外）。
- 何が起きているか：最後の道では `(row m j).formMap S z F = ofAlgForm (定数 • lastPathChain S z j F)`（LastPath:1069）、第一列では `transposedChain = (∏ 位数) • ∑_S columnPointDatum • (column).formMap S`（GridFirstColumns:508）、`∫ transposedChain φ · weightedChain y = ∫ transposedChain_0 φ · y`（FirstPath:175）、`∫ y' · lowerChainUpTo ϑ m (r φ) = diagonalPeriodForm …`（FirstPath:391）。関係は補題にあるが、名前からは「どれがどれの特殊化・随伴か」が分からない。
- どう直せそうか：対応表を `PathData.lean` の見出しに置く。可能なら「辺ごとのデータを与えると鎖ができる」一つの定義に寄せる（候補 13）。
- 確かさ：主張はコードで確かめた。

---

## 3. ファイルごとの読んだ範囲

| ファイル | 行数 | 定義・主張 | 証明 |
|---|---|---|---|
| AuxiliaryForms/RegularParameters.lean | 202 | 全部読んだ | 読んでいない |
| AuxiliaryForms/PathData.lean | 803 | 全部読んだ | 読んでいない |
| AuxiliaryForms/GridPaths.lean | 453 | 全部読んだ | 読んでいない |
| AuxiliaryForms/GridFirstColumns.lean | 825 | 全部読んだ | 読んでいない |
| AuxiliaryForms/Turns.lean | 1021 | 全部読んだ | 読んでいない（`exists_squareLaw_grid_hasAbsUpToNormPower` の 49 行の証明も読んでいない。L 値の仕組みは `OneSquare` と `Moduli` の主張から） |
| AuxiliaryForms/DiagonalTurns.lean | 702 | 全部読んだ | 読んでいない |
| AuxiliaryForms/FirstPath.lean | 437 | 全部読んだ | 読んでいない |
| AuxiliaryForms/LastPath.lean | 1203 | 全部読んだ | 読んでいない |
| AuxiliaryForms/DeepLevelPoincarePeriod.lean | 792 | 全部読んだ | 読んでいない |
| AuxiliaryForms/DeepLevelVanishing.lean | 804 | 全部読んだ | `gridRestrictionPoint_spec`（:740–803）だけ読んだ |
| AuxiliaryForms/SpanningForms.lean | 842 | 全部読んだ | :184–231、:255–302、:364–419、:719–783、:827–839 を読んだ |
| Chain/SquareLaw.lean | 559 | 全部読んだ | 読んでいない |
| Chain/TriangleLifts.lean | 722 | 全部読んだ | 読んでいない |
| Chain/TriangleNorms.lean | 546 | 全部読んだ | 読んでいない |
| Norms/AdjointThetaLift.lean | 1094 | 全部読んだ | 読んでいない（`rallisOperator` の定義の中の証明は定義の一部として読んだ） |
| Norms/VectorKernel.lean | 177 | 全部読んだ | 読んでいない |

読み方の注意：定理・補題の証明の本体は、主張の終わりを機械的に見つけて飛ばす抜き出し（一時的なスクリプト）で読んだ。`let …` で始まる主張は結論まで出ていることを確かめた（最初の版で二つ切れていたので直して読み直した）。`instance` と `def` は全文を読んだ。

確かめていないこと（本文で断った所の一覧）：
- 対角線上の曲がり角で `σ`、`ψ` をどう選んでいるか（候補 1）。
- `ChainNorms.lean` で `SquareCommutes` が四角形の法則からどう出るか（筋 (b)）。
- Rallis 公式の定数 `C` が Lib のどの定理から来るか、三角形側の `C` と同じか（候補 12、39）。
- `SquareLaw` の宇宙（候補 33）。
- `D.Y 1`／`GridIndex z 0 1`、`triangleBase false`／`principalForms` などが定義として一致するか（候補 15、46）。
- 担当ファイルの外での使用箇所（「使うのは一か所だけ」と書いた所は担当ファイルの中での話）。
