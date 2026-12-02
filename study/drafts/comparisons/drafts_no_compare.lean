/-
案：定理 A(a) の道筋の上の主な定理を、「大きさの比べ」（`le_of_hasLogBound` の類）を使わない形にした主張。

- 何の案か：大きさの比べの下調べ（grh-snapshot、印 snap-20261202-11）の見本。
  比べの場所を (ア) 丸め／(イ) 本当に要る／(ウ) 出口に合わせる、に分け、(ア)(ウ) は誤差を式のまま運んで無くし、
  (イ) は仮定として主張に書いた。
- 依存する宣言（grh-snapshot）：`New.Data.rowSizeSum`、`New.Data.chainSize`、`New.Data.jetSize`、
  `New.Data.rowMainLength`、`New.Data.weight`、`New.Data.liftWeight`、`New.Data.gap`、`New.Data.halfGap`、
  `New.Data.gridParam`、`New.Data.gridSigns`、`New.Data.levelPrime`、`New.Data.ChosenPlace`、
  `New.Variety.classAut_eq_bot`、`New.Data.n`、`New.Data.k`、`New.Data.t`、`New.Data.M`、`New.Parameters.bigOmega`。
- コンパイルしていない。名前の末尾の `'` は、いまの宣言と区別するためだけのもの。
- 段階 1（ここで書いたもの）：D はまだ取るが、D の尺度の条件（S1〜S5、`scale_inequalities`）も比べの補題も
  使わない。要る不等式は仮定に出る。段階 2（D を外す）は、定義（`rowSizeSum` など）が D を取るので、
  定義の引数を替える仕事と一緒になる。最後に、段階 2 の形の署名の見当を一つ書いた。
-/

namespace New.Data

variable {P : Parameters} (D : Data P)

/-! ## 1. 行の大きさの和（`sum_rowSizeSum_le`。いまは比べ 1 か所、閉包に 7 か所） -/

/-- 行の長さの上界（丸めない）：長い行 `a`、短い行 `κ(τ)` の最大 `natB + offWeight`、
はみ出しの箱 `m Δ + Δ/2`。いまは `2 a` に丸めている（`rowMainLength_add_halfGap_sq_le` の
`natB + offWeight + halfGap² ≤ a`。(ウ)）。 -/
def rowLengthBound : ℕ := D.a + (D.natB + D.offWeight) + (D.m * D.gap + D.halfGap)

/-- 一つの箱の費用（丸めない）。いまは `log (2a + 1) + log (M/Ω)`。 -/
noncomputable def rowSizeBoxCost' : ℝ :=
  Real.log (D.rowLengthBound + 1) + Real.log (D.M / P.bigOmega D.towerExp)

/-- はみ出しの箱の費用（丸めない）。いまの `rowSizeSlack` の `halfGap ^ 2` を、
出どころの `m Δ + Δ/2` に戻した（`diagramWeight_le_rowMainLength_add_halfGap_sq` の
`m Δ + Δ/2 ≤ (Δ/2)²`。(ウ)）。 -/
noncomputable def rowSizeSlack' : ℝ :=
  D.m * (D.f * (D.rowSizeBoxCost' *
    (D.natB + D.offWeight + D.n D.m * (D.m * D.gap + D.halfGap))))

/-- 案：残る仮定は「周期 Ω は M 以下」（`log (M/Ω) ≥ 0`。箱の費用が負でないため。(イ)）だけ。
階数の関係 `0 < k`、`n` の単調は、D の定義から出る（尺度の条件は要らない）。 -/
theorem sum_rowSizeSum_le' (h_period : P.bigOmega D.towerExp ≤ D.M) :
    ∑ j ∈ Finset.range D.m, D.rowSizeSum j ≤ D.chainSize + D.rowSizeSlack' := by
  sorry

/-! ## 2. 格子の母数の離れ方（`two_mul_gap_le_abs_gridParam_sub` ほか、比べ 4 か所） -/

/-- 重さの関係の束（主題：重さ）。四つの比べ（`gap ≤ w_j`、`2Δ ≤ w_{l+1}` など）は、
`w_j(τ) = κ(τ) + jΔ + Δ/2` から、この一つで出る。`gap_le_liftWeight_succ` は仮定なしで出る。 -/
structure WeightGapRelation (κ : D.Φ → ℕ) (Δ : ℕ) : Prop where
  half_le : ∀ τ, Δ / 2 ≤ κ τ

/-- 階数の関係の束（主題：階数）。Setting の小さな補題が、いま D から出しているもの。 -/
structure RankRelation (m r k t Δ : ℕ) : Prop where
  r_add_one : r + 1 = k + m
  t_eq : t = 5 * r
  gap_eq : Δ = 2 * r ^ 8
  three_le_r : 3 ≤ r
  /-- 格子の中心の離れ（`mul_card_gridIndex_add_pow_three_le`）。 -/
  grid : 500 * (4 * (k + m * (t + 1))) ^ 3 + t + 2 ≤ Δ

/-- 案：符号の違う二つの母数は `2 Δ` 以上離れる。仮定は重さの束と階数の束だけ。 -/
theorem two_mul_gap_le_abs_gridParam_sub'
    (hw : WeightGapRelation D D.weight D.gap)
    (hr : RankRelation D.m D.r D.k D.t D.gap)
    {z : Bool} {o i j : ℕ} {τ : D.Φ} {x y : D.GridIndex z i j}
    (h_sign : D.gridSigns z o i j x ≠ D.gridSigns z o i j y) :
    2 * (D.gap : ℤ) ≤ |D.gridParam z o i j τ x - D.gridParam z o i j τ y| := by
  sorry

/-! ## 3. 類の自己同型が自明（`classAut_eq_bot_of_le_levelOf_chosenPlace`、比べ 1 か所＋表 5 か所） -/

/-- 案：いまの仮定 `card n ≤ 4 n_m` と、比べ `(8 n_m)² < p_i` を、ミンコフスキーの形の
一つの仮定 `(2 · card n)² < p_i` に替える。`n_m`、`b` の大きさの表（`k`、`n m` の指数）は要らなくなる。 -/
theorem classAut_eq_bot_of_le_levelOf_chosenPlace' (i : Fin 2) {n : Type*} [Fintype n]
    [DecidableEq n] {K : Subgroup (Gf D.E n)}
    (hK : K ≤ levelOf (n := n) (fun w : D.ChosenPlace i ↦ w.1) ⊥)
    (h_level : (2 * Fintype.card n) ^ 2 < D.levelPrime i) (g : Gf D.E n) :
    classAut stdRatPoints K g = ⊥ := by
  sorry

/-! ## 4. 素数の和の台（`two_mul_sum_gain_mul_log` と、その下の 3 か所） -/

/-- 重さの上界と、切り捨ての点の束（主題：素数の和の台）。 -/
structure PrimeSumSupport (κ : D.Φ → ℕ) (a : ℕ) (x₁ : ℝ) : Prop where
  weight_le : ∀ τ, (κ τ : ℝ) ≤ a
  one_le_x₁ : 1 ≤ x₁
  x₁_le_a : ⌈x₁⌉₊ ≤ a

theorem two_mul_sum_gain_mul_log' (h : PrimeSumSupport D D.weight D.a D.x₁) :
    2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * Real.log p =
      D.m * ∑ τ ∈ D.aPlaces, D.primeSum D.a τ +
        D.m * D.k * ∑ τ : D.Φ, D.primeSum (D.weight τ) τ := by
  sorry

/-! ## 5. 出口（定理 A(a)）。段階 1 の形 -/

/-- レベルの関係の束（主題：レベル）。`p_i ≠ N` は、いまは `p_i < b^{11} < b^{101} ≤ N` を
大きさの表（`log N` の窓、`logLevelTarget` の窓）から出している。 -/
structure LevelRelation (p : Fin 2 → ℕ) (N nmax : ℕ) : Prop where
  ne_N : ∀ i, p i ≠ N
  minkowski : ∀ i, (2 * (4 * nmax)) ^ 2 < p i

/-- 案：結論はいまと同じ（誤差の項は `rowSizeSlack` を `rowSizeSlack'` に替えたもの）。
仮定が 4 束増える。それぞれ 1〜5 行。 -/
theorem span_setOf_normSqAt_projectedPoincare_le_eq_top'
    (h_period : P.bigOmega D.towerExp ≤ D.M)
    (hw : WeightGapRelation D D.weight D.gap)
    (hr : RankRelation D.m D.r D.k D.t D.gap)
    (hs : PrimeSumSupport D D.weight D.a D.x₁)
    (hl : LevelRelation D.levelPrime D.N (D.n D.m))
    (B : ℝ) (hB : D.shortSpanningThreshold ≤ Real.exp B) :
    Submodule.span ℂ {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.projectedPoincareAt g₀ t₀ scale s φ)).normSqAt σ ≤
        Real.exp (D.mainAmount - D.m * D.totalRemainder +
          2 * (∑ p ∈ D.smallNonsplitPrimes, D.gain p * Real.log p) + B +
          (D.rowSizeSlack' + D.chainCombinationLogError D.expandedTranslationLogBound +
            D.restrictionLogError + D.stirlingLevelExcess) +
          Real.log D.projectedPoincareClassFactor)} = ⊤ := by
  sorry

end New.Data

/-! ## 6. 段階 2 の見当（D を外した形。定義の引数を替えた後） -/

/-- 見当だけ：行の大きさの和を、数と重さだけで述べる。`rowSizeSum` の一般の形
`rowSizeSum' (κ) (columnCount) (n : ℕ → ℕ) (M Ω : ℝ) j` が要る。
仮定：`Ω ≤ M`（周期）、`0 < k`、`Monotone n`（階数）。 -/
theorem New.sum_rowSizeSum_le_general
    {Φ : Type*} [Fintype Φ] (κ : Φ → ℕ) (aPlaces : Finset Φ) (a m k Δ : ℕ) (n : ℕ → ℕ)
    (M Ω : ℝ) (h_period : Ω ≤ M) (hk : 0 < k) (hn : Monotone n) : True := by
  trivial
