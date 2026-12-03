module

public import New.YoungDiagram.Sizes.TruncatedDiagramCounts
public import Representations.SchurModule.YoungDiagram.General.ProductsOfMinors
public import Foundations.LinearAlgebra.NumberTheory.General.FactorialValuation
public import AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.NullFrames
public import AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm
public import AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.MinorDirectionJets
public import AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.DeductionSum
public import AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.SchurEntryBounds

/-!
# Divisibility of the jets of a series with the normal form along products of minors

* `SchurModule.minorProd`, `ThetaFunction.predictedDivisibility`: products of minors, and the divisibility predicted
  by their shape.
* `CyclotomicTower.Parameters.norm_jet_minorProd_le_of_charges`: the count with charges. The columns of height
  one at a set of marked places are removed from the prediction, and powers `p ^ w` of `p` on the
  rows, the charges, pay for them. The exponents `w` satisfy the condition of `ThetaFunction.IsChargeExponent`
  for pairs of columns that occur in `κ`, and `ThetaFunction.fillingCharge` is their sum over the boxes.
* `ThetaFunction.mul_norm_schurJet_le_of_minorProd_bound`: an entry of the Schur matrix may be replaced by
  a product of minors of `z y` with `y` integral.

A linear substitution makes the couplings that matter in the degree of the jet divisible by `π_p`,
so that the series becomes integral in that degree. Legendre's bound applies, and the chain rule
gives the factor whose valuation is deducted. Each box gains about `γ_p`, and the deduction is
`v(π_p)` times a sum of numbers `ThetaFunction.columnBoxOverlapBound`. The argument is carried out once, with charges
(`CyclotomicTower.Parameters.norm_jet_minorProd_le_of_charges`), including the case with no marked places
and zero charge exponents.

Notions from other files:
* `valRingCp p`: the valuation ring of `ℂ_[p]`; its elements are called integral, and a lower bound
  for a valuation is written as an upper bound for the norm.
* `FormalSeries.jet R Q F`: the number `(Q(∂) F)(0)`, for a polynomial `Q` and a power series `F`.
* `SchurModule.WeylIndex n κ`, `SchurModule.schur`, `ThetaFunction.schurJet`: `κ τ h` is the number of columns of height `h`
  of a diagram at the place `τ`. The standard fillings of these diagrams index the Schur matrix of a
  family of matrices `z_τ`, and `schurJet κ F` is the matrix of jets of `F` along its entries.
* `ThetaFunction.coupling pr e`: the series `Γ_e = ∑ z_(τ, c) ^ p ^ e * z_(pr e τ, c)`, where `pr e τ` is the
  partner of the place `τ`. `ThetaFunction.columnBoxOverlapBound p κ N marked τ τ' e` is the real number
  `min (t / p ^ e) (r' + t') + r / p ^ e + min (B / p ^ e) B'`. Only heights below `N` count: `t`
  is the number of columns of height one at `τ` (zero if `τ ∈ marked`), `r` that of the low columns
  (the other ones) and `B` that of their boxes. The primed letters refer to `τ'`.
* For `K = ℚ(√-d)`: `χ_K = NumberFields.chiK d`, `π_p = ThetaFunction.piPrimeInt d` has valuation
  `v(π_p) = ThetaFunction.piPrimeValuation d p`, `ρ_p = ThetaFunction.varpiValuation d p`, and
  `γ_p = ThetaFunction.gammaPrime d p = 1 / (p - 1) - ρ_p`. The set `I_p° = ThetaFunction.partnerExponents d p` consists
  of the odd numbers if `p` is inert and of all numbers if `p = d`, and
  `I_p = ThetaFunction.positivePartnerExponents d p` of its positive elements. `CyclotomicTower.Parameters.partner` is the
  partner `-p ^ e τ` of `τ`.
* `ThetaFunction.HasNormalForm`: `F(ϖ z)` is an integral series times the exponential of `ϖ ^ (p + 1) / p`
  times an integral combination of the powers `Γ_e ^ p ^ j`.

## Relation to the literature

One- and two-variable divisibility at inert `p` over an imaginary quadratic field is known in the
literature.

Related work: Katz, Divisibilities, congruences, and Cartier duality, 1981; Chellali, Congruences
entre nombres de Bernoulli–Hurwitz dans le cas supersingulier, 1990; Fujiwara, On divisibilities of
special values of real analytic Eisenstein series, 1988; Bannai–Kobayashi–Yasuda, Radius of
convergence of the p-adic sigma function, 2017.
-/

open New Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Finset MvPolynomial Matrix Fintype

namespace ThetaFunction

/-- If the coefficients of `X_o ^ (p ^ e) * X_q` are divisible by `π` after replacing
each `(∑_o z x o * X_o) ^ (p ^ e)` by the sum of its individual powers, then the original
sum of products of linear forms is divisible by `π`. The congruence uses `π ∣ p`. -/
lemma dvd_sum_linearSeries_pow_mul_of_dvd_coefficients
    {R X ι : Type*} [CommRing R] [Fintype X] [Fintype ι]
    {p : ℕ} [Fact p.Prime] {π : R} (hπ : π ∣ (p : R)) (e : ℕ)
    (partner : X → X) (z : X → ι → R)
    (hz : ∀ o q : ι, π ∣ ∑ x : X, z x o ^ p ^ e * z (partner x) q) :
    MvPowerSeries.C π ∣ ∑ x : X, linearSeries (z x) ^ p ^ e * linearSeries (z (partner x)) := by
  classical
  have hp : MvPowerSeries.C π ∣ (p : MvPowerSeries ι (R)) := by
    simpa using map_dvd MvPowerSeries.C hπ
  have h_pow (x : X) : MvPowerSeries.C π ∣
      linearSeries (z x) ^ p ^ e - ∑ o, (z x o • MvPowerSeries.X o) ^ p ^ e :=
    dvd_sum_pow_sub_sum hp _ _ e
  have h_expand :
      ∑ x, (∑ o, (z x o • MvPowerSeries.X o) ^ p ^ e) * linearSeries (z (partner x)) =
        ∑ o, ∑ q, (∑ x, z x o ^ p ^ e * z (partner x) q) •
          (MvPowerSeries.X o ^ p ^ e * MvPowerSeries.X q) := by
    simp only [linearSeries, Finset.sum_mul_sum, smul_pow, smul_mul_smul_comm, sum_smul]
    exact sum_comm.trans (sum_congr rfl fun o _ ↦ sum_comm)
  have h_comb : MvPowerSeries.C π ∣
      ∑ x, (∑ o, (z x o • MvPowerSeries.X o) ^ p ^ e) * linearSeries (z (partner x)) := by
    rw [h_expand]
    exact dvd_sum fun o _ ↦ dvd_sum fun q _ ↦ by
      simpa only [MvPowerSeries.smul_eq_C_mul] using (map_dvd _ (hz o q)).mul_right _
  rw [← dvd_sub_left h_comb, ← sum_sub_distrib]
  simpa only [← sub_mul] using dvd_sum fun x (_ : x ∈ univ) ↦ (h_pow x).mul_right _

section Couplings
variable {p : ℕ} [Fact p.Prime] {Φ n n' : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [Fintype n']
  [DecidableEq n'] {π : valRingCp p} {pr : ℕ → Φ → Φ} {e : ℕ}

omit [DecidableEq Φ] in
/-- Let `π` divide `p`, let `α` be the index type of the entries at one place, and substitute linear
forms `∑_o z x o * s_o` for the variables `X_x`, `x = (τ, a) ∈ Φ × α`, of the coupling
`Γ_e = ∑ X_(τ, a) ^ p ^ e * X_(pr e τ, a)`. Modulo `p` the result is a combination of the
`s_o ^ p ^ e * s_q`. If `π` divides all coefficients of this combination, it divides the result. -/
lemma dvd_subst_coupling {α ι : Type} [Fintype α] [Fintype ι] (hπ : π ∣ p)
    {z : Φ × α → ι → valRingCp p}
    (hz : ∀ o q : ι, π ∣ ∑ x : Φ × α, z x o ^ p ^ e * z (pr e x.1, x.2) q) :
    MvPowerSeries.C π ∣ (coupling pr e : MvPowerSeries (Φ × α) (valRingCp p)).subst
      fun x : Φ × α ↦ linearSeries (z x) := by
  rw [subst_coupling (MvPowerSeries.hasSubst_of_constantCoeff_zero (by simp [linearSeries]))]
  exact dvd_sum_linearSeries_pow_mul_of_dvd_coefficients hπ e (fun x ↦ (pr e x.1, x.2)) z hz

/-- Let `π` divide `p`. The source variables `s_(τ h k b)` are indexed by a height `h < N`, a
direction `k < h`, a place `τ` and a row `b`. The matrix `directionSubst c β` defines the
substitution `z_(τ b a) = ∑_(h, k) c_(τ h b) * β_(τ h k a) * s_(τ h k b)`, with row factors `c` and
directions `β`. If `π` divides `c ^ p ^ e * c'` times the pairing `[β, β']_e = ∑ β_a ^ p ^ e * β'_a`
for each place `τ` and its partner `pr e τ`, each row and all directions `β` at `τ` and `β'` at the
partner, then `π` divides `Γ_e(z(s))`. -/
lemma dvd_subst_coupling_directionSubst (hπ : π ∣ p) {N : ℕ} {c : Φ → ℕ → n' → valRingCp p}
    {β : Φ → ∀ h : ℕ, Fin h → n → valRingCp p}
    (h_pair : ∀ (τ : Φ) (b : n') (h : ℕ) (k : Fin h) (h' : ℕ) (k' : Fin h'),
      π ∣ c τ h b ^ p ^ e * c (pr e τ) h' b * ∑ a : n, β τ h k a ^ p ^ e * β (pr e τ) h' k' a) :
    MvPowerSeries.C π ∣ (coupling pr e : MvPowerSeries (Φ × n' × n) (valRingCp p)).subst
      fun x : Φ × n' × n ↦ linearSeries (directionSubst (N := N) c β x) := by
  classical
  refine dvd_subst_coupling hπ fun ⟨⟨h, k⟩, τ, b⟩ ⟨⟨h', k'⟩, τ', b'⟩ ↦ ?_
  -- The coefficient vanishes unless `τ'` is the partner of `τ` and `b' = b`.
  have h_coeff : ∑ x : Φ × n' × n, directionSubst c β x (⟨h, k⟩, τ, b) ^ p ^ e *
      directionSubst c β (pr e x.1, x.2) (⟨h', k'⟩, τ', b') =
      if τ' = pr e τ ∧ b' = b then
        c τ h b ^ p ^ e * c (pr e τ) h' b * ∑ a, β τ h k a ^ p ^ e * β (pr e τ) h' k' a
      else 0 := by
    simp only [directionSubst, of_apply, ite_pow, zero_pow (NeZero.ne (p ^ e)), ite_mul, zero_mul,
      Prod.mk.injEq, sum_prod_type, ite_and (τ = _), sum_ite_irrel, sum_const_zero,
      Fintype.sum_ite_eq]
    simp only [mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, mul_pow, mul_sum,
      mul_mul_mul_comm _ (β τ h k _ ^ p ^ e)]
  rw [h_coeff]
  split_ifs
  exacts [h_pair τ b h k h' k', dvd_zero π]

/-- The charges `p ^ w τ h b` (place, height, row) cover the exempt pairs for the set `ev` of marked
places and the map `partner` on places. A pair consists of the height one at `τ` and a height `h` at
`partner τ`. It is exempt if `τ ∈ ev`, or if `h = 1` and `partner τ ∈ ev`. In each exempt pair and
each row `b`, one of the two exponents is not zero, so that `p` divides the product of the
charges. -/
def IsChargeExponent (partner : Φ → Φ) (ev : Finset Φ) (w : Φ → ℕ → n' → ℕ) : Prop :=
  ∀ (τ : Φ) (h : ℕ) (b : n'),
    τ ∈ ev ∨ h = 1 ∧ partner τ ∈ ev → w τ 1 b ≠ 0 ∨ w (partner τ) h b ≠ 0

/-- The sum of the exponents `w τ h r` over the boxes in the columns of height `h < card n'` of the
diagrams `κ τ`, where `r` is the row that the filling `i'` puts into the box. -/
def fillingCharge {κ : Φ → ℕ → ℕ} (w : Φ → ℕ → n' → ℕ) (i' : WeylIndex n' κ) : ℕ :=
  ∑ τ : Φ, ∑ h : Fin (card n'), ∑ j : Fin (κ τ h), ∑ b : Fin h, w τ h ((i' τ).val h j b)

omit [DecidableEq Φ] in
lemma fillingCharge_zero {κ : Φ → ℕ → ℕ} (i' : WeylIndex n' κ) :
    fillingCharge (0 : Φ → ℕ → n' → ℕ) i' = 0 := by simp [fillingCharge]

/-- Let `π` divide `p` and let `marked` be a set of places. A pair of heights `h` at `τ` and `h'` at
the partner `τ' = pr e τ` is exempt (`IsExemptPair`) if `h = 1`, and `τ ∈ marked` or both `h' = 1`
and `τ' ∈ marked`. Suppose that `π` divides the pairings `∑ β_a ^ p ^ e * β'_a` of directions `β` at
`τ` and `β'` at `τ'`, except for the exempt pairs. If one of the two exponents `w` is positive in
each exempt pair (`IsChargeExponent`), then `π` divides the coupling
`Γ_e = ∑ z_(τ b a) ^ p ^ e * z_(pr e τ, b a)` after the substitution `directionSubst`. -/
lemma dvd_subst_coupling_directionSubst_of_charges (hπ : π ∣ p) {N : ℕ} {marked : Finset Φ}
    {w : Φ → ℕ → n' → ℕ} {β : Φ → ∀ h : ℕ, Fin h → n → valRingCp p}
    (hw : IsChargeExponent (pr e) marked w)
    (h_pair : ∀ (τ : Φ) (h : ℕ) (k : Fin h) (h' : ℕ) (k' : Fin h'),
      ¬IsExemptPair marked τ (pr e τ) h h' →
        π ∣ ∑ a : n, β τ h k a ^ p ^ e * β (pr e τ) h' k' a) :
    MvPowerSeries.C π ∣ (coupling pr e : MvPowerSeries (Φ × n' × n) (valRingCp p)).subst
      fun x : Φ × n' × n ↦ linearSeries (directionSubst (N := N)
        (fun (τ : Φ) (h : ℕ) (b : n') ↦ (p : valRingCp p) ^ w τ h b) β x) := by
  refine dvd_subst_coupling_directionSubst hπ fun τ b h k h' k' ↦ ?_
  by_cases h_exempt : IsExemptPair marked τ (pr e τ) h h'
  · obtain ⟨rfl, h_place⟩ := h_exempt
    have h_factor : (p : valRingCp p) ∣ (p ^ w τ 1 b) ^ p ^ e * p ^ w (pr e τ) h' b := by
      obtain h_left | h_right := hw τ h' b h_place
      · exact (dvd_pow (dvd_pow_self _ h_left) (pow_ne_zero e (Nat.Prime.ne_zero Fact.out))
          ).mul_right _
      · exact (dvd_pow_self _ h_right).mul_left _
    exact (hπ.trans h_factor).mul_right _
  · exact (h_pair τ h k h' k' h_exempt).mul_left _

/-- The chain rule in norms for `F(ϖ z)`. Here `z` is the linear substitution `directionSubst`, that
is `z_(τ r a) = ∑_(h, k) p ^ (w τ h r) * β_(τ h k a) * s_(τ h k r)` with the new directions
`β_(τ h k a) = ∑_k' (g τ h)_(k k') y_(τ a k')`, and `seriesToCp` reads an integral series as one
over `ℂ_[p]`. The filling `i'` puts a row `r` into each box of the `κ τ h` columns of height `h` at
the place `τ`. The polynomial `columnDetProd` is the product over the columns with `h < card n'` of
the determinants `det (s_(τ h k r))`, with `k < h` and `r` among the rows of the column, and
`minorProd` is the product of the corresponding minors of `z_τ y_τ`. The norm of the jet along the
former is that of the jet of `F` along the latter up to factors: each box gives `ϖ` and its row
factor, and each column gives `det (g τ h)`. -/
lemma norm_jet_columnDetProd_subst {κ : Φ → ℕ → ℕ} (i' : WeylIndex n' κ) (w : Φ → ℕ → n' → ℕ)
    (g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) (valRingCp p)) (y : Φ → n → ℕ → valRingCp p)
    (ϖ : ℂ_[p]) (F : MvPowerSeries (Φ × n' × n) ℂ_[p]) :
    ‖jet ℂ_[p] (columnDetProd ℂ_[p] i') (F.subst fun x : Φ × n' × n ↦ ϖ • seriesToCp
        (linearSeries (directionSubst (fun (τ : Φ) (h : ℕ) (b : n') ↦ p ^ w τ h b)
          (directionRowCombination g y) x)))‖ =
      ‖ϖ‖ ^ boxes κ (card n') * (p : ℝ)⁻¹ ^ fillingCharge w i' *
        (∏ τ : Φ, ∏ h : Fin (card n'), ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h) *
        ‖jet ℂ_[p] (minorProd i' fun (τ : Φ) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ := by
  let g' (τ : Φ) (h : ℕ) : Matrix (Fin h) (Fin h) ℂ_[p] := (valRingCp p).subtype.mapMatrix (g τ h)
  have h_subst (x : Φ × n' × n) : ϖ • seriesToCp
      (linearSeries (directionSubst (fun τ h b ↦ p ^ w τ h b) (directionRowCombination g y) x)) =
      linearSeries (directionSubst (N := card n') (fun τ h b ↦ ϖ * p ^ w τ h b)
        (directionRowCombination g' fun τ a k ↦ (y τ a k : ℂ_[p])) x) := by
    simp only [linearSeries, map_sum, seriesToCp_smul, MvPowerSeries.map_X, smul_sum, smul_smul]
    refine sum_congr rfl fun o _ ↦ congrArg (· • _) ?_
    simp only [directionSubst, of_apply]
    split_ifs <;> simp [g', directionRowCombination, dotProduct, mul_assoc]
  simp only [h_subst, jet_columnDetProd_subst, g', ← RingHom.map_det, Subring.subtype_apply, boxes,
    sum_range, fillingCharge, norm_prod, norm_mul, norm_pow, norm_p_eq_inv, prod_mul_distrib,
    prod_const, card_univ, Fintype.card_fin, ← pow_mul, prod_pow_eq_pow_sum]
  ring

end Couplings

end ThetaFunction
namespace CyclotomicTower.Parameters
open ThetaFunction
variable (P : Parameters) (s : ℕ) {p : ℕ} [Fact p.Prime] [PadicPlace p] {n n' : Type} [Fintype n]
  [Fintype n'] {κ : P.Φ s → ℕ → ℕ} {ϖ : ℂ_[p]} {l : ℕ → ℕ → valRingCp p}
  {F : MvPowerSeries (P.Φ s × n' × n) ℂ_[p]}

/-- For `P_y = minorProd i' y` and `κ° = eraseHeightOne κ marked`, the sum
`v(jet P_y F) + fillingCharge w i'` is at least the predicted divisibility of `κ°` plus
`gammaPrime P.d p * (B - boxes κ° N) - directionJetFactorialLoss p f N B`. Here `f` is the
number of infinite places, `N` is the number of rows, and `B = boxes κ N` counts the boxes
of `κ` at heights below `N`.

The prime `p` is nonsplit, and `v(ϖ) = varpiValuation P.d p = v(π_p) / (q_p - 1)` for the
norm `q_p` of a prime above `p`. In the normal form for `partnerExponents P.d p`, namely odd
exponents at inert primes and all exponents at `p = d`, `F(ϖ z)` is an integral series
times the exponential of `ϖ ^ (p + 1) / p` times the sum of `Γ_e ^ p ^ j` with integral
coefficients `l e j`.

The filling `i'` selects rows in each column of `κ`. The product `P_y` uses the minors of
`z_τ y_τ` in those rows and the first `h` columns, for each column of height `h`. The
charges satisfy `IsChargeExponent`: for every exempt pair of heights at a source
place `τ` and its partner `τ'`, at least one of `w τ 1 b` and `w τ' h b` is positive at
each row `b`. -/
theorem norm_jet_minorProd_le_of_charges_factorialLoss [DecidableEq n'] (hp : chiK P.d p ≠ 1)
    (hϖ : ‖ϖ‖ = p ^ (-varpiValuation P.d p))
    (hF : HasNormalForm (partnerExponents P.d p) (P.partner s p) ϖ l F)
    (marked : Finset (P.Φ s)) (w : P.Φ s → ℕ → n' → ℕ)
    (hw : ∀ e ∈ partnerExponents P.d p, IsChargeExponent (P.partner s p e) marked w)
    (i' : WeylIndex n' κ) (y : P.Φ s → n → ℕ → valRingCp p) :
    let N : ℕ := card n'
    let B : ℕ := boxes κ N
    ‖jet ℂ_[p] (minorProd i' fun (τ : P.Φ s) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ ≤
      p ^ (fillingCharge w i' -
        (predictedDivisibility P.d p (P.partner s p) (eraseHeightOne κ marked) N +
          gammaPrime P.d p * (B - boxes (eraseHeightOne κ marked) N) -
          directionJetFactorialLoss p (card (P.Φ s)) N B) : ℝ) := by
  classical
  intro N B
  have h_raw :
      ‖jet ℂ_[p] (minorProd i' fun (τ : P.Φ s) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ ≤
        p ^ (fillingCharge w i' - (gammaPrime P.d p * B -
          piPrimeValuation P.d p * ∑ e ≤ p.log B with e ∈ partnerExponents P.d p,
            ∑ τ : P.Φ s, columnBoxOverlapBound p κ N marked τ (P.partner s p e τ) e -
          directionJetFactorialLoss p (card (P.Φ s)) N B) : ℝ) := by
    set m : ℕ := fillingCharge w i'
    have hp_pos : (0 : ℝ) < p := mod_cast Nat.Prime.pos Fact.out
    let π : valRingCp p := piPrimeInt P.d
    have hπ_dvd : π ∣ p := piPrimeInt_dvd_natCast P.d
    have hπ : ‖(π : ℂ_[p])‖ = p ^ (-piPrimeValuation P.d p) := norm_piPrimeInt P.d
    -- Step 1: new directions, and the chain rule.
    let S : Finset ℕ := {e ≤ p.log B | e ∈ partnerExponents P.d p}
    let D : ℝ := ∑ e ∈ S, ∑ τ : P.Φ s, columnBoxOverlapBound p κ N marked τ (P.partner s p e τ) e
    obtain ⟨g, h_pair, h_det⟩ :=
      exists_congruenceDirectionInputs hπ_dvd (P.partner s p) S N κ marked y
    let z := directionSubst (N := N) (fun τ h b ↦ (p : valRingCp p) ^ w τ h b) (directionRowCombination g y)
    let G : MvPowerSeries (DirectionVar (P.Φ s) n' N) ℂ_[p] :=
      F.subst fun x ↦ ϖ • seriesToCp (linearSeries (z x))
    let c : ℝ := ‖ϖ‖ ^ B * (p : ℝ)⁻¹ ^ m * ∏ τ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h
    have h_chain : ‖jet ℂ_[p] (columnDetProd ℂ_[p] i') G‖ =
        c * ‖jet ℂ_[p] (minorProd i' fun τ a k ↦ (y τ a k : ℂ_[p])) F‖ :=
      norm_jet_columnDetProd_subst i' w g y ϖ F
    -- Step 2: `G` is integral in degree `B`, as `π` divides the couplings of `z` for `e ∈ S`.
    have hG (d : DirectionVar (P.Φ s) n' N →₀ ℕ) (hd : d.degree = B) : ‖G.coeff d‖ ≤ 1 :=
      hF.norm_coeff_subst_le_one (P.norm_pow_succ_div_mul_piPrimeInt hp hϖ).le
        (by simp [linearSeries]) (fun e he he_le ↦ dvd_subst_coupling_directionSubst_of_charges
          hπ_dvd (hw e he) (h_pair e (by simpa [S] using And.intro he_le he))) hd.le
    -- Step 3: Legendre's bound for `G`, divided by the factor `c` of the chain rule.
    have h_legendre : ‖jet ℂ_[p] (columnDetProd ℂ_[p] i') G‖ ≤
        p ^ (directionJetFactorialLoss p (card (P.Φ s)) N B - B / (p - 1) : ℝ) := by
      rw [← map_columnDetProd (valRingCp p).subtype]
      simpa only [directionJetFactorialLoss, card_directionVar] using
        norm_jet_le_of_isHomogeneous hG (isHomogeneous_columnDetProd i')
    have h_factor : p ^ (-varpiValuation P.d p * B - m + -piPrimeValuation P.d p * D : ℝ) ≤ c := by
      rw [Real.rpow_add hp_pos, Real.rpow_sub hp_pos, Real.rpow_mul_natCast hp_pos.le, ← hϖ,
        Real.rpow_natCast, div_eq_mul_inv, ← inv_pow, Real.rpow_mul hp_pos.le, ← hπ]
      exact mul_le_mul_of_nonneg_left h_det (by positivity)
    refine le_of_mul_le_mul_left ?_ (h_factor.trans_lt' (by positivity))
    calc
      _ ≤ (p : ℝ) ^ (directionJetFactorialLoss p (card (P.Φ s)) N B - B / (p - 1) : ℝ) :=
        h_chain.symm.trans_le h_legendre
      _ = p ^ (-varpiValuation P.d p * B - m + -piPrimeValuation P.d p * D : ℝ) *
          p ^ (m - (gammaPrime P.d p * B - piPrimeValuation P.d p * D -
            directionJetFactorialLoss p (card (P.Φ s)) N B) : ℝ) := by
        rw [← Real.rpow_add hp_pos, gammaPrime]
        ring_nf
      _ ≤ _ := by gcongr
  refine h_raw.trans (Real.rpow_le_rpow_of_exponent_le (mod_cast Nat.Prime.one_le Fact.out) ?_)
  linarith [mul_sum_columnBoxOverlapBound_le P.d p (P.partner s p) κ N marked (p.log B)]

/-- The bound for a product of minors with the numerical upper bound on the factorial loss. -/
theorem norm_jet_minorProd_le_of_charges [DecidableEq n'] (hp : chiK P.d p ≠ 1)
    (hϖ : ‖ϖ‖ = p ^ (-varpiValuation P.d p))
    (hF : HasNormalForm (partnerExponents P.d p) (P.partner s p) ϖ l F)
    (marked : Finset (P.Φ s)) (w : P.Φ s → ℕ → n' → ℕ)
    (hw : ∀ e ∈ partnerExponents P.d p, IsChargeExponent (P.partner s p e) marked w)
    (i' : WeylIndex n' κ) (y : P.Φ s → n → ℕ → valRingCp p) :
    let N : ℕ := card n'
    let B : ℕ := boxes κ N
    ‖jet ℂ_[p] (minorProd i' fun (τ : P.Φ s) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ ≤
      p ^ (fillingCharge w i' -
        (predictedDivisibility P.d p (P.partner s p) (eraseHeightOne κ marked) N +
          gammaPrime P.d p * (B - boxes (eraseHeightOne κ marked) N) -
          card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max B 1 : ℕ))) : ℝ) := by
  intro N B
  refine (P.norm_jet_minorProd_le_of_charges_factorialLoss s hp hϖ hF marked w hw i' y).trans
    (Real.rpow_le_rpow_of_exponent_le (mod_cast Nat.Prime.one_le Fact.out) ?_)
  linarith [directionJetFactorialLoss_le p (card (P.Φ s)) N B]

end CyclotomicTower.Parameters
namespace ThetaFunction

end ThetaFunction
