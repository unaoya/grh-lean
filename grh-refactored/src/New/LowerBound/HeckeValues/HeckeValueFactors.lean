module

public import Foundations.LinearAlgebra.General.Groups.FiniteProductCancellation
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.HeckeReciprocals
public import New.LowerBound.CarrierForms.ClassSumExchanges
public import New.NumberTheory.Twists.LValues.LValueRatios
public import New.NumberTheory.Twists.CriticalPairRamification
public import NumberTheory.ProductFormula.PrimePadicIso

/-!
# Factorization of the twisted Hecke value product

The lift character gives an upper interval of main pairs. The other factors come from the
remaining lower interval for the lift and the two signed characters. Their lengths and the
sum of squares of the three endpoints determine the factorization.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

open ProductFormula

noncomputable section

namespace ClassField.CriticalPair

open Finset

variable {E : Type} [Field E] [CMType E] {allowed : Set (FinPlace E)}
  {pointUpper levelModulus : ℕ} {weightUpper : ℝ}

/-- The product of the twisted L-value products for a family of pairs splits into the untwisted
product, squared ratios at the points of each pair and the product of the local norm powers. -/
lemma prod_lValueProd_eq_mul_prod_ratio_sq {I : Type*} [Fintype I]
    (pairs : I → CriticalPair E allowed pointUpper weightUpper)
    (sign : I → ℤˣ) (ϑ : TameChar E levelModulus)
    (hAllowed : allowed.Finite) (hDisjoint : Disjoint allowed (ϑ.Q : Set (FinPlace E))) :
    (∏ i : I, (lValueProd (allowed ∪ ϑ.Q)
      ((pairs i).character * ϑ.toAutChar ^ (sign i : ℤ))⁻¹ (pairs i).z : ℂ)) =
      ϑ.normQ ^ twistModulusNormExponent pairs *
      (∏ i : I, ∏ z ∈ Icc 1 (pairs i).z, ((pairs i).lowerPoint z).ratio ϑ (sign i)) ^ 2 *
      ∏ i : I, (lValueProd allowed (pairs i).character⁻¹ (pairs i).z : ℂ) := by
  simp only [lValueProd_eq_mul_prod_ratio_sq _ _ ϑ hAllowed hDisjoint, twistModulusNormExponent,
    prod_mul_distrib, prod_pow_eq_pow_sum, ← prod_pow]
  ring

/-- The signed ratios over the three exchange intervals split into the upper interval of the
unsigned pair and the remaining ratios. -/
lemma prod_lowerPoint_ratio_eq_mul_of_exchangePoints
    (m k : ℕ) (pairs : Option ℤˣ → CriticalPair E allowed pointUpper weightUpper)
    (h_points : ∀ i, (pairs i).z = i.elim (mainPairPoint m k) (signPoint m))
    (ϑ : TameChar E levelModulus) :
    (∏ i : Option ℤˣ, ∏ z ∈ Icc 1 (pairs i).z, ((pairs i).lowerPoint z).ratio ϑ (i.getD 1)) =
      (∏ a ∈ heckeMainIndices m k, ((pairs none).lowerPoint a).ratio ϑ) *
        ∏ b ∈ lowerExchangeRatioIndices m, ((pairs b.1).lowerPoint b.2).ratio ϑ (b.1.getD 1) := by
  have h_interval (i : Option ℤˣ) :
      Icc 1 (pairs i).z = Ioc 0 (i.elim (mainPairPoint m k) (signPoint m)) := by
    exact congrArg (Icc 1) (h_points i)
  simp only [heckeMainIndices, lowerExchangeRatioIndices, Finset.prod_sigma, h_interval,
    mainPairPoint, Fintype.prod_option, Option.elim, Option.getD,
    ← prod_Ioc_consecutive _ zero_le le_self_add]
  ring

/-- The normalized reciprocal cancels the twisted ratios of the three exchange
pairs. The remaining value is the squared product of untwisted main reciprocals
times the product of the untwisted Hecke values. -/
lemma normalizedHeckeValueReciprocal_mul_exchangeProd
    (m k : ℕ) (pairs : Option ℤˣ → CriticalPair E allowed pointUpper weightUpper)
    (h_points : ∀ i, (pairs i).z = i.elim (mainPairPoint m k) (signPoint m))
    (ϑ : Twist E levelModulus) (hAllowed : allowed.Finite)
    (hDisjoint : Disjoint allowed (ϑ.Q : Set (FinPlace E)))
    (G : ↥(heckeMainIndices m k) → Twist E levelModulus → ℂ)
    (hG : ∀ a, G a ϑ * ((pairs none).lowerPoint a).ratio ϑ.toTameChar = G a 1) :
    ClassField.normalizedHeckeValueReciprocal (heckeMainIndices m k).attach
        (lowerExchangeRatioIndices m) (fun a ↦ (pairs none).lowerPoint a)
        (fun b ↦ (pairs b.1).lowerPoint b.2) (fun b ↦ b.1.getD 1)
        ϑ (ClassField.twistModulusNormExponent pairs) (fun a _ ↦ G a) *
      (∏ i : Option ℤˣ, (lValueProd (allowed ∪ ϑ.Q)
        ((pairs i).character * ϑ.toAutChar ^ (i.getD 1 : ℤ))⁻¹ (pairs i).z : ℂ)) =
      (∏ a ∈ (heckeMainIndices m k).attach, G a 1) ^ 2 *
        ∏ i : Option ℤˣ, (lValueProd allowed (pairs i).character⁻¹ (pairs i).z : ℂ) := by
  let s := heckeMainIndices m k
  let r := lowerExchangeRatioIndices m
  let R (b : Σ _ : Option ℤˣ, ℕ) := ((pairs b.1).lowerPoint b.2).ratio ϑ.toTameChar (b.1.getD 1)
  have hQ : (ϑ.normQ : ℂ) ≠ 0 := by simp [Finset.prod_eq_zero_iff]
  have h_cancel := Finset.inv_mul_prod_inv_sq_cancel s.attach r
    (fun a ↦ G a ϑ) (fun a ↦ ((pairs none).lowerPoint a.1).ratio ϑ.toTameChar)
    (fun a ↦ G a 1) R (pow_ne_zero (ClassField.twistModulusNormExponent pairs) hQ)
    (fun b _ ↦ ClassField.CriticalPair.ratio_ne_zero ((pairs b.1).lowerPoint b.2)
      ϑ.toTameChar hAllowed (b.1.getD 1))
    (fun a _ ↦ hG a)
  have h_twisted := ClassField.CriticalPair.prod_lValueProd_eq_mul_prod_ratio_sq
    pairs (fun i ↦ i.getD 1) ϑ.toTameChar hAllowed hDisjoint
  rw [ClassField.CriticalPair.prod_lowerPoint_ratio_eq_mul_of_exchangePoints
    m k pairs h_points ϑ.toTameChar] at h_twisted
  rw [ClassField.normalizedHeckeValueReciprocal, h_twisted,
    ← s.prod_attach (fun a : ℕ ↦ ((pairs none).lowerPoint a).ratio ϑ.toTameChar),
    ← mul_assoc, h_cancel]

/-- The two index intervals contribute their cardinalities to the logarithmic
bound. The modulus contributes no cost at a prime coprime to it. -/
lemma norm_padic_normalizedHeckeValueReciprocal_le
    (m k : ℕ) (hm : Even m) (hk : Even k)
    (pairs : Option ℤˣ → CriticalPair E allowed pointUpper weightUpper)
    (ι : PrimePadicIso) (ϑ : Twist E levelModulus) (hϑ : (ι.prime : ℕ).Coprime ϑ.normQ)
    {G : ↥(heckeMainIndices m k) → ℂ} {a ρ : ℝ}
    (hG : ∀ i, ‖ι.iso (G i)‖ ≤ Real.exp a)
    (h_ram : ∀ b ∈ lowerExchangeRatioIndices m,
      ‖ι.iso (((pairs b.1).lowerPoint b.2).ratio ϑ.toTameChar (b.1.getD 1))⁻¹‖ ≤ Real.exp ρ) :
    ‖ι.iso (ClassField.normalizedHeckeValueReciprocal (heckeMainIndices m k).attach
      (lowerExchangeRatioIndices m) (fun i ↦ (pairs none).lowerPoint i)
      (fun b ↦ (pairs b.1).lowerPoint b.2) (fun b ↦ b.1.getD 1) ϑ
      (ClassField.twistModulusNormExponent pairs) (fun i _ _ ↦ G i))‖ ≤
      Real.exp (k * a + 10 * m * ρ) := by
  let Q := (ϑ.normQ : ℂ) ^ ClassField.twistModulusNormExponent pairs
  have h_unit : ‖ι.iso Q⁻¹‖ = 1 := by
    simp only [Q, map_inv₀, map_pow, map_natCast, norm_inv, norm_pow,
      hϑ.norm_natCast_eq_one, one_pow, inv_one]
  have h_bound := Finset.norm_map_inv_mul_prod_inv_sq_le ι.iso
    (heckeMainIndices m k).attach (lowerExchangeRatioIndices m) Q G
    (fun b ↦ ((pairs b.1).lowerPoint b.2).ratio ϑ.toTameChar (b.1.getD 1))
    (a := fun _ ↦ a) (b := fun _ ↦ ρ) h_unit.le (fun i _ ↦ hG i) h_ram
  have h_main_card : (2 : ℝ) * #(heckeMainIndices m k) = k :=
    by exact_mod_cast two_mul_card_heckeMainIndices m k hk
  have h_cost :
      2 * ((#(heckeMainIndices m k) : ℝ) * a + (#(lowerExchangeRatioIndices m) : ℝ) * ρ) =
        k * a + 10 * m * ρ := by
    rw [card_lowerExchangeRatioIndices m hm]
    push_cast
    linear_combination a * h_main_card
  simpa only [Q, ClassField.normalizedHeckeValueReciprocal, Finset.sum_const,
    nsmul_eq_mul, card_attach, h_cost] using h_bound

/-- Lowering the point keeps the tame character and the weight shift.
The rank is twice the new point as soon as it contains the fixed blocks. -/
lemma lowerPoint_isMainPair_of_weightShift
    (p : CriticalPair E allowed pointUpper weightUpper)
    {j m r z shift : ℕ} {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {W : NumberField.InfinitePlace E → ℕ}
    (hj : j ∈ Set.Icc 1 m) (hz : z ∈ Set.Ioc m r) (h_rank : 10 ≤ z)
    (h_point : z ≤ p.z) (h_tame : p.tamePart = ω ^ (j : ℤ))
    (h_shift : r + shift ≤ pointUpper) (h_weight : ∀ τ, p.negWeight τ = W τ - shift) :
    (p.lowerPoint z).IsMainPair j m r ω W := by
  have h_z : (p.lowerPoint z).z = z := p.lowerPoint_z_of_mem ⟨by omega, h_point⟩
  refine ⟨⟨?_, by rw [h_z]; omega⟩, h_z.symm ▸ hz, hj, h_tame, ?_, ?_⟩
  · have h_card : Fintype.card (RankOneIndex (p.lowerPoint z).z) =
        20 + (2 * (p.lowerPoint z).z - 20) := by simp
    omega
  · intro τ
    exact (h_weight τ).trans_le (Nat.sub_le _ _)
  · intro τ
    have h := h_weight τ
    exact (by omega : W τ + r ≤ p.negWeight τ + pointUpper)

/-- The ratio at a trivial tame character equals one because the denominator is nonzero. -/
private lemma ratio_one (hAllowed : allowed.Finite)
    (p : CriticalPair E allowed pointUpper weightUpper) (u : ℤˣ) :
    p.ratio (TameChar.one (levelModulus := levelModulus)) u = 1 := by
  have h_ne : p.character⁻¹.L allowed p.z ≠ 0 :=
    p.hasWeight.inv.L_ne_zero hAllowed (neg_ne_zero.2 p.neg_negWeight_ne_zero) p.one_le_cast_z
  simp [ratio, AutChar.lValueNormRatio, h_ne]

/-- Lowering the critical point preserves its residue characters. If those characters
are a nonzero power below the chosen order bound, their nontrivial places are exactly
the allowed places. -/
lemma isRamified_lowerPoint_of_tamePart_eq_zpow
    (p : CriticalPair E allowed pointUpper weightUpper)
    (χ : ∀ w : FinPlace E, MulChar (ResField w) ℂ)
    {threshold bound order : ℕ} (n : ℤ) (z : ℕ)
    (h_order : ∀ {w}, w ∈ allowed → orderOf (χ w) = order)
    (h_trivial : ∀ w, w ∉ allowed → χ w = 1) (h_dvd : bound ∣ order)
    (h_bound : threshold < bound) (hn_ne : n ≠ 0) (hn_le : n.natAbs ≤ threshold)
    (h_tame : p.tamePart = χ ^ n) : (p.lowerPoint z).IsRamified := by
  intro w
  have h_nontrivial :=
    NumberFields.residueChar_zpow_ne_one_iff χ allowed h_order h_trivial h_dvd
      h_bound n hn_ne hn_le w
  rw [← h_tame] at h_nontrivial
  exact h_nontrivial

end ClassField.CriticalPair

namespace New.Data

open Fintype Finset Rows CriticalPair Exchange AutChar

variable {P : Parameters} {D : Data P}

/-- Square the product of the main-pair reciprocals `G a ϑ` and the reciprocals of
the signed ramified ratios. Multiply by the inverse power of the twist-modulus norm. -/
abbrev normalizedHeckeValueReciprocal (j : D.LiftIndex)
    (G : ↥(heckeMainIndices D.m D.k) → (ClassField.Twist D.E (D.M * D.N)) → ℂ) (ϑ : (ClassField.Twist D.E (D.M * D.N))) : ℂ :=
  ClassField.normalizedHeckeValueReciprocal (heckeMainIndices D.m D.k).attach
    (lowerExchangeRatioIndices D.m)
    (fun a ↦ (exchangePair j none).lowerPoint a)
    (fun b ↦ (exchangePair j b.1).lowerPoint b.2) (fun b ↦ b.1.getD 1)
    ϑ (ClassField.twistModulusNormExponent (exchangePair j)) (fun a _ ↦ G a)

/-! ## Standard data -/

/-- Let `1 ≤ j ≤ m`, and let `exchangePair j none = (ν_j, z_*)` be the pair made from the character
of the `j`-th lift, of tame part `D.chiMLocal ^ j`, at the point
`z_* = mainPairPoint = 7 (m / 2) + k / 2`, where `m = D.m` and `k = D.r + 1 - m`. For
`7 (m / 2) < z ≤ z_*` the pair `lowerPoint z = (ν_j, z)` is a main pair for `j`. -/
lemma isMainPair_lowerPoint_exchangePair_none (j : D.LiftIndex) {z : ℕ}
    (hz : z ∈ Ioc (7 * (D.m / 2)) (mainPairPoint D.m D.k)) :
      ((exchangePair j none).lowerPoint z).IsMainPair j := by
  refine ClassField.CriticalPair.lowerPoint_isMainPair_of_weightShift (exchangePair j none)
    (shift := j + (D.t - 11 * D.m - 1) / 2) j.2 ?_ ?_ (Finset.mem_Ioc.1 hz).2 rfl ?_ (fun _ ↦ rfl)
  · grind [mainPairPoint, ten_thousand_le_m]
  · grind [ten_thousand_le_m]
  · have hj := j.2.2
    have h_rank := D.r_add_one
    have h_k := D.k_pos
    unfold Data.t
    omega

end New.Data

end
