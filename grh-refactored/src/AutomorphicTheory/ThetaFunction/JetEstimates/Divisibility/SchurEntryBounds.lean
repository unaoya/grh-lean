module

public import Foundations.LinearAlgebra.NumberTheory.General.PadicComplexInt
public import Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosedLocalInstances
public import Representations.SchurModule.YoungDiagram.General.ProductsOfMinors
public import AutomorphicTheory.ThetaFunction.ThetaProducts.NormalForm
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurMatrix
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurTableauBasis

/-! # Bounds on Schur jet entries from bounds on products of minors -/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


open Finset MvPolynomial Matrix Fintype

namespace ThetaFunction

section SchurEntries
variable {p : ℕ} [Fact p.Prime] {Φ n n' R : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [CommRing R] {κ : Φ → ℕ → ℕ}

omit [DecidableEq n] [DecidableEq n'] in
/-- Each Schur entry is the jet along the corresponding polynomial entry of the Schur matrix. -/
lemma schurJet_apply_jet (F : MvPowerSeries (Φ × n' × n) R)
    (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    schurJet κ F i' i =
      jet R (schur κ (fun τ : Φ ↦ of fun (r : n') (a : n) ↦ X (τ, r, a)) i' i) F := rfl

omit [DecidableEq n'] [DecidableEq n] in
/-- If `κ` fits the source and target ranks, mapping the coefficients commutes with the Schur
jet at each entry: `φ (schurJet κ F i' i) = schurJet κ (F.map φ) i' i`. -/
lemma map_schurJet_apply_of_fitsRanks {S : Type} [CommRing S]
    (hκ : FitsRanks (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ)
    (φ : R →+* S) (F : MvPowerSeries (Φ × n' × n) R)
    (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    φ (schurJet κ F i' i) = schurJet κ (F.map φ) i' i := by
  simp [schurJet_apply_jet, map_jet, map_schur hκ]

/-- Suppose the polynomials `b t` are linearly independent after reduction to the residue
field. If every integral evaluation of `∑ t, α t * b t` has norm at most `B` after multiplying
by `c ≥ 0`, then `c * ‖α t₁‖ ≤ B` for each index `t₁`. -/
lemma mul_norm_le_of_norm_sum_mul_eval_le {ι σ : Type} [Fintype ι]
    {b : ι → MvPolynomial σ (PadicComplexInt p)}
    (hb : LinearIndependent (IsLocalRing.ResidueField (PadicComplexInt p))
      fun t : ι ↦ (b t).map (IsLocalRing.residue (PadicComplexInt p)))
    (α : ι → ℂ_[p]) (t₁ : ι) {c B : ℝ} (hc : 0 ≤ c)
    (h_bound : ∀ y : σ → PadicComplexInt p,
      c * ‖∑ t : ι, α t * (eval y (b t) : PadicComplexInt p)‖ ≤ B) :
    c * ‖α t₁‖ ≤ B := by
  have : Nonempty ι := ⟨t₁⟩
  obtain ⟨t₀, h_max⟩ := Finite.exists_max fun t ↦ ‖α t‖
  by_cases h_zero : α t₀ = 0
  · have h_zero' : ‖α t₁‖ = 0 :=
      le_antisymm ((h_max t₁).trans (by simp [h_zero])) (norm_nonneg _)
    rw [h_zero', mul_zero]
    exact (mul_nonneg hc (norm_nonneg _)).trans (h_bound 0)
  let β (t : ι) : PadicComplexInt p :=
    ⟨α t / α t₀,
      PadicComplexInt.mem_iff_norm_le_one.mpr ((norm_div _ _).trans_le (div_le_one_of_le₀ (h_max t) (norm_nonneg _)))⟩
  have hβ : β t₀ = 1 := Subtype.ext (div_self h_zero)
  let Q : MvPolynomial σ (PadicComplexInt p) := ∑ t, β t • b t
  let red := IsLocalRing.residue (PadicComplexInt p)
  have h_ne : Q.map red ≠ 0 := fun h_map ↦ by
    simpa [hβ] using Fintype.linearIndependent_iff.1 hb (fun t ↦ red (β t))
      (by simpa only [Q, map_sum, smul_eq_C_mul, map_mul, map_C] using h_map) t₀
  have : IsAlgClosed (IsLocalRing.ResidueField (PadicComplexInt p)) :=
    ((Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ_[p]).of_surjective
      IsLocalRing.residue_surjective).isAlgClosed
  obtain ⟨x, h_eval⟩ : ∃ x, eval x (Q.map red) ≠ 0 := by
    by_contra! h
    exact h_ne (MvPolynomial.funext fun x ↦ by simpa using h x)
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective.comp_left x
  rw [← map_eval] at h_eval
  have h_unit : IsUnit (eval y Q) := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 h_eval
  have h_eq : ∑ t, α t * (eval y (b t) : PadicComplexInt p) =
      α t₀ * (eval y Q : PadicComplexInt p) := by
    simp [Q, β, mul_sum, smul_eval, ← mul_assoc, mul_div_cancel₀ _ h_zero]
  have h_le := h_bound y
  rw [h_eq, norm_mul, isUnit_integer_iff_norm_eq_one.1 h_unit, mul_one] at h_le
  exact (mul_le_mul_of_nonneg_left (h_max t₁) hc).trans h_le

omit [DecidableEq n'] [DecidableEq n] in
/-- If `κ` fits both ranks and `c ≥ 0`, a bound `c * ‖jet (minorProd i' y) F‖ ≤ B` for
every integral family `y` gives `c * ‖schurJet κ F i' i‖ ≤ B` for each column index `i`. -/
lemma mul_norm_schurJet_le_of_minorProd_bound
    (hκ : FitsRanks (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ)
    (F : MvPowerSeries (Φ × n' × n) ℂ_[p]) (i' : WeylIndex n' κ) (i : WeylIndex n κ)
    {c B : ℝ} (hc : 0 ≤ c)
    (h_bound : ∀ y : Φ → n → ℕ → PadicComplexInt p,
      c * ‖jet ℂ_[p]
        (minorProd i' fun (τ : Φ) (a : n) (k : ℕ) ↦ (y τ a k : ℂ_[p])) F‖ ≤ B) :
    c * ‖schurJet κ F i' i‖ ≤ B := by
  let b (t : WeylIndex n κ) : MatrixPoly (Σ _ : Φ, n) (PadicComplexInt p) :=
    nablaBasis (PadicComplexInt p) (fun _ ↦ n) κ t *
      detPow (PadicComplexInt p) (fun _ ↦ n) (schurDetExp (fun _ ↦ n) (fun _ ↦ n') κ)
  have hb : LinearIndependent (IsLocalRing.ResidueField (PadicComplexInt p))
      fun t ↦ (b t).map (IsLocalRing.residue (PadicComplexInt p)) := by
    simpa only [b, map_mul, map_nablaBasis, map_detPow] using
      GL.linearIndependent_nablaBasis_mul_detPow (schurDetExp (fun _ ↦ n) (fun _ ↦ n') κ)
  refine mul_norm_le_of_norm_sum_mul_eval_le hb (schurJet κ F i') i hc fun y ↦ ?_
  have h_eq : ∑ t, schurJet κ F i' t * (eval y (b t) : PadicComplexInt p) =
      jet ℂ_[p] (minorProd i' fun τ a k ↦ (y (⟨τ, a⟩, k) : ℂ_[p])) F := by
    have h_eval (t : WeylIndex n κ) : ((eval y (b t) : PadicComplexInt p) : ℂ_[p]) =
        eval (fun x ↦ (y x : ℂ_[p])) ((b t).map (PadicComplexInt p).subtype) :=
      map_eval (PadicComplexInt p).subtype y (b t)
    rw [minorProd_eq_sum hκ i' fun x ↦ (y x : ℂ_[p]), map_sum, LinearMap.sum_apply]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [LinearMap.map_smul₂, smul_eq_mul, mul_comm, schurJet_apply_jet, h_eval, map_mul, map_nablaBasis,
      map_detPow]
  rw [h_eq]
  exact h_bound fun τ a k ↦ y (⟨τ, a⟩, k)

end SchurEntries

end ThetaFunction
