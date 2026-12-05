module

public import New.AutomorphicForm.SourceForms.LevelPrimeColength
public import NumberTheory.ProductFormula.CoordinateMinors
import AutomorphicTheory.AutomorphicForm.General.AdaptedGaugeCoordinates
import NumberTheory.ProductFormula.CoordinateColength
public import New.AutomorphicForm.SourceForms.RamificationProjection

/-! # Source coordinates for the level-prime Up operator -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ProductFormula

noncomputable section

namespace AutomorphicForm

open NumberField Finset Matrix GeneralLinearGroup

/-- At adapted representatives, a last-coordinate diagonal with entry `p` is normalized by
multiplying each Weyl coordinate by `p` to minus its total last-coordinate tableau weight. -/
theorem exists_coordinateLattice_eq_integralFormAt_of_last_diagonal
    {E I : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {K : Subgroup (Gf E (I ⊕ Unit))}
    (ι : PrimePadicIso) (d δ : Gf E (I ⊕ Unit)) (r : StdClasses K → Gf E (I ⊕ Unit))
    (h_reps : ∀ g : Gf E (I ⊕ Unit),
      ∃ (c : StdClasses K) (γ : U (stdSpace E (I ⊕ Unit)).J) (k : K), g = stdEmbFin γ * r c * k)
    (h_level : ∀ k : K, d⁻¹ * (k : Gf E (I ⊕ Unit)) * d ∈ integralAbove (I ⊕ Unit) ι.prime)
    (h_adapted : ∀ c, δ⁻¹ * (r c * d) ∈ integralAbove (I ⊕ Unit) ι.prime)
    (h_e : e = 0)
    (h_diag : letI : Fact (ι.prime : ℕ).Prime := ⟨ι.prime.prop⟩
      letI := ι.place
      ∀ τ : InfinitePlace E,
        GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) δ.val =
          diagGL fun i : I ⊕ Unit ↦ if i.isLeft then 1 else Units.mk0
            ((ι.prime : ℕ) : ℂ_[ι.prime]) NeZero.out) :
    let S := levelSpace (algFormRep κ e) K 1
    letI := ι.place
    ∃ c : S →ₗ[ℂ] (StdClasses K × WeylIndex (I ⊕ Unit) κ) → ℂ,
      coordinateLattice ι c = (IntegralFormAt S d).comap (S.subtype.restrictScalars ι.integers) := by
  classical
  subst e
  let p : ℕ := ι.prime
  let : Fact p.Prime := ⟨ι.prime.prop⟩
  let : PadicPlace p := ι.place
  let w (j : WeylIndex (I ⊕ Unit) κ) : ℕ := ∑ τ : InfinitePlace E, tableauWeight j τ (.inr ())
  let a (j : WeylIndex (I ⊕ Unit) κ) : ℂ := (p : ℂ) ^ (-(w j : ℤ))
  have h_norm (v : WeylIndex (I ⊕ Unit) κ → ℂ) :
      weylGauge κ 0 δ v = ‖fun j ↦ ιₚ (a j * v j)‖ := by
    let y (j : WeylIndex (I ⊕ Unit) κ) : ℂ := a j * v j
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast ι.prime.prop.ne_zero
    have h_cancel (j : WeylIndex (I ⊕ Unit) κ) : (p : ℂ) ^ w j * y j = v j := by
      simp [y, a, _root_.zpow_neg, hpC]
    have h_value : ιₚ ∘ v =
        schur κ (fun _ ↦ diagonal (1 ⊕ᵥ p)) *ᵥ fun j ↦ ιₚ (y j) := by
      ext j
      calc (ιₚ ∘ v) j = ιₚ ((p : ℂ) ^ w j * y j) := congrArg ιₚ (h_cancel j).symm
        _ = _ := by simp [w, schur_diagonal, prod_pow_eq_pow_sum, mulVec_diagonal]
    refine weylGauge_eq_norm_of_weylRep_mulVec (p := p) (κ := κ) (e := 0)
      δ v (fun j ↦ ιₚ (y j)) ?_
    have h_diagonal : ((1 : I → ℂ_[p]) ⊕ᵥ (p : Unit → ℂ_[p])) =
        (fun i : I ⊕ Unit ↦ (↑(if i.isLeft then (1 : ℂ_[p]ˣ) else Units.mk0 ↑p NeZero.out) : ℂ_[p])) := by
      funext i
      cases i <;> rfl
    rw [h_value, h_diagonal]
    simp [weylRep, h_diag, p, -coe_units_inv]
  have h_coordinate (c : StdClasses K) (v : WeylIndex (I ⊕ Unit) κ → ℂ) :
      weylGauge κ 0 (r c * d) v = ‖fun j ↦ ιₚ (a j * v j)‖ := by
    calc
      _ = weylGauge κ 0 δ v := by
        rw [← weylGauge_mul_of_mem_integralAbove δ (h_adapted c), mul_inv_cancel_left]
      _ = _ := h_norm v
  exact exists_coordinateLattice_eq_integralFormAt_of_adapted_reps ι d r a h_reps h_level h_coordinate

end AutomorphicForm

end
