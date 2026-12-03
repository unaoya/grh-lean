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

namespace New.Data

open Finset Matrix Equiv IsSplitLevel

variable {P : Parameters} (D : Data P)

/-- At the level prime `N`, the coordinate lattice is the preimage of `D.UpIntegralForm`.
The coordinates evaluate `Up ^ (D.ϱ + 1)` at adapted representatives and multiply each Weyl
coordinate by `N ^ (-w)`, where `w` sums its tableau weights in the last direction. -/
lemma exists_levelPrimeSourceCoordinates (iso : ℂ ≃+* PadicAlgCl D.N) :
    let ι : PrimePadicIso := ⟨⟨D.N, D.N_prime⟩, iso⟩
    ∃ c : D.RamifiedSourceForm →ₗ[ℂ]
        (StdClasses (D.levelX 0) × WeylIndex (D.X 0) D.columnCount) → ℂ,
      ∀ φ : D.RamifiedSourceForm, φ ∈ coordinateLattice ι c ↔
        letI := ι.place
        (φ.val : D.FormX 0) ∈ D.UpIntegralForm := by
  classical
  let ι : PrimePadicIso := ⟨⟨D.N, D.N_prime⟩, iso⟩
  let : PadicPlace D.N := ι.place
  let Up : Module.End ℂ (D.FormX 0) := upOperator (D.formRepAtN 0)
  let d : Gf D.E (D.X 0) := (D.diagPoint 0 D.nonInducedPlaces)⁻¹
  choose γ _ h_diagPoint using D.exists_mul_dualPointN_mem_integralAbove
  let r (c : StdClasses (D.levelX 0)) : Gf D.E (D.X 0) := stdEmbFin (γ c.out) * c.out
  let w (j : WeylIndex (D.X 0) D.columnCount) : ℕ := ∑ τ : D.Φ, tableauWeight j τ (.inr ())
  let a (j : WeylIndex (D.X 0) D.columnCount) : ℂ := (D.N : ℂ) ^ (-(w j : ℤ))
  let f : D.RamifiedSourceForm →ₗ[ℂ] D.FormX 0 :=
    D.SourceForm.subtype ∘ₗ D.RamifiedSourceForm.subtype
  have h_pow (q : ℕ) (φ : D.RamifiedSourceForm) : (Up ^ q) (f φ) ∈ D.SourceForm := by
    induction q with
    | zero =>
        simpa only [pow_zero, Module.End.one_apply, f, LinearMap.comp_apply, Submodule.subtype_apply]
          using φ.val.prop
    | succ q ih => simpa [Up, pow_succ', Module.End.mul_apply] using D.upOperator_mem_sourceForm ih
  let upPower : D.RamifiedSourceForm →ₗ[ℂ] D.SourceForm :=
    LinearMap.codRestrict D.SourceForm ((Up ^ (D.ϱ + 1)) ∘ₗ f) (h_pow (D.ϱ + 1))
  have h_norm (v : WeylIndex (D.X 0) D.columnCount → ℂ) :
      weylGauge D.columnCount (D.lastEntry 0) d⁻¹ v = ‖fun j ↦ ιₚ (a j * v j)‖ := by
    let y (j : WeylIndex (D.X 0) D.columnCount) : ℂ := a j * v j
    have hN : (D.N : ℂ) ≠ 0 := by exact_mod_cast D.N_prime.ne_zero
    have h_cancel (j : WeylIndex (D.X 0) D.columnCount) : (D.N : ℂ) ^ w j * y j = v j := by
      simp [y, a, _root_.zpow_neg, hN]
    have h_value : ιₚ ∘ v =
        schur D.columnCount (fun _ ↦ diagonal (1 ⊕ᵥ D.N)) *ᵥ fun j ↦ ιₚ (y j) := by
      ext j
      calc (ιₚ ∘ v) j = ιₚ ((D.N : ℂ) ^ w j * y j) := congrArg ιₚ (h_cancel j).symm
        _ = _ := by simp [w, schur_diagonal, prod_pow_eq_pow_sum, mulVec_diagonal]
    refine weylGauge_eq_norm_of_weylRep_mulVec (p := D.N) (κ := D.columnCount)
      (e := D.lastEntry 0) d⁻¹ v (fun j ↦ ιₚ (y j)) ?_
    have h_diagonal : ((1 : D.InitIndex 0 → ℂ_[D.N]) ⊕ᵥ (D.N : Unit → ℂ_[D.N])) =
        (fun i : D.X 0 ↦
          (↑(if i.isLeft then (1 : ℂ_[D.N]ˣ) else Units.mk0 ↑D.N NeZero.out) : ℂ_[D.N])) := by
      funext i
      cases i <;> rfl
    rw [h_value, h_diagonal]
    simp [weylRep, lastEntry, d, map_adeleExtension_diagPoint,
      star_inducedPlace_mem_nonInducedPlaces, -coe_units_inv]
  have h_reps (g : Gf D.E (D.X 0)) : ∃ (c : StdClasses (D.levelX 0))
      (δ : U (stdSpace D.E (D.X 0)).J) (k : D.levelX 0), g = stdEmbFin δ * r c * k := by
    obtain ⟨c, δ, k, rfl⟩ := exists_eq_map_mul_rep_mul stdEmbFin (D.levelX 0) Quotient.out_eq g
    exact ⟨c, δ * (γ c.out)⁻¹, k, by simp [r, mul_assoc]⟩
  have h_level (k : D.levelX 0) :
      (D.diagPointN 0)⁻¹ * k.val * D.diagPointN 0 ∈ integralAbove (D.X 0) D.N := by
    obtain ⟨a, -, ha⟩ := D.atPlaces_conj_mem_mirabolic k
    exact mem_integralAbove_of_inclGL_eq ha
  have h_coordinate (c : StdClasses (D.levelX 0)) (v : WeylIndex (D.X 0) D.columnCount → ℂ) :
      weylGauge D.columnCount (D.lastEntry 0) (r c * D.diagPointN 0) v =
        ‖fun j ↦ ιₚ (a j * v j)‖ := by
    have h_point : d * (r c * D.diagPointN 0) ∈ integralAbove (D.X 0) D.N := by
      simpa [r, mul_assoc] using h_diagPoint c.out
    calc
      _ = weylGauge D.columnCount (D.lastEntry 0) d⁻¹ v := by
        rw [← weylGauge_mul_of_mem_integralAbove d⁻¹ h_point, inv_mul_cancel_left d]
      _ = _ := h_norm v
  obtain ⟨ev, h_ev⟩ := AutomorphicForm.exists_coordinateLattice_eq_integralFormAt_of_adapted_reps
    ι (D.diagPointN 0) r a h_reps h_level h_coordinate
  refine ⟨ev.comp upPower, fun φ ↦ ?_⟩
  rw [coordinateLattice_comp, h_ev]
  rfl

end New.Data

end
