module

public import New.UpperBound.Divisibility.LevelPrime.ColengthAtLevel
public import NumberTheory.ProductFormula.CoordinateMinors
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
  let J : Type := StdClasses (D.levelX 0) × WeylIndex (D.X 0) D.columnCount
  let Up : Module.End ℂ (D.FormX 0) := upOperator (D.formRepAtN 0)
  let d : Gf D.E (D.X 0) := (D.diagPoint 0 D.nonInducedPlaces)⁻¹
  choose γ _ h_diagPoint using D.exists_mul_dualPointN_mem_integralAbove
  let r (c : StdClasses (D.levelX 0)) : Gf D.E (D.X 0) := stdEmbFin (γ c.out) * c.out
  let w (j : WeylIndex (D.X 0) D.columnCount) : ℕ := ∑ τ : D.Φ, tableauWeight j τ (.inr ())
  let a (j : WeylIndex (D.X 0) D.columnCount) : ℂ := (D.N : ℂ) ^ (-(w j : ℤ))
  let ev : (D.FormX 0) →ₗ[ℂ] J → ℂ :=
    { toFun φ j := a j.2 * φ.val (r j.1) j.2
      map_add' φ ψ := by
        funext j
        exact mul_add _ _ _
      map_smul' z φ := by
        funext j
        exact mul_left_comm _ _ _ }
  let f : D.RamifiedSourceForm →ₗ[ℂ] D.FormX 0 :=
    D.SourceForm.subtype ∘ₗ D.RamifiedSourceForm.subtype
  refine ⟨ev ∘ₗ (Up ^ (D.ϱ + 1)) ∘ₗ f, fun φ ↦ ?_⟩
  rw [coordinateLattice_mem_iff]
  let ψ : D.FormX 0 := (Up ^ (D.ϱ + 1)) (f φ)
  have h_pow (q : ℕ) : (Up ^ q) (f φ) ∈ D.SourceForm := by
    induction q with
    | zero =>
        simpa only [pow_zero, Module.End.one_apply, f, LinearMap.comp_apply, Submodule.subtype_apply]
          using φ.val.prop
    | succ q ih => simpa [Up, pow_succ', Module.End.mul_apply] using D.upOperator_mem_sourceForm ih
  have hψ : ψ ∈ D.SourceForm := h_pow _
  change (∀ j : J, ‖ι.iso (ev ψ j)‖ ≤ 1) ↔
    ψ ∈ IntegralFormAt D.SourceForm (D.diagPointN 0)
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
    simp [weylGauge, h_value, weylRep, lastEntry, d, y, map_adeleExtension_diagPoint,
      star_inducedPlace_mem_nonInducedPlaces, -coe_units_inv]
  have h_rep (c : StdClasses (D.levelX 0)) :
      ψ.val (r c) =
        (stdSpace D.E (D.X 0)).weightRep D.columnCount (D.lastEntry 0) (γ c.out) (ψ.val c.out) := by
    simpa [r] using levelSpace_smoothFormRep_apply hψ (γ c.out) c.out 1
  have h_translate (c : StdClasses (D.levelX 0)) (k : D.levelX 0) :
      weylGauge D.columnCount (D.lastEntry 0) (r c * (k.val * D.diagPointN 0))
        (ψ.val (r c)) = ‖fun j ↦ ιₚ (ev ψ (c, j))‖ := by
    have hk : (D.diagPointN 0)⁻¹ * k.val * D.diagPointN 0 ∈ integralAbove (D.X 0) D.N := by
      obtain ⟨a, -, ha⟩ := D.atPlaces_conj_mem_mirabolic k
      exact mem_integralAbove_of_inclGL_eq ha
    have h_point : d * (r c * (k.val * D.diagPointN 0)) ∈ integralAbove (D.X 0) D.N := by
      simpa [r, mul_assoc] using mul_mem (h_diagPoint c.out) hk
    calc
      _ = weylGauge D.columnCount (D.lastEntry 0) d⁻¹ (ψ.val (r c)) := by
        rw [← weylGauge_mul_of_mem_integralAbove d⁻¹ h_point, inv_mul_cancel_left d]
      _ = _ := h_norm (ψ.val (r c))
  constructor
  · intro h
    refine ⟨hψ, fun g ↦ ?_⟩
    obtain ⟨c, δ, k, rfl⟩ : ∃ (c : StdClasses (D.levelX 0)) (δ : U (stdSpace D.E (D.X 0)).J)
        (k : D.levelX 0), g = stdEmbFin δ * c.out * k :=
      exists_eq_map_mul_rep_mul stdEmbFin (D.levelX 0) Quotient.out_eq g
    have h_class : ψ.val (stdEmbFin δ * c.out * k) =
        (stdSpace D.E (D.X 0)).weightRep D.columnCount (D.lastEntry 0) δ (ψ.val c.out) := by
      simpa using levelSpace_smoothFormRep_apply hψ δ c.out k
    calc
      _ = weylGauge D.columnCount (D.lastEntry 0) (r c * (k.val * D.diagPointN 0))
          (ψ.val (r c)) := by
        rw [h_class, h_rep, mul_assoc, mul_assoc, mul_assoc, weylGauge_embFin, weylGauge_embFin]
      _ = ‖fun j ↦ ιₚ (ev ψ (c, j))‖ := h_translate c k
      _ ≤ 1 := (pi_norm_le_iff_of_nonempty _).2
        fun j ↦ (ι.norm_place _).trans_le (h (c, j))
  · intro h j
    rw [← ι.norm_place]
    have h_at : weylGauge D.columnCount (D.lastEntry 0) (r j.1 * D.diagPointN 0) (ψ.val (r j.1)) ≤ 1 :=
      h.2 (r j.1)
    have h_vec : ‖fun k ↦ ιₚ (ev ψ (j.1, k))‖ ≤ 1 :=
      (h_translate j.1 1).symm.trans_le (by simpa using h_at)
    exact (pi_norm_le_iff_of_nonempty (fun k ↦ ιₚ (ev ψ (j.1, k)))).1 h_vec j.2

end New.Data

end
