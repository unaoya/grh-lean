module

public import New.UpperBound.Divisibility.SourceMinorCoordinates
public import NumberTheory.ProductFormula.AugmentedCoordinates
import New.UpperBound.Divisibility.ExceptionalPrimes.MarkOperator

/-! # Coordinates of the marked Hecke image at exceptional primes -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ProductFormula

open HeckeColength

noncomputable section

open scoped NNReal ENNReal Pointwise

namespace New

open Finset Matrix Submodule

namespace Data

variable {P : Parameters} (D : Data P)

open Matrix in
/-- At a small exceptional prime, take the maximal minor of the augmentation of the matrix of
the marked Hecke product. Its reciprocal measures the colength on the full integral source,
and bounds the minor norm on the ramified submodule. -/
lemma exists_exceptionalSourceCoordinates (ι : PrimePadicIso)
    (hm : (ι.prime : ℕ) ∈ D.smallNonsplitPrimes) (he : D.IsExceptional ι.prime) :
    ∃ (cs : D.RamifiedSourceForm →ₗ[ℂ] (StdClasses (D.levelX 0) × WeylIndex (D.X 0) D.columnCount) → ℂ) (κ : ℝ≥0∞),
      (∀ φ : D.RamifiedSourceForm, φ ∈ coordinateLattice ι cs →
        letI := ι.place; φ.val ∈ D.localSourceModule ι.prime) ∧
      colengthNorm ι cs (letI := ι.place
        D.IntegralSourceForm.comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers)) ≤ κ ∧
      κ ≤ ENNReal.ofReal (((ι.prime : ℕ) : ℝ) ^ (D.allowedLoss ι.prime * Module.finrank ℂ D.SourceForm)) := by
  classical
  let : PadicPlace ι.prime := ι.place
  let p : ℕ := ι.prime
  let O := ι.integers
  let I := (StdClasses (D.levelX 0) × WeylIndex (D.X 0) D.columnCount)
  let M := D.IntegralSourceForm
  let hΛ := D.fullMark_spec (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hm).1 he
  let Y : Module.End O D.SourceForm := hΛ.scaledHeckeOperatorProduct ^ D.m
  let a : O := (p : O) ^ D.collisionExponent p
  let S : Submodule O D.SourceForm := M.map Y ⊔ a • M
  have hm' : p ∈ D.smallNonsplitPrimes := hm
  have he' : D.IsExceptional p := he
  have h_local : D.localSourceModule p = S := by
    simp only [localSourceModule, hm', he', dite_true]
    rfl
  obtain ⟨r, hr, h_r⟩ := exists_reps_integralAbove (K := D.levelX 0) p
  let ev : D.SourceForm →ₗ[ℂ] (StdClasses (D.levelX 0) × WeylIndex (D.X 0) D.columnCount) → ℂ :=
    (LinearEquiv.curry ℂ ℂ _ _).symm.toLinearMap ∘ₗ
      AutomorphicForm.evalClassReps stdEmbFin
        ((stdSpace D.E (D.X 0)).weightRep D.columnCount (D.lastEntry 0)) 1 r
  let F : (I → O) →ₗ[O] D.SourceForm :=
    Columns.sourceFormOfValues hr ∘ₗ (LinearEquiv.curry O O _ _).toLinearMap
  have h_ev (x : I → O) : ev (F x) = fun i ↦ (x i : ℂ) := by
    funext j
    exact congrFun (Columns.sourceFormOfValues_apply_rep hr
      ((LinearEquiv.curry O O _ _) x) j.1) j.2
  have h_inj : Function.Injective ev := by
    intro φ ψ h
    apply levelSpace_ext_doubleCosets hr
    intro x
    funext j
    exact congrFun h (x, j)
  have hF : Function.Injective F := by
    intro x y h
    funext i
    apply Subtype.ext
    exact congrFun ((h_ev x).symm.trans ((congrArg ev h).trans (h_ev y))) i
  have h_range : F.range = M := by
    simp only [F]
    rw [LinearMap.range_comp,
      LinearMap.range_eq_top.2 (LinearEquiv.curry O O _ _).surjective, Submodule.map_top]
    exact Columns.range_sourceFormOfValues hr h_r
  let cost (l : FinPlace D.E) : ℝ :=
    12 * D.heckeScalingExponent l / (D.m * p) + 1 / (D.m ^ 2 * D.f) * D.collisionExponent p
  obtain ⟨A, h_comm, h_trunc⟩ := exists_truncatedColengthMatrix_markedProduct_pow
    ι (D.fullMark (p := p)) M F hF h_range hΛ.toIsMarked.scaledHeckeOperator
    (fun l ↦ cost l * Module.finrank ℂ D.SourceForm) D.m (D.collisionExponent p)
    (fun l ↦ hΛ.toIsMarked.isOntoUpToColength_scaledHeckeOperator _ l.prop)
  have h_trunc' : truncatedColength p ι.integerValuation A a ≤
      D.markedColengthLoss (D.fullMark (p := p)) * Module.finrank ℂ D.SourceForm := by
    have h_cost :
        (D.m : ℝ) * (∑ l ∈ (D.fullMark (p := p)).attach, cost l * Module.finrank ℂ D.SourceForm) =
          (D.m * ∑ l ∈ D.fullMark (p := p), cost l) * Module.finrank ℂ D.SourceForm := by
      rw [← (D.fullMark (p := p)).sum_attach, mul_assoc, sum_mul]
    exact h_trunc.trans_eq h_cost
  have h_bound : truncatedColength p ι.integerValuation A a ≤
      D.allowedLoss p * Module.finrank ℂ D.SourceForm := by
    refine h_trunc'.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    simp only [allowedLoss, hm', he', dite_true, ite_true]
    exact D.markedColengthLoss_le_exceptionalPrimeLoss hΛ.isSmallNonsplit he'
  have ha : (a : ℂ) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast ι.prime.prop.ne_zero)
  obtain ⟨c, hc, h_κ⟩ := exists_coordinateLattice_map_sup_smul ι M ev F h_inj h_ev
    hF h_range Y A a ha h_comm
  let cs := c.comp D.RamifiedSourceForm.subtype
  let ramifiedLattice : Submodule ι.integers D.RamifiedSourceForm :=
    D.IntegralSourceForm.comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers)
  have h_restrict : colengthNorm ι cs ramifiedLattice ≤ colengthNorm ι c M :=
    colengthNorm_comp_le ι c D.RamifiedSourceForm.subtype M ramifiedLattice
      (fun _ h ↦ h)
  refine ⟨cs, colengthNorm ι c M, fun φ hφ ↦ ?_, h_restrict, ?_⟩
  · have h_lattice : coordinateLattice ι c = S := hc
    rw [h_local, ← h_lattice]
    exact hφ
  · rw [h_κ, ProductFormula.augmented_minor_inv_eq_rpow_truncatedColength ι A (D.collisionExponent p),
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_rpow, NNReal.coe_natCast]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ι.prime.prop.one_le) h_bound)


end Data

end New

end
