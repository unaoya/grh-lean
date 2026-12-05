module

public import New.UpperBound.Divisibility.SourceMinorCoordinates
public import NumberTheory.ProductFormula.AugmentedCoordinates

/-! # Coordinates for the augmented lattice of a product of local operators -/

open MatrixAlgebra NumberFields

@[expose] public section

noncomputable section

open scoped NNReal ENNReal Pointwise

namespace ProductFormula

open Finset Matrix Submodule

/-- Local operators with truncated colength bounds give coordinates for their iterated product
after adjoining the precision lattice. Pulling the coordinates back preserves the bound.
This is the component form of `New.Data.exists_exceptionalSourceCoordinates`. -/
lemma exists_coordinateLattice_markedProduct_pow
    {E I V W : Type} [Field E] [NumberField E] [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ι : PrimePadicIso) (Λ : Finset (FinPlace E)) (M : Submodule ι.integers V)
    (ev : V →ₗ[ℂ] I → ℂ) (F : (I → ι.integers) →ₗ[ι.integers] V)
    (h_inj : Function.Injective ev) (h_ev : ∀ x, ev (F x) = fun i ↦ (x i : ℂ))
    (h_range : F.range = M) (f : W →ₗ[ℂ] V)
    (Y : Λ → Module.End ι.integers V) (cost : Λ → ℝ) (m r : ℕ)
    (hY : ∀ l, IsOntoUpToColength ((ι.prime : ℕ) : ι.integers) M r (Y l) (cost l))
    {limit : ℝ} (h_limit : m * ∑ l ∈ Λ.attach, cost l ≤ limit) :
    let Ypow := (Λ.attach.toList.map Y).prod ^ m
    let a : ι.integers := ((ι.prime : ℕ) : ι.integers) ^ r
    ∃ c : W →ₗ[ℂ] I → ℂ,
      coordinateLattice ι c ≤ (M.map Ypow ⊔ a • M).comap (f.restrictScalars ι.integers) ∧
      colengthNorm ι c (M.comap (f.restrictScalars ι.integers)) ≤
        ENNReal.ofReal (((ι.prime : ℕ) : ℝ) ^ limit) := by
  classical
  let Ypow := (Λ.attach.toList.map Y).prod ^ m
  let a : ι.integers := ((ι.prime : ℕ) : ι.integers) ^ r
  have hF : Function.Injective F := by
    intro x y h
    funext i
    apply Subtype.ext
    exact congrFun ((h_ev x).symm.trans ((congrArg ev h).trans (h_ev y))) i
  obtain ⟨A, h_comm, h_trunc⟩ := exists_truncatedColengthMatrix_markedProduct_pow
    ι Λ M F hF h_range Y cost m r hY
  have ha : (a : ℂ) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast ι.prime.prop.ne_zero)
  obtain ⟨c, h_coords, h_norm⟩ := exists_coordinateLattice_map_sup_smul ι M ev F h_inj h_ev
    hF h_range Ypow A a ha h_comm
  refine ⟨c.comp f, ?_, (colengthNorm_comp_le ι c f M _ fun _ h ↦ h).trans ?_⟩
  · rw [coordinateLattice_comp, h_coords]
  · rw [h_norm, augmented_minor_inv_eq_rpow_truncatedColength ι A r,
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_rpow, NNReal.coe_natCast]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ι.prime.prop.one_le) (h_trunc.trans h_limit))

end ProductFormula

end
