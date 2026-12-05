module

public import New.UpperBound.ProjectedPoincareIndex
public import New.UpperBound.Divisibility.LevelPrime.LevelPrimeMinorCoordinates
public import NumberTheory.ProductFormula.CoordinateColength

/-! # Coordinates under iteration and the norm of a local colength -/

open MatrixAlgebra NumberFields

@[expose] public section

open scoped NNReal ENNReal

namespace ProductFormula

/-- An operator preserving a subspace allows coordinates there to be pulled back through any
power of the operator. A one-step colength estimate then bounds the norm on the initial lattice.
This is the component form of `New.Data.exists_sourceCoordinates_at_levelPrime`. -/
lemma exists_coordinateLattice_endPow_of_colengthDvd
    {V W I : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Fintype I]
    (ι : PrimePadicIso) (S : Submodule ℂ V) (f : W →ₗ[ℂ] S)
    (M N L : Submodule ι.integers V) (T : Module.End ℂ V) (r degree : ℕ)
    (h_stays : ∀ v ∈ S, T v ∈ S)
    (ev : S →ₗ[ℂ] I → ℂ)
    (h_ev : coordinateLattice ι ev = L.comap (S.subtype.restrictScalars ι.integers))
    (h_colength : ColengthDvd N L ((ι.prime : ℕ) ^ degree)) (h_base : M ≤ N)
    (h_step : ∀ v ∈ L, T v ∈ N)
    {limit : ℝ} (h_limit : ((degree * (r + 1) : ℕ) : ℝ) ≤ limit) :
    let e := (S.subtype.comp f).restrictScalars ι.integers
    ∃ c : W →ₗ[ℂ] I → ℂ,
      coordinateLattice ι c = (L.comap ((T ^ r).restrictScalars ι.integers)).comap e ∧
      colengthNorm ι c (M.comap e) ≤ ENNReal.ofReal (((ι.prime : ℕ) : ℝ) ^ limit) := by
  let e := S.subtype.comp f
  have h_stays_pow (q : ℕ) (w : W) : (T ^ q) (e w) ∈ S := by
    induction q with
    | zero =>
      simpa only [pow_zero, Module.End.one_apply, e, LinearMap.comp_apply, Submodule.subtype_apply]
        using (f w).prop
    | succ q ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact h_stays _ ih
  let u : W →ₗ[ℂ] S := LinearMap.codRestrict S ((T ^ r).comp e) (h_stays_pow r)
  let c := ev.comp u
  have hc : coordinateLattice ι c =
      (L.comap ((T ^ r).restrictScalars ι.integers)).comap (e.restrictScalars ι.integers) := by
    rw [coordinateLattice_comp, h_ev]
    rfl
  have h_pow (q : ℕ) : (T.restrictScalars ι.integers) ^ q = (T ^ q).restrictScalars ι.integers := by
    induction q with
    | zero => rfl
    | succ q ih => rw [pow_succ, ih, pow_succ]; rfl
  have h_div : ColengthDvd M (L.comap ((T ^ r).restrictScalars ι.integers))
      ((ι.prime : ℕ) ^ (degree * (r + 1))) := by
    simpa only [h_pow, ← pow_mul] using
      h_colength.comap_pow h_base (T.restrictScalars ι.integers) h_step r
  have h_pull : ColengthDvd (M.comap (e.restrictScalars ι.integers)) (coordinateLattice ι c)
      ((ι.prime : ℕ) ^ (degree * (r + 1))) := by
    rw [hc]
    exact h_div.comap (e.restrictScalars ι.integers) le_rfl (fun _ _ hv ↦ hv)
  refine ⟨c, hc, (colengthNorm_le_of_colengthDvd ι c _ _ h_pull).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ι.prime.prop.one_le) h_limit

end ProductFormula

end
