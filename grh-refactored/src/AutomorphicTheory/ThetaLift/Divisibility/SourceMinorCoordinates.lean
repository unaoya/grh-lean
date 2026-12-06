module

public import AutomorphicTheory.ThetaLift.Divisibility.LevelPrime.LevelPrimeMinorCoordinates
public import NumberTheory.ProductFormula.CoordinateColength
import AutomorphicTheory.AutomorphicForm.SourceForms.LevelPrimeColength

/-! # Coordinates under iteration and the norm of a local colength -/

open MatrixAlgebra NumberFields

@[expose] public section


open Exchange

open scoped NNReal ENNReal

namespace ProductFormula

/-- An operator preserving a subspace allows coordinates there to be pulled back through any
power of the operator. A one-step colength estimate then bounds the norm on the initial lattice. -/
private lemma exists_coordinateLattice_endPow_of_colengthDvd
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

namespace AutomorphicForm

open Matrix NumberField ProductFormula SchurModule UnitaryGroups

/-- An endomorphism returning the diagonal lattice to its dual gives coordinates for
its `r`-fold pullback. The colength exponent is at most `degree * (r + 1)`, where
`degree` is the total last-coordinate tableau weight. -/
theorem exists_coordinateLattice_endPow_of_last_diagonal
    {E I W : Type} [Field E] [CMType E] [Fintype I] [DecidableEq I]
    [AddCommGroup W] [Module ℂ W]
    {κ : InfinitePlace E → ℕ → ℕ} {K : Subgroup (Gf E (I ⊕ Unit))} [IsLevel K]
    (ι : PrimePadicIso) (d dual δ : Gf E (I ⊕ Unit)) (h_points : dual * δ = d)
    (f : W →ₗ[ℂ] levelSpace (algFormRep κ 0) K 1)
    (T : Module.End ℂ (AlgForm (E := E) (I ⊕ Unit) κ 0)) (r : ℕ) {limit : ℝ} :
    let : Fact (ι.prime : ℕ).Prime := ⟨ι.prime.prop⟩
    let : PadicPlace ι.prime := ι.place
    let S := levelSpace (algFormRep (E := E) (n := I ⊕ Unit) κ 0) K 1
    let degree : ℕ := ∑ i : StdClasses K × WeylIndex (I ⊕ Unit) κ, ∑ τ, tableauWeight i.2 τ (.inr ())
    (∀ k : K, d⁻¹ * k.val * d ∈ integralAbove (I ⊕ Unit) ι.prime) →
    (∀ τ : InfinitePlace E, GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) δ.val =
      diagGL fun i : I ⊕ Unit ↦ if i.isLeft then 1 else Units.mk0 ((ι.prime : ℕ) : ℂ_[ι.prime]) NeZero.out) →
    (∀ v ∈ S, T v ∈ S) →
    IntegralFormAt S 1 ≤ IntegralFormAt S dual →
    (∀ v ∈ IntegralFormAt S d, T v ∈ IntegralFormAt S dual) →
    ((degree * (r + 1) : ℕ) : ℝ) ≤ limit →
    let e := (S.subtype.comp f).restrictScalars ι.integers
    ∃ c : W →ₗ[ℂ] (StdClasses K × WeylIndex (I ⊕ Unit) κ) → ℂ,
      coordinateLattice ι c =
        ((IntegralFormAt S d).comap ((T ^ r).restrictScalars ι.integers)).comap e ∧
      colengthNorm ι c ((IntegralFormAt S 1).comap e) ≤
        ENNReal.ofReal (((ι.prime : ℕ) : ℝ) ^ limit) := by
  intro hp pl S degree h_level h_diag h_stays h_base h_step h_limit
  obtain ⟨γ, h_dual, h_adapted⟩ := exists_integralAbove_classRepresentatives ι.prime K h_points
  let reps (c : StdClasses K) := stdEmbFin (γ c) * c.out
  have h_reps (g : Gf E (I ⊕ Unit)) :
      ∃ (c : StdClasses K) (η : U (stdSpace E (I ⊕ Unit)).J) (k : K),
        g = stdEmbFin η * reps c * k := by
    obtain ⟨c, η, k, rfl⟩ := exists_eq_map_mul_rep_mul stdEmbFin K Quotient.out_eq g
    exact ⟨c, η * (γ c)⁻¹, k, by simp [reps, mul_assoc]⟩
  obtain ⟨ev, h_ev⟩ := exists_coordinateLattice_eq_integralFormAt_of_last_diagonal
    (κ := κ) (e := 0) ι d δ reps h_reps h_level h_adapted rfl h_diag
  have h_degree := colengthDvd_integralFormAt_of_diagonal_last_coordinate K κ d dual δ⁻¹
    γ h_dual h_adapted h_level (by simpa only [inv_inv] using h_diag)
  exact ProductFormula.exists_coordinateLattice_endPow_of_colengthDvd
    ι S f (IntegralFormAt S 1) (IntegralFormAt S dual) (IntegralFormAt S d)
    T r degree h_stays ev h_ev h_degree h_base h_step h_limit

end AutomorphicForm

end
