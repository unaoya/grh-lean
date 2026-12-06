module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ResidueData

/-!
# The Up operator on a marked lattice
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace AutomorphicForm

open Matrix Finset Function MulAction GeneralLinearGroup Exchange SemilocalField Valued WithZero

section

variable {E n n' n'' : Type} [Field E] [CMType E]
  {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] [Fintype n'']

variable [WeilData E]

namespace IsSplitLevel

variable [Λ : IsSplitLevel P N] (π : Rep ℂ (GL (n ⊕ Unit) (LocProd P)))
  (π' : Rep ℂ (GL (n' ⊕ Unit) (LocProd P)))

open scoped Classical in
/-- The operator `Up = π (D) ∑ y, ψ_N (y_last) π (lastRowColGL y)`, where `D = diagNInv` and `y`
runs over the vectors modulo `N` whose last entry `y_last` is a unit. The matrix `D` replaces the
standard lattice by the lattice enlarged by the last basis vector divided by `N`. -/
def upOperator : Module.End ℂ π :=
  π.ρ diagNInv * ∑ y : n ⊕ Unit → P → ZMod N with IsUnit (y (.inr ())),
    psiN (y (.inr ())) • π.ρ (inclGL (lastRowColGL y))

/-- A vector is ramified if at each place `w` of `P` it has the form `ψ - x ψ` for an integral unit
scalar `x` that is `1` modulo `N` at the other places. A vector that is fixed by the scalars
congruent to `1` modulo `N` has this form if its mean over the unit scalars at each `w` is zero.
The lift laws use only this form.
The name `ramified` referred to the local scalar difference condition. -/
def scalarDifferenceVectors : Set π :=
  {φ : π | ∀ w : P, ∃ x : (O (F := LocProd P))ˣ, (∀ w' : P, w' ≠ w → Λ.reduction x w' = 1) ∧
    φ ∈ (1 - π.ρ (inclGL (scalar (n ⊕ Unit) x))).range}

variable {π π'} {φ : π}

/-! ## The operator `Up` -/

/-- `Up` preserves the vectors fixed by `mirabolic`, the group of integral invertible matrices at
`P` whose last column is the last basis vector modulo `N`. -/
lemma mirabolic_fix_upOperator
    (hφ : ∀ a : GL (n ⊕ Unit) (LocProd P), a ∈ Λ.mirabolic → π.ρ a φ = φ)
    {g : GL (n ⊕ Unit) (LocProd P)} (hg : g ∈ Λ.mirabolic) :
    π.ρ g (upOperator π φ) = upOperator π φ := by
  classical
  -- `k = diagNInv⁻¹ g diagNInv` is integral, and its last row is the last basis vector modulo `N`.
  let k := conjugatedMatrixLift hg
  obtain ⟨h_row, hk⟩ : (Λ.reductionGL k).val (.inr ()) = lastBasisVector ∧
      inclGL k = Λ.diagNInv⁻¹ * g * Λ.diagNInv := conjugatedMatrixLift_spec hg
  have h_last (y : n ⊕ Unit → P → ZMod N) : (reductionGL k • y) (.inr ()) = y (.inr ()) := by
    change (Λ.reductionGL k).val (.inr ()) ⬝ᵥ y = y (.inr ())
    rw [h_row, single_one_dotProduct]
  -- Both `k * lastRowColGL y` and `lastRowColGL (k y)` have last column `k y` modulo `N`, so they
  -- differ by an element of `mirabolic`.
  have h_term (y : n ⊕ Unit → P → ZMod N) (hy : IsUnit (y (.inr ()))) :
      π.ρ g (π.ρ (diagNInv * inclGL (lastRowColGL y)) φ) =
        π.ρ (diagNInv * inclGL (lastRowColGL (reductionGL k • y))) φ := by
    have h_mem : (diagNInv * inclGL (lastRowColGL (reductionGL k • y)))⁻¹ * g *
        (diagNInv * inclGL (lastRowColGL y)) ∈ Λ.mirabolic := by
      refine mem_mirabolic.2
        ⟨(lastRowColGL (reductionGL k • y))⁻¹ * k * lastRowColGL y, ?_, by simp [hk, mul_assoc]⟩
      rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_eq_iff,
        lastRowColGL_smul_lastBasisVector hy,
        lastRowColGL_smul_lastBasisVector (by rwa [h_last])]
    rw [← π.ρ.inv_apply_eq_iff, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul,
      ← map_mul]
    exact hφ _ h_mem
  -- So `g` permutes the terms of the sum that defines `Up`, by `y ↦ k y`.
  simp only [upOperator, mul_sum, mul_smul_comm, ← map_mul, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul]
  refine sum_equiv (toPerm (reductionGL k)) (by simp [h_last]) fun y hy ↦ ?_
  rw [h_term y (mem_filter.1 hy).2, toPerm_apply, h_last]

/-- An endomorphism of `π` that commutes with the action of all matrices at `P` commutes with `Up`
(`upOperator`). -/
lemma commute_upOperator {T : Module.End ℂ π}
    (hT : ∀ g : GL (n ⊕ Unit) (LocProd P), Commute T (π.ρ g)) : Commute T (upOperator π) :=
  (hT _).mul_right (Commute.sum_right _ _ _ fun _ _ ↦ (hT _).smul_right _)

/-- The action of an integral unit scalar matrix commutes with `upOperator π`. -/
lemma scalar_commute_upOperator (x : (O (F := LocProd P))ˣ) :
    Commute (π.ρ (inclGL (scalar (n ⊕ Unit) x))) (upOperator π) := by
  simp [upOperator, commute_iff_eq, mul_sum, sum_mul, ← map_mul, map_scalar,
    GeneralLinearGroup.scalar_commute]

omit [WeilData E] in
/-- A linear map `T` from `π` to `π'` that commutes with integral unit scalars sends ramified
vectors to ramified vectors.
The name `map_mem_ramified` described preservation under an intertwining map. -/
lemma map_mem_scalarDifferenceVectors (T : π →ₗ[ℂ] π')
    (hT : ∀ (x : (O (F := LocProd P))ˣ) (ψ : π),
      π'.ρ (inclGL (scalar (n' ⊕ Unit) x)) (T ψ) = T (π.ρ (inclGL (scalar (n ⊕ Unit) x)) ψ))
    (hφ : φ ∈ scalarDifferenceVectors π) : T φ ∈ scalarDifferenceVectors π' := by
  intro w
  obtain ⟨x, hx_one, ψ, rfl⟩ := hφ w
  exact ⟨x, hx_one, T ψ, by simp [hT]⟩

/-- `Up` (`upOperator`) commutes with integral unit scalars, so it preserves ramified vectors.
The name `upOperator_mem_ramified` described preservation under `upOperator`. -/
lemma upOperator_mem_scalarDifferenceVectors (hφ : φ ∈ scalarDifferenceVectors π) :
    upOperator π φ ∈ scalarDifferenceVectors π :=
  map_mem_scalarDifferenceVectors _
    (fun x ψ ↦ LinearMap.congr_fun (scalar_commute_upOperator x).eq ψ) hφ

/-- The powers of `Up` (`upOperator`) preserve ramified vectors.
The name `upOperator_pow_mem_ramified` described preservation under powers of `upOperator`. -/
lemma upOperator_pow_mem_scalarDifferenceVectors (hφ : φ ∈ scalarDifferenceVectors π) (q : ℕ) :
    (upOperator π ^ q) φ ∈ scalarDifferenceVectors π := by
  induction q with
  | zero => exact hφ
  | succ q ih => simpa [pow_succ'] using upOperator_mem_scalarDifferenceVectors ih

end IsSplitLevel

end

end AutomorphicForm

end
