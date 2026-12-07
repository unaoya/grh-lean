module

public import AutomorphicTheory.ThetaLift.Weil.Lift

/-!
# Block restrictions and diagonal Petersson pairings

Let `W` be `V` with a signed line added and indices relabelled by `σ`.
Right translation by `u` on `V` and `U.block σ (u, 1)` on `W` preserves their period.
Conjugating and reversing the inputs gives an antilinear family of period functionals.
For finite-dimensional `A`, the map from `B` to `A` represents those functionals by
the Petersson inner product.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm MatrixAlgebra NumberFields ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace UnitaryGroups.Space

/-- The finite adelic action on forms is smooth, since each form has an open level. -/
private lemma isSmoothRep_formRep {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (V : Space E n s) (e : GInf E s → ℂ) : IsSmoothRep (V.formRep e) :=
  ⟨fun y ↦ by
    obtain ⟨K, hK⟩ := y.2.exists_level
    filter_upwards [K.mem_nhds_one] with k hk using Subtype.ext (funext (hK k hk))⟩

open Function Matrix in
/-- When `W` is the reindexed sum of `V` and a signed line, the integral over `V`
is invariant under right translation of `y` by `u` and of `φ` by `U.block σ (u, 1)`. -/
lemma integral_blockRestriction_mul_formRep
    {E n n' : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {t : n' → ℤˣ} (V : Space E n s) (W : Space E n' t)
    (ε : ℤˣ) (σ : n ⊕ Unit ≃ n') (hs : Sum.elim s (fun _ : Unit ↦ ε) ∘ σ.symm = t)
    (hW : W = (V.sum (signedSpace E fun _ : Unit ↦ ε)).reindex σ hs)
    (a : Gf E Unit) (g : GInf E t) (u : Gf E n)
    {e : GInf E s → ℂ} {f : GInf E t → ℂ} (y : V.Form e) (φ : W.Form f) :
    (∫ x, (V.formRep e u y).1 x *
      (W.formRep f (U.block σ (u, 1)) φ).1
        (G.reindex σ hs (G.sum (x, 1, a)) * (g, 1)) ∂V.quotMeasure) =
    ∫ x, y.1 x * φ.1 (G.reindex σ hs (G.sum (x, 1, a)) * (g, 1)) ∂V.quotMeasure := by
  let ι (x : G E s) : G E t := .reindex σ hs (.sum (x, 1, a))
  let F (x : G E s) : ℂ := y.1 x * φ.1 (ι x * (g, 1))
  have h_rat : V.Γ.FixesLeft F := fun γ hγ x ↦ by
    let γ' : G E t := .reindex σ hs (.sum (γ, 1))
    have hγ' : γ' ∈ W.Γ := by
      rw [hW]
      simp_all [γ', mem_Gamma_iff_range, Space.reindex, Space.sum, ← map_inv,
        reindex_equiv σ, -coe_units_inv, -RingHom.mem_range, Matrix.fromBlocks_multiply]
    have h_mul : ι (γ * x) = γ' * ι x := by simp [ι, γ', ← map_mul]
    simp only [F, h_mul, mul_assoc, y.2.rat_mul _ hγ, φ.2.rat_mul _ hγ']
  have h_cont : Continuous F := y.2.continuous.mul (φ.2.continuous.comp (by fun_prop))
  have h_mul (x) : ι (x * (1, u)) = ι x * (1, U.block σ (u, 1)) := by
    refine Prod.ext ?_ ?_
    · simp [ι, Prod.mul_def]
      rfl
    · refine .trans ?_ ((U.block σ).map_mul (x.2, a) (u, 1))
      simp
      rfl
  refine Eq.trans ?_ (integral_comp_mul_right (1, u) h_rat h_cont).1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  refine (congrArg₂ (· * ·) (Space.formRep_apply u y x)
    (Space.formRep_apply (U.block σ (u, 1)) φ (ι x * (g, 1)))).trans ?_
  simp only [F, h_mul]
  simp [Prod.mul_def]

/-- For `he : e' = star e`, the new pairing sends `φ` and `y` to the conjugate
of `period (conjForm he y) φ`. -/
noncomputable def conjugateDiagonalPeriod
    {E n n' : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {t : n' → ℤˣ} {V : Space E n s} {W : Space E n' t}
    {e e' : GInf E s → ℂ} {f : GInf E t → ℂ}
    (he : e' = star e) (period : V.Form e' →ₗ[ℂ] W.Form f →ₗ[ℂ] ℂ) :
    W.Form f →ₗ⋆[ℂ] V.Form e →ₗ[ℂ] ℂ :=
  (period ∘ₛₗ conjForm he).flip.compr₂ₛₗ (starLinearEquiv ℂ).toLinearMap

section PeterssonMap

variable {E n n' : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {t : n' → ℤˣ} {V : Space E n s} {W : Space E n' t}
  {e : GInf E s → ℂ} {f : GInf E t → ℂ}
  (A : Submodule ℂ (V.Form e)) (B : Submodule ℂ (W.Form f)) [Module.Finite ℂ A]
  (period : W.Form f →ₗ⋆[ℂ] V.Form e →ₗ[ℂ] ℂ)

/-- Represent the conjugate diagonal period by a Petersson vector in the
finite-dimensional space `A`. For each `φ : B`, take the adjoint of the
restricted period functional and evaluate it at `1`. -/
noncomputable def diagonalPeterssonMap : B →ₗ[ℂ] A :=
  LinearMap.applyₗ 1 ∘ₗ LinearMap.adjoint.toLinearMap ∘ₛₗ period.domRestrict₁₂ B A

/-- For `φ : B` and `y : A`, the Petersson product with the representing vector
`diagonalPeterssonMap A B period φ` is `period φ.val y.val`. -/
lemma diagonalPeterssonMap_inner (φ : B) (y : A) :
    innerₛₗ ℂ (diagonalPeterssonMap A B period φ).val y.val = period φ.val y.val := by
  simpa [diagonalPeterssonMap] using! ((period φ.val).domRestrict A).adjoint_inner_left y 1

end PeterssonMap

end UnitaryGroups.Space

end
