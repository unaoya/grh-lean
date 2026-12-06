module

public import Representations.UnitaryGroups.Adelic.Reduction.RationalLineColumns
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.RealConvolution

/-!
# Unfolding periods over rational cosets

Period integrals expand over rational translates and over cosets of the group fixing the line.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


open MeasureTheory Matrix Space G EuclideanSpace Fintype Set Measure Subtype U Norms.L2Operator
  ComplexConjugate

/-- Unfolding: the translates by the rational points `V.Γ` of an integrable function on the adelic
group are integrable for the quotient measure, and their integrals sum to its integral. -/
lemma UnitaryGroups.Space.hasSum_integral_translates {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] (V : Space E n s) {𝕜 : Type*} [RCLike 𝕜]
    {f : G E s → 𝕜} (hf : Integrable f) :
    (∀ δ : V.Γ, Integrable (fun h : G E s ↦ f (δ * h)) V.quotMeasure) ∧
    HasSum (fun δ : V.Γ ↦ ∫ h : G E s, f (δ * h) ∂V.quotMeasure) (∫ g : G E s, f g) := by
  -- `(δ, h) ↦ δ * h` carries `count × quotMeasure` to Haar measure
  obtain ⟨h_int, h_eq⟩ :
      Integrable (fun p : V.Γ × G E s ↦ f (p.1 * p.2)) (Measure.count.prod V.quotMeasure) ∧
      ∫ δ : V.Γ, ∫ h : G E s, f (δ * h) ∂V.quotMeasure ∂Measure.count = ∫ g : G E s, f g :=
    (measurePreserving_orbitMeasure.comp (measurePreserving_swap (ν := V.quotMeasure))).fubini hf
  exact ⟨by simpa using h_int.prod_right_ae,
    by simpa [← h_eq] using! hasSum_integral_measure h_int.integral_prod_left⟩

/-- Let `E` have a primitive root of unity of order `5040`. A sum over the rational points of
`V ⊕ ⟨1⟩` is a sum over the cosets of the rational points of `V`, embedded by
`inlLine E s : h ↦ h ⊕ 1`. Here `C` is a set of representatives, and `W ⊆ C` contains every `σ`
for which `p` is nonzero somewhere on `σ (G E s ⊕ 1)`, in adelic points. -/
lemma UnitaryGroups.Space.tsum_eq_tsum_cosets {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E] (V : Space E n s)
    {C : Set (V.sum (signedSpace (n := Unit) E 1)).Γ}
    (hC : Subgroup.IsComplement C
      ((inlLine E s).range.subgroupOf (V.sum (signedSpace (n := Unit) E 1)).Γ))
    {W : Set C} {p : G E (s ⊕ᵥ (1 : Unit → ℤˣ)) → ℂ}
    (h_supp : ∀ (σ : C) (h : G E s), p (σ * inlLine E s h) ≠ 0 → σ ∈ W) :
    ∑' γ : (V.sum (signedSpace (n := Unit) E 1)).Γ, p γ =
      ∑' q : W × V.Γ, p (q.1 * inlLine E s q.2) := by
  set Z := V.sum (signedSpace (n := Unit) E 1)
  let emb (δ : V.Γ) : (inlLine E s).range.subgroupOf Z.Γ :=
    ⟨⟨inlLine E s δ, by simp [Z, inlLine, sum_mem_Gamma]⟩, δ, rfl⟩
  have emb_inj : emb.Injective := fun δ δ' h_eq ↦ by
    simpa [emb, inlLine, isClosedEmbedding_sum.injective.eq_iff] using h_eq
  let mul (q : W × V.Γ) : Z.Γ := q.1 * emb q.2
  have mul_inj : mul.Injective := fun q q' (h_eq : mul q = mul q') ↦
    Subtype.val_injective.prodMap emb_inj (hC.1 h_eq)
  have support_le : Function.support (fun γ : Z.Γ ↦ p γ) ⊆ range mul := by
    -- every rational point is `σ * inlLine E s h` for some `σ` in `C`; as `h` is then rational
    -- and `p` vanishes unless `σ ∈ W`, the point is a value of `mul`
    refine hC.2.forall.2 ?_
    rintro ⟨σ, ⟨_, h_rat⟩, h, ⟨⟩⟩ h_ne
    have h_mem_Γ : h ∈ V.Γ := ((sum_mem_Gamma ..).1 h_rat).1
    have σ_mem : σ ∈ W := h_supp σ h h_ne
    exact ⟨(⟨σ, σ_mem⟩, ⟨h, h_mem_Γ⟩), rfl⟩
  exact (mul_inj.tsum_eq support_le).symm

/-- Unfolding of a countable family `P` of integrable functions whose `L¹` norms are summable: the
integrals of the `P i` over the group sum to the integral over the quotient of the sum of all
translates of all `P i` by `V.Γ`. -/
lemma UnitaryGroups.Space.hasSum_integral_of_summable_integral_norm {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] (V : Space E n s) {ι : Type*} [Countable ι]
    {P : ι → G E s → ℂ} (hP_int : ∀ i : ι, Integrable (P i))
    (hP_sum : Summable fun i : ι ↦ ∫ h : G E s, ‖P i h‖) :
    HasSum (fun i : ι ↦ ∫ h : G E s, P i h)
      (∫ h : G E s, ∑' q : ι × V.Γ, P q.1 (q.2 * h) ∂V.quotMeasure) := by
  have unfold_norm (i : ι) : HasSum (fun δ : V.Γ ↦ ∫ h, ‖P i (δ * h)‖ ∂V.quotMeasure)
      (∫ h, ‖P i h‖) := (V.hasSum_integral_translates (hP_int i).norm).2
  have summable_norm : Summable fun q : ι × V.Γ ↦ ∫ h, ‖P q.1 (q.2 * h)‖ ∂V.quotMeasure := by
    refine (summable_prod_of_nonneg fun _ ↦ by positivity).2 ⟨fun i ↦ (unfold_norm i).summable, ?_⟩
    simpa only [fun i ↦ (unfold_norm i).tsum_eq] using hP_sum
  have translate_int (q : ι × V.Γ) : Integrable (fun h ↦ P q.1 (q.2 * h)) V.quotMeasure :=
    (V.hasSum_integral_translates (hP_int q.1)).1 q.2
  -- interchange the sum over all pairs `(i, δ)` with the integral
  have pair_sum : HasSum (fun q : ι × V.Γ ↦ ∫ h, P q.1 (q.2 * h) ∂V.quotMeasure)
      (∫ h, ∑' q : ι × V.Γ, P q.1 (q.2 * h) ∂V.quotMeasure) :=
    MeasureTheory.hasSum_integral_of_summable_integral_norm translate_int summable_norm
  -- for each `i`, the terms `(i, δ)` sum to the integral of `P i` over the group
  have fiber_sum (i : ι) : HasSum (fun δ : V.Γ ↦ ∫ h, P i (δ * h) ∂V.quotMeasure) (∫ h, P i h) :=
    (V.hasSum_integral_translates (hP_int i)).2
  exact pair_sum.prod_fiberwise fiber_sum
