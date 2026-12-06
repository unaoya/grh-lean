module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.Basic

/-!
# Automorphic forms and quotient integrals under opposite signs

If `G.neg` carries the rational points of `W` to those of `S`, the pullback `F ∘ G.neg`
preserves the type of a form and satisfies `∫ F ∂S.quotMeasure = ∫ (F ∘ G.neg) ∂W.quotMeasure`.
-/

open Analysis AutomorphicForm ClassField DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


namespace AutomorphicForm
end AutomorphicForm
namespace UnitaryGroups.Space
open AutomorphicForm

open Matrix MeasureTheory G

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}

attribute [mk_iff] IsForm IsAutomorphic

/-- If `G.neg` takes `W.Γ` onto `S.Γ`, then `F ∘ G.neg` is a form of type `typeKernel l s`
on `W` exactly when `F` is a form of type `typeKernel l (-s)` on `S`. The quotient integrals
`∫ F ∂S.quotMeasure` and `∫ (F ∘ G.neg) ∂W.quotMeasure` agree. -/
lemma isForm_neg_iff_and_integral_neg (W : Space E n s) (S : Space E n (-s))
    (hΓ : ∀ g : G E s, G.neg g ∈ S.Γ ↔ g ∈ W.Γ) :
    (∀ (l : NumberField.InfinitePlace E → n → ℤ) (F : G E (-s) → ℂ),
      W.IsForm (FormKernel.ofHC l s) (fun g : G E s ↦ F (G.neg g)) ↔
        S.IsForm (FormKernel.ofHC l (-s)) F) ∧
    ∀ F : G E (-s) → ℂ,
      ∫ g : G E (-s), F g ∂S.quotMeasure = ∫ g : G E s, F (G.neg g) ∂W.quotMeasure := by
  -- `U (signMatrix (-s))` is the same subgroup as `U (signMatrix s)`, with the same Haar measure.
  have h_group : U (signMatrix s : Matrix n n ℂ) = U (signMatrix (-s)) := by simp [U]
  -- This is stated for any proof `h_mem` that the subgroups agree, as that proof changes below.
  have h_haar (h_mem : ∀ g : GL n ℂ, g ∈ U (signMatrix s) ↔ g ∈ U (signMatrix (-s))) :
      MeasurePreserving (Equiv.subtypeEquivRight h_mem : USign s ≃ USign (-s)) :=
    measurePreserving_haarU 1 1 (-1) _ (by simp) (by simp)
  -- Both claims hold by definition once the subgroup and its measure are identified. To see this,
  -- unfold the notions that mention `s` until it enters only through these two and the relation
  -- `s i = s j`, which is the same for `-s`. Some occurrences are in types, so `delta` is used.
  simp_rw [isForm_iff, isAutomorphic_iff, quotMeasure]
  generalize W.Γ = Γ' at *
  delta HasLevel realConv FormKernel.ofHC typeKernel dsKernel formalDegree dsCoeff
    blockDiagPart flenstedJensen kTypeNormSq lowestKType haarK maxCompactU G.neg USign G GInf
    measureSpaceU at *
  simp_rw [Pi.neg_apply, neg_inj]
  -- The group occurs in types, so it is made a variable `H` (with the instance proofs about it)
  -- before it is replaced by the group for `-s`; then `G.neg` is the identity.
  generalize_proofs at *
  generalize U (signMatrix s) = H, haarU (signMatrix s) = μ' at *
  subst h_group
  obtain rfl : S.Γ = Γ' := Subgroup.ext hΓ
  obtain rfl : μ' = haarU (signMatrix (-s)) := Measure.map_id.symm.trans (h_haar (by simp)).map_eq
  exact ⟨fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩

end UnitaryGroups.Space
namespace AutomorphicForm
end AutomorphicForm
