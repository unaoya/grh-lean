module

public import Lib.Adelic.AutomorphicForms.HeckeEigenforms
public import Lib.Weil.DualPair.FiniteAction

/-!
# Central translation and dimension of algebraic level forms
-/

@[expose] public section

noncomputable section

namespace New

open NumberField Finset Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

/-- The representation of the norm-one finite adeles, acting by translation by scalar matrices,
on algebraic forms of weight (κ, e) on which J acts through χ. -/
def algFormCentralRep {J : Subgroup (Gf E n)} {χ : J →* ℂ} :
    Representation ℂ (unitary (𝔸f E)) (levelSpace (algFormRep κ e) J χ) :=
  Representation.subrepresentation ((algFormRep κ e).comp (scalarFin n))
    (levelSpace (algFormRep κ e) J χ) fun _ _ hφ ↦ map_mem_levelSpace_of_commute hφ fun k ↦
      (Seesaw.commute_scalarFin k.1).symm.map (algFormRep κ e)

/-- For `φ` in the level space of `algFormRep κ e` for `J` and `χ`, the form underlying
`algFormCentralRep z φ` is `φ` right-translated by the scalar matrix `scalarFin n z` under
`algFormRep κ e`. -/
lemma coe_algFormCentralRep_apply {J : Subgroup (Gf E n)} {χ : J →* ℂ} (z : unitary (𝔸f E))
    (φ : levelSpace (algFormRep κ e) J χ) :
    (algFormCentralRep z φ).val = algFormRep κ e (scalarFin n z) φ.val :=
  rfl

/-- For levels `K' ≤ K` such that `classAut stdRatPoints K g` and `classAut stdRatPoints K' g` are
trivial for every `g`, the dimension of `levelSpace (algFormRep κ e) K'` is `[K : K']` times the
dimension of `levelSpace (algFormRep κ e) K`. -/
lemma relIndex_mul_finrank_levelSpace {K K' : Subgroup (Gf E n)} [IsLevel K] [IsLevel K']
    (h_le : K' ≤ K) (K_free : ∀ g : Gf E n, classAut stdRatPoints K g = ⊥)
    (K'_free : ∀ g : Gf E n, classAut stdRatPoints K' g = ⊥) :
    (K'.relIndex K : ℝ) * Module.finrank ℂ (levelSpace (algFormRep κ e) K) =
      Module.finrank ℂ (levelSpace (algFormRep κ e) K') := by
  -- At a free level the dimension is the number of classes times the dimension of the weight,
  -- and the number of classes is multiplied by the index (`classSum_one_of_le`).
  simp only [Space.finrank_levelSpace_formTranslation (stdSpace E n) (κ, e) 1 K_free,
    Space.finrank_levelSpace_formTranslation (stdSpace E n) (κ, e) 1 K'_free,
    Nat.cast_mul, mul_assoc, card_classes_eq_classSum K_free, card_classes_eq_classSum K'_free,
    classSum_one_of_le h_le]

end New

end
