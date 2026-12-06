module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.RealConvolution
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.OrbitalUnfolding
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings

/-!
# Vanishing of Poincaré periods under Petersson orthogonality

The translated type coefficients and the level indicator define a Poincaré kernel.
Its period against a function vanishes under Petersson orthogonality to
restrictions of forms of the given type and level.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm DiscreteSeries MatrixAlgebra MeasureTheory NumberField NumberFields
  UnitaryGroups

@[expose] public section


noncomputable section

open ComplexConjugate Finset Fintype Matrix Set

namespace AutomorphicForm

/-- The conjugated type coefficients with a translation on either side. -/
def translatedTypeCoefficient {E : Type*} {n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] (l : NumberField.InfinitePlace E → HCParam s)
    (α ω g : GInf E s) : ℂ :=
  ∏ w : NumberField.InfinitePlace E, conj ((l w).dsCoeff ((α w)⁻¹ * g w * ω w : USign s))

/-- The real coefficient times the indicator of the finite level. -/
def poincareLevelKernel {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] (φ : GInf E s → ℂ) (K : Subgroup (Gf E n)) (g : G E s) : ℂ :=
  φ g.1 * indicator K 1 g.2

/-- The identity translates give the type kernel after multiplication by the formal degrees. -/
lemma typeKernel_eq_formalDegreeProduct_mul_translatedTypeCoefficient {E n : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    (l : NumberField.InfinitePlace E → HCParam s) (g : GInf E s) :
    typeKernel l s g =
      (∏ w : NumberField.InfinitePlace E, ((l w).formalDegree : ℂ)) *
        translatedTypeCoefficient l 1 1 g := by
  simp [typeKernel, dsKernel, translatedTypeCoefficient, Finset.prod_mul_distrib]

end AutomorphicForm

namespace UnitaryGroups.Space

/-- Petersson orthogonality to restrictions of the level space forces the
period of its Poincaré kernel to vanish. -/
lemma poincareLevelKernel_period_eq_zero_of_petersson_orthogonal
    {E n : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} {V : Space E n s} {A : ℕ}
    {l' : NumberField.InfinitePlace E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hA : 8 * (card n + 1) ^ 2 < A)
    (h_gap' : ∀ w : NumberField.InfinitePlace E, (l' w).HasLargeGap (2 * A))
    {ω : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))} {y : G E s → ℂ}
    {K : Subgroup (Gf E (n ⊕ Unit))} [IsLevel K]
    (h_orth : ∀ φ ∈ levelSpace
        ((V.sum (signedSpace E (1 : Unit → ℤˣ))).formRep (FormKernel.ofHC l' (s ⊕ᵥ 1))) K,
      V.petersson y (fun x : G E s ↦ φ (G.sum (x, (1 : G E (1 : Unit → ℤˣ))) * (ω, 1))) = 0)
    (x : G E s) (α : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))) :
    ∫ h : G E s, ∑' γ : (V.sum (signedSpace E (1 : Unit → ℤˣ))).Γ,
      poincareLevelKernel (translatedTypeCoefficient l' α ω) K
        ((G.sum (x, (1 : G E (1 : Unit → ℤˣ))))⁻¹ * γ * G.sum (h, (1 : G E (1 : Unit → ℤˣ)))) * y h ∂V.quotMeasure = 0 := by
  -- The Poincaré series is, up to the nonzero formal degrees, the conjugate of the value at
  -- a translate of `h ⊕ 1` of a form `Q` of type `l'` and level `K` on `Z`.
  -- The decay of the coefficient gives convergence to a form.
  let Z : Space E (n ⊕ Unit) (s ⊕ᵥ 1) := V.sum (signedSpace E 1)
  let term (γ : Z.Γ) (h : G E s) : ℂ :=
    poincareLevelKernel (translatedTypeCoefficient l' α ω) K
      ((G.sum (x, (1 : G E (1 : Unit → ℤˣ))))⁻¹ * γ.val * G.sum (h, (1 : G E (1 : Unit → ℤˣ))))
  let deg : ℂ := ∏ w, (l' w).formalDegree
  have deg_ne : deg ≠ 0 := by simp [deg, prod_ne_zero_iff, (formalDegree_pos (h_gap' _)).ne']
  have h_order : 8 * card (n ⊕ Unit) ^ 2 < 2 * A := by grind [card_sum, card_unit]
  let centreInv : G E (s ⊕ᵥ 1) := (G.sum (x, (1 : G E (1 : Unit → ℤˣ))) * (α, 1))⁻¹
  obtain ⟨Q, hQ⟩ : ∃ Q : levelSpace (Z.formRep (typeKernel l' (s ⊕ᵥ 1))) K,
      ∀ g : G E (s ⊕ᵥ 1), conj (Q.val g) = ∑' γ : Z.Γ,
        typeKernel l' (s ⊕ᵥ 1) (centreInv * γ * g).1 * Set.indicator K 1 (centreInv * γ * g).2 :=
    Z.exists_kernel_form h_order (isCuspKernel_typeKernel h_gap') centreInv K
  have conj_Q (h : G E s) :
      conj (Q.val (G.sum (h, (1 : G E (1 : Unit → ℤˣ))) * (ω, 1))) = deg * ∑' γ : Z.Γ, term γ h := by
    rw [hQ, ← tsum_mul_left]
    congr! 2 with γ
    simp [term, deg, centreInv, poincareLevelKernel, translatedTypeCoefficient,
      typeKernel_eq_formalDegreeProduct_mul_translatedTypeCoefficient, mul_assoc]
  refine (mul_eq_zero_iff_left deg_ne).1 ?_
  calc deg * ∫ h : G E s, ∑' γ : Z.Γ, term γ h * y h ∂V.quotMeasure
    _ = V.petersson
        (fun h : G E s ↦ Q.val (G.sum (h, (1 : G E (1 : Unit → ℤˣ))) * (ω, 1))) y := by
      simp_rw [petersson, conj_Q, tsum_mul_right, ← integral_const_mul, mul_assoc]
    _ = 0 := by rw [← conj_petersson, h_orth Q.val Q.prop, map_zero]

end UnitaryGroups.Space

end
