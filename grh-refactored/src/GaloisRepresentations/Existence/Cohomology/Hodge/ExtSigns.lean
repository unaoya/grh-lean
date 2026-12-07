module

public import GaloisRepresentations.Existence.Cohomology.Hodge.CupProduct
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyAsExt
public import GaloisRepresentations.Existence.Cohomology.Etale.CohomologyFunctoriality

/-!
# The sign rule for connecting classes in total Ext

The two connecting maps associated with a short exact sequence of functors
anticommute, with sign `(-1)^a` on classes of degree `a`.
-/

open Existence FormalSeries MatrixAlgebra

@[expose] public section

namespace Existence.Variety
open FormalSeries.Variety

open CategoryTheory Limits Abelian.Ext AddCommGrpCat ShortComplex LinearMap TotalH pushout

variable {C : Type 1} [Category C] {F G : AbFunctor C}

set_option backward.isDefEq.respectTransparency false

/-! ### The sign rule for connecting classes -/

/-- Let `S` be a short exact sequence of functors, `α : A ⟶ B` a monomorphism, and `a : S.X₁ ⟶ A`,
`b : S.X₂ ⟶ B` with `a ≫ α = S.f ≫ b`. Then there is a map `c : S.X₃ ⟶ cokernel α` that
commutes with the quotient maps, and the class of `S` followed by `a` is `c` followed by the class
of the sequence `A → B → cokernel α`. -/
lemma exists_cokernel_map_extClass {S : ShortComplex (AbFunctor C)} (hS : S.ShortExact)
    {A B : AbFunctor C} (α : A ⟶ B) [Mono α] (a : S.X₁ ⟶ A) (b : S.X₂ ⟶ B)
    (h_square : a ≫ α = S.f ≫ b) :
    ∃ c : S.X₃ ⟶ cokernel α,
      S.g ≫ c = b ≫ cokernel.π α ∧
      hS.extClass.comp (mk₀ a) (add_zero 1) =
        (mk₀ c).comp (ShortExact.mk (exact_cokernel α)).extClass (zero_add 1) := by
  have hS_epi : Epi S.g := hS.epi_g
  -- `S.f ≫ b = a ≫ α` dies in the cokernel of `α`
  obtain ⟨c, hc⟩ := hS.exact.desc' (b ≫ cokernel.π α) (by simp [← reassoc_of% h_square])
  exact ⟨c, hc, hS.extClass_naturality ⟨exact_cokernel α⟩ ⟨a, b, c, h_square, hc.symm⟩⟩

/-- Let `0 → Ψ K → Ξ K → Φ K → 0` (maps `i`, `p`) be short exact for every `K`, with `Φ`, `Ψ`
exact and `Ξ` additive, and let `T` be a short exact sequence of functors. In the 3 × 3 diagram
with these rows for the three terms of `T`, the two composites of connecting classes from
`Φ T.X₃` to `Ψ T.X₁` in `Ext²` differ by a sign. -/
lemma extClass_anticomm {Ψ Ξ Φ : AbFunctor C ⥤ AbFunctor C} [IsExactFunctor Φ] [IsExactFunctor Ψ]
    [Ξ.Additive] {i : Ψ ⟶ Ξ} {p : Ξ ⟶ Φ} {hw_zero : ∀ K : AbFunctor C, i.app K ≫ p.app K = 0}
    (h_row : ∀ K : AbFunctor C, ShortExact ⟨i.app K, p.app K, hw_zero K⟩)
    {T : ShortComplex (AbFunctor C)} (hT : T.ShortExact) :
    (hT.map_of_exact Φ).extClass.comp (h_row T.X₁).extClass (rfl : 1 + 1 = 2) =
      -(h_row T.X₃).extClass.comp (hT.map_of_exact Ψ).extClass rfl := by
  have h_mono (K : AbFunctor C) : Mono (i.app K) := (h_row K).mono_f
  have h_epi (K : AbFunctor C) : Epi (p.app K) := (h_row K).epi_g
  have hT_mono : Mono T.f := hT.mono_f
  -- Both classes that end in `Ψ.obj T.X₁` are pulled back from the class of the diagonal
  -- monomorphism `α`, along maps `u` and `v` to its cokernel.
  let α : Ψ.obj T.X₁ ⟶ Ξ.obj T.X₂ := Ψ.map T.f ≫ i.app T.X₂
  obtain ⟨u, hu : p.app T.X₁ ≫ u = Ξ.map T.f ≫ cokernel.π α, hu_class⟩ :=
    exists_cokernel_map_extClass (h_row T.X₁) α (𝟙 _) (Ξ.map T.f) (by simp [α])
  obtain ⟨v, hv : Ψ.map T.g ≫ v = i.app T.X₂ ≫ cokernel.π α, hv_class⟩ :=
    exists_cokernel_map_extClass (hT.map_of_exact Ψ) α (𝟙 _) (i.app T.X₂) (Category.id_comp α)
  -- Push the row at `T.X₃` out along `v`; this compares its class with that of `inl`.
  obtain ⟨c, hc : p.app T.X₃ ≫ c = inr v (i.app T.X₃) ≫ cokernel.π (inl v (i.app T.X₃)),
      hc_class⟩ :=
    exists_cokernel_map_extClass (h_row T.X₃) (inl v (i.app T.X₃)) v (inr v (i.app T.X₃)) condition
  -- The column of `Φ` maps to the same pushed-out sequence, by `u`, `b` and `-c`. The sign comes
  -- from the difference that defines `b`.
  have h_desc : i.app T.X₂ ≫ (cokernel.π α ≫ pushout.inl v (i.app T.X₃) -
      Ξ.map T.g ≫ pushout.inr v (i.app T.X₃)) = 0 := by
    simp [← reassoc_of% hv, condition]
  obtain ⟨b, hb⟩ : ∃ b : Φ.obj T.X₂ ⟶ pushout v (i.app T.X₃), p.app T.X₂ ≫ b =
      cokernel.π α ≫ pushout.inl v (i.app T.X₃) - Ξ.map T.g ≫ pushout.inr v (i.app T.X₃) :=
    (h_row T.X₂).exact.desc' _ h_desc
  have h_left : u ≫ pushout.inl v (i.app T.X₃) = Φ.map T.f ≫ b := by
    simp [← cancel_epi (p.app _), ← p.naturality_assoc, hb, reassoc_of% hu, ← Ξ.map_comp_assoc]
  have h_right : b ≫ cokernel.π (pushout.inl v (i.app T.X₃)) = Φ.map T.g ≫ (-c) := by
    simp [← cancel_epi (p.app _), ← p.naturality_assoc, hc, reassoc_of% hb]
  have h_column : (hT.map_of_exact Φ).extClass.comp (mk₀ u) (add_zero 1) =
      (mk₀ (-c)).comp (ShortExact.mk (exact_cokernel (pushout.inl v (i.app T.X₃)))).extClass
        (zero_add 1) :=
    (hT.map_of_exact Φ).extClass_naturality ⟨exact_cokernel _⟩ ⟨u, b, -c, h_left, h_right⟩
  -- With `ε`, `ε'` the classes of `α` and `inl`, both sides are `-c` followed by `ε'` and `ε`.
  -- Write the two classes through `α` as `u`, `v` followed by `ε`, then move `-c` across.
  rw [comp_mk₀_id] at hu_class hv_class
  rw [hu_class, hv_class]
  simp [← comp_assoc_of_second_deg_zero, h_column, hc_class]

/-- Let `Φ`, `Ψ` be exact functors and `Ξ` an additive functor to `AbFunctor C`, with natural maps
`i : Ψ ⟶ Ξ` and `p : Ξ ⟶ Φ` such that `0 → ΨK → ΞK → ΦK → 0` is short exact for every `K`. For `x`
in `Ext^a(F,G)`, `Φ(x)` followed by the extension class at `G` equals `(−1)^a` times the extension
class at `F` followed by `Ψ(x)`, in total Ext. -/
lemma TotalH.extClass_sign_comm {Ψ Ξ Φ : (C ⥤ Ab) ⥤ AbFunctor C} [IsExactFunctor Φ]
    [IsExactFunctor Ψ] [Ξ.Additive] {i : Ψ ⟶ Ξ} {p : Ξ ⟶ Φ}
    {hw_zero : ∀ K : C ⥤ Ab, i.app K ≫ p.app K = 0}
    (h_row : ∀ K : C ⥤ Ab, ShortExact ⟨i.app K, p.app K, hw_zero K⟩) {a : ℕ} (x : H F G a) :
    comp (map Φ (DirectSum.of (H F G) a x)) (h_row G).extClass.toTotalH =
      (-1) ^ a • comp (h_row F).extClass.toTotalH (map Ψ x.toTotalH) := by
  -- Induction on the degree: `x` is a map `f`, or a class followed by the class of a short
  -- exact sequence `T`. In degree zero the claim is the naturality of the rows in `f`.
  induction x with
  | h₀ G f =>
    have h_nat : (h_row F).extClass.comp (mk₀ (Ψ.map f)) (add_zero 1) =
        (mk₀ (Φ.map f)).comp (h_row G).extClass (zero_add 1) :=
      (h_row F).extClass_naturality (h_row G)
        ⟨Ψ.map f, Ξ.map f, Φ.map f, i.naturality f, p.naturality f⟩
    simp [comp_of, h_nat, mapExactFunctor_mk₀]
  | h T hT n x ih =>
    -- compose `ih` with the class of `Ψ T`; passing the class of `T` costs one more sign
    calc comp (map Φ (DirectSum.of (H F T.X₁) (n + 1) (x.comp hT.extClass rfl)))
          (h_row T.X₁).extClass.toTotalH
        = comp (map Φ (DirectSum.of (H F T.X₃) n x))
            (comp (h_row T.X₃).extClass.toTotalH (-map Ψ hT.extClass.toTotalH)) := by
          -- `extClass_anticomm` for `T`, in the total Ext groups
          have h_anti :
              comp (map Φ (DirectSum.of (H T.X₃ T.X₁) 1 hT.extClass))
                  (h_row T.X₁).extClass.toTotalH =
                -comp (h_row T.X₃).extClass.toTotalH (map Ψ hT.extClass.toTotalH) := by
            simp [comp_of, mapExactFunctor_extClass, extClass_anticomm h_row hT]
          simp only [← comp_of, map_comp, comp_assoc, h_anti, map_neg]
      _ = comp ((-1) ^ n • comp (h_row F).extClass.toTotalH (map Ψ x.toTotalH))
            (-map Ψ hT.extClass.toTotalH) := comp_assoc_of_eq ih _
      _ = (-1) ^ (n + 1) • comp (h_row F).extClass.toTotalH
            (map Ψ (x.comp hT.extClass rfl).toTotalH) := by
          simp [← comp_of, map_comp, pow_add, comp_assoc]

end Existence.Variety
