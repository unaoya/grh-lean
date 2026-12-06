module

public import NumberTheory.CyclotomicTower.Setting.Parameters.FieldsAndPlaces

/-!
# The action on infinite places of the cyclotomic CM field

An automorphism of `ℂ` over `K` acts on the chosen embeddings of `E` over `K`.
`placePerm` is multiplication by the place of the image of the identity embedding.
-/

open ClassField CyclotomicTower Existence MatrixAlgebra NumberFields

@[expose] public section


noncomputable section

namespace CyclotomicTower.Parameters

/-!
## Action of automorphisms of ℂ over K on the infinite places of E

An automorphism `σ` of `ℂ` over `K` permutes the embeddings `Φ v` of `E = P.E s` over `K`, which are
indexed by the infinite places `v`.
-/

/-- For an automorphism `σ` of `ℂ` over `K`, the permutation of the infinite places of `E = P.E s`
given by multiplication by the place of the embedding `σ ∘ Φ 1`. Here `Φ v : E →+* ℂ` is the
embedding over `K` chosen at the place `v`, and the places carry the group structure of
`Gal(E/K)` (that of `P.Φ s`). -/
noncomputable def placePerm {P : Parameters} (s : ℕ) (σ : Gal(ℂ/K P)) :
    Equiv.Perm (NumberField.InfinitePlace (P.E s)) :=
  Equiv.mulLeft (NumberField.InfinitePlace.mk (RingHom.comp σ (Φ 1)) : P.Φ s)

lemma placePerm_apply {P : Parameters} {s : ℕ} (σ : Gal(ℂ/P.K)) (v : P.Φ s) :
    placePerm s σ v = (NumberField.InfinitePlace.mk (RingHom.comp σ (Φ 1)) : P.Φ s) * v := rfl

/-- An automorphism `σ` of `ℂ` over `K` carries the embedding `Φ v : E →+* ℂ` chosen at the infinite
place `v` of `E = P.E s` to the embedding chosen at the place `placePerm s σ v`. -/
lemma apply_Phi_eq_Phi_placePerm {P : Parameters} {s : ℕ} {σ : Gal(ℂ/P.K)}
    (v : NumberField.InfinitePlace (P.E s)) (x : P.E s) :
    σ (Φ v x) = Φ (placePerm (P := P) s σ v) x := by
  -- `σ ∘ Φ 1` is an embedding over `K`, so it is `Φ` of the place `v₀` that it induces.
  let φ : P.E s →ₐ[P.K] ℂ := .comp σ ⟨Φ 1, by simp⟩
  let v₀ : P.Φ s := .mk (RingHom.comp σ (Φ 1))
  have h_emb : (⟨Φ v₀, by simp⟩ : P.E s →ₐ[P.K] ℂ) = φ := P.algHom_eq_of_mk_eq s (mk_Φ v₀)
  have h_apply (y : P.E s) : Φ v₀ y = σ (Φ 1 y) := DFunLike.congr_fun h_emb y
  rw [placePerm_apply, phi_mul, h_apply, ← phi_mul, one_mul]

end CyclotomicTower.Parameters

end
