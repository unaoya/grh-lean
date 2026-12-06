module

public import KeyTheorems.GoodTwists.LiftRepresentations.LatticeMatrices
public import KeyTheorems.GoodTwists.LocalLoss.Basic

/-!
# Block diagonal lattices for a twisted main summand and the Tate twists

A trace identity identifies a representation with the direct sum of the twisted main summand
and the rank-one cyclotomic characters. The coordinates place these summands in a specified
order. For a family of representations, the construction uses the given lattice off the
members with the trace identity.

## Relation to the literature

Source: new. The construction applies conjugacy from equality of traces to the summands used
in Ribet's method.
-/

open ClassField CyclotomicTower MatrixAlgebra NumberFields PadicHodge Selmer

@[expose] public section


open Rows

namespace GoodTwists.Selmer

open Matrix Fintype Finset CoeffRing
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer

variable {p : ℕ} [ThePrime p]
  {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {Y n r : Type} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  {t : ℕ} {O : CoeffRing p}

omit [NumberField.IsCMField E] in
/-- The summand `e` of `summandRep T`, the family of a main summand `T` and `t` characters, is the
`1 × 1` matrix of the power `e` of the inverse cyclotomic character `cyclotomicInv`. -/
lemma summandRep_some_apply (T : Gal(Ω/E) →* Matrix r r O) (e : Fin t) (g : Gal(Ω/E)) :
    summandRep T (some e) g =
      of fun _ _ : SummandCoordIndex r (some e) ↦ cyclotomicInv p E O g ^ (e : ℕ) :=
  rfl

/-- The index set of a main summand and `t` characters, as a sum and as a family of summands. -/
def summandCoordIndexEquiv (r : Type) (t : ℕ) :
    r ⊕ Fin t ≃ Sigma (SummandCoordIndex r (t := t)) where
  toFun := Sum.elim (fun a ↦ ⟨none, a⟩) fun e ↦ ⟨some e, ()⟩
  invFun := Sigma.rec (Option.rec .inl fun e _ ↦ .inr e)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨_ | _, _⟩ <;> rfl

@[simp]
lemma summandCoordIndexEquiv_inl {r : Type} {t : ℕ} (a : r) :
    summandCoordIndexEquiv r t (Sum.inl a) = ⟨none, a⟩ := rfl

@[simp]
lemma summandCoordIndexEquiv_inr {r : Type} {t : ℕ} (e : Fin t) :
    summandCoordIndexEquiv r t (Sum.inr e) = ⟨some e, ()⟩ := rfl

omit [NumberField.IsCMField E] in
/-- The block diagonal sum of a main summand `T` and the `t` characters `cyclotomicInv ^ e` is the
matrix with `T g` and a diagonal matrix on the diagonal, reindexed by `summandCoordIndexEquiv`. -/
lemma blockDiagonal'_summandRep (T : Gal(Ω/E) →* Matrix r r O) (g : Gal(Ω/E)) :
    blockDiagonal' (fun i : Option (Fin t) ↦ summandRep T i g) =
      reindex (summandCoordIndexEquiv r t) (summandCoordIndexEquiv r t)
        (fromBlocks (T g) 0 0 (diagonal fun e : Fin t ↦ cyclotomicInv p E O g ^ e.val)) := by
  refine (reindex _ _).symm_apply_eq.1 ?_
  ext1 (_ | _) (_ | _) <;>
    simp [Matrix.blockDiagonal', summandRep_some_apply, diagonal] <;> rfl

/-- Put `ψ' R₀` on the main diagonal block and `cyclotomicInv ^ e` on the one-dimensional
block of each `e : Fin t`. The equivalence `ϵ` places these blocks in the coordinates of `n`. -/
noncomputable def blockDiagonalLattice (R₀ : Gal(Ω/E) →* Matrix r r O) (ψ' : Gal(Ω/E) →* O)
    (ϵ : Sigma (SummandCoordIndex r (t := t)) ≃ n) : Gal(Ω/E) →* Matrix n n O :=
  ((reindexAlgEquiv O O ϵ).toAlgHom.comp blockDiagonalAlgHom).toMonoidHom.comp
    (.pi (summandRep (twistRep (.id O) ψ' R₀)))

omit [NumberField.IsCMField E] in
/-- At `g` the assembled lattice is the block diagonal matrix of `(ψ' R₀) g` and the
scalars `cyclotomicInv g ^ e`, reindexed by `ϵ` on both sides. -/
lemma blockDiagonalLattice_apply (R₀ : Gal(Ω/E) →* Matrix r r O) (ψ' : Gal(Ω/E) →* O)
    (ϵ : Sigma (SummandCoordIndex r (t := t)) ≃ n) (g : Gal(Ω/E)) :
    blockDiagonalLattice R₀ ψ' ϵ g = reindex ϵ ϵ
      (blockDiagonal' fun i : Option (Fin t) ↦ summandRep (twistRep (.id O) ψ' R₀) i g) := rfl

omit [NumberField.IsCMField E] in
/-- Let the trace form be non-degenerate on the span of the image of `R'` (`IsTraceNondeg`). Let
`R'` have the trace of the twisted main summand `ψ R` plus the characters `O(-e)`, `e < t`, and let
the twisted lattice `ψ' R₀` span all matrices over `O`. Then `R'` has a lattice that is block
diagonal with summands `ψ' R₀` and the characters (`summandRep`), the summands being placed by
`ϵ`. -/
lemma blockDiagonalLattice_spec {ψ : Gal(Ω/E) →* PadicAlgCl p} {R : GalRep p E r}
    {R' : GalRep p E n} (hR' : IsTraceNondeg R')
    (h_trace : ∀ g : Gal(Ω/E), (R' g).val.trace =
      ψ g * (R g).val.trace + ∑ e ∈ range t, cyclotomicInv p E (PadicAlgCl p) g ^ e)
    {R₀ : Gal(Ω/E) →* Matrix r r O} (hR₀ : IsLatticeIn R R₀) {ψ' : Gal(Ω/E) →* O}
    (hψ' : ∀ g : Gal(Ω/E), ψ' g = ψ g)
    (h_span : Submodule.span O (.range (twistRep (.id O) ψ' R₀)) = ⊤)
    (ϵ : Sigma (SummandCoordIndex r (t := t)) ≃ n) :
    IsLatticeIn R' (blockDiagonalLattice R₀ ψ' ϵ) := by
  set T : Gal(Ω/E) →* Matrix r r O := twistRep (.id O) ψ' R₀
  -- `Φ` puts a family of blocks along the diagonal; `ρ` is the family of summands over `ℚ̄_p`
  let Φ (A : Type) [CommRing A] := (reindexAlgEquiv A A ϵ).toAlgHom.comp blockDiagonalAlgHom
  let ρ : Gal(Ω/E) →* ∀ i : Option (Fin t),
      Matrix (SummandCoordIndex r i) (SummandCoordIndex r i) (PadicAlgCl p) :=
    .pi fun i ↦ O.1.val.mapMatrix.toMonoidHom.comp (summandRep T i)
  have h_semi : HasSemiprimeSpan (PadicAlgCl p) ρ := by
    intro y _ hy
    ext (_ | e) a b
    · -- on `T`, `y M y = 0` extends from `M = T g` to all matrices `M`; take an elementary one
      have h_all : LinearMap.mulLeftRight O (y none, y none) ∘ₗ
          (Algebra.linearMap O (PadicAlgCl p)).mapMatrix = 0 :=
        LinearMap.ext_on_range h_span fun g ↦ congrFun (hy g) none
      simpa [mul_apply, single_apply, ite_and] using
        congrFun₂ (LinearMap.congr_fun h_all (.single b a 1)) a b
    · -- on a character, `y * y = 0` is an equation between numbers
      let y_e : Matrix Unit Unit (PadicAlgCl p) := y (some e)
      have h_sq_all : y * y = 0 := by simpa using hy 1
      have h_sq : y_e * y_e = 0 := congrFun h_sq_all (some e)
      have h_entry : y_e () () * y_e () () = 0 := by simpa [mul_apply] using congrFun₂ h_sq () ()
      exact mul_self_eq_zero.1 h_entry
  -- both traces are the sum of the traces of the summands
  have h_trace_main (g : Gal(Ω/E)) : (ρ g none).trace = ψ g * (R g).val.trace := by
    change ((T g).map O.1.val).trace = _
    rw [← hR₀.trace_eq, ← hψ']
    simp [T, twistRep, trace, mul_sum]
  have h_trace_char (g : Gal(Ω/E)) (e : Fin t) :
      (ρ g (some e)).trace = cyclotomicInv p E (PadicAlgCl p) g ^ e.val := by
    change ((summandRep T (some e) g).map O.1.val).trace = _
    rw [summandRep_some_apply]
    simp [trace, cyclotomicInv]
    simp! [map_pow, inv_pow]
  have h_trace_eq (g : Gal(Ω/E)) : (R' g).val.trace = (Φ (PadicAlgCl p) (ρ g)).trace := calc
    _ = ∑ i : Option (Fin t), (ρ g i).trace := by
      simp only [h_trace, sum_range, Fintype.sum_option, h_trace_main, h_trace_char]
    _ = _ := by simp [Φ, trace, ← ϵ.sum_comp, Fintype.sum_sigma]
  -- equal traces make `R'` conjugate to `Φ ρ`, which has entries in `O`
  obtain ⟨Z, hZ⟩ := hR'.exists_conj_of_trace_eq ρ (Φ _) h_semi h_trace_eq
  refine ⟨Z, fun g ↦ ?_⟩
  have h_map : (Φ O fun i ↦ summandRep T i g).map O.1.val = Φ (PadicAlgCl p) (ρ g) := by
    change _ = Φ (PadicAlgCl p) fun i ↦ (summandRep T i g).map O.1.val
    simp [Φ, ← submatrix_map, blockDiagonal'_map]
  change _ = (Φ O fun i ↦ summandRep T i g).map O.1.val
  rw [h_map]
  simp [hZ, mul_assoc]

open Classical in
/-- Use the assembled block lattice on `𝓧` and the given fallback lattice elsewhere. -/
noncomputable def blockDiagonalLatticeFamily {𝓧 : Set Y}
    (R₀ : 𝓧 → Gal(Ω/E) →* Matrix r r O) (ψ' : 𝓧 → Gal(Ω/E) →* O)
    (ϵ : Sigma (SummandCoordIndex r (t := t)) ≃ n) (fallback : Y → Gal(Ω/E) →* Matrix n n O)
    (x : Y) : Gal(Ω/E) →* Matrix n n O :=
  if hx : x ∈ 𝓧 then blockDiagonalLattice (R₀ ⟨x, hx⟩) (ψ' ⟨x, hx⟩) ϵ else fallback x

omit [NumberField.IsCMField E] in
/-- Let the representations `u x`, indexed by the type `Y`, have non-degenerate trace form
(`IsTraceNondeg`) and have lattices over `O`, and for `x ∈ 𝓧` let the trace of `u x` be that of the
twisted main summand `ψ (R x)` plus the characters `O(-e)`, `e < t`, where the twisted lattice
`ψ' x R₀ x` spans all matrices. Then there are lattices in all these representations that, for
`x ∈ 𝓧`, are block diagonal with the twisted lattice of the main summand and the characters. -/
lemma blockDiagonalLatticeFamily_spec {u : Y → GalRep p E n}
    (hu : ∀ x : Y, IsTraceNondeg (u x))
    (fallback : Y → Gal(Ω/E) →* Matrix n n O)
    (h_lat : ∀ x : Y, IsLatticeIn (u x) (fallback x))
    {ψ : Gal(Ω/E) →* PadicAlgCl p} {𝓧 : Set Y} {R : 𝓧 → GalRep p E r}
    (h_trace : ∀ (x : 𝓧) (g : Gal(Ω/E)), (u x g).val.trace =
      ψ g * (R x g).val.trace + ∑ e ∈ range t, cyclotomicInv p E (PadicAlgCl p) g ^ e)
    {R₀ : 𝓧 → Gal(Ω/E) →* Matrix r r O} (hR₀ : ∀ x : 𝓧, IsLatticeIn (R x) (R₀ x))
    {ψ' : 𝓧 → Gal(Ω/E) →* O} (hψ' : ∀ (x : 𝓧) (g : Gal(Ω/E)), ψ' x g = ψ g)
    (h_span : ∀ x : 𝓧, Submodule.span O (.range (twistRep (.id O) (ψ' x) (R₀ x))) = ⊤)
    (ϵ : Sigma (SummandCoordIndex r (t := t)) ≃ n) :
    let u' := blockDiagonalLatticeFamily R₀ ψ' ϵ fallback
    (∀ x : Y, IsLatticeIn (u x) (u' x)) ∧
      ∀ (x : 𝓧) (g : Gal(Ω/E)), u' x g = reindex ϵ ϵ (blockDiagonal'
        fun i : Option (Fin t) ↦ summandRep (twistRep (.id O) (ψ' x) (R₀ x)) i g) := by
  classical
  intro u'
  refine ⟨fun x ↦ ?_, fun x g ↦ ?_⟩
  · by_cases hx : x ∈ 𝓧
    · simpa only [u', blockDiagonalLatticeFamily, dite_eq_left hx] using
        blockDiagonalLattice_spec (hu x) (h_trace ⟨x, hx⟩) (hR₀ ⟨x, hx⟩)
          (hψ' ⟨x, hx⟩) (h_span ⟨x, hx⟩) ϵ
    · simpa only [u', blockDiagonalLatticeFamily, dite_eq_right hx] using h_lat x
  · simpa only [u', blockDiagonalLatticeFamily, dite_eq_left x.prop] using
      blockDiagonalLattice_apply (R₀ x) (ψ' x) ϵ g

end GoodTwists.Selmer
