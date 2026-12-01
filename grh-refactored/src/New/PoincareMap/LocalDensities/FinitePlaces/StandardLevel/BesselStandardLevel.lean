module

public import New.PoincareMap.BesselFunctions.Basic.BesselBasic

/-!
# Unimodularity of the middle Gram matrix

The middle Gram matrix of the lattice is unimodular over the subring
when its parameter lies in the subring and is fixed by conjugation.
-/

@[expose] public section

namespace New

open Matrix Fin Sum Floors Finset

variable {A : Type _} [CommRing A] {R : Subring A}

/-- Let `R` be a subring of `A` and let `N ∈ R` be fixed by the involution. Then
`latticeMiddleGram 𝔰 N`, the Gram matrix of the middle space `X₀ ⊕ A z` in the lattice basis, is
hermitian and lies in `GL(R)`. -/
lemma isUnimodular_latticeMiddleGram [StarRing A] (𝔰 : Shape) {N : A} (hN : N ∈ R ∧ star N = N) :
    IsUnimodular R (latticeMiddleGram 𝔰 N) := by
  -- the inverse is the same matrix for `N = 0` with `N` put at the diagonal place `(k₀, k₀)`
  let inv : Matrix 𝔰.MiddleIndex 𝔰.MiddleIndex A :=
    latticeMiddleGram 𝔰 0 + diagonal (Pi.single (inl 𝔰.k₀) N)
  have h_inv : latticeMiddleGram 𝔰 N * inv = 1 := by
    aesop (add simp [inv, latticeMiddleGram, mul_apply, diagonal, Matrix.one_apply])
  -- hermitian, as `N` is fixed by `star`; the entries of both matrices are `0`, `±1`, `±N`
  have h_herm : (latticeMiddleGram 𝔰 N)ᴴ = latticeMiddleGram 𝔰 N := by
    aesop (add simp [latticeMiddleGram, diagonal])
  have h_mem (a b : 𝔰.MiddleIndex) : latticeMiddleGram 𝔰 N a b ∈ R ∧ inv a b ∈ R := by
    aesop (add simp [inv, latticeMiddleGram, diagonal])
  let u : GL 𝔰.MiddleIndex A := ⟨latticeMiddleGram 𝔰 N, inv, h_inv, mul_eq_one_comm.1 h_inv⟩
  exact ⟨h_herm, u, mem_intGL.2 ⟨fun a b ↦ (h_mem a b).1, fun a b ↦ (h_mem a b).2⟩, rfl⟩

end New
