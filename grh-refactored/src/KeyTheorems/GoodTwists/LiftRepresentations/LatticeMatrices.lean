module

public import GaloisRepresentations.Selmer.GaloisRep.Pseudocharacter.SemisimpleRepresentations

/-!
# Matrices of a lattice in a Galois representation

Entry inclusion followed by conjugation identifies a representation on a lattice with its
extension to the algebraic closure. This gives its continuity, determinant and trace.

## Relation to the literature

Source: undetermined. General facts on the matrices of a lattice in a Galois representation; no
reference is recorded here.
-/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields PadicHodge Selmer

namespace GoodTwists.Selmer
end GoodTwists.Selmer
namespace Selmer.IsLatticeIn
end Selmer.IsLatticeIn
namespace GoodTwists.Selmer
end GoodTwists.Selmer

@[expose] public section


open Rows


namespace GoodTwists
namespace Selmer
open MatrixAlgebra.Selmer NumberFields.Selmer Selmer
end GoodTwists.Selmer
namespace Selmer.IsLatticeIn
open Selmer
end Selmer.IsLatticeIn
namespace GoodTwists.Selmer
end Selmer
end GoodTwists

namespace GoodTwists
namespace Selmer
open MatrixAlgebra.Selmer NumberFields.Selmer Selmer

open Matrix Topology

variable {p : ℕ} [ThePrime p] {O : CoeffRing p} {G : Type} [Group G]
  {n : Type} [Fintype n] [DecidableEq n]
  {R : G →* GL n (PadicAlgCl p)} {u : G →* Matrix n n O}

/-- If `q = ConjAct.ofConjAct Q`, the map sends a matrix `A` to `q * A.map O.val.val * q⁻¹`. -/
noncomputable def latticeMatrixMap (Q : ConjAct (GL n (PadicAlgCl p))) :
    Matrix n n O →ₐ[O] Matrix n n (PadicAlgCl p) :=
  (MulSemiringAction.toAlgHom O _ Q).comp (Algebra.ofId O (PadicAlgCl p)).mapMatrix

/-- If `Q⁻¹ • R g = (u g).map O.val.val`, the injective map sends `u g` to `R g`.
For every `A` over `O`, its image has determinant `A.det.val` and trace `A.trace.val`. -/
lemma latticeMatrixMap_spec (Q : ConjAct (GL n (PadicAlgCl p)))
    (hQ : ∀ g : G, Q⁻¹ • (R g).val = (u g).map O.val.val) :
    Function.Injective (latticeMatrixMap (O := O) Q) ∧
      (∀ g : G, latticeMatrixMap Q (u g) = R g) ∧
      ∀ A : Matrix n n O, (latticeMatrixMap Q A).det = A.det.val ∧
        (latticeMatrixMap Q A).trace = A.trace.val := by
  refine ⟨(MulAction.injective Q).comp (map_injective Subtype.coe_injective),
    fun g ↦ (eq_inv_smul_iff (g := Q)).1 (hQ g).symm, fun A ↦ ?_⟩
  let q : GL n (PadicAlgCl p) := ConjAct.ofConjAct Q
  change (q.val * A.map O.val.val * q⁻¹.val).det = _ ∧ (q.val * A.map O.val.val * q⁻¹.val).trace = _
  rw [det_units_conj, trace_units_conj]
  simp [trace, det_apply]

open MatrixAlgebra.Selmer NumberFields.Selmer Selmer Selmer.IsLatticeIn in
open Selmer.IsLatticeIn in
/-- If u is a lattice in R over O (`Selmer.IsLatticeIn`: R is conjugate to the image of u over
ℚ̄_p), some injective O-algebra map F from matrices over O to matrices over ℚ̄_p sends u(g) to R(g)
and preserves determinants and traces. -/
lemma _root_.Selmer.IsLatticeIn.exists_algHom (h : IsLatticeIn R u) :
    ∃ F : Matrix n n O →ₐ[O] Matrix n n (PadicAlgCl p),
      -- (a) `F` is injective and carries `u` to `R`
      Function.Injective F ∧
      (∀ g : G, F (u g) = R g) ∧
      -- (b) `F` keeps determinants and traces
      ∀ A : Matrix n n O, (F A).det = A.det.val ∧ (F A).trace = A.trace.val := by
  obtain ⟨Q : ConjAct (GL n (PadicAlgCl p)), hQ⟩ := h
  obtain ⟨h_inj, h_map, h_det_trace⟩ := latticeMatrixMap_spec Q hQ
  exact ⟨latticeMatrixMap Q, h_inj, h_map, h_det_trace⟩

open MatrixAlgebra.Selmer NumberFields.Selmer Selmer Selmer.IsLatticeIn in
open Selmer.IsLatticeIn in
/-- A lattice in a continuous representation is continuous. -/
lemma _root_.Selmer.IsLatticeIn.continuous [TopologicalSpace G] (h : IsLatticeIn R u)
    (hR : Continuous R) : Continuous u := by
  -- After the embedding of the entries, `u` is a fixed conjugate of `R`.
  obtain ⟨Q, hQ⟩ := h
  exact IsInducing.subtypeVal.matrix_map.continuous_iff.2 (.congr (by fun_prop) hQ)

open MatrixAlgebra.Selmer NumberFields.Selmer Selmer Selmer.IsLatticeIn in
open Selmer.IsLatticeIn in
/-- A lattice in `R` is trivial wherever `R` is trivial. -/
lemma _root_.Selmer.IsLatticeIn.eq_one (h : IsLatticeIn R u) {g : G} (hg : R g = 1) : u g = 1 := by
  obtain ⟨F, hF_inj, hF_u, -⟩ := h.exists_algHom
  exact hF_inj (by simp [hF_u, hg])

open MatrixAlgebra.Selmer NumberFields.Selmer Selmer Selmer.IsLatticeIn in
open Selmer.IsLatticeIn in
/-- If `u` is a lattice in `R` (`IsLatticeIn R u`), then for every `g` in `G` the trace of
`u g`, read in `ℚ̄_p`, equals the trace of `R g`. -/
lemma _root_.Selmer.IsLatticeIn.trace_eq (h : IsLatticeIn R u) (g : G) :
    (u g).trace.val = (R g).val.trace := by
  obtain ⟨F, -, hF_u, hF_inv⟩ := h.exists_algHom
  rw [← hF_u, (hF_inv _).2]

end Selmer
end GoodTwists
