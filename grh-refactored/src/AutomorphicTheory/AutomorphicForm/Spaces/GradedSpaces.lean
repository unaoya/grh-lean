module

public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IntegralOrthonormalFrames

/-!
# Hermitian spaces with a graded lattice

The positive block and string specify a Gram matrix and a finite lattice. The ordered complex
frame supplies the desired signs, and the finite frame can be corrected to preserve the lattice
and its prescribed reductions.

## Relation to the literature

Source: undetermined.
-/

open Matrix MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section


noncomputable section

namespace AutomorphicForm

/-- The graded hermitian space from the block and string decomposition and an orthonormal
frame of the finite lattice Gram matrix. The integral change in its finite frame reduces to one
at all marked places. -/
def gradedSpace
    {E ι X I : Type} [Field E] [CMType E]
    [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {s N : ℕ} {ε : ι → ℤˣ}
    (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) (orderX : X ≃ Fin (Fintype.card X))
    (hN : 0 < N) (hε : Exchange.negCount ε = (s + 1) / 2)
    (L : Matrix ι ι (𝔸f E)) (w : I → FinPlace E) [Finite I] [IsConjApart w]
    (l : intGL ι (Ô E))
    (hl : l.val.valᴴ * (Lᴴ * (gradedGram e (N : E)).map (algebraMap E (𝔸f E)) * L) *
      l.val.val = 1) :
    {V : Space E ι ε // V.J = gradedGram e (N : E) ∧
      ∃ k : intGL ι (Ô E),
        (∀ i, intGL.map (reduceAt (w i)) k = 1) ∧
        V.xFin.val = L * (k : GL ι (𝔸f E)).val} := by
  let J : Matrix ι ι E := gradedGram e (N : E)
  let A := Seesaw.gradedGramFrame e orderX N hε
  have h_A (v : NumberField.InfinitePlace E) : Aᴴ * J.map (NumberFields.Φ v) * A = signMatrix ε :=
    (Seesaw.gradedGramFrame_spec e orderX (NumberFields.Φ v) hN hε).1
  have h_det (v : NumberField.InfinitePlace E) : A.det ≠ 0 := by
    have h_sign : IsUnit (signMatrix ε) :=
      .of_mul_eq_one (signMatrix ε) (signMatrix_mul_self ε)
    have h_frame : IsUnit ((Aᴴ * J.map (NumberFields.Φ v)) * A) := (h_A v).symm ▸ h_sign
    exact (A.isUnit_iff_isUnit_det.mp (isUnit_of_mul_isUnit_right h_frame)).ne_zero
  let y (v : NumberField.InfinitePlace E) : GL ι ℂ :=
    GeneralLinearGroup.mkOfDetNeZero A (h_det v)
  have hy (v : NumberField.InfinitePlace E) :
      (y v).valᴴ * J.map (NumberFields.Φ v) * (y v).val = signMatrix ε := h_A v
  let q := l.val
  have h_lattice : IsUnit (q.valᴴ * (Lᴴ * J.map (algebraMap E (𝔸f E)) * L) * q.val) :=
    hl.symm ▸ isUnit_one
  have hL_unit : IsUnit L := isUnit_of_mul_isUnit_right
    (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h_lattice))
  let reductions (i : I) : GL ι (ResField (w i)) :=
    (intGL.map (reduceAt (w i)) l)⁻¹
  let k : stdLevel E ι := liftResidue (w := w) reductions
  have hk : stdLevel.reduceFamily w k = reductions := reduceFamily_liftResidue (w := w) reductions
  let k' : intGL ι (Ô E) := ⟨k.val.val, k.prop⟩
  let b := hL_unit.unit * (q * k'.val)
  have hb : b.valᴴ * J.map (algebraMap E (𝔸f E)) * b.val = 1 := by
    exact gram_mul_of_gram_eq (x := hL_unit.unit) (y := q * k'.val) rfl
      (gram_mul_of_gram_eq (x := q) (y := k'.val) hl k.val.prop)
  let V : Space E ι ε := ⟨J, mkAdelicGL (y, b), gram_mkAdelicGL (J := J) (a := y) (b := b) hy hb⟩
  let c : intGL ι (Ô E) := l * k'
  have h_reduce (i : I) : intGL.map (reduceAt (w i)) c = 1 := by
    have hk' : intGL.map (reduceAt (w i)) k' = (intGL.map (reduceAt (w i)) l)⁻¹ :=
      congrFun hk i
    dsimp only [c]
    rw [map_mul, hk', mul_inv_cancel]
  have h_xFin : V.xFin.val = b.val := by
    ext i j
    rfl
  have h_b : b.val = L * (c : GL ι (𝔸f E)).val := by
    simp only [b, c, q, Subgroup.coe_mul, Units.val_mul, IsUnit.unit_spec]
  exact ⟨V, rfl, c, h_reduce, h_xFin.trans h_b⟩

/-- The positive block and string with index equivalence `e` determine a hermitian space
with signs `ε` and Gram matrix `gradedGram e N`. Its finite frame is `gradedLatticeBasis e a π u`
followed by an integral change of basis whose reduction at every marked place `w i` is the identity. -/
lemma exists_space_gradedGram_and_latticeBasis
    {E ι X I : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {s N : ℕ} {ε : ι → ℤˣ}
    (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) (orderX : X ≃ Fin (Fintype.card X))
    (hN : 0 < N) (hε : Exchange.negCount ε = (s + 1) / 2)
    (a π : (𝔸f E)ˣ) (u : unitary (𝔸f E))
    (hπ : algebraMap E (𝔸f E) (N : E) = π * star (π : 𝔸f E))
    (w : I → FinPlace E) [Finite I] [IsConjApart w] :
    ∃ V : Space E ι ε, V.J = gradedGram e (N : E) ∧
      ∃ k : intGL ι (Ô E),
        (∀ i, intGL.map (reduceAt (w i)) k = 1) ∧
        V.xFin.val = gradedLatticeBasis e a π u * (k : GL ι (𝔸f E)).val := by
  let J : Matrix ι ι E := gradedGram e (N : E)
  let L : Matrix ι ι (𝔸f E) := gradedLatticeBasis e a π u
  have h_unimodular : IsUnimodular (Ô E) (Lᴴ * J.map (algebraMap E (𝔸f E)) * L) :=
    Seesaw.isUnimodular_gradedLatticeBasis_gram (O := Ô E) (a := a) (u := u) e hπ
  obtain ⟨l, hl, hl_orth⟩ := exists_orthonormal_Ô h_unimodular
  let V := gradedSpace e orderX hN hε L w ⟨l, hl⟩ hl_orth
  exact ⟨V.val, V.prop⟩

end AutomorphicForm

end
