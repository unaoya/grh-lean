module

public import AutomorphicTheory.ThetaLift.Chains.AdmissibleCombinations
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs

/-!
# Glued tensors of scaled vacua

Normalization of each edge vacuum commutes with the finite gluing maps. The corresponding
change of scale in the tensor of the evaluated pairs is the product of the pairwise changes.

## Relation to the literature

Source: undetermined.
-/

open ClassField MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift.Seesaw

open Finset Set Space TensorChain TensorProduct
open scoped TensorProduct

variable {E : Type} [Field E] [CMType E] [WeilData E] {I : ℕ → Type}
  [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {ε : ∀ j, I j → ℤˣ}
  (V : ∀ j, Space E (I j) (ε j))

/-- The finite data of a pair of consecutive edges. -/
abbrev PairFinitePart (i : ℕ) :=
  ((V (2 * i)).hom (V (2 * i + 1))).finitePart ⊗[ℂ]
    ((V (2 * i + 1)).hom (V (2 * i + 2))).finitePart

variable (glue : ∀ i, Module.End ℂ (PairFinitePart V i))

/-- Gluing the two translates of the ordinary vacua of the spaces of maps. -/
def gluedVacuumPair (i : ℕ)
    (t : (I (2 * i + 1) × I (2 * i) → 𝔸f E) ×
      (I (2 * i + 2) × I (2 * i + 1) → 𝔸f E)) :
    PairFinitePart V i :=
  glue i (((V (2 * i)).hom (V (2 * i + 1))).heisenbergFinPart t.1
      ⟨vacElem _, vacElem_mem_finitePart⟩ ⊗ₜ
    ((V (2 * i + 1)).hom (V (2 * i + 2))).heisenbergFinPart t.2
      ⟨vacElem _, vacElem_mem_finitePart⟩)

/-- A rank-one scalar raises to the rank of the space of maps on the edge. -/
def edgeVacuumPower (_V : ∀ j, Space E (I j) (ε j)) (z : ℂ) (j : ℕ) : ℂ :=
  z ^ Fintype.card (I (j + 1) × I j)

/-- The normalized vacuum translated by the finite Heisenberg operator on an edge. -/
def translatedScaledVacuum (z : ℂ) (j : ℕ) (t : I (j + 1) × I j → 𝔸f E) :
    ((V j).hom (V (j + 1))).finitePart :=
  let U := (V j).hom (V (j + 1))
  U.heisenbergFinPart t (edgeVacuumPower V z j • ⟨U.vacElem, U.vacElem_mem_finitePart⟩)

/-- The tensor of finite translates of scaled vacua, with the gluing map applied to each pair. -/
def gluedScaledVacuumTensor (z : ℂ) (m : ℕ) (t : ∀ j, I (j + 1) × I j → 𝔸f E) :
    TensorChain (PairFinitePart V) m :=
  pure (fun i ↦ glue i (translatedScaledVacuum V z (2 * i) (t (2 * i)) ⊗ₜ
    translatedScaledVacuum V z (2 * i + 1) (t (2 * i + 1)))) m

/-- The tensor of translated scaled vacua grouped by pairs of consecutive edges before gluing. -/
def ungluedScaledVacuumTensor (z : ℂ) (m : ℕ) (t : ∀ j, I (j + 1) × I j → 𝔸f E) :
    TensorChain (PairFinitePart V) m :=
  gluedScaledVacuumTensor V (fun _ ↦ LinearMap.id) z m t

/-- The finitely supported sum of glued tensors of translated scaled vacua. -/
def gluedScaledVacuumTensorSum (glue : ∀ i, Module.End ℂ (PairFinitePart V i)) (z : ℂ) (m : ℕ)
    (Ψ : (∀ j, I (j + 1) × I j → 𝔸f E) →₀ ℂ) : TensorChain (PairFinitePart V) m :=
  Ψ.sum fun x c ↦ c • gluedScaledVacuumTensor V glue z m x

/-- The finitely supported sum of tensors of translated scaled vacua before gluing. -/
def ungluedScaledVacuumTensorSum (z : ℂ) (m : ℕ)
    (Ψ : (∀ j, I (j + 1) × I j → 𝔸f E) →₀ ℂ) : TensorChain (PairFinitePart V) m :=
  Ψ.sum fun x c ↦ c • ungluedScaledVacuumTensor V z m x

/-- Divide the evaluation scale of each pair by the normalization of its two edge vacua. -/
def gluedScaledVacuumScale (z : ℂ) (C : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∏ i ∈ range m, C i / (edgeVacuumPower V z (2 * i) * edgeVacuumPower V z (2 * i + 1))

/-- Taking the tensor commutes with changing the normalization of each pair of vacua. -/
lemma pure_gluedVacuumPair_eq_scaled (z : ℂ) (hz : z ≠ 0) (C : ℕ → ℂ) (m : ℕ)
    (t : ∀ j, I (j + 1) × I j → 𝔸f E) :
    pure (fun i ↦ C i • gluedVacuumPair V glue i (t (2 * i), t (2 * i + 1))) m =
      gluedScaledVacuumScale V z C m • gluedScaledVacuumTensor V glue z m t := by
  let a := edgeVacuumPower V z
  let c (i : ℕ) : ℂ := C i / (a (2 * i) * a (2 * i + 1))
  have h_translation (j : ℕ) (t : I (j + 1) × I j → 𝔸f E) :
      translatedScaledVacuum V z j t =
        a j • ((V j).hom (V (j + 1))).heisenbergFinPart t ⟨vacElem _, vacElem_mem_finitePart⟩ :=
    (((V j).hom (V (j + 1))).heisenbergFinPart t).map_smul (a j) ⟨vacElem _, vacElem_mem_finitePart⟩
  have h_scale (i : ℕ) : c i * (a (2 * i) * a (2 * i + 1)) = C i :=
    div_mul_cancel₀ _ (by simp [a, edgeVacuumPower, hz])
  have h_pair (t : ∀ j, I (j + 1) × I j → 𝔸f E) (i : ℕ) :
      C i • gluedVacuumPair V glue i (t (2 * i), t (2 * i + 1)) =
      c i • glue i (translatedScaledVacuum V z (2 * i) (t (2 * i)) ⊗ₜ
        translatedScaledVacuum V z (2 * i + 1) (t (2 * i + 1))) := by
    simp only [gluedVacuumPair, h_translation, smul_tmul_smul, map_smul, smul_smul, h_scale]
  exact pure_smul _ c m fun i _ ↦ h_pair t i

/-- An admissible combination on each pair gives an admissible combination of tensors of glued
scaled vacua. The denominator is multiplied over the pairs, and the scale accounts for the
normalization of both edges in each pair. -/
lemma isAdmissibleCombination_gluedScaledVacuumTensor
    (z : ℂ) (hz : z ≠ 0) (C : ℕ → ℂ) (m d n : ℕ) (p : Prop)
    (A : ∀ j, AddSubgroup (I (j + 1) × I j → 𝔸f E))
    (f : ∀ i, PairFinitePart V i)
    (h : ∀ i < m, IsAdmissibleCombination
      (fun t ↦ C i • gluedVacuumPair V glue i t)
      (A (2 * i) ×ˢ A (2 * i + 1)) n d p 1 (f i)) :
    IsAdmissibleCombination
      (fun t ↦ gluedScaledVacuumScale V z C m • gluedScaledVacuumTensor V glue z m t)
      {t | ∀ j, t j ∈ A j} n (d ^ m) p 1 (pure f m) := by
  have h_pure :
      (fun t : ∀ j, I (j + 1) × I j → 𝔸f E ↦
        pure (fun i ↦ C i • gluedVacuumPair V glue i (t (2 * i), t (2 * i + 1))) m) =
      (fun t ↦ gluedScaledVacuumScale V z C m • gluedScaledVacuumTensor V glue z m t) :=
    funext (pure_gluedVacuumPair_eq_scaled V glue z hz C m)
  have h_tensor := IsAdmissibleCombination.pure
    (n := n) (p := p) (α := fun j ↦ I (j + 1) × I j → 𝔸f E)
    (F := PairFinitePart V) (A := A) (f := f)
    (v := fun i t ↦ C i • gluedVacuumPair V glue i t) d 1 m h
  rw [h_pure, abs_one, one_pow] at h_tensor
  exact h_tensor

end ThetaLift.Seesaw
