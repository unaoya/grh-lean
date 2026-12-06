module

public import Representations.UnitaryGroups.Adelic.Unitary.Defs

/-! # The finite part of the adelic embedding of rational unitary points -/

open MatrixAlgebra NumberFields

@[expose] public section

namespace UnitaryGroups

open NumberField Matrix Function Subtype

variable {E : Type*} [Field E] [CMType E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)

namespace Space

lemma adeleMatrix_ratEmbed (γ : U V.J) :
    (V.ratEmbed γ).adeleMatrix = V.x⁻¹ * ((γ : GL n E) : Matrix n n E).map toAdele * V.x := rfl

/-- For a space `V = (J, x)`, the finite part of the change of basis `x`, in `GL n (𝔸f E)`. -/
@[local simp]
noncomputable def xFin : GL n (𝔸f E) := V.x.map (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E))

/-- For a space `V = (J, x)` and `γ` in the rational unitary group `U V.J`, the finite part
`V.embFin γ` of `x⁻¹ γ x` is, in `GL n (𝔸f E)`, the conjugate of `γ` by the finite part
`V.xFin` of `x`. -/
lemma coe_embFin (γ : U V.J) : (V.embFin γ : GL n (𝔸f E)) =
    V.xFin⁻¹ * GeneralLinearGroup.map (algebraMap E (𝔸f E)) (γ : GL n E) * V.xFin := by
  change GeneralLinearGroup.map (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E))
    (V.x⁻¹ * GeneralLinearGroup.map toAdele (γ : GL n E) * V.x) = _
  rw [map_mul, map_mul, map_inv]
  rfl

/-- For the standard space (`J = 1`, `x = 1`), the finite part of the embedding of rational points
applies `E → 𝔸f E` to each entry. -/
@[simp]
lemma _root_.UnitaryGroups.stdSpace_embFin (γ : U (stdSpace E n).J) :
    ((stdSpace E n).embFin γ).val = GeneralLinearGroup.map (algebraMap E (𝔸f E)) γ := by
  simp [coe_embFin]

end Space

end UnitaryGroups
