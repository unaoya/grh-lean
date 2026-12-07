module

public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleTopology
public import NumberTheory.NumberFields.Adelic.AdelicMatrixSpaces.MatrixConstructions
public import NumberTheory.NumberFields.General.NumberTheory.CMBase

/-! # Adelic signed frames and principal levels of similitudes -/

open Analysis MatrixAlgebra NumberFields

namespace UnitaryGroups.Variety
end UnitaryGroups.Variety

@[expose] public section

noncomputable section

/-!
## Adelic frames, the similitude group and the signature condition

* `UnitaryGroups.Variety.GU`, `UnitaryGroups.Variety.GUPlus`: the finite adelic similitudes, and those whose inverse is
  integral.
* `UnitaryGroups.Variety.IsSignedFrame.mul`: `UnitaryGroups.Variety.IsSignedFrame x J` is kept by
  `(x, J) ↦ (z x g, z J z⁻¹)` for `z ∈ GL_n(E)` and a similitude `g`.
-/

section Frames

open NumberField ConjAct Matrix GeneralLinearGroup ComplexOrder Pointwise

namespace UnitaryGroups

variable (E : Type) [Field E] [NumberField E] (n : Type) [Fintype n] [IsCMField E]

namespace Variety
open NumberFields.Variety

variable {E n} [DecidableEq n] (β : Matrix n n E) (x : GL n (𝔸f E))

/-! ### Frames and similitudes -/

/-- `x` is a frame for the form `β`: `xᴴ β x = ε • 1` (`ᴴ` is the conjugate transpose for the star
of `𝔸f E`) for a unit `ε` of `Ẑ = Ô ℚ`. -/
def IsFrameFor : Prop :=
  ∃ ε : (Ô ℚ)ˣ, xᴴ * β.map (algebraMap E (𝔸f E)) * x.1 = finAdeleIncl ℚ E ε • 1

/-- The rational number c is positive and x is a frame for the scalar matrix c·1: c·xᴴx = ε·1
for some unit ε of Ẑ. -/
@[simp]
abbrev IsScalarFrame (c : ℚ) : Prop := 0 < c ∧ IsFrameFor ((c : E) • 1) x

/-- Let `x` be a frame for `β`. Then `x g` is a frame for `c β` exactly when `g` is a frame for
the scalar form `c • 1`. -/
lemma IsFrameFor.mul_iff {c : E} {g : GL n (𝔸f E)} (hx : IsFrameFor β x) :
    IsFrameFor (c • β) (x * g) ↔ IsFrameFor (c • 1) g := by
  -- Both sides say that `c • gᴴ g` is a unit scalar, the left one after multiplication by the
  -- unit `ε`.
  obtain ⟨ε, hε⟩ : ∃ ε : (Ô ℚ)ˣ,
      (x.val)ᴴ * β.map (algebraMap E (𝔸f E)) * x.val = finAdeleIncl ℚ E ε • 1 := hx
  refine (Equiv.mulLeft ε⁻¹).exists_congr' fun δ ↦ ?_
  have h_unit : IsUnit (finAdeleIncl ℚ E ε) := (ε.isUnit.map (Ô ℚ).subtype).map _
  -- `-conjTranspose_mul` leaves `(x g)ᴴ … (x g)` to `gram_mul`; without it `simpa` gets stuck.
  simpa [map_smul', gram_mul, -conjTranspose_mul, hε, mul_smul, smul_comm c] using
    h_unit.smul_left_cancel

variable (E n)

/-- The number |n| times the number of infinite places of E; for a CM field E this is
|n|·[E⁺:ℚ], with E⁺ the maximal real subfield. -/
def abelianDim : ℕ := Fintype.card n * Fintype.card (InfinitePlace E)

/-- The unitary similitudes: the `g ∈ GL_n(𝔸f E)` with `c • gᴴ g = ε • 1` for some rational
`c > 0` and unit `ε` of `Ẑ`, that is, the frames of the scalar forms `c • 1`. Every finite
idele of `ℚ` has the form `ε / c`, so this says that `gᴴ g` is a scalar finite idele of `ℚ`. -/
def GU : Subgroup (GL n (𝔸f E)) :=
  Subgroup.ofDiv {g : GL n (𝔸f E) | ∃ c : ℚ, IsScalarFrame g c} ⟨1, 1, rfl, 1, by simp⟩ <| by
    rintro g ⟨c, hc, hg⟩ g' ⟨c', hc', hg'⟩
    -- By `IsFrameFor.mul_iff`, `g g'⁻¹` is a frame of `c'⁻¹ • c • 1` if `g'⁻¹` is one of
    -- `c'⁻¹ • 1`, that is, if `g' g'⁻¹ = 1` is one of `c'⁻¹ • c' • 1 = 1`.
    refine ⟨c'⁻¹ * c, by bound, ?_⟩
    simpa [mul_smul, hg.mul_iff, ← hg'.mul_iff, hc'.ne'] using ⟨1, by simp⟩

/-- The monoid of similitudes `g` whose inverse has integral entries, that is, which enlarge the
standard lattice. It is the intersection of `GU` with the inverse of the monoid of integral
matrices, with the carrier written out. -/
def GUPlus : Submonoid (GL n (𝔸f E)) :=
  Submonoid.copy (M := GL n (𝔸f E))
    ((GU E n).toSubmonoid ⊓ ((Ô E).matrix.toSubmonoid.comap (Units.coeHom (Matrix n n (𝔸f E))))⁻¹)
    {g ∈ GU E n | ∀ i j : n, g⁻¹ i j ∈ Ô E} rfl

end Variety

end UnitaryGroups

namespace UnitaryGroups.Variety
open NumberFields.Variety

variable {E : Type} [Field E] [CMBase E] {n : Type} [Fintype n] [DecidableEq n]
  {β : Matrix n n E} (x : GL n (𝔸f E)) (z : GL n E) (J : Matrix n n ℂ)

lemma mem_GUPlus_iff {g : GL n (𝔸f E)} :
    g ∈ GUPlus E n ↔ g ∈ GU E n ∧ ∀ i j : n, (g⁻¹ : GL n (𝔸f E)) i j ∈ Ô E :=
  Iff.rfl

/-- `E` is a subfield of `ℂ` through the embedding `Φ v₀` at the base place. -/
instance : Algebra E ℂ := (Φ v₀).toAlgebra

/-! ### Reflections and the signature condition -/

/-- A reflection: `J = u wᵀ - 1` with `w ⬝ᵥ u = 2`, so `J` is `1` on the line of `u` and `-1` on
the kernel of `w`. -/
def IsReflection : Prop := ∃ u w : n → ℂ, w ⬝ᵥ u = 2 ∧ J = vecMulVec u w - 1

/-- `x` is a frame for `β`, the matrix `β.map (Φ w)` is positive definite for every infinite place
`w ≠ v₀`, and `β.map (Φ v₀) * J` is positive definite (the `ite` joins the two cases). -/
abbrev IsSignedFrameFor (β : Matrix n n E) : Prop :=
  IsFrameFor β x ∧ ∀ w : InfinitePlace E, (β.map (Φ w) * if w = v₀ then J else 1).PosDef

/-- `x` is a frame for some form `β` over `E` with the positivity conditions of
`IsSignedFrameFor`. -/
def IsSignedFrame : Prop := ∃ β : Matrix n n E, IsSignedFrameFor x J β

/-- The conjugate `Φ v₀ (z) * J * Φ v₀ (z)⁻¹` of the complex matrix `J` by `z` in `GL n E`, taken
through the embedding `Φ v₀`. -/
def ratConj : Matrix n n ℂ := toConjAct (z.map (Φ v₀)) • J

/-- Every conjugate of a reflection is a reflection. -/
lemma IsReflection.conj {J : Matrix n n ℂ} (z : GL n ℂ) (hJ : IsReflection J) :
    IsReflection (z.val * J * z⁻¹.val) := by
  obtain ⟨u, w, h_dot, rfl⟩ := hJ
  -- The new line is `z u` and the new form is `w z⁻¹`.
  refine ⟨z.val *ᵥ u, w ᵥ* z⁻¹.val, by simpa [dotProduct_mulVec] using h_dot, ?_⟩
  simp [mul_sub, sub_mul, mul_vecMulVec, vecMulVec_mul]

/-- Changing the form `β` to `zᴴ β z`, for `z` in `GL_n(E)`, corresponds to multiplying the frame by
`z` on the left. -/
lemma IsFrameFor.conj_iff : IsFrameFor (zᴴ * β * z.val) x ↔ IsFrameFor β (toFinGL z * x) := by
  -- `↓`: the rule must fire before `simp` pushes `map` through `ᴴ`.
  simp [IsFrameFor, ↓map_conjTranspose_mul_mul, mul_assoc]

/-- The signature condition is kept when `x` is multiplied by a rational matrix `z` on the left
and a similitude `g` on the right, and `J` is conjugated by `z` at the base place:
`ratConj z J = Φ v₀ (z) J Φ v₀ (z)⁻¹`, where `Φ w` is the complex embedding of `E` at the infinite
place `w` given by the CM type and `v₀` is the base place. -/
lemma IsSignedFrame.mul {x : GL n (𝔸f E)} {J : Matrix n n ℂ} (h : IsSignedFrame x J) (z : GL n E)
    {g : GL n (𝔸f E)} (hg_GU : g ∈ GU E n) :
    IsSignedFrame (toFinGL z * x * g) (ratConj z J) := by
  -- If `β` serves for `x` and `g` is a frame of the scalar form `c > 0`, then `c • z⁻¹ᴴ β z⁻¹`
  -- serves for `z x g`.
  obtain ⟨c, hc, hg⟩ := hg_GU
  obtain ⟨β, h_frame, h_pos⟩ := h
  have h_conj : IsFrameFor ((z⁻¹).valᴴ * β * (z⁻¹).val) (toFinGL z * x) :=
    (IsFrameFor.conj_iff (toFinGL z * x) z⁻¹).mpr (by simpa using h_frame)
  refine ⟨(c : E) • ((z⁻¹).valᴴ * β * (z⁻¹).val), h_conj.mul_iff.mpr hg, fun w ↦ ?_⟩
  -- At `w` the new matrix is the old positive definite one, scaled by `c` and transported by `z⁻¹`;
  -- at `v₀` the `z⁻¹` of the form cancels `z` in `z J z⁻¹`.
  have h_eq : ((c : E) • ((z⁻¹).valᴴ * β * (z⁻¹).val)).map (Φ w) * ite (w = v₀) (ratConj z J) 1 =
      star (z⁻¹.map (Φ w)).val * c • (β.map (Φ w) * ite (w = v₀) J 1) * (z⁻¹.map (Φ w)).val := by
    obtain rfl | hw := eq_or_ne w v₀ <;>
      simp [*, ratConj, units_smul_def, mul_assoc, ↓map_smul', ↓map_conjTranspose_mul_mul,
        ↓← val_map_apply, Rat.cast_smul_eq_qsmul, star_eq_conjTranspose]
  rw [h_eq]
  exact (z⁻¹.map (Φ w)).isUnit.posDef_star_left_conjugate_iff.mpr ((h_pos w).smul hc)

end UnitaryGroups.Variety

end Frames

namespace UnitaryGroups.Variety
open NumberFields.Variety

open NumberField

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E] (n : Type) [Fintype.{0} n]
  [DecidableEq n] (𝔑 : 𝓞 E)

/-- The principal level: the similitudes in `GL_n(Ô E)` that are congruent to `1` modulo `𝔑`. -/
def levelGU : Subgroup (GL n (𝔸f E)) :=
  GU E n ⊓ congruenceGL (Ô E ∙ algebraMap (𝓞 E) (𝔸f E) 𝔑) id

end

variable {E : Type} [Field.{0} E] [CMBase E] {n : Type} [Fintype.{0} n] [DecidableEq n]

/-- The principal level consists of similitudes. -/
lemma levelGU_le_GU {𝔑 : 𝓞 E} : levelGU n 𝔑 ≤ GU E n :=
  inf_le_left

end UnitaryGroups.Variety

end
