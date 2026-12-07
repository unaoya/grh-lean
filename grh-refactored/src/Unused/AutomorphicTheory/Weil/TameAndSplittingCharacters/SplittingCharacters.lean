module

public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplittingCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts

section SplittingCharacters

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace ClassField.HeckeChar
end ClassField.HeckeChar

@[expose] public section

open Exchange

noncomputable section

namespace Weil

open WeilData Fintype

variable {E : Type} [Field E] [CMType E]

lemma divStar_eq_iff {y : (𝔸 E)ˣ} {u : unitary (𝔸 E)} :
    divStar y = u ↔ (y : 𝔸 E) = u * star (y : 𝔸 E) := by
  rw [Subtype.ext_iff, coe_divStar]
  exact Units.mul_inv_eq_iff_eq_mul (star y)

lemma divStar_eq_one_iff {x : (𝔸 E)ˣ} : divStar x = 1 ↔ star x = x := by
  rw [divStar_eq_iff, OneMemClass.coe_one, one_mul, Units.ext_iff, eq_comm, Units.coe_star]

variable [WeilData E]

open ClassField.HeckeChar in
/-- A Hecke character `ξ` that is trivial on the ideles of the totally real subfield, that is, on
the ideles fixed by conjugation, is a base change from `[U(1)]`: `ξ(y) = ν(y / ȳ)` for a character
`ν` of `[U(1)]`. -/
theorem _root_.ClassField.HeckeChar.exists_baseChange_eq {ξ : HeckeChar E}
    (h_fixed : ∀ x : (𝔸 E)ˣ, star x = x → ξ.val x = 1) : ∃ ν : AutChar E, ν.baseChange = ξ := by
  -- The character descends along `f : y ↦ y / ȳ`, which is a quotient map by the open mapping
  -- theorem; the descended character is trivial on the points of `E` by Hilbert's Theorem 90.
  let f : (𝔸 E)ˣ →* unitary (𝔸 E) := (divStar : (𝔸 E)ˣ →ₜ* unitary (𝔸 E)).toMonoidHom
  have f_cont : Continuous f := (divStar : (𝔸 E)ˣ →ₜ* unitary (𝔸 E)).continuous_toFun
  have : SecondCountableTopology (𝔸 E)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  have : SecondCountableTopology (𝔸 E)ˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  have : LocallyCompactSpace (unitary (𝔸 E)) :=
    isClosed_unitary.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have f_quot : Topology.IsQuotientMap f :=
    (f.isOpenMap_of_sigmaCompact divStar_surjective f_cont).isQuotientMap f_cont divStar_surjective
  have h_ker : f.ker ≤ ξ.val.toMonoidHom.ker := fun x hx ↦ h_fixed x (divStar_eq_one_iff.mp hx)
  let ν : unitary (𝔸 E) →* Circle :=
    f.liftOfSurjective divStar_surjective ⟨ξ.val.toMonoidHom, h_ker⟩
  have ν_f (x : (𝔸 E)ˣ) : ν (f x) = ξ.val x :=
    f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv divStar_surjective) _ x
  have ν_cont : Continuous ν :=
    f_quot.continuous_iff.mpr (ξ.val.continuous_toFun.congr fun x ↦ (ν_f x).symm)
  -- A point `a` of `E` of norm one is `b / b̄` with `b ∈ Eˣ`, so its image `u` has
  -- `ν u = ξ(b) = 1`.
  have ν_eq_one (u : unitary (𝔸 E)) (a : E) (ha : toAdele a = (u : 𝔸 E)) : ν u = 1 := by
    have norm_a : a * star a = 1 := (toAdele (E := E)).injective <| by
      rw [map_mul, ← star_toAdele, ha, map_one]
      exact Unitary.coe_mul_star_self u
    obtain ⟨b, hb_ne, hb_eq⟩ := exists_eq_mul_star j_ne_zero star_j norm_a
    let y : (𝔸 E)ˣ := (Units.mk0 b hb_ne).map (toAdele (E := E)).toMonoidHom
    have f_y : f y = u := by
      refine divStar_eq_iff.mpr ?_
      show toAdele b = u * star (toAdele b)
      rw [← ha, star_toAdele, ← map_mul, ← hb_eq]
    rw [← f_y, ν_f, ξ.prop y ⟨b, rfl⟩]
  refine ⟨⟨⟨ν, ν_cont⟩, fun u ⟨a, ha⟩ ↦ ν_eq_one u a ha⟩, Subtype.ext ?_⟩
  ext x : 1
  exact ν_f x

open ClassField.HeckeChar in
/-- A Hecke character is a base change from `[U(1)]` if and only if it is trivial on the ideles
fixed by conjugation. -/
theorem _root_.ClassField.HeckeChar.exists_baseChange_iff {ξ : HeckeChar E} :
    (∃ ν : AutChar E, ν.baseChange = ξ) ↔ ∀ x : (𝔸 E)ˣ, star x = x → ξ.val x = 1 := by
  refine ⟨?_, exists_baseChange_eq⟩
  rintro ⟨ν, rfl⟩ x hx
  show ν.val (divStar x) = 1
  rw [divStar_eq_one_iff.mpr hx, map_one]

open ClassField.HeckeChar in
/-- A splitting character for a space of rank `k`: a Hecke character whose restriction to the ideles
of the totally real subfield (the ideles fixed by conjugation) is that of `υ ^ k`. Classically this
restriction is `η ^ k`, with `η` the quadratic character of the CM extension; here we use only that
the restriction of `υ` has order at most two. -/
def _root_.ClassField.HeckeChar.IsSplitting (χ : HeckeChar E) (k : ℕ) : Prop :=
  ∀ x : (𝔸 E)ˣ, star x = x → χ.val x = υ.val x ^ k

end Weil
namespace ClassField.AutChar
open Weil
open WeilData Fintype
variable {E : Type} [Field E] [CMType E]
variable [WeilData E]

variable {ν ν' : AutChar E} {χ : HeckeChar E} {k l : ℕ}

lemma spaceChar_eq_iff : ν.spaceChar k = χ ↔ ν.baseChange = χ * υ ^ k := by
  rw [spaceChar, inv_pow, mul_inv_eq_iff_eq_mul]

open ClassField.HeckeChar in
/-- A Hecke character `χ` is a splitting character for rank `k` if and only if
`ν(y / ȳ) = χ(y) υ(y) ^ k` for exactly one character `ν` of `[U(1)]`.

The Weil representation `ω_{χ_S, χ_T}` is `pairWeil` at these characters for `χ_S` and `χ_T`. -/
theorem _root_.ClassField.HeckeChar.isSplitting_iff :
    χ.IsSplitting k ↔ ∃! ν : AutChar E, ν.spaceChar k = χ := by
  -- Both sides say that `χ * υ ^ k` is trivial on the ideles fixed by conjugation, since `υ`
  -- takes values of order at most two there.
  have h_υ_inv (x : (𝔸 E)ˣ) (hx : star x = x) : (υ.val x)⁻¹ = υ.val x := by rw [← υ_star x, hx]
  have h_existsUnique_iff : (∃! ν : AutChar E, ν.spaceChar k = χ) ↔
      ∀ x : (𝔸 E)ˣ, star x = x → (χ * υ ^ k).val x = 1 := by
    simp only [spaceChar_eq_iff]
    rw [← baseChange_injective.mem_range_iff_existsUnique, Set.mem_range,
      HeckeChar.exists_baseChange_iff]
  rw [HeckeChar.IsSplitting, h_existsUnique_iff]
  refine forall₂_congr fun x hx ↦ ?_
  show χ.val x = υ.val x ^ k ↔ χ.val x * (υ.val ^ k) x = 1
  rw [ContinuousMonoidHom.pow_apply, mul_eq_one_iff_eq_inv, ← inv_pow, h_υ_inv x hx]

end ClassField.AutChar

end
end

end SplittingCharacters
