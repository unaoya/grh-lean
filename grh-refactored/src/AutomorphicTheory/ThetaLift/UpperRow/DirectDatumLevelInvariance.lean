module

public import AutomorphicTheory.ThetaLift.UpperRow.LiftsAtLevelPrime

/-!
# Invariance of direct data at a split level

## Relation to the literature

Source: new.
-/

open AutomorphicForm ClassField Matrix NumberFields UnitaryGroups Weil

public section

namespace ThetaLift.Kernel

open IsSplitLevel SemilocalField Space Gf

variable {E n m : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e e' : NumberField.InfinitePlace E → ℤ}
  {J : Subgroup (Gf E (n ⊕ Unit))} {S : Finset (FinPlace E)} {N : ℕ}
  [Fact N.Prime] [IsSplitLevel S N]

/-- Translation of the direct Schrödinger datum commutes with the Weil action of
level elements that are mirabolic in the translated lattices. -/
lemma omega_translatedSchrodingerOp_directDatum_of_levels
    {J' : Subgroup (Gf E (m ⊕ Unit))} [IsLevel J] [IsLevel J']
    (k : Kernel (n ⊕ Unit) (m ⊕ Unit) κ e e' J
      ((stdSpace E (n ⊕ Unit)).hom (stdSpace E (m ⊕ Unit))).finitePart)
    {χ χ' : AutChar E}
    (h_ω : k.ω = pairWeilFinite (stdSpace E (n ⊕ Unit)) (stdSpace E (m ⊕ Unit)) χ χ')
    (δ : GL (n ⊕ Unit) (LocProd S)) (δ' : GL (m ⊕ Unit) (LocProd S))
    (a : J) (b : J')
    (ha : atPlaces S ((embedGL δ)⁻¹ * a.val * embedGL δ) ∈ mirabolic)
    (hb : atPlaces S ((embedGL δ')⁻¹ * b.val * embedGL δ') ∈ mirabolic)
    (v : ((stdSpace E (n ⊕ Unit)).hom (stdSpace E (m ⊕ Unit))).finitePart) :
    k.ω (a.val, b.val)
      (k.translatedSchrodingerOpAt (N := N) (embedGL δ) (embedGL δ') (directDatum (P := S) (N := N)) v) =
      k.translatedSchrodingerOpAt (N := N) (embedGL δ) (embedGL δ')
        (directDatum (P := S) (N := N)) (k.ω (a.val, b.val) v) := by
  simpa only [translatedSchrodingerOpAt, LinearMap.comp_apply, LinearMap.llcomp_apply] using
    k.omega_schrodingerOp_directDatum_of_conj_mem_mirabolic (S := S) (N := N) h_ω δ δ'
      (IsLevel.le (K := J) a.prop) (IsLevel.le (K := J') b.prop) ha hb v

end ThetaLift.Kernel

end
