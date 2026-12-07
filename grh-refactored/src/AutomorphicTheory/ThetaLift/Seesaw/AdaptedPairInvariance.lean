module

public import AutomorphicTheory.ThetaLift.Seesaw.SeesawIdentity
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicLeviRadical

/-!
# Invariance of the finite seesaw datum from adapted pair points

The adapted evaluations intertwine finite translations at the three stages
of each pair. The last translation has trivial finite part.
-/

@[expose] public section

open AutomorphicForm ClassField Matrix NumberField Prod NumberFields ThetaLift UnitaryGroups Weil Weil.Seesaw
open scoped NumberField TensorProduct

namespace ThetaLift.Seesaw

section

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {I X q : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Fintype (q i)] [∀ i, DecidableEq (q i)]
  {ε : ∀ i, I i → ℤˣ} {V : ∀ i, Space E (I i) (ε i)} {N : E} {last : ℕ} {depth : ℕ → ℕ}

local notation "U" => (fun i ↦ stdSpace E (X i))
local notation "FinitePart(" i ")" => (Space.finitePart (Space.hom (U i) (U (i + 1))))

/-- Adapted pair evaluations give an invariant tensor after summing over the
finite cuts and their multiplicities. The final grading can use a smaller
definite index, because its input translation is the identity. -/
theorem isPairedTensorInvariant_seesawDatum_of_adaptedPairPoints
    (Y : ∀ i, i < 2 * (last + 1) → Grading (V i) N (X i) (depth i))
    {Xlast qlast : Type} [Fintype Xlast] [DecidableEq Xlast] [Fintype qlast] [DecidableEq qlast]
    {lastDepth : ℕ} (Ylast : Grading (V (2 * last + 1 + 1)) N Xlast lastDepth)
    (R : ∀ j (hj : j < last), DoubleLiftData (X (2 * j + 1 + 1)) (q j)
      (Y (2 * j) (by omega)) (Y (2 * j + 1) (by omega)) (Y (2 * j + 1 + 1) (by omega)))
    (Rlast : DoubleLiftData (X (2 * last + 1 + 1)) qlast
      (Y (2 * last) (by omega)) (Y (2 * last + 1) (by omega)) Ylast)
    (gₐ : ∀ j, j < last → G E (homSigns (ε (2 * j + 1)) (-ε (2 * j) ⊕ᵥ ε (2 * j + 1 + 1))))
    (gLast : G E (homSigns (ε (2 * last + 1)) (-ε (2 * last) ⊕ᵥ ε (2 * last + 1 + 1))))
    (hAdapted : ∀ j hj, (R j hj).splitting.IsAdapted (gₐ j hj) 1)
    (hLastAdapted : Rlast.splitting.IsAdapted gLast 1)
    (hEmb : ∀ j hj (b : Gf E (X (2 * j + 1 + 1))), (R j hj).embX (1, b) = (1, b))
    (J : ∀ i, Subgroup (Gf E (I i)))
    {κ : InfinitePlace E → ℕ → ℕ} {e : ℕ → InfinitePlace E → ℤ}
    {K : ∀ i, Subgroup (Gf E (X i))}
    (kernels : ∀ i, Kernel (X i) (X (i + 1)) κ (e i) (e (i + 1)) (K i) (FinitePart(i)))
    (α : ℕ → AutChar E) (F : ∀ i, ((V i).hom (V (i + 1))).finitePart)
    (hWeil : ∀ i u, (kernels i).ω u = liftWeilFin (α i) u)
    (datum : (∀ i, Gf E (I i)) → ∀ j, FinitePart(2 * j) ⊗[ℂ] FinitePart(2 * j + 1))
    (hDatum : ∀ y y' : ∀ i, Gf E (I i),
      (∀ i, (y i : Gf E (I i) ⧸ J i) = (y' i : Gf E (I i) ⧸ J i)) → datum y' = datum y)
    (hEval : ∀ y j hj, datum y j =
      evaluatedPairDatum ((R j hj).finEval (gₐ j hj)) (α (2 * j)) (α (2 * j + 1))
        (y (2 * j), y (2 * j + 1), y (2 * j + 1 + 1)) (F (2 * j)) (F (2 * j + 1)))
    (hLastEval : ∀ y, datum y last =
      evaluatedPairDatum (Rlast.finEval gLast) (α (2 * last)) (α (2 * last + 1))
        (y (2 * last), y (2 * last + 1), y (2 * last + 1 + 1)) (F (2 * last)) (F (2 * last + 1)))
    (points : ∀ i, i < 2 * (last + 1) → Finset (Gf E (I i) ⧸ J i))
    (μ : ∀ i, i < 2 * (last + 1) → Gf E (I i) ⧸ J i → ℕ)
    (hCut : ∀ i (hi : i < 2 * (last + 1)) (b : K i) (c : Gf E (I i) ⧸ J i),
      (c ∈ points i hi ↔ (Y i hi).inclXFin b • c ∈ points i hi) ∧
      μ i hi ((Y i hi).inclXFin b • c) = μ i hi c) :
    IsPairedTensorInvariant kernels (last + 1) (seesawDatum U J datum (last + 1) points μ) := by
  refine isPairedTensorInvariant_seesawDatum_of_boundedAction U J kernels datum hDatum
    (last + 1) points μ (fun i hi b ↦ (Y i hi).inclXFin b) hCut ?_
  intro act b hb y j hj
  have h_action (i : ℕ) (hi : i < 2 * (last + 1)) : act b i = (Y i hi).inclXFin (b i) :=
    dite_eq_left hi
  have hj₀ : 2 * j < 2 * (last + 1) := by omega
  have hj₁ : 2 * j + 1 < 2 * (last + 1) := by omega
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hmid | hfinal
  · have hj₂ : 2 * j + 1 + 1 < 2 * (last + 1) := by omega
    simp only [hEval _ _ hmid, twoKernelAction, evaluatedPairDatum, hWeil,
      h_action _ hj₀, h_action _ hj₁, h_action _ hj₂,
      ← Prod.mk_mul_mk, map_mul, Module.End.mul_apply]
    exact DoubleLiftData.finEval_arrowProduct_equivariant (R j hmid) (gₐ j hmid) (hAdapted j hmid)
      (α (2 * j)) (α (2 * j + 1)) (hEmb j hmid _) _ _
  · subst j
    have h_terminal : 2 * last + 1 + 1 = 2 * (last + 1) := by omega
    have h_terminal_unit (i : ℕ) (hi : i = 2 * (last + 1)) : b i = 1 := by
      subst i
      exact hb
    have h_unit := h_terminal_unit _ h_terminal
    have h_last : act b (2 * last + 1 + 1) = Ylast.inclXFin 1 := by
      rw [map_one]
      exact dite_eq_right (by omega)
    simp only [hLastEval, twoKernelAction, evaluatedPairDatum, hWeil,
      h_action _ hj₀, h_action _ hj₁, h_last, h_unit, Subgroup.coe_one,
      ← Prod.mk_mul_mk, map_mul, Module.End.mul_apply]
    exact DoubleLiftData.finEval_arrowProduct_equivariant Rlast gLast hLastAdapted
      (α (2 * last)) (α (2 * last + 1)) (map_one Rlast.embX) _ _

end

end ThetaLift.Seesaw
