module

public import KeyTheorems.HeckeColength.General.ParahoricCosets
public import Representations.FiniteGL.Green.CuspidalFunctions

/-!
# Counting flags over finite residue fields

Indices of parahoric and Levi subgroups are bounded by a count of full flags.

## Relation to the literature

Source: undetermined. General statements that are not specific to this proof; no reference is
recorded here.
-/

open Analysis MatrixAlgebra NumberFields

@[expose] public section


open FiniteGL

namespace HeckeColength

open Subgroup Matrix Finset Nat Fintype Set

variable {k : ℕ} {W K : Type} [CommRing W] [IsLocalRing W] [Field K]

/-- Over a local ring `W` with finite residue field, the parahoric subgroup of `GL_k(W)` of every
labelling `τ` has finite index. -/
instance [Finite (IsLocalRing.ResidueField W)] (τ : Fin k → ℕ) :
    (parahoric (k := k) W τ).FiniteIndex :=
  finiteIndex_of_le (ker_le_comap (GeneralLinearGroup.map (IsLocalRing.residue W)) _)

/-- Bound for the number of full flags over a finite field `K` with `q` elements: the index of the
subgroup of lower triangular matrices in `GL_k(K)` is at most `∏ (q ^ (l + 1) - 1) / (q - 1)` over
`l < k`. -/
lemma index_borel_le [Finite K] :
    (parabolic (R := K) (OrderDual.toDual ∘ (Fin.val : Fin k → ℕ))).index ≤
      ∏ l : Fin k, ((Nat.card K : ℝ) ^ (l.val + 1) - 1) / (Nat.card K - 1) := by
  -- A unit on the diagonal and `i` free entries left of it, in each row `i`, give
  -- `∏ (q - 1) q ^ i` elements of `B`. Divide `#GL = ∏ q ^ i (q ^ (i + 1) - 1)` by this number.
  set B : Subgroup (GL (Fin k) K) := parabolic (OrderDual.toDual ∘ (Fin.val : Fin k → ℕ))
  set q : ℝ := (Nat.card K : ℝ)
  let Rows : Type := ∀ i : Fin k, Kˣ × (Set.Iio i → K)
  let low (x : Rows) : Matrix (Fin k) (Fin k) K :=
    of fun i j ↦ if i < j then 0 else if h : j < i then (x i).2 ⟨j, h⟩ else (x i).1
  have det_low (x : Rows) : (low x).det ≠ 0 := by
    simp +contextual [low, BlockTriangular, det_of_isLowerTriangular, univ.prod_eq_zero_iff]
  let f (x : Rows) : B := ⟨.mkOfDetNeZero _ (det_low x), fun _ _ hij ↦ ite_eq_left hij⟩
  have f_inj : f.Injective := by
    intro x y hxy
    have h_low : low x = low y :=
      congrArg (fun g : B ↦ ((g : GL (Fin k) K) : Matrix (Fin k) (Fin k) K)) hxy
    ext i j
    · simpa [low] using congrFun₂ h_low i i
    · simpa [low, Set.mem_Iio.1 j.2, (Set.mem_Iio.1 j.2).not_gt] using congrFun₂ h_low i j
  have h_card : (B.index : ℝ) * Nat.card Rows ≤ Nat.card (GL (Fin k) K) :=
    mod_cast (mul_le_mul_right (card_le_card_of_injective f f_inj) _).trans B.index_mul_card.le
  have hq : 1 < q := Nat.one_lt_cast.2 Finite.one_lt_card
  have h_rows : (Nat.card Rows : ℝ) = ∏ i : Fin k, (q - 1) * q ^ i.val := by
    simp [Rows, q, Nat.card_pi, Nat.card_units]
  have h_GL : (Nat.card (GL (Fin k) K) : ℝ) = ∏ i : Fin k, q ^ i.val * (q ^ (i.val + 1) - 1) := by
    simp [q, card_GL_eq_prod, prod_range]
  have h_pos : 0 < ∏ i : Fin k, (q - 1) * q ^ i.val :=
    prod_pos fun i _ ↦ mul_pos (sub_pos.2 hq) (pow_pos (one_pos.trans hq) _)
  refine le_of_mul_le_mul_right ?_ h_pos
  calc (B.index : ℝ) * ∏ i : Fin k, (q - 1) * q ^ i.val
      ≤ ∏ i : Fin k, q ^ i.val * (q ^ (i.val + 1) - 1) := by rwa [h_rows, h_GL] at h_card
    _ = (∏ l : Fin k, (q ^ (l.val + 1) - 1) / (q - 1)) * ∏ i : Fin k, (q - 1) * q ^ i.val := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun i _ ↦ by field [(sub_pos.2 hq).ne']

/-- The product of the parahoric index and the number of flags inside its Levi subgroup is
bounded by the number of full flags over the residue field. The previous
`FrobeniusCycle.index_mul_relIndex_le` used a cycle to supply the size of that field. -/
lemma index_mul_relIndex_le [Finite (IsLocalRing.ResidueField W)] (r : ℕ) :
    ((parahoric W (twoBlock k r)).index *
        (parahoric W Fin.val).relIndex (levi W (twoBlock k r)) : ℝ) ≤
      ∏ l : Fin k, ((Nat.card (IsLocalRing.ResidueField W) : ℝ) ^ (l.val + 1) - 1) /
        (Nat.card (IsLocalRing.ResidueField W) - 1) := by
  have h_iff {τ : Fin k → ℕ} {g : GL (Fin k) W} :
      g ∈ parahoric W τ ↔ ∀ ⦃i j : Fin k⦄, τ i < τ j → ¬IsUnit (g i j) := by
    simp [parahoric, parabolic, BlockTriangular]
  -- The entries of the Levi subgroup between the blocks vanish, and
  -- `twoBlock k r i < twoBlock k r j` implies `i < j`.
  have h_levi : levi W (twoBlock k r) ≤ parahoric W (twoBlock k r) :=
    fun g hg ↦ h_iff.2 fun i j h_lt ↦ by simp [show g i j = 0 from hg i j h_lt.ne]
  have h_iwahori_le : parahoric W Fin.val ≤ parahoric W (twoBlock k r) := fun g hg ↦
    h_iff.2 fun i j h_lt ↦ h_iff.1 hg (by grind [twoBlock] : i.val < j.val)
  calc ((parahoric W (twoBlock k r)).index *
          (parahoric W Fin.val).relIndex (levi W (twoBlock k r)) : ℝ)
      ≤ (parahoric W (twoBlock k r)).index *
          (parahoric W Fin.val).relIndex (parahoric W (twoBlock k r)) := by
        gcongr
        exact relIndex_le_of_le_right h_levi index_ne_zero_of_finite
    _ = (parahoric (k := k) W Fin.val).index := by
        rw [mul_comm, ← cast_mul, relIndex_mul_index h_iwahori_le]
    _ ≤ (parabolic (R := IsLocalRing.ResidueField W)
          (OrderDual.toDual ∘ (Fin.val : Fin k → ℕ))).index := by
        grw [parahoric, index_comap, relIndex_le_of_le_right le_top index_ne_zero_of_finite,
          relIndex_top_right]
    _ ≤ _ := index_borel_le

end HeckeColength

end
