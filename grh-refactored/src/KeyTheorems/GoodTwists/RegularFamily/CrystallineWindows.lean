module

public import KeyTheorems.GoodTwists.RegularFamily.CrystallineDefectData

/-! # Uniform bounds for crystalline jump windows -/

@[expose] public section



namespace GoodTwists.Selmer

open NumberField

/-- The shifted weights, the margin at each level prime, and the crystalline
size conditions hold at every lift index once the margins and the shift bound
hold at the largest index. -/
theorem LiftJumpWindows.ofLiftWeights_bounds
    {E : Type} [Field E] (highPlaces : Finset (InfinitePlace E))
    (base : InfinitePlace E → ℕ) (otherBase highBase halfGap : ℕ)
    (ranks : LiftRankBounds) (levelPrime : Fin 2 → ℕ)
    (h_base : ∀ v, base v = ite (v ∈ highPlaces) (h := Classical.dec (v ∈ highPlaces)) highBase otherBase)
    (h_pos : 0 < ranks.t) (h_gap : 3 * ranks.t ≤ halfGap)
    (h_other : ∀ n, otherBase + (ranks.m * (2 * halfGap) + halfGap) +
      (6 * (4 * ranks.t + (halfGap ^ 2 + 1)) + (ranks.r ^ 2 * ((ranks.r + ranks.t) * ranks.r + 1) ^ 2 + 2)) <
        levelPrime n)
    (h_high : ∀ n, highBase + (ranks.m * (2 * halfGap) + halfGap) +
      (6 * (4 * ranks.t + (halfGap ^ 2 + 1)) + (ranks.r ^ 2 * ((ranks.r + ranks.t) * ranks.r + 1) ^ 2 + 2)) <
        levelPrime n)
    (h_sizes : CrystallineSizes (ranks.k * ranks.t) ranks.m halfGap otherBase highBase
      (ranks.m * (2 * halfGap) + halfGap) (halfGap ^ 2 + 1) (4 * ranks.t)) :
    let windows := ofLiftWeights highPlaces otherBase highBase halfGap ranks.t
    windows.HasWeightEndpoints ranks ⟨halfGap, fun i v ↦ SchurModule.liftWeightAt (base v) halfGap i⟩ ∧
    (∀ n, ∀ i ≤ ranks.m, ∀ σ : E →+* ℂ,
      windows.start i σ + 6 * (4 * ranks.t + (halfGap ^ 2 + 1)) +
        ranks.r ^ 2 * ((ranks.r + ranks.t) * ranks.r + 1) ^ 2 + 2 < levelPrime n) ∧
    ∀ i ≤ ranks.m, CrystallineSizes (ranks.k * ranks.t) ranks.m halfGap
      windows.otherBase windows.highBase (windows.shift i) (halfGap ^ 2 + 1) (4 * ranks.t) := by
  intro windows
  refine ⟨hasWeightEndpoints_ofLiftWeights highPlaces otherBase highBase
    (weights := ⟨halfGap, fun i v ↦ SchurModule.liftWeightAt (base v) halfGap i⟩) h_pos h_gap ?_, ?_, ?_⟩
  · intro i _ σ
    exact congrArg (fun w ↦ SchurModule.liftWeightAt w halfGap i) (h_base (InfinitePlace.mk σ))
  · intro n i hi σ
    simpa only [Nat.add_assoc] using
      start_ofLiftWeights_add_lt highPlaces (length := ranks.t) hi σ (h_other n) (h_high n)
  · intro i hi
    refine { h_sizes with shift_lt := ?_ }
    change i * (2 * halfGap) + halfGap - 2 * ranks.t < halfGap ^ 2 + 1
    exact (Nat.sub_le ..).trans_lt
      ((Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _).trans_lt h_sizes.shift_lt)

end GoodTwists.Selmer
