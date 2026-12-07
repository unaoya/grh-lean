module

public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.DeepLevelPeterssonRestriction
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.PeterssonRestrictionSurjectivity
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.StationaryRestrictionPoint
public import KeyTheorems.ChainVolume.GridPaths.FirstColumnDiagonalPeriods
public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.DeepLevelVanishing
public import KeyTheorems.ChainVolume.GridPaths.PathData

/-!
# Surjectivity of the stationary Petersson restriction

Vanishing against all diagonal restrictions gives surjectivity of the
Petersson map. The deep-level estimates supply the vanishing at the
stationary restriction point.
-/

open AutomorphicForm DiscreteSeries MatrixAlgebra NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section

open NumberField in
/-- The diagonal Petersson map is surjective if `V.petersson y (φ ∘ embed) = 0`
for every upper-level form `φ` forces `y = 0`, where `embed` is the translated
inclusion into the orthogonal sum with the line. -/
private theorem UnitaryGroups.Space.surjective_diagonalPeterssonMap_of_vanishing
    {E n n' : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {t : n' → ℤˣ} {V : Space E n s} {W : Space E n' t}
    {K : Subgroup (Gf E n)} {J : Subgroup (Gf E n')}
    {k : Bool → GInf E s → ℂ} {k' : GInf E t → ℂ}
    (hK : ThetaLift.Exchange.IsConjKernelPair k)
    (line : Unit → ℤˣ) (σ : n ⊕ Unit ≃ n')
    (h_signs : Sum.elim s line ∘ σ.symm = t)
    (h_sum : W = (V.sum (signedSpace E line)).reindex σ h_signs)
    (q : Gf E Unit) (g : GInf E t)
    [finite : Module.Finite ℂ (levelSpace (V.formRep (k false)) K)]
    (h_zero : ∀ y : levelSpace (V.formRep (k false)) K,
      (∀ φ : levelSpace (W.formRep k') J,
        V.petersson y.val (fun x ↦ φ.val (G.reindex σ h_signs (G.sum (x, 1, q)) * (g, 1))) = 0) →
      y = 0) :
    Function.Surjective (diagonalPeterssonMap
      (levelSpace (V.formRep (k false)) K) (levelSpace (W.formRep k') J)
      (conjugateDiagonalPeriod (hK false).right
        (ThetaLift.diagonalLinePeriod (d := true) hK line σ h_signs h_sum q g))) := by
  let A := levelSpace (V.formRep (k false)) K
  let B := levelSpace (W.formRep k') J
  let P := ThetaLift.diagonalLinePeriod (d := true) (k' := k') hK line σ h_signs h_sum q g
  let r := diagonalPeterssonMap A B (conjugateDiagonalPeriod (hK false).right P)
  refine LinearMap.range_eq_top.1 (range_eq_top_of_petersson_restrictions r
    (LinearMap.id : B →ₗ[ℂ] B) (fun x ↦ G.reindex σ h_signs (G.sum (x, 1, q)) * (g, 1))
    Function.surjective_id ?_ h_zero)
  intro φ y
  refine star_injective ?_
  calc
    star (V.petersson y.val (r φ).val) = innerₛₗ ℂ (r φ).val y.val :=
      inner_conj_symm (𝕜 := ℂ) (r φ).val y.val
    _ = conjugateDiagonalPeriod (hK false).right P φ.val y.val :=
      diagonalPeterssonMap_inner A B (conjugateDiagonalPeriod (hK false).right P) φ y
    _ = star (V.petersson y.val (fun x ↦ φ.val (G.reindex σ h_signs
        (G.sum (x, 1, q)) * (g, 1)))) := by
      refine congrArg star ?_
      exact (ThetaLift.diagonalLinePeriod_apply (d := true) hK line σ h_signs h_sum q g
        (conjForm (hK false).right y.val) φ.val).trans (by simp [petersson])

open NumberField MeasureTheory Matrix U Norms.L2Operator ComplexConjugate UnitaryGroups.Space in
/-- The deep principal-level vanishing criterion makes the diagonal Petersson map
surjective at any archimedean point with the stated local pairing bounds. -/
private theorem UnitaryGroups.Space.surjective_diagonalPeterssonMap_of_deepLevel
    {E n : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype n] [DecidableEq n] [Nonempty n]
    {M conductor A L N : ℕ} [NeZero M] [NeZero conductor]
    {a : RingOfIntegers E} [Fact (a ≠ 0)] {β m : ℝ}
    {s : n → ℤˣ} {t : n ⊕ Unit → ℤˣ} {V : Space E n s}
    {K : Subgroup (Gf E n)} {l : InfinitePlace E → HCParam s}
    {l' : InfinitePlace E → HCParam t}
    [finite : Module.Finite ℂ (levelSpace
      (V.formRep (ThetaLift.Exchange.kernelPair (fun w ↦ l w) s false)) K)]
    (h_signs : Sum.elim s (1 : Unit → ℤˣ) = t)
    (h_gap : ∀ w, (l w).HasLargeGap (4 * A))
    (h_gap' : ∀ w, (l' w).HasLargeGap (2 * A))
    (h_entry : ∀ w i, |l w i| ≤ L)
    (h_sizes : HasDeepLevelSizes E n M conductor a A L N β m)
    (h_shallow : principalLevel n (M : RingOfIntegers E) ≤ K)
    (h_deep : principalLevel n a ≤ K)
    (h_different : (conductor : RingOfIntegers E) ∈ differentIdeal ℤ (RingOfIntegers E))
    {ω : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (h_place : ∀ w : InfinitePlace E,
      ‖(ω w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β ∧
      volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1} ≤ β ^ N *
        ‖∫ r : USign s, (l w).dsCoeff r *
          conj ((toHCParam (s ⊕ᵥ 1) (l' w)).dsCoeff
            ((ω w)⁻¹ * inl s 1 r * ω w : USign (s ⊕ᵥ (1 : Unit → ℤˣ))))‖)
    {W : Space E (n ⊕ Unit) t}
    {h_sum : W = (V.sum (signedSpace E (1 : Unit → ℤˣ))).reindex (.refl (n ⊕ Unit)) h_signs}
    (hK : ThetaLift.Exchange.IsConjKernelPair (ThetaLift.Exchange.kernelPair (fun w ↦ l w) s)) :
    Function.Surjective (diagonalPeterssonMap
      (levelSpace (V.formRep (ThetaLift.Exchange.kernelPair (fun w ↦ l w) s false)) K)
      (levelSpace (W.formRep (typeKernel l' t)) (principalLevel (n ⊕ Unit) a))
      (conjugateDiagonalPeriod (hK false).right
        (ThetaLift.diagonalLinePeriod (S := V) (T := W) (k' := typeKernel l' t)
          (d := true) hK 1 (.refl (n ⊕ Unit)) h_signs h_sum 1 (h_signs ▸ ω)))) := by
  subst W
  refine surjective_diagonalPeterssonMap_of_vanishing
    (V := V) (K := K) (J := principalLevel (n ⊕ Unit) a) (k' := typeKernel l' t)
    hK 1 (.refl (n ⊕ Unit))
    h_signs rfl 1 (h_signs ▸ ω) ?_
  intro y h_orth
  refine Subtype.ext (Subtype.ext ?_)
  exact eq_zero_of_deepLevel_petersson_restrictions (h_signs := h_signs)
    h_gap h_gap' h_entry h_sizes h_shallow h_deep h_different ω h_place
    y.val y.prop fun φ hφ ↦ h_orth ⟨φ, hφ⟩

open NumberField Fintype UnitaryGroups.Space in
/-- The stationary restriction point gives a surjective diagonal Petersson map
when the lower and upper parameters and the levels satisfy the deep-level bounds. -/
theorem UnitaryGroups.Space.surjective_diagonalPeterssonMap_at_stationaryRestrictionPoint
    {E n X : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype X]
    {M conductor A L h r : ℕ} [NeZero M] [NeZero conductor]
    {a : RingOfIntegers E} [Fact (a ≠ 0)] {β m : ℝ}
    {s : n → ℤˣ} {t : n ⊕ Unit → ℤˣ} {V : Space E n s}
    {K : Subgroup (Gf E n)} {l : InfinitePlace E → HCParam s}
    {l' : InfinitePlace E → HCParam (Sum.elim s (1 : Unit → ℤˣ))}
    {B : InfinitePlace E → ℝ} {e : X ⊕ Fin r ≃ n} {e' : X ⊕ Fin (r + 1) ≃ n ⊕ Unit}
    [finite : Module.Finite ℂ (levelSpace
      (V.formRep (ThetaLift.Exchange.kernelPair (fun w ↦ l w) s false)) K)]
    (h_signs : Sum.elim s (1 : Unit → ℤˣ) = t)
    (hr : Even r)
    (h_steep : ∀ w, IsSteep (l w) (B w) e)
    (h_steep' : ∀ w, IsSteep (-(l' w)) (B w) e')
    (hB : ∀ w, 1 ≤ B w)
    (h_gap : ∀ w, (l w).HasLargeGap h) (h_gap' : ∀ w, (l' w).HasLargeGap h)
    (h_entry : ∀ w i, |l w i| ≤ L) (h_entry' : ∀ w i, |l' w i| ≤ L)
    (hβ : 10 ^ 12 ≤ β) (h_rank : card (n ⊕ Unit) + card n + L ≤ β)
    (h_size : ∀ w, card (n ⊕ Unit) ^ 4 * (6 * B w) ^ (2 * r + 2) ≤ β)
    (hh : 10 ^ 30 * ((card (n ⊕ Unit) + card n) ^ 2 * β.log) ^ 3 ≤ h)
    (h_deep_gap : ∀ w, (l w).HasLargeGap (4 * A))
    (h_deep_gap' : ∀ w, (toHCParam t (l' w)).HasLargeGap (2 * A))
    (h_sizes : HasDeepLevelSizes E n M conductor a A L
      (20 * (card (n ⊕ Unit) + card n) ^ 2) β m)
    (h_shallow : principalLevel n (M : RingOfIntegers E) ≤ K)
    (h_deep : principalLevel n a ≤ K)
    (h_different : (conductor : RingOfIntegers E) ∈ differentIdeal ℤ (RingOfIntegers E))
    {W : Space E (n ⊕ Unit) t}
    {h_sum : W = (V.sum (signedSpace E (1 : Unit → ℤˣ))).reindex (.refl (n ⊕ Unit)) h_signs}
    (hK : ThetaLift.Exchange.IsConjKernelPair (ThetaLift.Exchange.kernelPair (fun w ↦ l w) s)) :
    Function.Surjective (diagonalPeterssonMap
      (levelSpace (V.formRep (ThetaLift.Exchange.kernelPair (fun w ↦ l w) s false)) K)
      (levelSpace (W.formRep (typeKernel (fun w ↦ toHCParam t (l' w)) t)) (principalLevel (n ⊕ Unit) a))
      (conjugateDiagonalPeriod (hK false).right
        (ThetaLift.diagonalLinePeriod (S := V) (T := W) (k' := typeKernel (fun w ↦ toHCParam t (l' w)) t)
          (d := true) hK 1 (.refl (n ⊕ Unit)) h_signs h_sum 1
            (reindexedStationaryRestrictionPoint h_signs hr h_steep h_steep' hB h_gap)))) := by
  have h_place := stationaryRestrictionPoint_spec hr h_steep h_steep' hB h_gap h_gap'
    h_entry h_entry' hβ h_rank h_size hh
  exact surjective_diagonalPeterssonMap_of_deepLevel
    (V := V) (W := W) (K := K) (l := l) (l' := fun w ↦ toHCParam t (l' w))
    (h_sum := h_sum) (finite := finite) h_signs h_deep_gap h_deep_gap' h_entry
    h_sizes h_shallow h_deep h_different
    (ω := stationaryRestrictionPoint hr h_steep h_steep' hB h_gap) h_place hK

end
