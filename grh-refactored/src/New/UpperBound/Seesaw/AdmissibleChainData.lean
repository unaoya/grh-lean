module

public import New.NumberTheory.Sizes.LevelPrimes
public import New.NumberTheory.Levels.LevelN.Idele
public import New.ThetaLift.UpperRow.FlipScaleOfData
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumLattice
public import AutomorphicTheory.ThetaFunction.SpaceTheta.StandardDataStability
public import AutomorphicTheory.ThetaLift.EdgePairs.AdmissibleEvaluation
public import AutomorphicTheory.ThetaLift.EdgePairs.NeighbourVacuum
public import New.ThetaLift.LowerRow.RowChain
public import New.UpperBound.Seesaw.EdgePairEvaluation
public import New.UpperBound.Seesaw.WeightedLevelClasses

/-!
# Evaluated data as admissible combinations of glued translates of the vacuum

The data `pointDatumY ϑ k` of the chain of spaces `D.spaceY k`, moved by elements that are integral
away from the level of the twist, are admissible combinations of translates of the vacuum. The
tensor of their evaluations is an admissible combination of the glued translates
`New.Data.gluedVacuum` (`New.Data.gluedVacuumScale_spec`). Taking the weighted sum over the
outer variables gives the jointly invariant tensor `New.Data.seesawDatum`, with controlled
denominators and size (`New.Data.gluedVacuumScale_seesawDatum_spec`).

Notions from other files:

* `V.finHeisenbergOp x V.vacElem`: the translate of the vacuum of the space `V` by the finite adelic
  vector `x`, in the space `𝒮 V` of the Weil representation `V.ω`.
* `translations ι q d`, `weightedTranslations q d`: the finite adelic vectors `x` such that `d x`
  (respectively each `d i * x i`) is integral at the places not dividing `q`.
* `IsAdmissibleCombination v A q d p B z`: `z` is a finite combination of the `v x` with `x ∈ A`,
  whose coefficients times `d` are integral away from `q` and, if `p` holds, have absolute sum at
  most `B` under every automorphism of `ℂ`.
* `localLevel n S`: the elements of the finite adelic unitary group `Gf E n` that are integral at
  the places of `S`.
* `D.piM`: the integer `π̄₀ π̄₁` of `E`, whose prime divisors are the chosen places.
* An edge of the chain is an arrow `D.spaceY k → D.spaceY (k + 1)`; the pair of edges number `i`
  consists of the arrows from `2 i` to `2 i + 1` and from `2 i + 1` to `2 i + 2`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for the unfolding and the references. Here the
pairwise reconstruction gives a separate integrality estimate away from the conductor.
The only finite denominator in the coefficient estimate is a power of the residue matrix bound.
-/

/-! ## Scaling factors and the evaluation of a pair of edges -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

namespace New.Data

open TensorProduct Seesaw Prod Space Ideal Weil Matrix Grading Finset Modulus TensorChain
open scoped NumberField

variable {P : Parameters} (D : Data P)


variable {X X'' : Type}

/-- Let `β = D.piM` and `δ = divStar D.chosenIdele`, and let `κ` be factors on the rows
`PairIndex X X''`, each equal to `1` or `δ` and equal to `1` on the first block. Then `κ` is a
scaling (`IsScalingAtM`). The ratio satisfies `δ * star δ = 1` and equals `1` above `D.N`, where
`β` is a unit. The factors become integral after multiplication by `β̄`, and those of the
first block also become integral after multiplication by `β`. -/
lemma isScalingAtM_of_eq_one_or_eq {κ : PairIndex X X'' → 𝔸f D.E}
    (hκ : ∀ b : PairIndex X X'', κ b = 1 ∨ κ b = (divStar D.chosenIdele).val)
    (hκ_inl : ∀ a : X ⊕ Unit, κ (.inl a) = 1) :
    IsScalingAtM D.N (algebraMap (𝓞 D.E) (Ô D.E) D.piM) (divStar D.chosenIdele).val κ := by
  let β : Ô D.E := algebraMap (𝓞 D.E) (Ô D.E) D.piM
  have hβ : (β : 𝔸f D.E) ∈ Ô D.E := SetLike.coe_mem β
  have h_star (b : PairIndex X X'') : star (β : 𝔸f D.E) * κ b ∈ Ô D.E := by
    rcases hκ b with h_one | h_ratio
    · simpa only [h_one, mul_one] using star_mem_Ô hβ
    · rw [h_ratio]
      exact mem_Ô.2 fun w ↦ (D.v_star_piM_mul_chosenRatio w).trans_le (mem_Ô.1 hβ w)
  have h_selfOrConj : ∀ b : PairIndex X X'', selfOrConj β b * κ b ∈ Ô D.E := by
    rintro (a | b)
    · simp [selfOrConj, hκ_inl]
    · simpa [selfOrConj] using h_star (.inr b)
  exact
    { mul_star_self_eq_one := Unitary.mul_star_self_of_mem (divStar D.chosenIdele).property
      apply_eq_one := fun _ ↦ D.chosenRatio_apply_of_N_mem
      v_eq_one := fun _ ↦ D.v_piM_eq_one_of_N_mem
      eq_one_or_eq := hκ
      star_mul_mem := h_star
      selfOrConj_mul_mem := h_selfOrConj }

/-- The scaling of a pair of edges other than the last: the factors `1` on all rows
`PairIndex X X''` form a scaling for `β = D.piM` and `δ = divStar D.chosenIdele`
(see `isScalingAtM_of_eq_one_or_eq`). -/
lemma isScalingAtM_one :
    IsScalingAtM D.N (algebraMap (𝓞 D.E) (Ô D.E) D.piM) (divStar D.chosenIdele).val
      (1 : PairIndex X X'' → 𝔸f D.E) :=
  D.isScalingAtM_of_eq_one_or_eq (fun _ ↦ Or.inl rfl) fun _ ↦ rfl

/-- The scaling of the last pair of edges: the factors `lastScaling`, equal to `δ` at the last row
and to `1` elsewhere, form a scaling for `β = D.piM` and `δ = divStar D.chosenIdele`. -/
lemma isScalingAtM_lastScaling :
    IsScalingAtM D.N (algebraMap (𝓞 D.E) (Ô D.E) D.piM) (divStar D.chosenIdele).val
      (lastScaling X X'' (divStar D.chosenIdele).val) := by
  refine D.isScalingAtM_of_eq_one_or_eq ?_ fun a ↦ by simp [lastScaling]
  rintro (a | b | c) <;> simp [lastScaling]

/-- Evaluate the scale of the splitting at the adapted point, with scaling `1` for
`i < ϱ` and `lastScaling` for `i = ϱ`. The value is zero for `i > ϱ`. -/
noncomputable def evaluatedDatumScale (i : ℕ) : ℂ :=
  if hi : i < D.ϱ then
    (D.middlePairData i hi).evaluationScale (D.middlePairPoint i hi)
      D.isSplitSquarefree_piNIdele D.isScalingAtM_one
  else if hl : D.ϱ = i then
    (D.lastPairData i hl).evaluationScale (D.lastPairPoint i hl)
      D.isSplitSquarefree_piNIdele D.isScalingAtM_lastScaling
  else 0

/-- The chain of hermitian spaces `Y j = D.spaceY j` ends at `j = D.m = 2 ϱ + 2`, where `ϱ = D.ϱ`.
For `i ≤ ϱ`, `D.doubleLiftEvalY i` is the map, attached to the arrows
`Y (2 i) → Y (2 i + 1) → Y (2 i + 2)`, from data on `Hom(Y (2 i + 1), (Y (2 i))⁻ ⊕ Y (2 i + 2))` to
tensors of finite data on `Hom(X (2 i), X (2 i + 1))` and `Hom(X (2 i + 1), X (2 i + 2))`, for the
standard definite spaces with basis `X j = D.X j`. Let `β = D.piM` and `C = D.evaluatedDatumScale i`. For every `n` prime to the prime `D.N`, this map sends the translate of the vacuum by a matrix
that is integral away from `n` after multiplication by `β` on the rows of `Y (2 i)` and by `β̄` on
those of `Y (2 i + 2)` to a finite combination of the vectors
`C • gluedTranslate D.N D.piNPlaces (t₁, t₂)` with `β̄ t₁`, `β̄ t₂` integral away from `n`. The
coefficients are integral away from `n` after multiplication by the number of integral matrices
modulo `β` of shape `(X (2 i) ⊕ X (2 i + 2)) × X (2 i + 1)`, and the absolute sum of their images
under any automorphism of `ℂ` is at most `1`. Here `gluedTranslate` is the sum, over vectors with
simple poles at the places `D.piNPlaces` dividing `π = D.piN` (where `π π̄ = D.N`), of translates of
the tensor of the two vacua moved by `t₁` and `t₂`. -/
lemma isAdmissibleEval_doubleLiftEvalY (i : ℕ) (hi : i ≤ D.ϱ) :
    IsAdmissibleEval D.N D.piNPlaces (algebraMap (𝓞 D.E) (Ô D.E) D.piM) (D.doubleLiftEvalY i)
      (selfOrConj (algebraMap (𝓞 D.E) (Ô D.E) D.piM)) (D.evaluatedDatumScale i) := by
  -- Apply `isAdmissibleEval_finEval` to the middle pair (`i < ϱ`) or the last pair (`i = ϱ`).
  have h_scale : (flipScale D.E : 𝔸f D.E) * D.latticeScale (2 * i) =
      star (normNegOne (E := D.E) : 𝔸f D.E) * (divStar D.chosenIdele).val * D.latticeScale (2 * i + 2) := by
    rw [D.latticeScale_two_mul hi, Submonoid.coe_mul, ← mul_assoc, D.flipScale_mul_divStar_ideleA]
  rcases lt_or_eq_of_le hi with h_middle | rfl
  · rw [D.doubleLiftEvalY_of_lt i h_middle, evaluatedDatumScale, dite_eq_left h_middle]
    apply isAdmissibleEval_finEval (hP := D.isSplitLevel_piNPlaces) (hκ := D.isScalingAtM_one)
      (hπ := D.isSplitSquarefree_piNIdele) (hL := D.spansLattice_gradingY (2 * i + 1) _)
    · exact DoubleLiftData.evaluationPoint_isAdapted _ _ _ _ _ _
    · apply liftsNeighbours_middleDoubleLift (h_scale := h_scale) <;> apply D.spansLattice_gradingY
    · apply matchesDenominators_middleDoubleLift
  · -- The last space is standard (an instance argument of `liftsNeighbours_lastDoubleLift`), and
    -- its factor `latticeScale` is `1`.
    rw [D.doubleLiftEvalY_of_eq D.ϱ rfl, evaluatedDatumScale,
      dite_eq_right (lt_irrefl D.ϱ), dite_eq_left rfl]
    have h_std : (D.spaceY (2 * D.ϱ + 2)).IsStd := by
      rw [← D.m_eq_two_mul_varrho_add_two]
      exact D.isStd_spaceY_last
    have h_one : D.latticeScale (2 * D.ϱ + 2) = 1 := by
      simp [latticeScale, D.m_eq_two_mul_varrho_add_two]
    rw [h_one, OneMemClass.coe_one, mul_one] at h_scale
    apply isAdmissibleEval_finEval (hP := D.isSplitLevel_piNPlaces)
      (hκ := D.isScalingAtM_lastScaling) (hπ := D.isSplitSquarefree_piNIdele)
      (hL := D.spansLattice_gradingY (2 * D.ϱ + 1) _)
    · exact DoubleLiftData.evaluationPoint_isAdapted _ _ _ _ _ _
    · -- `D.piNIdele` is by definition the principal idele of `π`.
      apply liftsNeighbours_lastDoubleLift (hπ := rfl) (h_scale := h_scale)
      exact D.spansLattice_gradingY (2 * D.ϱ) _
    · apply matchesDenominators_lastDoubleLift (hδ := D.v_star_piM_mul_chosenRatio)

end New.Data

/-! ## The Weil action and products of translates of the vacuum -/

namespace New.Data

open NumberField TensorProduct Seesaw Space Ideal Matrix Finset TensorChain

variable {P : Parameters} (D : Data P)

/-- Let `Y j = D.Y j` and `X j = D.X j` be the basis index sets of the spaces `D.spaceY j` and of
the standard definite spaces of rank `D.n j`, for `j ≤ D.m = 2 D.ϱ + 2`, and let `i ≤ D.ϱ`. The
numbers of matrices modulo `D.piM` of the three shapes `Y (2 i + 1) × Y (2 i)`,
`Y (2 i + 2) × Y (2 i + 1)` and `(X (2 i) ⊕ X (2 i + 2)) × X (2 i + 1)` multiply to a divisor of
`D.residueMatrixCardBound ^ 4`, where `D.residueMatrixCardBound` is the norm of `D.piM` to the power
`D.n D.m ^ 2`. -/
lemma absNorm_pow_mul_card_dvd_residueMatrixCardBound_pow {i : ℕ} (hi : i ≤ D.ϱ) :
    absNorm (span {D.piM}) ^ Fintype.card (D.Y (2 * i + 1) × D.Y (2 * i)) *
        absNorm (span {D.piM}) ^ Fintype.card (D.Y (2 * i + 2) × D.Y (2 * i + 1)) *
        Nat.card (PairIndex (D.InitIndex (2 * i)) (D.InitIndex (2 * i + 2)) × D.X (2 * i + 1) →
          Ô D.E ⧸ span {algebraMap (𝓞 D.E) (Ô D.E) D.piM}) ∣
      D.residueMatrixCardBound ^ 4 := by
  -- All three are powers of the norm of `D.piM`, and all ranks are at most `D.n D.m`.
  have h_last : 2 * i + 2 ≤ D.m := by
    rw [D.m_eq_two_mul_varrho_add_two]
    omega
  let r : ℕ := D.n D.m
  have hY (j : ℕ) (hj : j ≤ 2 * i + 2) : Fintype.card (D.Y j) ≤ r :=
    D.card_Y_le (hj.trans h_last)
  have hX (j : ℕ) (hj : j ≤ 2 * i + 2) : Fintype.card (D.X j) ≤ r :=
    (D.card_X _).trans_le (D.n_mono (hj.trans h_last))
  have h_exp :
      Fintype.card (D.Y (2 * i + 1)) * Fintype.card (D.Y (2 * i)) +
          Fintype.card (D.Y (2 * i + 2)) * Fintype.card (D.Y (2 * i + 1)) +
          (Fintype.card (D.X (2 * i)) + Fintype.card (D.X (2 * i + 2))) *
            Fintype.card (D.X (2 * i + 1)) ≤ r ^ 2 * 4 :=
    calc
      _ ≤ r * r + r * r + (r + r) * r := by
        gcongr <;> first | exact hY _ (by lia) | exact hX _ (by lia)
      _ = r ^ 2 * 4 := by ring
  have h_bound : D.residueMatrixCardBound ^ 4 = absNorm (span {D.piM}) ^ (r ^ 2 * 4) := by
    rw [residueMatrixCardBound, absNorm_piM, ← pow_mul, ← pow_mul, mul_assoc]
  rw [Nat.card_fun, card_Ô_quot_span D.piM_ne_zero, Nat.card_eq_fintype_card, ← pow_add,
    ← pow_add, h_bound]
  exact pow_dvd_pow _ <| by
    simpa only [Fintype.card_prod, Fintype.card_sum (α := D.X (2 * i))] using h_exp

/-- Let `ϑ` be a tame character of `U(1)(𝔸)`, with tame part supported on the finite set of places
`ϑ.Q`, and let `q = ϑ.normQ` be the product of the norms of these places. Let every point `y k` of
the unitary group of `Y k = D.spaceY k` be integral away from `q`. The product `arrowProduct` of the
data `translatedPointDatumY ϑ y k` on `Hom(Y k, Y (k + 1))` and `translatedPointDatumY ϑ y (k + 1)`
on `Hom(Y (k + 1), Y (k + 2))` lies on `Hom(Y (k + 1), (Y k)⁻ ⊕ Y (k + 2))`. It is a finite
combination of translates of the vacuum by matrices that become integral away from `q` after
multiplication by `D.piM` on the rows of `Y k` and by its conjugate on those of `Y (k + 2)`. The
coefficients become integral away from `q` after multiplication by the numbers of matrices modulo
`D.piM` of the two shapes, and if `ϑ.Q` is empty the absolute sum of their images under any
automorphism of `ℂ` is at most `1`. -/
lemma isAdmissibleCombination_arrowProduct_translatedPointDatumY (ϑ : D.TameChar)
    {y : ∀ k : ℕ, Gf D.E (D.Y k)}
    (hy : ∀ k : ℕ, y k ∈ localLevel (D.Y k) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) (k : ℕ) :
    IsAdmissibleCombination
      (fun z : (D.Y k ⊕ D.Y (k + 2)) × D.Y (k + 1) → 𝔸f D.E ↦
        ((D.spaceY (k + 1)).hom (flipSum (D.spaceY k) (D.spaceY (k + 2)))).finHeisenbergOp z
          (vacElem ((D.spaceY (k + 1)).hom (flipSum (D.spaceY k) (D.spaceY (k + 2))))))
      (weightedTranslations ϑ.normQ fun r : (D.Y k ⊕ D.Y (k + 2)) × D.Y (k + 1) ↦
        selfOrConj (algebraMap (𝓞 D.E) (Ô D.E) D.piM) r.1)
      ϑ.normQ
      (absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 1) × D.Y k) *
        absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 2) × D.Y (k + 1)))
      (ϑ.Q = ∅) 1
      (arrowProduct (translatedPointDatumY ϑ y k : 𝒮 ((D.spaceY k).hom (D.spaceY (k + 1))))
        (translatedPointDatumY ϑ y (k + 1) : 𝒮 ((D.spaceY (k + 1)).hom (D.spaceY (k + 2))))) := by
  -- The product is bilinear and takes two translated vacua to a root of unity times a third.
  have h_bilinear := (D.isAdmissibleCombination_translatedPointDatumY ϑ hy k).map_bilinear
    arrowProduct.toLinearMap₁₂ (D.isAdmissibleCombination_translatedPointDatumY ϑ hy (k + 1))
  rw [abs_one, mul_one] at h_bilinear
  refine h_bilinear.of_eq_isOfFinOrder_smul fun _ ⟨hx, hx'⟩ ↦ ?_
  obtain ⟨hζ, hz, h⟩ := arrowTranslation_spec (β := algebraMap _ (Ô D.E) D.piM) _ _ _ hx hx'
  exact ⟨_, hζ, _, hz, h⟩

/-- For `i ≤ ϱ`, the datum `evaluatedDatum ϑ y i` is a finite combination of
`D.evaluatedDatumScale i • gluedTranslate D.N D.piNPlaces (t₁, t₂)` when the points
`y k` are integral away from `q = ϑ.normQ`, the product of the norms of places in `ϑ.Q`.
The map `D.doubleLiftEvalY i` takes the product of the moved data for
`Y (2 i) → Y (2 i + 1) → Y (2 i + 2)` to this datum.

The matrices `t₁` and `t₂` are indexed by the bases of the definite spaces and have
denominator `star D.piM` away from `q`. The sum `gluedTranslate` uses the tensor of the two
translated vacua and the simple poles at the places `D.piNPlaces` above `D.N`.
Multiplying each coefficient by `D.residueMatrixCardBound ^ 4` makes it integral away
from `q`. If `ϑ.Q = ∅`, the sum of absolute values of the coefficients after any
automorphism of `ℂ` is at most `1`. -/
lemma evaluatedDatumScale_spec {i : ℕ} (hi : i ≤ D.ϱ) :
    ∀ (ϑ : D.TameChar) (y : ∀ k : ℕ, Gf D.E (D.Y k)),
      (∀ k : ℕ, y k ∈ localLevel (D.Y k) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) →
        IsAdmissibleCombination
          (fun t : (D.X (2 * i + 1) × D.X (2 * i) → 𝔸f D.E) ×
              (D.X (2 * i + 2) × D.X (2 * i + 1) → 𝔸f D.E) ↦
            D.evaluatedDatumScale i • gluedTranslate D.N D.piNPlaces t)
          (translations (D.X (2 * i + 1) × D.X (2 * i)) ϑ.normQ (star (D.piM : 𝔸f D.E)) ×ˢ
            translations (D.X (2 * i + 2) × D.X (2 * i + 1)) ϑ.normQ (star (D.piM : 𝔸f D.E)))
          ϑ.normQ (D.residueMatrixCardBound ^ 4) (ϑ.Q = ∅) 1 (evaluatedDatum ϑ y i) := by
  -- The product of the two data is a combination of translates `V.finHeisenbergOp z V.vacElem` of
  -- the vacuum of `V = Hom(Y (2 i + 1), (Y (2 i))⁻ ⊕ Y (2 i + 2))`, and the evaluation takes each
  -- of these to a combination of the vectors `C • gluedTranslate …`. Substitute the latter.
  let β : Ô D.E := algebraMap (𝓞 D.E) (Ô D.E) D.piM
  let V := (D.spaceY (2 * i + 1)).hom (flipSum (D.spaceY (2 * i)) (D.spaceY (2 * i + 2)))
  have h_eval : IsAdmissibleEval D.N D.piNPlaces β (D.doubleLiftEvalY i) (selfOrConj β) (D.evaluatedDatumScale i) :=
    D.isAdmissibleEval_doubleLiftEvalY i hi
  intro ϑ y hy
  have h_coprime : D.N.Coprime ϑ.normQ := ϑ.coprime.coprime_mul_left
  have h_product :
      IsAdmissibleCombination (fun z ↦ D.doubleLiftEvalY i (V.finHeisenbergOp z V.vacElem))
        (weightedTranslations ϑ.normQ
          fun r : (D.Y (2 * i) ⊕ D.Y (2 * i + 2)) × D.Y (2 * i + 1) ↦ selfOrConj β r.1) ϑ.normQ
        (absNorm (span {D.piM}) ^ Fintype.card (D.Y (2 * i + 1) × D.Y (2 * i)) *
          absNorm (span {D.piM}) ^ Fintype.card (D.Y (2 * i + 2) × D.Y (2 * i + 1)))
        (ϑ.Q = ∅) 1 (evaluatedDatum ϑ y i) :=
    (D.isAdmissibleCombination_arrowProduct_translatedPointDatumY ϑ hy (2 * i)).map
      (D.doubleLiftEvalY i)
  exact h_product.bind _ 1 (h_eval ϑ.normQ (ϑ.Q = ∅) h_coprime)
    (D.absNorm_pow_mul_card_dvd_residueMatrixCardBound_pow hi)
    fun _ ↦ by simp

/-- The integral vacuum scale on edge `j` is the vacuum scale to the power
`card (X_{j+1} × X_j)`. -/
noncomputable def edgeVacuumScale (j : ℕ) : ℂ :=
  P.vacuumScale D.towerExp ^ Fintype.card (D.X (j + 1) × D.X j)

/-- The scale for the glued vacuum is
`∏ i ≤ ϱ, evaluatedDatumScale i / (edgeVacuumScale (2 i) * edgeVacuumScale (2 i + 1))`. -/
noncomputable def gluedVacuumScale : ℂ :=
  ∏ i ∈ range (D.ϱ + 1), D.evaluatedDatumScale i / (D.edgeVacuumScale (2 * i) * D.edgeVacuumScale (2 * i + 1))

/-- The chain of spaces `Y j = D.spaceY j` ends at `j = D.m = 2 D.ϱ + 2`.
Let `C = D.gluedVacuumScale`, the product of the pairwise evaluation scales divided by the
two edge vacuum scales at each pair. Let `ϑ` be a tame character of `U(1)(𝔸)`, with tame part supported on
the finite set of places `ϑ.Q`, let `q = ϑ.normQ` be the product of their norms, and let the points
`y k` of the unitary groups of the `Y k` be integral away from `q`. Then the pure tensor of the
vectors `evaluatedDatum ϑ y i` for `i ≤ D.ϱ` is a finite combination of the vectors
`C • D.gluedVacuum t`, where `t` is a tuple of matrices with denominator `star D.piM` away from `q`.
The coefficients times `D.residueMatrixCardBound ^ (2 * D.m)`, a power of the norm of `D.piM`, are
integral away from `q`, and if `ϑ.Q` is empty the absolute sum of their images under any
automorphism of `ℂ` is at most `1`. -/
lemma gluedVacuumScale_spec :
    ∀ (ϑ : D.TameChar) (y : ∀ k : ℕ, Gf D.E (D.Y k)),
      (∀ k : ℕ, y k ∈ localLevel (D.Y k) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) →
        IsAdmissibleCombination
          (fun t : D.Translations ↦ D.gluedVacuumScale • D.gluedVacuum t)
          (admissibleTranslations ϑ.normQ)
          ϑ.normQ (D.residueMatrixCardBound ^ (2 * D.m)) (ϑ.Q = ∅) 1
          (pure (evaluatedDatum ϑ y) (D.ϱ + 1)) := by
  -- Tensor the combinations of the pairs, and divide each constant by the factors `edgeVacuumScale` that relate
  -- the integral vacuum to the vacuum.
  let glued (i : ℕ) (t : D.Translations) :
      (D.homX (2 * i)).finitePart ⊗[ℂ] (D.homX (2 * i + 1)).finitePart :=
    gluedTranslate D.N D.piNPlaces (t (2 * i), t (2 * i + 1))
  let C := D.evaluatedDatumScale
  have hC (i : ℕ) (hi : i ≤ D.ϱ) := D.evaluatedDatumScale_spec hi
  -- `translateDatum t j` translates the integral vacuum, which is `D.edgeVacuumScale j` times the vacuum.
  have h_datum (t : D.Translations) (j : ℕ) : D.translateDatum t j =
      D.edgeVacuumScale j • (D.homX j).heisenbergFinPart (t j) ⟨vacElem _, vacElem_mem_finitePart⟩ :=
    ((D.homX j).heisenbergFinPart (t j)).map_smul (D.edgeVacuumScale j) ⟨vacElem _, vacElem_mem_finitePart⟩
  let c (i : ℕ) : ℂ := C i / (D.edgeVacuumScale (2 * i) * D.edgeVacuumScale (2 * i + 1))
  have h_factor (t : D.Translations) (i : ℕ) :
      C i • glued i t = c i • D.gluedDoubleLiftDatum (D.translateDatum t) i := by
    have h_const : c i * (D.edgeVacuumScale (2 * i) * D.edgeVacuumScale (2 * i + 1)) = C i :=
      div_mul_cancel₀ _ (by simp [edgeVacuumScale])
    simp only [glued, gluedTranslate, gluedDoubleLiftDatum, h_datum, smul_tmul_smul, map_smul,
      smul_smul, h_const]
  have h_pure (t : D.Translations) : pure (fun i ↦ C i • glued i t) (D.ϱ + 1) =
      (∏ i ∈ range (D.ϱ + 1), c i) • D.gluedVacuum t :=
    pure_smul _ c _ fun i _ ↦ h_factor t i
  have h_den : (D.residueMatrixCardBound ^ 4) ^ (D.ϱ + 1) = D.residueMatrixCardBound ^ (2 * D.m) := by
    rw [← pow_mul, D.m_eq_two_mul_varrho_add_two]
    ring
  intro ϑ y hy
  have h_tensor :
      IsAdmissibleCombination (fun t : D.Translations ↦ pure (fun i ↦ C i • glued i t) (D.ϱ + 1))
        (admissibleTranslations ϑ.normQ) ϑ.normQ ((D.residueMatrixCardBound ^ 4) ^ (D.ϱ + 1)) (ϑ.Q = ∅)
        (|1| ^ (D.ϱ + 1)) (pure (evaluatedDatum ϑ y) (D.ϱ + 1)) :=
    .pure (v := fun i x ↦ C i • gluedTranslate D.N D.piNPlaces x)
      (A := fun j ↦ translations (D.X (j + 1) × D.X j) ϑ.normQ (star (D.piM : 𝔸f D.E)))
      (D.residueMatrixCardBound ^ 4) 1 (D.ϱ + 1) fun i hi ↦ hC i (Nat.le_of_lt_succ hi) ϑ y hy
  simpa only [gluedVacuumScale, h_pure, c, C, h_den, abs_one, one_pow] using h_tensor

noncomputable section

open Function MulAction

variable {D}

/-! ### The tensor `φ_ξ` -/

/-- The tensor product of the evaluated data (`evaluatedDatum`) of all double lifts, translated by
representatives of the classes `c j` of the outer variables of the lower chain. -/
def evaluatedTensor (ϑ : D.TameChar) (c : ∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) :
    D.ChainTensor :=
  pure (evaluatedDatum ϑ fun i ↦ (c i).out) (D.ϱ + 1)

/-- At the classes of a tuple `y` of points of `G_f`, `evaluatedTensor ϑ` is the pure tensor
`pure (evaluatedDatum ϑ y) (D.ϱ + 1)`, built from the first `D.ϱ + 1` evaluated data. -/
lemma evaluatedTensor_mk (ϑ : D.TameChar) (y : ∀ i : ℕ, Gf D.E (D.Y i)) :
    (evaluatedTensor ϑ fun i : ℕ ↦ y i) = pure (evaluatedDatum ϑ y) (D.ϱ + 1) := by
  rw [evaluatedTensor, evaluatedDatum_out]

/-- The tensor `φ_ξ` for the upper chain is the sum of `evaluatedTensor` over the cuts for
stages `0` through `2 * D.ϱ + 1`, with each term weighted by the inverse of the product of
its class multiplicities. -/
def seesawDatum (ϑ : D.TameChar) (cuts : PositiveStageCuts ϑ) : D.ChainTensor :=
  cutSum ϑ cuts (2 * D.ϱ + 2) le_rfl (evaluatedTensor ϑ)

/-- The tensor `φ_ξ = seesawDatum ϑ cuts` for the chain `X_0 → ⋯ → X_m`, with `m = 2 ϱ + 2`, is
jointly invariant for `ϑ` (`IsInvariant`): it is fixed
by every tuple `b` with `b j` in the level `D.levelX j` of `X_j` and `b m = 1`. -/
lemma isInvariant_seesawDatum (ϑ : D.TameChar) (cuts : PositiveStageCuts ϑ)
    (h_cuts : ∀ k hk, IsIntegralBoundedOrbitCover ϑ (k + 1) hk (cuts k hk)) :
    (seesawDatum ϑ cuts).IsInvariant ϑ := by
  -- Translating the cut variables by the images of the tuple `b` does not change the weighted sum,
  -- and evaluation turns this translation into the joint action of `b`.
  intro b hb_top
  let bY (i : ℕ) : Gf D.E (D.Y i) :=
    if hi : i < 2 * D.ϱ + 2 then (D.gradingY i).inclXFin (b i) else 1
  rw [seesawDatum, map_cutSum, ← cutSum_comp_smul ϑ cuts h_cuts _ le_rfl (h := bY)
    (evaluatedTensor ϑ) (fun i hi ↦ ⟨b i, (b i).2, dite_eq_left hi⟩) fun i hi ↦ dite_eq_right hi.not_gt]
  congr with c
  simp only [evaluatedTensor, ← Quotient.mk_smul_out, evaluatedDatum_out,
    twoKernelAction, TensorChain.map_pure]
  refine (pure_congr fun i hi ↦ ?_).symm
  have h_lower (k : ℕ) (hk : k < 2 * D.ϱ + 2) : bY k = (D.gradingY k).inclXFin (b k) :=
    dite_eq_left hk
  have h_top : bY (2 * D.ϱ + 2) = (D.lastGrading D.m_eq_two_mul_varrho_add_two).inclXFin 1 := by
    simp [bY]
  simp only [evaluatedDatum, translatedPointDatumY, smul_eq_mul, ← Prod.mk_mul_mk, map_mul,
    Module.End.mul_apply]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
  · -- An earlier double lift is evaluated by a middle pair, which commutes with its three groups.
    simp (disch := lia) only [D.doubleLiftEvalY_of_lt i hi', h_lower]
    exact DoubleLiftData.finEval_arrowProduct_equivariant _ _
      (DoubleLiftData.evaluationPoint_isAdapted _ _ _ _ _ _) _ _ rfl _ _
  · -- The last double lift is evaluated by the last pair; there both `bY` and `b` end in `1`.
    simp (disch := lia) only [D.doubleLiftEvalY_of_eq D.ϱ rfl, h_lower, h_top, hb_top]
    exact DoubleLiftData.finEval_arrowProduct_equivariant _ _
      (DoubleLiftData.evaluationPoint_isAdapted _ _ _ _ _ _) _ _ (map_one _) _ _

/-- The tensor `φ_ξ = seesawDatum ϑ cuts` of data for the upper chain is a combination of translated
vacuum data, with bounds. There is one number `C` as follows for every tame character `ϑ`. Let `ϑ.Q`
be its modulus, a finite set of finite places, and `q = ϑ.normQ` the product of their norms. Let
`m = 2 ϱ + 2` be the number of lifts and `B = D.residueMatrixCardBound = D.M ^ (D.f * D.n D.m ^ 2)`,
with `D.M` the principal level and `D.n D.m` the rank of `X_m`. An element `x` of `Translations` is
a tuple of finite adelic matrices, one for each lift, and `D.gluedVacuum x` is the tensor of the
integral vacuum data translated by `x`. Then `φ_ξ` is a finite sum `∑ r x • C • D.gluedVacuum x`,
with coefficients `r x`, over `x` in `admissibleTranslations q`. Each `B ^ (2 m) * r x` is integral
at the primes not dividing `q`. If `ϑ.Q = ∅`, then `∑ ‖σ (r x)‖ ≤ B ^ (2 ϱ + 2)` for every
automorphism `σ` of `ℂ`. -/
lemma gluedVacuumScale_seesawDatum_spec (D : Data P) (ϑ : D.TameChar)
    (cuts : PositiveStageCuts ϑ) (h_cuts : ∀ k hk, IsIntegralBoundedOrbitCover ϑ (k + 1) hk (cuts k hk)) :
    let C := D.gluedVacuumScale
    IsAdmissibleCombination (fun x : Translations (P := P) (D := D) ↦ C • D.gluedVacuum x)
        (admissibleTranslations ϑ.normQ)
        ϑ.normQ (D.residueMatrixCardBound ^ (2 * D.m)) (ϑ.Q = ∅) (D.residueMatrixCardBound ^ (2 * D.ϱ + 2))
      (seesawDatum ϑ cuts) := by
  let C := D.gluedVacuumScale
  have h_comb := D.gluedVacuumScale_spec
  -- The values of `evaluatedTensor` at integral points are such combinations with size `1`, and
  -- `seesawDatum ϑ cuts` is an admissible combination of these values.
  have h_value (y : ∀ i : ℕ, localLevel (D.Y i) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) :
      IsAdmissibleCombination (fun x : Translations (P := P) (D := D) ↦ C • D.gluedVacuum x)
        (admissibleTranslations ϑ.normQ) ϑ.normQ (D.residueMatrixCardBound ^ (2 * D.m)) (ϑ.Q = ∅) 1
        (evaluatedTensor ϑ fun i : ℕ ↦ ⟦(y i).val⟧) := by
    simpa [evaluatedTensor_mk] using h_comb ϑ _ fun i ↦ (y i).2
  exact (isAdmissibleCombination_cutSum ϑ cuts h_cuts _ le_rfl _).bind _ 1
    (fun y _ ↦ h_value y) (one_mul _).dvd (by simp)

end

end New.Data
