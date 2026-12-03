module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.ThetaLift.SingleLifts.ChainGoodLifts
public import New.AutomorphicForm.FormSpaces.GoodFormMultiplicities
public import New.LowerBound.ComparisonGeometry.GluedForms
public import New.LowerBound.ComparisonOperators.ProductsSpan
public import New.LowerBound.FalseLifts.PeriodVanishing
public import New.AutomorphicForm.FormSpaces.GoodLevelDimension

/-!
# Form tuples and the divided splitting

The form tuples on the second factor, the split index space, and the lattices used by the gluing map.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows SchurModule.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory

open LinearMap Fintype LevelPlaces DescentPair

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

/-! ### Tuples of forms on `V°`, the splitting and the lattices -/

/-- The hook number `hk` of the diagram `μ⁻`, which gives the weight of the forms on `V°`. -/
abbrev hookNumberMinus : ℤ :=
  hookNumber (untwistedDescentPair j).colsMinus (rankAt fun _ ↦ D.SecondFactorIndex)

/-- The values of the forms on `V°`, with the invariant metric. -/
@[implicit_reducible] def SecondFactorFormValues : Type :=
  WeylIndex D.SecondFactorIndex (untwistedDescentPair j).colsMinus → ℂ

instance : NormedAddCommGroup (SecondFactorFormValues j) :=
  Matrix.toNormedAddCommGroup _ weylGramOver_posDef

instance : InnerProductSpace ℂ (SecondFactorFormValues j) := .ofCore (F := _ → ℂ) _

instance : Module.Finite ℂ (SecondFactorFormValues j) := .pi

/-- `𝒜^⊕`: one copy of the forms on `V°` for each choice. The level `J (ϖ²)` is sufficiently small
(all stabilisers of classes are trivial), so a form is the table of its values at representatives
of the classes, and an inner product is a plain sum over the classes. -/
abbrev _root_.New.Data.FormTuple : Type := PiLp 2 fun _ : ChoiceIndex j × D.SecondFactorClasses ↦
  SecondFactorFormValues j

open scoped Classical in
/-- A tuple placed at choice `i` has the supplied value at that choice and zero elsewhere. -/
lemma formTuple_toLp_single_apply (i i' : ChoiceIndex j)
    (ζ : D.SecondFactorClasses → SecondFactorFormValues j) (c : D.SecondFactorClasses) :
    (WithLp.toLp 2 (Function.uncurry (Pi.single i ζ)) : FormTuple j) (i', c) =
      if i' = i then ζ c else 0 := by
  by_cases hi : i' = i
  · subst i'
    simp only [Function.uncurry_def, Pi.single_eq_same, ite_true]
  · simp only [Function.uncurry_def, Pi.single_eq_of_ne hi, Pi.zero_apply, ite_eq_right hi]

open scoped Classical in
/-- The conjugate theta pairing is the sum of the inner products of the kernel and form
coordinates at each class. -/
lemma star_thetaKernelPairing_eq_sum_inner
    (ζ : D.SecondFactorClasses → SecondFactorFormValues j) (g : G D.E (D.signsW j)) :
    star (thetaKernelPairing j ζ g) =
      ∑ c : D.SecondFactorClasses, @inner ℂ (SecondFactorFormValues j) _
        (star ∘ kernelVector (untwistedDescentPair j) (upsilonU1 ^ (D.m / 2 - j : ℤ))
          (D.untwistedModulus 2) (Pi.single (inclMatrix _ Sum.inl) 1)
          (untwistedDescentPair j).colsMinus g c.out : SecondFactorFormValues j)
        (ζ c) := by
  simp [thetaKernelPairing_apply, secondFactorThetaKernel_apply, inner, letterPoly, toPoly,
    linearCombination_apply, ← modKernelBilin_apply, Matrix.mulVec, dotProduct]
  rfl

variable {j} in
/-- A tuple of forms on `V°` is integral at the place `φ` over `p` if all its values are, that is,
have `weylGauge` at most `1`. A matrix acts on the values by its inverse transpose, so the gauge is
that of the conjugate vector at the conjugate place. -/
def IsIntegralFormTuple {p : ℕ} [Fact p.Prime] (φ : PadicPlace p) (ζ : FormTuple j) : Prop :=
  ∀ b : ChoiceIndex j × D.SecondFactorClasses,
    weylGauge (ι := ⟨φ.ιₚ.comp conj⟩) (untwistedDescentPair j).colsMinus 0 b.2.out (star (ζ b)) ≤ 1

variable {j} in
/-- The squared norm `‖ζ‖_σ²` of a tuple of forms on `V°`: a plain sum over the classes. -/
def formTupleNormSq (σ : ℂ ≃+* ℂ) (ζ : FormTuple j) : ℝ :=
  ∑ b : ChoiceIndex j × D.SecondFactorClasses, weylNormSq (σ ∘ ζ b)

/-- The rank `r + 9 m + 1` of `V″` is at most `2 n_m`. -/
lemma card_firstFactorIndex_le_two_mul_n : card (FirstFactorIndex j) ≤ 2 * D.n D.m := by
  rw [card_firstFactorIndex]
  linarith [D.six_mul_r_le_n, D.r_add_one, D.hundred_mul_m_add_nine_lt_k]

variable (D) in
/-- The rank `r + t = 6 r` of `V_j` is at most `2 n_m`. -/
lemma card_rowIndex_sum_fin_le_two_mul_n : card (D.RowIndex ⊕ Fin D.t) ≤ 2 * D.n D.m := by
  rw [D.card_rowIndex_sum_fin]
  linarith [D.six_mul_r_le_n, D.t_eq_five_mul_r]

/-- The carrier directions are placed in the definite summand of the first factor. Number the
two carrier blocks consecutively, then use the initial segment of `D.FlatIndex`. The former
`nonempty_carrierIndex_embedding_firstFactorIndex` established that the first factor had
enough indices. -/
def carrierIndexToFlatFirstFactor : D.CarrierIndex ↪ FirstFactorIndex j :=
  (finSumFinEquiv.toEmbedding.trans
    (Fin.castLEEmb (by omega : 2 * D.m + D.m ≤ 6 * D.m + 1))).trans Function.Embedding.inr

variable (D) in
/-- The rank of `V°` is at most `t = 5 r`. -/
lemma card_secondFactorIndex_le : card D.SecondFactorIndex ≤ D.t := by
  rw [Fintype.card_sum, Fintype.card_fin, D.card_rowIndex]
  grind [D.hundred_mul_m_add_nine_lt_k, D.r_add_one, D.t_eq_five_mul_r]

/-- If `card N ≤ card n` and the diagram `κ` has no column of height at least `card N`, then
`HasColumnsBelow n N κ` holds. -/
lemma hasColumnsBelow_of_eq_zero {Φ n N : Type} [Fintype n] [Fintype N] {κ : Φ → ℕ → ℕ}
    (h_card : card N ≤ card n) (h_zero : ∀ (τ : Φ) (h : ℕ), card N ≤ h → κ τ h = 0) :
    HasColumnsBelow n N κ := by
  refine ⟨fun τ ↦ ⟨h_card, fun h h_mem ↦ h_zero τ h (mem_Ioo.1 h_mem).1.le⟩, funext fun τ ↦ ?_⟩
  simp [schurDetExp, h_zero τ (card N) le_rfl]

/-- The indices of `V″ ⊕ V°` other than those of `W_j` in `V″` are `t` in number. -/
lemma card_padIndex_sum_flatIndex_sum_secondFactorIndex :
    card (PadIndex j ⊕ D.FlatIndex ⊕ D.SecondFactorIndex) = D.t := by
  have k_large : 100 * D.m + 9 < D.k := D.hundred_mul_m_add_nine_lt_k
  have r_add_one : D.r + 1 = D.k + D.m := D.r_add_one
  have t_eq : D.t = 5 * D.r := D.t_eq_five_mul_r
  have j_le : j.val ≤ D.m := j.2.2
  simp only [Fintype.card_sum, Fintype.card_fin, D.card_rowIndex]
  omega

variable (ϑ : D.Twist)

/-- For the `j`-th pair `W_j, V_j` and the summand `V″` of `V_j` with basis `FirstFactorIndex j`:
the rank of `V″` is at most that of `V_j`, and the diagram `μ⁺`, given by its numbers `colsPlus τ h`
of columns of height `h` at the infinite place `τ`, has no column whose height is at least the rank
of `V″` and below the rank of `V_j`. -/
lemma hasColumnsBelow_colsPlus :
    HasColumnsBelow (D.RowIndex ⊕ Fin D.t) (FirstFactorIndex j) (D.descentPair ϑ j).colsPlus := by
  have k_large : 100 * D.m + 9 < D.k := D.hundred_mul_m_add_nine_lt_k
  have r_add_one : D.r + 1 = D.k + D.m := D.r_add_one
  refine hasColumnsBelow_of_eq_zero ?_ fun τ h h_le ↦ ?_
  · have t_eq : D.t = 5 * D.r := D.t_eq_five_mul_r
    rw [card_firstFactorIndex, D.card_rowIndex_sum_fin]
    omega
  · -- the entry `h - 1` of the row parameter lies below `-w_j`
    have h_rank : D.posRank j ≤ h - 1 := by
      have j_le : j.val ≤ D.m := j.2.2
      rw [card_firstFactorIndex] at h_le
      rw [posRank]
      omega
    have h_below : D.targetParameter τ (h - 1) + D.liftWeight j τ ≤ -D.halfGap :=
      D.targetParameter_add_liftWeight_le_neg_halfGap τ h_rank
    simp only [descentPair]
    omega

/-- For `D.descentPair ϑ j`, its diagram `μ⁻` (`colsMinus`) satisfies `HasColumnsBelow`: the rank of
`V°` is at most that of `V_j` (`D.RowIndex ⊕ Fin D.t`), and `μ⁻` has no column whose height is at
least the rank of `V°` and below the rank of `V_j`. -/
lemma hasColumnsBelow_colsMinus :
    HasColumnsBelow (D.RowIndex ⊕ Fin D.t) D.SecondFactorIndex (D.descentPair ϑ j).colsMinus := by
  refine hasColumnsBelow_of_eq_zero ?_ fun τ h h_le ↦ ?_
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · -- as `r ≤ h`, both entries of the row parameter in the formula are the entry `0`
    have h_index : D.r - h - 1 = D.r - h := by
      rw [Fintype.card_sum, D.card_rowIndex] at h_le
      omega
    simp only [descentPair, h_index]
    omega

/-- The splitting `V_j = V″ ⊕ V°` of the basis, for the pair `descentPair ϑ j`. The indices of `W_j`
come first in `V″`. The divided directions are given by an arbitrary embedding of `D.CarrierIndex`
in `FirstFactorIndex j`. The splitting and both embeddings in `FirstFactorIndex j` do not depend on
the twist. -/
def splittingV : DividedSplitting (FirstFactorIndex j) D.SecondFactorIndex D.CarrierIndex
  (D.descentPair ϑ j)
    Function.Embedding.inl where
  -- keep the indices of `W_j`, which come first in `V″`, and number the remaining ones
  ε := (Equiv.sumAssoc ..).trans <| (Equiv.sumAssoc ..).trans <|
    Equiv.sumCongr 1 (Fintype.equivFinOfCardEq
      (card_padIndex_sum_flatIndex_sum_secondFactorIndex j))
  fixedEmb := inl.trans Function.Embedding.inl
  equiv_inl_fixedEmb _ := rfl
  dividedEmb := carrierIndexToFlatFirstFactor j
  hasColumnsBelow := ⟨hasColumnsBelow_colsPlus j ϑ, hasColumnsBelow_colsMinus j ϑ⟩

/-- The level `J_Λ` on `V″` of a matrix `Λ` modulo `ϖ²`. It is `rowFixingLevel` for the rows of `Λ`
and of `ϖ • 1`: its elements are `1` modulo `ϖ` and fix `Λ` modulo `ϖ²`, and modulo `ϖ² Q`, for `Q`
the product of the twist places, their columns off the indices of `W_j` are those of the identity
matrix. -/
abbrev gluingLevel
    (Λ : Matrix D.CarrierIndex (FirstFactorIndex j)
      (D.descentPair ϑ j).chosenModulusSq.ResidueRing) :
    Subgroup (Gf D.E (FirstFactorIndex j)) :=
  rowFixingLevel (D.descentPair ϑ j).toLevelPlaces ((splittingV j ϑ).stackOverGenScalar Λ)
    (splittingV j ϑ).fixedEmb

/-- The level `J_Λ` (`gluingLevel`) is sufficiently small: at every point `g` the stabiliser
`classAut` is trivial. -/
lemma classAut_gluingLevel_eq_bot
    (Λ : Matrix D.CarrierIndex (FirstFactorIndex j) (D.descentPair ϑ j).chosenModulusSq.ResidueRing)
    (g : Gf D.E (FirstFactorIndex j)) :
    classAut (stdSpace D.E (FirstFactorIndex j)).embFin.range (gluingLevel j ϑ Λ) g = ⊥ := by
  have h_le : gluingLevel j ϑ Λ ≤ D.chosenLevel := rowFixingLevel_le_levelOf (splittingV j ϑ) Λ
  exact D.classAut_eq_bot_of_le_chosenLevel h_le (card_firstFactorIndex_le_two_mul_n j) g

/-- For each residue matrix used in gluing, the lattice at the chosen places for the trivial
twist. Its point is used at every twist. -/
abbrev GluingLattices :=
  Matrix D.CarrierIndex (FirstFactorIndex j)
      (D.descentPair (1 : D.Twist) j).chosenModulusSq.ResidueRing →
    DividedLattice (D.descentPair (1 : D.Twist) j)

/-- Every residue matrix can be assigned an admissible lattice. Build the family by inserting
each matrix in the finite residue space. -/
lemma exists_gluingLattices :
    ∃ L : GluingLattices j, ∀ s, (splittingV j 1).IsGlued s (L s) := by
  classical
  let A := Matrix D.CarrierIndex (FirstFactorIndex j)
    (D.descentPair (1 : D.Twist) j).chosenModulusSq.ResidueRing
  obtain ⟨L₀, -⟩ := (splittingV j 1).exists_isGlued (0 : A)
  have h_finite (t : Finset A) :
      ∃ L : GluingLattices j, ∀ s ∈ t, (splittingV j 1).IsGlued s (L s) := by
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨fun _ ↦ L₀, by simp⟩
    | @insert s t hst ih =>
      obtain ⟨L, hL⟩ := ih
      obtain ⟨Lₛ, hLₛ⟩ := (splittingV j 1).exists_isGlued s
      refine ⟨Function.update L s Lₛ, fun q hq ↦ ?_⟩
      rcases Finset.mem_insert.1 hq with rfl | hq
      · simpa using hLₛ
      · have h_ne : q ≠ s := fun he ↦ hst (he ▸ hq)
        simpa [Function.update_of_ne h_ne] using hL q hq
  obtain ⟨L, hL⟩ := h_finite Finset.univ
  exact ⟨L, fun s ↦ hL s (Finset.mem_univ s)⟩

-- Keeps definitional checks from unfolding the finite sums.
/-- The lattice at the twist `ϑ` with the same point as the supplied lattice for the residue
matrix `i.1` at the trivial twist. -/
def glueLattice (L : GluingLattices j) (i : ChoiceIndex j) :
    DividedLattice (D.descentPair ϑ j) :=
  { L i.1 with }

/-- A lattice that is glued for the twist `ϑ'` is glued for the twist `ϑ`. -/
lemma isGlued_splittingV_of_isGlued {ϑ' : D.Twist}
    {Λ : Matrix D.CarrierIndex (FirstFactorIndex j) (D.descentPair ϑ'
      j).chosenModulusSq.ResidueRing}
    {L : DividedLattice (D.descentPair ϑ' j)} (hL : (splittingV j ϑ').IsGlued Λ L) :
    (splittingV j ϑ).IsGlued Λ { L with } :=
  -- the conditions on a lattice do not involve the twist, up to unfolding
  { hL with }

/-- The lattice `glueLattice j ϑ i` is glued for the matrix `Λ = i.1` (`IsGlued`): the congruence
modulo `ϖ` that defines it is, after a translation by a unique element of `congruenceGroup`, a
pair of conditions on the blocks `V″` and `V°`, and its inverse is integral on most of `V″`. -/
lemma isGlued_glueLattice {L : GluingLattices j}
    (hL : ∀ s, (splittingV j 1).IsGlued s (L s)) (i : ChoiceIndex j) :
    (splittingV j ϑ).IsGlued i.1 (glueLattice j ϑ L i) :=
  isGlued_splittingV_of_isGlued j ϑ (hL i.1)

end New.Rows

end
