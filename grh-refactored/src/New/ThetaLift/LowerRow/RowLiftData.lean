module

public import New.AutomorphicForm.Spaces.Forms
public import Lib.Weil.Seesaw
public import New.ThetaLift.DescentPair.AuxiliaryPair
public import New.YoungDiagram.Parameters
public import New.ThetaFunction.SpaceTheta.VacuumData
public import New.YoungDiagram.LiftIndicesAndLabels
public import New.NumberTheory.Fields.SplitLevel.Residues
public import New.YoungDiagram.LiftRanks
public import New.AutomorphicForm.Levels.SourceLevel
public import New.AutomorphicForm.Levels.SourceForms
public import New.NumberTheory.Fields.SplitLevel.ScalarFinAtPlace
public import Lib.ClassField.Avatar.HeckeBaseChange
public import Lib.ClassField.HeckeCharacter.TameModulus
public import Lib.GLn.Branching.IntegralMap
public import Lib.Weil.DualPair.LevelModulus
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.NumberTheory.Fields.ChosenPlaces.ChosenResidueGroupOrders
public import New.Setting.ResidueCharacterOrder
public import New.NumberTheory.Fields.SplitLevel.SplitPrimeValuations
public import New.ThetaLift.Chains.LiftChains
public import Lib.General.LinearAlgebra.BlockEmbeddings
public import Lib.Shimura.HeckeTower.HeckeData
public import Lib.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Fields.FieldSizes.ArithmeticScaleBounds
public import New.Setting.ScaleAndTowerBounds
public import New.NumberTheory.Fields.LiftWeightsLevelsAndTwists
public import New.NumberTheory.Fields.ChosenPlaces.ChosenPlaceFamily
public import Lib.LocalGL.Shintani.LabelCharacters
public import New.NumberTheory.Fields.SplitLevel.MatrixReduction
public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import Lib.General.LinearAlgebra.TensorChains
public import New.YoungDiagram.Weights
public import New.NumberTheory.Fields.SplitLevel.SquarefreeIdeles
public import New.AutomorphicForm.Spaces.GradedLattices
public import New.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Lib.Weil.Periods.Grading
public import Lib.Adelic.AutomorphicForms.PAdicGauge
public import Lib.Adelic.Unitary.NegativeSignCounts
public import Lib.ClassField.HeckeCharacter.AlgebraicValues
public import Lib.Weil.DualPair.WeilAction
public import New.AutomorphicForm.FormSpaces.PrincipalForms -- shake: keep
public import New.AutomorphicForm.Levels.TwistLevels
public import New.NumberTheory.Fields.ChosenPlaces.ChosenPlaceIdeal

/-!
# Row data for the lower chain

The point data define the kernels and their translates for the successive
spaces `Y_j` of the lower chain.
-/

@[expose] public section

noncomputable section

namespace New.Data

section ChainData

open stdLevel

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar) (j : ℕ)

/-- The inclusion of the basis index set of Y_j in that of Y_{j+1} as the first summand. -/
abbrev inclY : D.Y j ↪ D.Y (j + 1) := Function.Embedding.inl

/-- At a place w of the modulus Q of ϑ the character `D.liftTamePart ϑ j w` = ω_w^j ψ_w equals the
tame part ψ_w = `ϑ.tamePart w` of ϑ, since w is not chosen and ω = `D.chiMLocal` is trivial at such
places. -/
lemma liftTamePart_eq_of_mem_Q (w : ϑ.Q) : D.liftTamePart ϑ j w = ϑ.tamePart w := by
  simp [liftTamePart, IsChosen, (D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl w.prop)).right.left]

/-- The group ∏_w GL(Y_j mod w) of families of invertible matrices indexed by the basis of Y_j, one
over the residue field of each level place w: the chosen places (the left summand of the index set)
and the places of the modulus Q of ϑ (the right summand). The reductions of an integral point of
U(Y_j) at the level places form such a family. -/
abbrev LevelReductionsY : Type :=
  ∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
    GL (D.Y j) (ResField ((D.levelPlaces ϑ).placeAt x))

/-- The datum `Υ_{j+1}` on `Hom(Y_j, Y_{j+1})`: at the level places (the chosen places and those of
`ϑ.Q`) it is the indicator function of the inclusion matrix modulo their product, and at the other
finite places it is the vacuum (`New.vacuumDatum`). -/
def pointDatumY : ((D.spaceY j).hom (D.spaceY (j + 1))).finitePart :=
  delta% vacuumDatum (D.spaceY j) (D.spaceY (j + 1)) (D.twistModulus ϑ 1)
    (Pi.single (inclMatrix (D.twistModulus ϑ 1).ResidueRing (D.inclY j)) 1)

/-- The Weil representation of U(Y_j) × U(Y_{j+1}) on data on Hom(Y_j, Y_{j+1}), with splitting
characters νυ^⌊n/2⌋ for the two ranks n, ν = μ⁰_{j+1}ϑ^{j+1}. -/
abbrev thetaKernelY :
    ThetaKernel (𝒮 ((D.spaceY j).hom (D.spaceY (j + 1)))) (D.spaceY j) (D.spaceY (j + 1)) :=
  pairThetaKer (D.spaceY j) (D.spaceY (j + 1)) (rankTwist (D.chainChar ϑ (j + 1)) (D.Y j))
    (rankTwist (D.chainChar ϑ (j + 1)) (D.Y (j + 1)))

/-- The tame part of the character μ⁰_{j+1}ϑ^{j+1} of lift j + 1, a family of characters of the
residue fields. -/
abbrev chainTamePart : (w : New.FinPlace D.E) → MulChar (ResField w) ℂ :=
  D.liftTamePart (TameChar.pow ϑ (j + 1)) (j + 1)

/-- Let `k`, `k'` be integral finite points of `U(Y_j)`, `U(Y_{j+1})` with reductions `g`, `g'` at
the level places. Assume `g' ι = ι g` at each of them, where `ι = inclMatrix _ (D.inclY j)` is the
matrix of the inclusion `Y_j → Y_{j+1}`, so that `g' ι` is the submatrix of the columns of `g'`
indexed by `Y_j`. Then in the Weil representation `New.Data.thetaKernelY` the pair `(k, k')`
multiplies the datum `New.Data.pointDatumY` by the product over the level places of
`ψ (det g') / ψ (det g)`, for `ψ` the tame character `New.Data.chainTamePart`. -/
lemma thetaKernelY_omega_pointDatumY_eq_smul {k : stdLevel D.E (D.Y j)}
    {k' : stdLevel D.E (D.Y (j + 1))} {g : LevelReductionsY ϑ j} {g' : LevelReductionsY ϑ (j + 1)}
    (hk : reduceFamily (D.levelPlaces ϑ).placeAt k = g)
    (hk' : reduceFamily (D.levelPlaces ϑ).placeAt k' = g')
    (h_incl : ∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
      (g' x).val.submatrix id (D.inclY j) =
        inclMatrix (ResField ((D.levelPlaces ϑ).placeAt x)) (D.inclY j) * (g x).val) :
    (thetaKernelY ϑ j).ω ((1, k), 1, k') (pointDatumY ϑ j) =
      (∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
          chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g' x).val.det /
            chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g x).val.det) •
        pointDatumY ϑ j := by
  subst hk hk'
  let 𝔪 : Modulus D.E := D.twistModulus ϑ 1
  -- `(k, k')` fixes the inclusion matrix modulo `𝔪`: check it at each place.
  have h_fixes :
      inclMatrix 𝔪.ResidueRing (D.inclY j) =
        (𝔪.reductionGL k')⁻¹.val * inclMatrix 𝔪.ResidueRing (D.inclY j) *
          (𝔪.reductionGL k).val := by
    refine (Modulus.matrix_eq_iff_map_modulusResidue_eq (𝔪 := D.twistModulus ϑ 1)
      (D.levelPlaces ϑ).apart.injective (D.levelPlaces ϑ).ideal_levelModulus_one).2 fun x ↦ ?_
    let w : New.FinPlace D.E := (D.levelPlaces ϑ).placeAt x
    have h_comm :
        inclMatrix (ResField w) (D.inclY j) * (stdLevel.reduceAt w k).val =
          (stdLevel.reduceAt w k').val * inclMatrix (ResField w) (D.inclY j) := by
      rw [mul_inclMatrix]
      exact (h_incl x).symm
    have h_place : inclMatrix (ResField w) (D.inclY j) = (stdLevel.reduceAt w k'⁻¹).val *
        (inclMatrix (ResField w) (D.inclY j) * (stdLevel.reduceAt w k).val) := by
      simp [h_comm]
    simpa [𝔪, ← map_inv, map_inclMatrix, Matrix.mul_assoc] using h_place
  have h_datum :
      (pointDatumY ϑ j : 𝒮 ((D.spaceY j).hom (D.spaceY (j + 1)))) =
        modDatum (D.spaceY j) (D.spaceY (j + 1)) 𝔪
          (Pi.single (inclMatrix 𝔪.ResidueRing (D.inclY j)) 1) Fock.vacVector :=
    (modDatum_vacVector (D.spaceY j) (D.spaceY (j + 1)) _).symm
  -- The tame part of the character is trivial away from the level places, so on integral points
  -- the character of the determinant is the product of the tame parts at the level places.
  have h_tame : ∀ u ∉ Set.range (D.levelPlaces ϑ).placeAt, chainTamePart ϑ j u = 1 :=
    fun _ hu ↦ D.liftTamePart_eq_one_of_notMem_levelPlaces (TameChar.pow ϑ (j + 1)) (j + 1) hu
  have h_char :
      pairChar (rankTwist (D.chainChar ϑ (j + 1)) (D.Y j))
          (rankTwist (D.chainChar ϑ (j + 1)) (D.Y (j + 1)))
          (((1, k.val), 1, k'.val) : New.G D.E (D.signsY j) × New.G D.E (D.signsY (j + 1))) =
        ∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
          chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x)
              (reduceFamily (D.levelPlaces ϑ).placeAt k' x).val.det /
            chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x)
              (reduceFamily (D.levelPlaces ϑ).placeAt k x).val.det := by
    rw [Finset.prod_div_distrib]
    simp [D.hasWeight_liftChar.hasWeight_rankTwist.apply_det_eq_prod
      (D.levelPlaces ϑ).apart.injective h_tame, reduceFamily, chainTamePart, div_eq_mul_inv]
  rw [← h_char, h_datum]
  exact Exchange.pairWeil_modDatum_single k k' h_fixes

end ChainData

section Parameters

open Finset Nat Fintype Exchange

variable {P : Parameters} (D : Data P)

attribute [-grind] m_even

/-- For `j ≤ m` the rank of `Y_j` is at most `n_m = k + m (t + 1)`. -/
lemma card_Y_le {j : ℕ} (hj : j ≤ D.m) : Fintype.card (D.Y j) ≤ D.n D.m := by
  have h_card : Fintype.card (D.Y j) = D.r + j * D.t := by simp [← D.card_rowIndex]
  grind [n, D.r_add_one, Nat.mul_le_mul_right D.t hj]

end Parameters

end New.Data

end

@[expose] public section

noncomputable section

namespace New.Data

open NumberField TensorProduct Seesaw Space Ideal Matrix Finset TensorChain Grading Modulus Weil

variable {P : Parameters} {D : Data P}

/-- For finite adelic points `y k` of the unitary groups, the datum `New.Data.pointDatumY ϑ k` on
Hom(Y_k, Y_{k+1}) moved by `(y k, y (k + 1))` under the finite Weil representation
`New.Seesaw.liftWeilFin` with the character `D.chainChar ϑ (k + 1)` of lift `k + 1`. -/
def translatedPointDatumY (ϑ : D.TameChar) (y : ∀ _ : ℕ, _) (k : ℕ) :=
  liftWeilFin (D.chainChar ϑ (k + 1)) (y k, y (k + 1)) (pointDatumY ϑ k)

end New.Data

end

@[expose] public section

noncomputable section

namespace New.Data

open NumberField TensorProduct Seesaw Space Ideal Matrix Finset TensorChain Grading Modulus Weil stdLattice

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar)

/-- Elements of the levels at `Y_k` and `Y_{k+1}` fix the datum `pointDatumY ϑ k` of lift `k + 1` of
the lower chain. -/
lemma liftWeilFin_pointDatumY (k : ℕ) {u : Gf D.E (D.Y k)} {u' : Gf D.E (D.Y (k + 1))}
    (hu : u ∈ levelY ϑ k) (hu' : u' ∈ levelY ϑ (k + 1)) :
    liftWeilFin (D.chainChar ϑ (k + 1)) (u, u') (pointDatumY ϑ k) = pointDatumY ϑ k := by
  -- `u` and `u'` reduce to 1 at every place of the level, so the factor in the action is 1.
  obtain ⟨hu_int, hu_red⟩ := mem_levelOf.1 hu
  obtain ⟨hu'_int, hu'_red⟩ := mem_levelOf.1 hu'
  ext1
  simpa using! thetaKernelY_omega_pointDatumY_eq_smul ϑ k hu_red hu'_red fun _ ↦
    (Matrix.mul_one _).symm

/-- The modulus `D.twistModulus ϑ 1` is the product of the chosen places and the places of `ϑ.Q`.
The finite datum `pointDatumY ϑ k` on `Hom(Y_k, Y_{k+1})` is the indicator function of the inclusion
matrix modulo it, and the vacuum at the other places. This datum is fixed by the Heisenberg
translation `finHeisenbergOp` by the generator of the modulus times any integral vector `x`. -/
lemma finHeisenbergOp_generator_smul_pointDatumY (k : ℕ) {x : D.Y (k + 1) × D.Y k → 𝔸f D.E}
    (hx : x ∈ stdLattice D.E (D.Y (k + 1) × D.Y k)) :
    finHeisenbergOp ((D.spaceY k).hom (D.spaceY (k + 1))) ((D.twistModulus ϑ 1).generator.val • x)
      (pointDatumY ϑ k).val = (pointDatumY ϑ k).val := by
  set 𝔪 : Modulus D.E := D.twistModulus ϑ 1
  -- The datum is a combination of translates `finHeisenbergOp t vacElem` of the vacuum, with
  -- `star 𝔪.generator • t` integral.
  obtain ⟨c, hc, h_sum⟩ : IsAdmissibleCombination
      (fun t : D.Y (k + 1) × D.Y k → 𝔸f D.E ↦
        finHeisenbergOp ((D.spaceY k).hom (D.spaceY (k + 1))) t
          ((D.spaceY k).hom (D.spaceY (k + 1))).vacElem)
      (translations (D.Y (k + 1) × D.Y k) 1 (star 𝔪.generator.val)) 1 _ _ 0 (pointDatumY ϑ k).val :=
    isAdmissibleCombination_schrodingerOp_of_reduction _ _ (g := 0) (hg := by simp)
      (hΨ_int := by simp [ite_mem, Pi.single_apply]) (hΨ_size := id) (huv := projOn_vacElem _)
      (d := ⟨𝔪.generator.val, 𝔪.generator_mem⟩)
      (hd := by simp [𝔪, reduction_eq_zero_iff_generator_inv_mul_mem])
  rw [h_sum, map_finsuppSum]
  refine Finsupp.sum_congr fun t ht ↦ ?_
  have h_int : star 𝔪.generator.val • t ∈ stdLattice D.E (D.Y (k + 1) × D.Y k) := fun i ↦
    mem_Ô.mpr (hc.support_subset t ht i · (mod_cast Ideal.one_notMem _))
  -- So the translation by `𝔪.generator • x` commutes with the one by `t`, and it fixes the vacuum.
  have h_comm : stdLattice.selfDualAddChar D.E (𝔪.generator.val * star t ⬝ᵥ x) = 1 := by
    simpa using mem_stdLattice_iff_selfDualAddChar.mp hx (star 𝔪.generator.val • t) h_int
  simp [finHeisenbergOp_comm _ (_ • x), h_comm,
    finHeisenbergOp_vacElem (smul_mem_stdLattice 𝔪.generator_mem hx)]

end New.Data

end

@[expose] public section

noncomputable section

namespace New.Data

open NumberField TensorProduct Seesaw Space Ideal Matrix Finset TensorChain Grading Modulus Weil

variable {P : Parameters} (D : Data P)

/-- Let `ϑ` be a tame character of `U(1)(𝔸)`, with tame part supported on the finite set of places
`ϑ.Q`, and let `q = ϑ.normQ` be the product of the norms of these places. Let `Y k = D.spaceY k` be
the hermitian spaces of the chain, with bases `D.Y k ⊆ D.Y (k + 1)`. The datum `pointDatumY ϑ k` on
`Hom(Y k, Y (k + 1))` is the indicator of the matrix of this inclusion modulo the product of the
prime divisors of `D.piM` and the places of `ϑ.Q`, and the vacuum at the other finite places. It is
a finite combination of Heisenberg translates of the vacuum by adelic matrices `x` with
`star D.piM * x` integral away from `q`. The coefficients become integral away from `q` after
multiplication by the number of matrices modulo `D.piM`, and the absolute sum of their images under
any automorphism of `ℂ` is at most `1`, so this bound holds whatever the proposition `p` under which
it is asked for. -/
lemma isAdmissibleCombination_pointDatumY (ϑ : D.TameChar) (k : ℕ) (p : Prop) :
    IsAdmissibleCombination
      (fun x : D.Y (k + 1) × D.Y k → 𝔸f D.E ↦
        ((D.spaceY k).hom (D.spaceY (k + 1))).finHeisenbergOp x
          (vacElem ((D.spaceY k).hom (D.spaceY (k + 1)))))
      (translations (D.Y (k + 1) × D.Y k) ϑ.normQ (star (D.piM : 𝔸f D.E))) ϑ.normQ
      (absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 1) × D.Y k)) p 1
      (pointDatumY ϑ k : 𝒮 ((D.spaceY k).hom (D.spaceY (k + 1)))) := by
  -- The datum is the Schrödinger operator of the indicator `Ψ` of the class `M` of the inclusion
  -- matrix, applied to the vacuum.
  let R : Type := (D.twistModulus ϑ 1).ResidueRing
  let M : Matrix (D.Y (k + 1)) (D.Y k) R := inclMatrix _ (D.inclY k)
  let Ψ : (D.Y (k + 1) × D.Y k → R) → ℂ := Pi.single M 1 ∘ vecToMatrix
  have hΨ_zero (x : D.Y (k + 1) × D.Y k → R) (hx : x ≠ matrixToVec M) : Ψ x = 0 :=
    Pi.single_eq_of_ne (fun h : vecToMatrix x = M ↦ hx (congrArg matrixToVec h)) 1
  have hΨ_size (σ : ℂ ≃+* ℂ) : ∑ x, ‖σ (Ψ x)‖ ≤ 1 := by
    rw [Fintype.sum_eq_single (matrixToVec M) fun x hx ↦ by simp [hΨ_zero x hx]]
    simp [Ψ]
  have h_datum : (pointDatumY ϑ k : 𝒮 ((D.spaceY k).hom (D.spaceY (k + 1)))) =
      ((D.spaceY k).hom (D.spaceY (k + 1))).schrodingerOp (D.twistModulus ϑ 1).places
        ((D.twistModulus ϑ 1).liftFn Ψ)
        (vacElem _) := rfl
  rw [h_datum]
  exact isAdmissibleCombination_schrodingerOp _ _ (D.piM_mul_normQ_mem_ideal ϑ)
    (fun x ↦ by simp [Ψ, Pi.single_apply, ite_mem]) (fun _ ↦ hΨ_size) (projOn_vacElem _)

/-- Let `ϑ` be a tame character of `U(1)(𝔸)`, with tame part supported on the finite set of places
`ϑ.Q`, and let `q = ϑ.normQ` be the product of the norms of these places. Let every finite adelic
point `y k` of the unitary group of `Y k = D.spaceY k` be integral away from `q`. The datum
`pointDatumY ϑ k` on `Hom(Y k, Y (k + 1))`, moved by `(y k, y (k + 1))` under the Weil
representation, is a finite combination of Heisenberg translates of the vacuum by matrices `x` with
`star D.piM * x` integral away from `q`. The coefficients become integral away from `q` after
multiplication by the number of matrices modulo `D.piM`, and if `ϑ.Q` is empty the absolute sum of
their images under any automorphism of `ℂ` is at most `1`. -/
lemma isAdmissibleCombination_translatedPointDatumY (ϑ : D.TameChar) {y : ∀ k : ℕ, Gf D.E (D.Y k)}
    (hy : ∀ k : ℕ, y k ∈ localLevel (D.Y k) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) (k : ℕ) :
    IsAdmissibleCombination
      (fun x : D.Y (k + 1) × D.Y k → 𝔸f D.E ↦
        ((D.spaceY k).hom (D.spaceY (k + 1))).finHeisenbergOp x
          (vacElem ((D.spaceY k).hom (D.spaceY (k + 1)))))
      (translations (D.Y (k + 1) × D.Y k) ϑ.normQ (star (D.piM : 𝔸f D.E))) ϑ.normQ
      (absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 1) × D.Y k)) (ϑ.Q = ∅) 1
      (translatedPointDatumY ϑ y k : 𝒮 ((D.spaceY k).hom (D.spaceY (k + 1)))) := by
  -- The pair `(y k, y (k + 1))` acts as a character value `c` times the Weil action of one element
  -- `g` of the finite unitary group of the space of maps.
  let V : Space D.E (D.Y (k + 1) × D.Y k) (homSigns (D.signsY k) (D.signsY (k + 1))) :=
    (D.spaceY k).hom (D.spaceY (k + 1))
  let pair : New.G D.E (D.signsY k) × New.G D.E (D.signsY (k + 1)) := ((1, y k), (1, y (k + 1)))
  let g : Gf D.E (D.Y (k + 1) × D.Y k) := (G.onHom pair).2
  let c : ℂ := pairChar (rankTwist (D.chainChar ϑ (k + 1)) (D.Y k))
    (rankTwist (D.chainChar ϑ (k + 1)) (D.Y (k + 1))) pair
  have h_act : (translatedPointDatumY ϑ y k : 𝒮 V) = c • V.ω (1, g) (pointDatumY ϑ k) := by
    rw [← G.onHom_fin]
    rfl
  have hg : g ∈ localLevel _ {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal} :=
    fun w hw ↦ G.onHom_atPlace_mem (hy k w hw) (hy (k + 1) w hw)
  -- The number `c` is a quotient of values, at the determinants of `y (k + 1)` and `y k`, of
  -- characters that have a weight.
  have hc_int : c ∈ integralAway ϑ.normQ := fun l _ hl ι ↦ by
    simp [c, pair, D.hasWeight_liftChar.hasWeight_rankTwist.norm_apply_detFin_eq_one,
      localLevel_le_integralAbove_of_coprime hl (hy _)]
  have hc_size (σ : ℂ ≃+* ℂ) : ‖σ c‖ ≤ 1 := by
    simp [c, pair, D.hasWeight_liftChar.hasWeight_rankTwist.norm_map_eq_one, funext_iff]
  -- Expand the datum in translates of the vacuum and move each translate by `g`.
  let A : AddSubgroup (D.Y (k + 1) × D.Y k → 𝔸f D.E) :=
    translations _ ϑ.normQ (star (D.piM : 𝔸f D.E))
  have h_term (x : D.Y (k + 1) × D.Y k → 𝔸f D.E) (hx : x ∈ A) :
      IsAdmissibleCombination (fun z ↦ V.finHeisenbergOp z V.vacElem) A ϑ.normQ 1 (ϑ.Q = ∅) 1
        (V.ω (1, g) (V.finHeisenbergOp x V.vacElem)) :=
    isAdmissibleCombination_weil_of_mem_localLevel V hg (star_mem_Ô (coe_mem_Ô _)) hx
      fun hQ ↦ by simp [hQ]
  have h_moved : IsAdmissibleCombination (fun z ↦ V.finHeisenbergOp z V.vacElem) A ϑ.normQ
      (absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 1) × D.Y k)) (ϑ.Q = ∅) 1
      (V.ω (1, g) (pointDatumY ϑ k)) :=
    ((D.isAdmissibleCombination_pointDatumY ϑ k _).map (V.ω (1, g)).toLinearMap).bind 1 1 h_term
      (mul_one _).dvd fun _ ↦ by simp
  rw [h_act]
  exact h_moved.smul hc_int fun _ ↦ hc_size

end New.Data

end
