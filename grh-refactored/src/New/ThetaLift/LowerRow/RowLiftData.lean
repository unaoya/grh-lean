module

public import AutomorphicTheory.ThetaLift.Weil.InclusionPointDatum
public import New.AutomorphicForm.Spaces.Forms
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import New.YoungDiagram.Grids.Parameters
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import New.YoungDiagram.Indices.RowIndices
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import New.YoungDiagram.Indices.LiftRanks
public import New.AutomorphicForm.Levels.SourceLevel
public import New.AutomorphicForm.Levels.SourceForms
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import New.Setting.Sizes.ResidueCharacterOrder
public import New.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Sizes.ArithmeticScaleBounds
public import New.Setting.Sizes.ScaleAndTowerBounds
public import New.NumberTheory.Twists.TameCharacters
public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import New.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import New.AutomorphicForm.FormSpaces.PrincipalForms -- shake: keep
public import New.AutomorphicForm.Levels.TwistLevels
public import New.NumberTheory.Levels.LevelM.ChosenPlaceIdeal

/-!
# Row data for the lower chain

The point data define the kernels and their translates for the successive
spaces `Y_j` of the lower chain.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

namespace ThetaLift

open Matrix NumberField Space stdLevel Weil.Seesaw ThetaLift.Seesaw stdLattice

variable {E n n' : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {t : n' → ℤˣ}
  (S : Space E n s) (T : Space E n' t) (L : LevelPlaces E) (incl : n ↪ n')

/-- The action on the inclusion datum of a pair whose residues intertwine the inclusion is the
ratio of the tame determinant characters. The former name
`thetaKernelY_omega_pointDatumY_eq_smul` referred to the standard row lift. -/
lemma pairWeil_inclusionPointDatum_eq_residueDetCharRatio_smul
    {χ : AutChar E} {e : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight e ψ) (h_tame : ∀ w ∉ Set.range L.placeAt, ψ w = 1)
    {k : stdLevel E n} {k' : stdLevel E n'}
    (h_incl : ∀ i : L.ChosenIndex ⊕ L.TwistIndex,
      (stdLevel.reduceAt (L.placeAt i) k').val * inclMatrix (ResField (L.placeAt i)) incl =
        inclMatrix (ResField (L.placeAt i)) incl * (stdLevel.reduceAt (L.placeAt i) k).val) :
    pairWeil S T (rankTwist χ n) (rankTwist χ n') ((1, k.val), 1, k'.val)
        (inclusionPointDatum S T (L.levelModulus 1) incl) =
      L.residueDetCharRatio (fun i ↦ ψ (L.placeAt i))
        (reduceFamily L.placeAt k) (reduceFamily L.placeAt k') •
          (inclusionPointDatum S T (L.levelModulus 1) incl : 𝒮 (S.hom T)) := by
  have h_char : pairChar (s := s) (s' := t) (rankTwist χ n) (rankTwist χ n')
      ((1, k.val), 1, k'.val) =
      L.residueDetCharRatio (fun i ↦ ψ (L.placeAt i))
        (reduceFamily L.placeAt k) (reduceFamily L.placeAt k') := by
    rw [LevelPlaces.residueDetCharRatio, Finset.prod_div_distrib]
    simp [hχ.hasWeight_rankTwist.apply_det_eq_prod L.apart.injective h_tame,
      reduceFamily, div_eq_mul_inv]
  rw [← h_char]
  exact pairWeil_inclusionPointDatum_eq_smul S T (L.levelModulus 1) incl L.apart.injective
    L.ideal_levelModulus_one h_incl

/-- The inclusion datum at the combined level is a combination of Heisenberg translates of the
vacuum. If `π` lies in the product of the chosen primes, the support and the coefficient
denominator are measured using `π`, away from the product of the norms of the twist places.
The sum of the absolute values of the conjugates of the coefficients is at most one.
The former name `isAdmissibleCombination_pointDatumY` referred to the standard row lift. -/
lemma isAdmissibleCombination_inclusionPointDatum
    {π : 𝓞 E} (hπ : π ∈ ∏ i : L.ChosenIndex, (L.chosenPlace i).asIdeal) (p : Prop) :
    let q := ∏ i : L.TwistIndex, (L.twistPlace i).q
    IsAdmissibleCombination
      (fun x : n' × n → 𝔸f E ↦ (S.hom T).finHeisenbergOp x (S.hom T).vacElem)
      (translations (n' × n) q (star (algebraMap (𝓞 E) (Ô E) π : 𝔸f E))) q
      (Ideal.absNorm (Ideal.span {π}) ^ Fintype.card (n' × n)) p 1
      (inclusionPointDatum S T (L.levelModulus 1) incl : 𝒮 (S.hom T)) := by
  let 𝔪 := L.levelModulus 1
  let M : Matrix n' n 𝔪.ResidueRing := inclMatrix _ incl
  let Ψ : (n' × n → 𝔪.ResidueRing) → ℂ := Pi.single M 1 ∘ vecToMatrix
  have hΨ_zero (x : n' × n → 𝔪.ResidueRing) (hx : x ≠ matrixToVec M) : Ψ x = 0 :=
    Pi.single_eq_of_ne (fun h : vecToMatrix x = M ↦ hx (congrArg matrixToVec h)) 1
  have hΨ_size (σ : ℂ ≃+* ℂ) : ∑ x, ‖σ (Ψ x)‖ ≤ 1 := by
    rw [Fintype.sum_eq_single (matrixToVec M) fun x hx ↦ by simp [hΨ_zero x hx]]
    simp [Ψ]
  have h_datum : (inclusionPointDatum S T (L.levelModulus 1) incl : 𝒮 (S.hom T)) =
      (S.hom T).schrodingerOp 𝔪.places (𝔪.liftFn Ψ) (S.hom T).vacElem := rfl
  dsimp only
  rw [h_datum]
  exact isAdmissibleCombination_schrodingerOp _ _ (L.mul_twistNorm_mem_levelModulus hπ)
    (fun x ↦ by simp [Ψ, Pi.single_apply, ite_mem]) (fun _ ↦ hΨ_size)
    (UnitaryGroups.Space.projOn_vacElem (S.hom T))

/-- Moving an inclusion datum by finite points that are integral away from the twist places
preserves its admissible expansion in translates of the vacuum. The coefficient bound is required
only under `p`, which implies that the product of the twist norms is one. -/
lemma isAdmissibleCombination_liftWeilFin_inclusionPointDatum
    {χ : AutChar E} {e : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight e ψ) {π : 𝓞 E} (hπ : π ∈ ∏ i : L.ChosenIndex, (L.chosenPlace i).asIdeal)
    {p : Prop} {x : Gf E n} {y : Gf E n'} :
    let q := ∏ i : L.TwistIndex, (L.twistPlace i).q
    (p → q = 1) →
    x ∈ localLevel n {w : FinPlace E | ↑q ∉ w.asIdeal} →
    y ∈ localLevel n' {w : FinPlace E | ↑q ∉ w.asIdeal} →
    IsAdmissibleCombination
      (fun z : n' × n → 𝔸f E ↦ (S.hom T).finHeisenbergOp z (S.hom T).vacElem)
      (translations (n' × n) q (star (algebraMap (𝓞 E) (Ô E) π : 𝔸f E))) q
      (Ideal.absNorm (Ideal.span {π}) ^ Fintype.card (n' × n)) p 1
      (liftWeilFin χ (x, y) (inclusionPointDatum S T (L.levelModulus 1) incl) : 𝒮 (S.hom T)) := by
  dsimp only
  set q := ∏ i : L.TwistIndex, (L.twistPlace i).q
  intro hq hx hy
  let V := S.hom T
  let pair : UnitaryGroups.G E s × UnitaryGroups.G E t := ((1, x), (1, y))
  let g : Gf E (n' × n) := (G.onHom pair).2
  let c : ℂ := pairChar (rankTwist χ n) (rankTwist χ n') pair
  let datum := inclusionPointDatum S T (L.levelModulus 1) incl
  -- The action is the determinant character times the Weil action on the space of maps.
  have h_act : (liftWeilFin χ (x, y) datum : 𝒮 V) = c • V.ω (1, g) datum := by
    rw [← G.onHom_fin]
    rfl
  have hg : g ∈ localLevel _ {w : FinPlace E | ↑q ∉ w.asIdeal} :=
    fun w hw ↦ G.onHom_atPlace_mem (hx w hw) (hy w hw)
  have hc_int : c ∈ integralAway q := fun l _ hl ι ↦ by
    simp [c, pair, hχ.hasWeight_rankTwist.norm_apply_detFin_eq_one,
      localLevel_le_integralAbove_of_coprime hl hx, localLevel_le_integralAbove_of_coprime hl hy]
  have hc_size (σ : ℂ ≃+* ℂ) : ‖σ c‖ ≤ 1 := by
    simp [c, pair, hχ.hasWeight_rankTwist.norm_map_eq_one, funext_iff]
  let A := translations (n' × n) q (star (algebraMap (𝓞 E) (Ô E) π : 𝔸f E))
  have h_term (z : n' × n → 𝔸f E) (hz : z ∈ A) :
      IsAdmissibleCombination (fun u ↦ V.finHeisenbergOp u V.vacElem) A q 1 p 1
        (V.ω (1, g) (V.finHeisenbergOp z V.vacElem)) :=
    isAdmissibleCombination_weil_of_mem_localLevel V hg (star_mem_Ô (coe_mem_Ô _)) hz
      fun hp ↦ by simp [hq hp]
  have h_expansion := isAdmissibleCombination_inclusionPointDatum S T L incl hπ p
  have h_moved : IsAdmissibleCombination (fun u ↦ V.finHeisenbergOp u V.vacElem) A q
      (Ideal.absNorm (Ideal.span {π}) ^ Fintype.card (n' × n)) p 1 (V.ω (1, g) datum) :=
    (h_expansion.map (V.ω (1, g)).toLinearMap).bind 1 1 h_term
      (mul_one _).dvd fun _ ↦ by simp
  rw [h_act]
  exact h_moved.smul hc_int fun _ ↦ hc_size

/-- The principal level at the places of the inclusion datum fixes that datum in the
finite Weil representation for a character with the prescribed unramified tame part. -/
lemma liftWeilFin_inclusionPointDatum_of_mem_principalLevel
    {χ : AutChar E} {e : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight e ψ) (h_tame : ∀ w ∉ Set.range L.placeAt, ψ w = 1)
    {u : Gf E n} {u' : Gf E n'}
    (hu : u ∈ levelOf L.placeAt ⊥) (hu' : u' ∈ levelOf L.placeAt ⊥) :
    liftWeilFin χ (u, u') (inclusionPointDatum S T (L.levelModulus 1) incl) =
      inclusionPointDatum S T (L.levelModulus 1) incl := by
  obtain ⟨hu_int, hu_red⟩ := mem_levelOf.1 hu
  obtain ⟨hu'_int, hu'_red⟩ := mem_levelOf.1 hu'
  have hu_one : stdLevel.reduceFamily L.placeAt ⟨u, hu_int⟩ = 1 := Subgroup.mem_bot.mp hu_red
  have hu'_one : stdLevel.reduceFamily L.placeAt ⟨u', hu'_int⟩ = 1 := Subgroup.mem_bot.mp hu'_red
  have h_finite := pairWeil_inclusionPointDatum_eq_residueDetCharRatio_smul S T L incl hχ h_tame
    (k := ⟨u, hu_int⟩) (k' := ⟨u', hu'_int⟩) (fun i ↦ by
      have h_source : stdLevel.reduceAt (L.placeAt i) ⟨u, hu_int⟩ = 1 := congrFun hu_one i
      have h_target : stdLevel.reduceAt (L.placeAt i) ⟨u', hu'_int⟩ = 1 := congrFun hu'_one i
      rw [h_source, h_target]
      simp)
  rw [hu_one, hu'_one] at h_finite
  ext1
  simpa [LevelPlaces.residueDetCharRatio] using! h_finite

/-- Multiples of the modulus by an integral vector fix the inclusion datum under
finite Heisenberg translation. -/
lemma finHeisenbergOp_generator_smul_inclusionPointDatum
    (𝔪 : Modulus E) {x : n' × n → 𝔸f E} (hx : x ∈ stdLattice E (n' × n)) :
    (S.hom T).finHeisenbergOp (𝔪.generator.val • x) (inclusionPointDatum S T 𝔪 incl).val =
      (inclusionPointDatum S T 𝔪 incl).val := by
  let V := S.hom T
  obtain ⟨c, hc, h_sum⟩ : IsAdmissibleCombination
      (fun t : n' × n → 𝔸f E ↦ V.finHeisenbergOp t V.vacElem)
      (translations (n' × n) 1 (star 𝔪.generator.val)) 1 _ _ 0
      (inclusionPointDatum S T 𝔪 incl).val :=
    isAdmissibleCombination_schrodingerOp_of_reduction _ _ (g := 0) (hg := by simp)
      (hΨ_int := by simp [ite_mem, Pi.single_apply]) (hΨ_size := id) (huv := projOn_vacElem _)
      (d := ⟨𝔪.generator.val, 𝔪.generator_mem⟩)
      (hd := by simp [Modulus.reduction_eq_zero_iff_generator_inv_mul_mem])
  rw [h_sum, map_finsuppSum]
  refine Finsupp.sum_congr fun t ht ↦ ?_
  have h_int : star 𝔪.generator.val • t ∈ stdLattice E (n' × n) := fun i ↦
    mem_Ô.mpr (hc.support_subset t ht i · (mod_cast Ideal.one_notMem _))
  have h_comm : stdLattice.selfDualAddChar E (𝔪.generator.val * star t ⬝ᵥ x) = 1 := by
    simpa using mem_stdLattice_iff_selfDualAddChar.mp hx (star 𝔪.generator.val • t) h_int
  simp [V, finHeisenbergOp_comm _ (_ • x), h_comm,
    finHeisenbergOp_vacElem (smul_mem_stdLattice 𝔪.generator_mem hx)]

/-- At every place of the twist conductor, the lifted residue character is nontrivial
if the original level character is supported at the places dividing the level generator. -/
lemma liftTamePart_ne_one_of_mem_Q
    {E : Type} [Field E] [CMType E] {M N : ℕ}
    (ω : (w : FinPlace E) → MulChar (ResField w) ℂ)
    (ϑ : ClassField.Twist E (M * N)) (j : ℕ)
    (π : 𝓞 E) (hπ : π * star π = (M : 𝓞 E))
    (hω : ∀ w, ¬FinPlace.Divides w π → ω w = 1) (w : ϑ.Q) :
    ThetaLift.liftTamePart ω ϑ.toTameChar j w ≠ 1 := by
  have h_not_dvd : ¬FinPlace.Divides w.val π :=
    (ClassField.TameChar.normQ_mem_and_notMem_level_factors ϑ.toTameChar π hπ (.inl w.prop)).2.1
  simpa [hω w h_not_dvd] using ϑ.tamePart_ne_one w.val w.prop

end ThetaLift

namespace New.Data

section ChainData

open stdLevel

variable {P : Parameters} {D : Data P} (ϑ : ClassField.TameChar D.E (D.M * D.N)) (j : ℕ)

/-- The datum `Υ_{j+1}` on `Hom(Y_j, Y_{j+1})`: at the level places (the chosen places and those of
`ϑ.Q`) it is the indicator function of the inclusion matrix modulo their product, and at the other
finite places it is the vacuum (`Weil.vacuumDatum`). -/
def pointDatumY : ((D.spaceY j).hom (D.spaceY (j + 1))).finitePart :=
  ThetaLift.inclusionPointDatum (D.spaceY j) (D.spaceY (j + 1)) ((D.levelPlaces ϑ).levelModulus 1 true)
    Function.Embedding.inl

/-- The tame part of the character μ⁰_{j+1}ϑ^{j+1} of lift j + 1, a family of characters of the
residue fields. -/
abbrev chainTamePart : (w : NumberFields.FinPlace D.E) → MulChar (ResField w) ℂ :=
  ThetaLift.liftTamePart D.chiMLocal (ϑ.pow (j + 1)) (j + 1)

end ChainData

section Parameters

open Finset Nat Fintype Exchange

variable {P : Parameters} (D : Data P)

attribute [-grind] m_even

/-- For `j ≤ m` the rank of `Y_j` is at most `n_m = k + m (t + 1)`. -/
lemma card_Y_le {j : ℕ} (hj : j ≤ D.m) : Fintype.card (D.Y j) ≤ D.n D.m := by
  simpa only [New.Data.Y, D.n_apply D.m, D.n_apply 0, Nat.zero_mul, Nat.add_zero] using
    (DiscreteSeries.card_rowStageIndex_le (t := D.t) D.k_pos D.two_le_m D.m_even hj)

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
`Weil.Seesaw.liftWeilFin` with the character of lift `k + 1`. -/
def translatedPointDatumY (ϑ : ClassField.TameChar D.E (D.M * D.N)) (y : ∀ _ : ℕ, _) (k : ℕ) :=
  liftWeilFin (ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (k + 1)) (y k, y (k + 1)) (pointDatumY ϑ k)

end New.Data

end

@[expose] public section

noncomputable section

/-! ## Standard data -/

namespace New.Data

open NumberField TensorProduct Seesaw Space Ideal Matrix Finset TensorChain Grading Modulus Weil stdLattice

variable {P : Parameters} {D : Data P} (ϑ : ClassField.TameChar D.E (D.M * D.N))

/-- Elements of the levels at `Y_k` and `Y_{k+1}` fix the datum `pointDatumY ϑ k` of lift `k + 1` of
the lower chain. -/
lemma liftWeilFin_pointDatumY (k : ℕ) {u : Gf D.E (D.Y k)} {u' : Gf D.E (D.Y (k + 1))}
    (hu : u ∈ levelOf (D.levelPlaces ϑ).placeAt ⊥)
    (hu' : u' ∈ levelOf (D.levelPlaces ϑ).placeAt ⊥) :
    liftWeilFin (ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ (k + 1)) (u, u') (pointDatumY ϑ k) = pointDatumY ϑ k := by
  exact ThetaLift.liftWeilFin_inclusionPointDatum_of_mem_principalLevel
    (D.spaceY k) (D.spaceY (k + 1)) (D.levelPlaces ϑ) Function.Embedding.inl
    (ThetaLift.liftChar_hasWeight D.chiZero_hasWeight D.chiM_hasWeight D.gap
      (ϑ.pow (k + 1)) (k + 1))
    (fun w hw ↦ D.liftTamePart_eq_one_of_notMem_levelPlaces (ϑ.pow (k + 1)) (k + 1) hw) hu hu'

/-- The modulus at the combined level is the product of the chosen places and the places of `ϑ.Q`.
The finite datum `pointDatumY ϑ k` on `Hom(Y_k, Y_{k+1})` is the indicator function of the inclusion
matrix modulo it, and the vacuum at the other places. This datum is fixed by the Heisenberg
translation `finHeisenbergOp` by the generator of the modulus times any integral vector `x`. -/
lemma finHeisenbergOp_generator_smul_pointDatumY (k : ℕ) {x : D.Y (k + 1) × D.Y k → 𝔸f D.E}
    (hx : x ∈ stdLattice D.E (D.Y (k + 1) × D.Y k)) :
    finHeisenbergOp ((D.spaceY k).hom (D.spaceY (k + 1))) (((D.levelPlaces ϑ).levelModulus 1 true).generator.val • x)
      (pointDatumY ϑ k).val = (pointDatumY ϑ k).val := by
  exact ThetaLift.finHeisenbergOp_generator_smul_inclusionPointDatum
    (D.spaceY k) (D.spaceY (k + 1)) Function.Embedding.inl ((D.levelPlaces ϑ).levelModulus 1 true) hx

end New.Data

end

@[expose] public section

noncomputable section

namespace New.Data

open NumberField TensorProduct Seesaw Space Ideal Matrix Finset TensorChain Grading Modulus Weil

variable {P : Parameters} (D : Data P)

/-- Let `ϑ` be a tame character of `U(1)(𝔸)`, with tame part supported on the finite set of places
`ϑ.Q`, and let `q = ϑ.normQ` be the product of the norms of these places. Let every finite adelic
point `y k` of the unitary group of `Y k = D.spaceY k` be integral away from `q`. The datum
`pointDatumY ϑ k` on `Hom(Y k, Y (k + 1))`, moved by `(y k, y (k + 1))` under the Weil
representation, is a finite combination of Heisenberg translates of the vacuum by matrices `x` with
`star D.piM * x` integral away from `q`. The coefficients become integral away from `q` after
multiplication by the number of matrices modulo `D.piM`, and if `ϑ.Q` is empty the absolute sum of
their images under any automorphism of `ℂ` is at most `1`. -/
lemma isAdmissibleCombination_translatedPointDatumY
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) {y : ∀ k : ℕ, Gf D.E (D.Y k)}
    (hy : ∀ k : ℕ, y k ∈ localLevel (D.Y k) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) (k : ℕ) :
    IsAdmissibleCombination
      (fun x : D.Y (k + 1) × D.Y k → 𝔸f D.E ↦
        ((D.spaceY k).hom (D.spaceY (k + 1))).finHeisenbergOp x
          (vacElem ((D.spaceY k).hom (D.spaceY (k + 1)))))
      (translations (D.Y (k + 1) × D.Y k) ϑ.normQ (star (D.piM : 𝔸f D.E))) ϑ.normQ
      (absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 1) × D.Y k)) (ϑ.Q = ∅) 1
      (translatedPointDatumY ϑ y k : 𝒮 ((D.spaceY k).hom (D.spaceY (k + 1)))) := by
  have hπ := Ideal.mem_span_singleton_self D.piM
  rw [NumberFields.span_singleton_eq_prod_asIdeal
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) D.piM_ne_zero D.range_chosenPlace
    D.isConjApart_chosenPlace.injective D.intValuation_piM] at hπ
  have hq : (∏ i : (D.levelPlaces ϑ).TwistIndex, ((D.levelPlaces ϑ).twistPlace i).q) = ϑ.normQ :=
    prod_coe_sort _ _
  simpa only [hq, coe_algebraMap_Ô, translatedPointDatumY, pointDatumY, ThetaLift.chainChar] using
    ThetaLift.isAdmissibleCombination_liftWeilFin_inclusionPointDatum
    (D.spaceY k) (D.spaceY (k + 1)) (D.levelPlaces ϑ) Function.Embedding.inl
    (ThetaLift.liftChar_hasWeight D.chiZero_hasWeight D.chiM_hasWeight D.gap (ϑ.pow (k + 1)) (k + 1))
    hπ (p := ϑ.Q = ∅) (fun hQ ↦ by simp [hq, hQ])
    (by simpa only [hq] using hy k) (by simpa only [hq] using hy (k + 1))

end New.Data

end
