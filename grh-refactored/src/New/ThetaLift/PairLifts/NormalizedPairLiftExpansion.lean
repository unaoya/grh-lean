module

public import New.ThetaLift.PairLifts.CharacterLiftNorm
public import New.AutomorphicForm.FormSpaces.ClassNumberBounds
public import AutomorphicTheory.AutomorphicForm.General.ClassCount
public import New.NumberTheory.Levels.LevelM.ArchimedeanGeneratorNorm
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.Weil.DualPair.KernelLaws

/-! # Expansion of the normalized pair lift in kernel values -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

namespace AutomorphicForm.LevelPlaces

variable {E : Type} [Field E] [CMType E]

/-- A class at the chosen level together with a family of units at the twist places. -/
abbrev PairLiftIndex (places : LevelPlaces E) : Type :=
  StdClasses (n := Unit) (levelOf places.chosenPlace ⊥) × TwistGL places Unit

/-- The finite point of the pair lift attached to a class and a family of twist residues. -/
abbrev pairLiftPoint (places : LevelPlaces E) (a : places.PairLiftIndex) : Gf E Unit :=
  a.1.out * places.twistResidueLift a.2

end AutomorphicForm.LevelPlaces

namespace ThetaLift.LValueData

open Matrix Fintype Finset LevelPlaces Rows

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]

/-- The vacuum with the identity block condition at the level of the lift, scaled by
`a ^ card (n × Unit)`. -/
def scaledPointDatum (X : LValueData E n) (a : ℂ) :
    ((stdSpace E Unit).hom (stdSpace E n)).finitePart :=
  a ^ card (n × Unit) •
    vacuumDatum (stdSpace E Unit) (stdSpace E n) (X.descentPair.levelModulus 1)
      X.descentPair.identityBlockIndicator

/-- The kernel evaluated on the scaled point datum, with the derivatives scaled by `c`. -/
abbrev scaledPointKernel (X : LValueData E n) (a c : ℂ) :
    Gf E Unit → Gf E n → WeylIndexFamily (fun _ ↦ n) X.descentPair.columnCount → ℂ :=
  X.kernelValue c (X.scaledPointDatum a)

/-- Rescaling the vacuum by `a` and the derivatives by `c` gives a sum over the twist residues. -/
lemma smul_kernelForm_apply_scaled (X : LValueData E n) (a c : ℂ)
    (g : Gf E Unit) (h : Gf E n) :
    (a ^ card n * c ^ boxes X.descentPair.columnCount (card n)) • X.kernelForm g h =
      ∑ u : TwistGL X.toLevelPlaces Unit,
        X.scaledPointKernel a c (g * X.toLevelPlaces.twistResidueLift u) h := by
  have h_form : X.kernelForm g h = ∑ u : TwistGL X.toLevelPlaces Unit, X.kernelValue 1
      (vacuumDatum (stdSpace E Unit) (stdSpace E n) (X.descentPair.levelModulus 1)
        X.descentPair.identityBlockIndicator) (g * X.toLevelPlaces.twistResidueLift u) h := by
    simp [vacuumDatum, kernelForm_apply, kernelValue, DescentPair.blockDatum_eq_sum_modDatum,
      sum_mulVec, rep_apply_apply]
  simp [h_form, smul_sum, kernelValue, scaledPointDatum, smul_smul, smul_mulVec,
    schurJet_jetSeries_eq_smul X.isLiftWeight c]

/-- At a free chosen level, the scaled lift is the sum of its scaled point kernels over
the source classes and the twist residues. -/
lemma smul_pairLift_apply (X : LValueData E n) (a c : ℂ)
    (h_aut : ∀ g : Gf E Unit, classAut stdRatPoints X.chosenLevel g = ⊥)
    (h : Gf E n) :
    ((a ^ card n * c ^ boxes X.descentPair.columnCount (card n)) • X.pairLift :
      X.descentPair.FormV) h =
      ∑ u : X.toLevelPlaces.PairLiftIndex,
        X.scaledPointKernel a c (X.toLevelPlaces.pairLiftPoint u) h := by
  have h_lift := X.pairLift_eq_sum_kernelForm h_aut DoubleCoset.out_eq'
  rw [sum_prod_type, h_lift]
  simp only [apply_eq_evalForm, map_smul, map_sum, LevelPlaces.pairLiftPoint, smul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simpa only [apply_eq_evalForm] using X.smul_kernelForm_apply_scaled a c u.out h

/-- The Gram pairing of two scaled point kernels, summed over the target classes at the
level of the lift. The kernel is sampled at the chosen representatives of the classes. -/
def kernelPairing (X : LValueData E n)
    (K : Gf E Unit → Gf E n → WeylIndexFamily (fun _ ↦ n) X.descentPair.columnCount → ℂ)
    (u v : X.toLevelPlaces.PairLiftIndex) : ℂ :=
  classSum stdRatPoints X.descentPair.levelGroup fun k : Gf E n ↦
    gramForm (K (X.toLevelPlaces.pairLiftPoint v) k) (K (X.toLevelPlaces.pairLiftPoint u) k)

end ThetaLift.LValueData

namespace New.Data.CriticalPair

variable {P : Parameters} {D : Data P} {pair : CriticalPair (P := P) D}

/-- For a critical pair `pair = (ν, z)`, a bound `D.t ≤ exp l` on the number `D.t`, which bounds `z`,
is also the bound `z ≤ exp l`. -/
instance {l : ℝ} [D.HasLogUpper D.t l] : D.HasLogUpper pair.z l := D.hasLogUpper_of_le pair.z_mem.2

end New.Data.CriticalPair

namespace ClassField.CriticalPair

open Matrix Fintype ThetaLift.LValueData LevelPlaces Parameters Complex Circle Finset Rows

variable {P : Parameters} {s levelModulus pointUpper : ℕ} {weightUpper : ℝ}
  {n I : Type} [Fintype n] [DecidableEq n] [Fintype I]
  {allowed : Set (FinPlace (P.E s))} {p : CriticalPair (P.E s) allowed pointUpper weightUpper}
  (H : p.HasLiftRank n) (chosen : I → FinPlace (P.E s))
  (h_apart : ∀ ϑ : ClassField.TameChar (P.E s) levelModulus,
    IsConjApart (Sum.elim chosen (Subtype.val : ↥ϑ.Q → FinPlace (P.E s))))
  (h_unram : ∀ (ϑ : ClassField.TameChar (P.E s) levelModulus) (w : FinPlace (P.E s)),
    w ∉ Set.range chosen ∪ ↑ϑ.Q → p.tamePart w * ϑ.tamePart w = 1)
  (πM : ℂ)
  (h_aut : ∀ g : Gf (P.E s) Unit,
    classAut stdRatPoints (levelOf (n := Unit) chosen ⊥) g = ⊥)
  (ϑ : ClassField.TameChar (P.E s) levelModulus)
  {ϑ' : ClassField.TameChar (P.E s) levelModulus} (hQ : ϑ'.Q = ϑ.Q)

include h_aut hQ in
/-- For twists with the same modulus at common chosen places, the normalized lift is the sum
of the point kernels for the zero power of `ϑ` with the character values of `ϑ'⁻¹` as coefficients.
The points are representatives of the chosen-level classes times the lifts of the twist residues. -/
lemma normalizedPairLiftAtLevel_apply_eq_sum_smul (h : Gf (P.E s) n) :
    let X (χ : ClassField.TameChar (P.E s) levelModulus) :=
      ClassField.CriticalPair.lValueData H χ
        (LevelPlaces.ofFamilyAndFinset chosen χ.Q (h_apart χ))
        (fun w hw ↦ h_unram χ w (by simpa [LevelPlaces.ofFamilyAndFinset] using hw))
    let lift (χ : ClassField.TameChar (P.E s) levelModulus) :=
      ClassField.CriticalPair.normalizedPairLiftAtLevel H χ (X χ).toLevelPlaces
        (X χ).unramified πM
    lift ϑ' h = ∑ a : (X ϑ).toLevelPlaces.PairLiftIndex,
      (ϑ'.toAutChar.1 (G.det (s := 1) (1, (X ϑ).toLevelPlaces.pairLiftPoint a)) : ℂ)⁻¹ •
        (X (ϑ.pow 0)).scaledPointKernel (P.vacuumScale s) (star πM * P.jetScale s)
          ((X ϑ).toLevelPlaces.pairLiftPoint a) h := by
  intro X lift
  have h_apply (χ : ClassField.TameChar (P.E s) levelModulus) :
      lift χ h = ∑ u : (X χ).toLevelPlaces.PairLiftIndex,
        (X χ).scaledPointKernel (P.vacuumScale s) (star πM * P.jetScale s)
          ((X χ).toLevelPlaces.pairLiftPoint u) h := by
    have h_boxes : boxes (X χ).descentPair.columnCount (card n) = p.rowLengthSum := by
      simp [X, boxes, DescentPair.columnCount, mixedWeight, (X χ).one_lt_card, Pi.single_apply]
    dsimp only [lift]
    rw [ClassField.CriticalPair.normalizedPairLiftAtLevel_eq_scale_smul]
    simpa only [h_boxes] using
      (X χ).smul_pairLift_apply (P.vacuumScale s) (star πM * P.jetScale s) h_aut h
  have h_char (χ : ClassField.TameChar (P.E s) levelModulus) :
      (X χ).u1Char = p.character * χ.toAutChar := rfl
  rw [h_apply]
  obtain ⟨Q, χ, star_notMem, coprime⟩ := ϑ'
  obtain rfl : Q = ϑ.Q := hQ
  -- The datum and the source points depend on the modulus.
  simp [h_char, LevelPlaces.pairLiftPoint, ClassField.TameChar.pow,
    ClassField.TameChar.toAutChar, kernelValue, pairWeil_apply, rankTwist, smul_smul, smul_mulVec]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  -- Move the scalar from the twist to the front of the Weil factor.
  rw [mul_left_comm]
  exact congrArg₂ (· • ·) rfl rfl

include h_aut hQ in
/-- The squared norm of the normalized lift for `ϑ'` is the sum of kernel pairings for the
zero power of a twist `ϑ` with the same modulus, weighted by the value of `ϑ'` at the
determinant of the quotient of the source points. -/
lemma norm_sq_normalizedPairLiftAtLevel_eq_sum :
    let X (χ : ClassField.TameChar (P.E s) levelModulus) :=
      ClassField.CriticalPair.lValueData H χ
        (LevelPlaces.ofFamilyAndFinset chosen χ.Q (h_apart χ))
        (fun w hw ↦ h_unram χ w (by simpa [LevelPlaces.ofFamilyAndFinset] using hw))
    let lift := ClassField.CriticalPair.normalizedPairLiftAtLevel H ϑ' (X ϑ').toLevelPlaces
      (X ϑ').unramified πM
    (‖lift‖ : ℂ) ^ 2 =
      ∑ a : (X ϑ).toLevelPlaces.PairLiftIndex, ∑ b : (X ϑ).toLevelPlaces.PairLiftIndex,
        ϑ'.toAutChar.1 (G.det (s := 1)
          ((1, (X ϑ).toLevelPlaces.pairLiftPoint b) / (1, (X ϑ).toLevelPlaces.pairLiftPoint a))) *
          (X ϑ).kernelPairing
            ((X (ϑ.pow 0)).scaledPointKernel (P.vacuumScale s) (star πM * P.jetScale s)) a b := by
  intro X lift
  have h_level : (X ϑ').descentPair.levelGroup = (X ϑ).descentPair.levelGroup := by
    obtain ⟨⟩ := ϑ'
    cases hQ
    rfl
  let c (a : (X ϑ).toLevelPlaces.PairLiftIndex) : Circle :=
    ϑ'.toAutChar.1 (G.det (s := 1) (1, (X ϑ).toLevelPlaces.pairLiftPoint a))
  let pairing := (X ϑ).kernelPairing
    ((X (ϑ.pow 0)).scaledPointKernel (P.vacuumScale s) (star πM * P.jetScale s))
  have h_eval (h : Gf (P.E s) n) :
      lift h = ∑ a : (X ϑ).toLevelPlaces.PairLiftIndex, (c a : ℂ)⁻¹ •
        (X (ϑ.pow 0)).scaledPointKernel (P.vacuumScale s) (star πM * P.jetScale s)
          ((X ϑ).toLevelPlaces.pairLiftPoint a) h :=
    normalizedPairLiftAtLevel_apply_eq_sum_smul H chosen h_apart h_unram πM h_aut ϑ hQ h
  calc (‖lift‖ : ℂ) ^ 2
      = classSum stdRatPoints (X ϑ).descentPair.levelGroup fun k : Gf (P.E s) n ↦
          gramForm (lift k) (lift k) := by
        simp [← coe_algebraMap, ← inner_self_eq_norm_sq_to_K, inner, h_level,
          LevelForm.innerAt_eq_stdClassSum]
    -- Expand the sesquilinear form using that the coefficients lie on the circle.
    _ = ∑ a : (X ϑ).toLevelPlaces.PairLiftIndex, ∑ b : (X ϑ).toLevelPlaces.PairLiftIndex,
          (c a : ℂ)⁻¹ * (c b * pairing a b) := by
        simp [c, h_eval, mul_sum, classSum_sum, ← coe_inv_eq_conj,
          ← mul_classSum, pairing, LValueData.kernelPairing]
    _ = _ := by simp_rw [c, map_div, Circle.coe_div, div_eq_inv_mul, mul_assoc, pairing]

end ClassField.CriticalPair

end
