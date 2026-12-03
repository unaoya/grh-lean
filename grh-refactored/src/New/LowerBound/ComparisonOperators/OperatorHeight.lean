module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import AutomorphicTheory.ThetaLift.DescentPair.DescentPairSplitPlaces
public import New.ThetaLift.SingleLifts.ChainGoodLifts
public import New.LowerBound.ComparisonOperators.GluingMaps
public import New.LowerBound.HeckeValues.MainPairReciprocal
public import Foundations.LinearAlgebra.General.MatrixMinors.CompressionDeterminant
public import AutomorphicTheory.ThetaLift.DescentPair.CompressionBounds
public import AutomorphicTheory.ThetaLift.DescentPair.ComparisonOperator
public import Foundations.LinearAlgebra.General.LinearAlgebra.ScaledAdjointPairing

/-!
# Compression of the comparison operator
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace AutomorphicForm.LevelPlaces
end AutomorphicForm.LevelPlaces
namespace AutomorphicForm.LevelPlaces.LevelForm
end AutomorphicForm.LevelPlaces.LevelForm
namespace ThetaLift.DescentPair
end ThetaLift.DescentPair

@[expose] public section

open GoodTwists

open ProductFormula

namespace New.Data

open Matrix NumberField Function ComplexConjugate IsAlgClosed Module Real Finset DescentPair Rows
open LinearMap Space «GL» LevelPlaces.LevelForm Selmer IsUltrametricDist
open scoped ComplexOrder

section Operator

variable {P : Parameters} {D : Data P}

/-- The untwisted pullback is `Θ₁.adjoint ∘ₗ U 1 ∘ₗ Θ₁`, where `Θ₁ = D.goodLift 1 j`. -/
noncomputable def untwistedComparison (j : D.LiftIndex)
    (U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV) : End ℂ (D.GoodForm (D.spaceW j)) :=
  (D.goodLift (1 : D.Twist) j).adjoint ∘ₗ U 1 ∘ₗ D.goodLift (1 : D.Twist) j

/-- The operator `U_ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`. Here `glue_ϑ = glue j ϑ L`
is the linear map that builds a form on `V_j` from a tuple of forms on `V°`,
`hk = hookNumberMinus j` is the hook number of the diagram `μ⁻` (the weight of the forms on `V°`),
and `n_Aut = D.chosenGroupOrder` is a multiple of the orders of all stabilisers. -/
noncomputable def comparisonOp (bases : D.ShortRowBases) (j : D.LiftIndex) (L : GluingLattices j) (ϑ : D.Twist) : End ℂ (D.descentPair ϑ j).FormV :=
  (D.chosenGroupOrder * hookNumberMinus j ^ 2 : ℂ) •
    glue (bases := bases) j ϑ L ∘ₗ (glue (bases := bases) j ϑ L).adjoint

end Operator

variable {P : Parameters} {D : Data P}

section Gluing

/-- The index set of the frame of tuples of forms on `V°`: an index `ChoiceIndex j` of a component
of the tuple (a matrix modulo `D.piM ^ 2` with a row choice), a class of `U(V°)` at principal level
`D.piM ^ 2`, and a basis tensor of the shape `μ⁻ = (untwistedDescentPair j).colsMinus`, the column
counts of the negative sign for the descent pair at the trivial twist. -/
abbrev TightFrameIndex (j : D.LiftIndex) : Type :=
  (ChoiceIndex j × D.SecondFactorClasses) ×
    ColumnFilling (fun _ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus

open scoped Classical in
/-- For the integer frame vector `v` of `T`, the moved vector is
`star (weightRep κ 0 γ⁻¹ (star v))`, where `κ = (untwistedDescentPair j).colsMinus`. -/
noncomputable def movedTightFrameVector (j : D.LiftIndex)
    (γ : U (stdSpace D.E D.SecondFactorIndex).J)
    (T : ColumnFilling (fun _ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus) :
    WeylIndex D.SecondFactorIndex (untwistedDescentPair j).colsMinus → ℂ :=
  star ((stdSpace D.E D.SecondFactorIndex).weightRep (untwistedDescentPair j).colsMinus 0 γ⁻¹
    (star (Int.cast ∘ GL.tightFrameVector T)))

/-- Let `V° = stdSpace D.E D.SecondFactorIndex` be the standard definite hermitian space over the CM
field `D.E` of the data `D`, with basis `D.SecondFactorIndex`. Let `γ` be an element of its rational
unitary group `U (stdSpace D.E D.SecondFactorIndex).J`. Let
`μ⁻ = (untwistedDescentPair j).colsMinus` be the family of Young diagrams, one at each infinite
place and given by its column counts. The group acts by `weightRep μ⁻ 0` on coordinate vectors
indexed by the standard fillings `WeylIndex` of `μ⁻`. The vectors `η T = movedTightFrameVector j γ T`
form a tight frame indexed by fillings `T` of `μ⁻` with increasing columns (`ColumnFilling`). They satisfy (a)
`∑ T, ⟨η T, ξ⟩ η T = hk² ξ` for all `ξ`, where `hk = hookNumberMinus j` is the hook number of `μ⁻`
and `⟨·, ·⟩ = gramForm` is the Hermitian form of the integer Gram matrix; (b) `γ` takes the complex
conjugate of each `η T` to an integer vector; (c) each has squared norm (`weylNormSq`, for that
form) at most `hk²` after every automorphism of `ℂ`. -/
lemma movedTightFrameVector_spec (j : D.LiftIndex)
    (γ : U (stdSpace D.E D.SecondFactorIndex).J) :
    let η := movedTightFrameVector j γ;
      (∀ ξ : WeylIndex D.SecondFactorIndex (untwistedDescentPair j).colsMinus → ℂ,
        ∑ T : ColumnFilling (fun _ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus,
          gramForm (η T) ξ • η T = (hookNumberMinus j : ℂ) ^ 2 • ξ) ∧
      (∀ T : ColumnFilling (fun _ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus,
        (stdSpace D.E D.SecondFactorIndex).weightRep (untwistedDescentPair j).colsMinus 0 γ
          (star (η T)) = Int.cast ∘ GL.tightFrameVector T) ∧
      ∀ (T : ColumnFilling (fun _ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus)
        (σ : ℂ ≃+* ℂ),
        weylNormSq (σ ∘ η T) ≤ (hookNumberMinus j : ℝ) ^ 2 := by
  -- Move the integral frame of `GL.tightFrameVector` by the unitary map `ξ ↦ star (γ⁻¹ (star ξ))`.
  classical
  let W : Type := WeylIndex D.SecondFactorIndex (untwistedDescentPair j).colsMinus → ℂ
  let η := GL.tightFrameVector (n := fun _ ↦ D.SecondFactorIndex)
    (κ := (untwistedDescentPair j).colsMinus)
  obtain ⟨h_sum, h_norm⟩ := GL.tightFrameVector_spec (n := fun _ ↦ D.SecondFactorIndex)
    (κ := (untwistedDescentPair j).colsMinus)
  have h_frame (ξ : W) :
      ∑ T, gramForm (Int.cast ∘ η T) ξ • (Int.cast ∘ η T : W) =
        (hookNumberMinus j : ℂ) ^ 2 • ξ := h_sum ξ
  let ρ : Representation ℂ (U (stdSpace D.E D.SecondFactorIndex).J) W :=
    (stdSpace D.E D.SecondFactorIndex).weightRep (untwistedDescentPair j).colsMinus 0
  let u (δ : U (stdSpace D.E D.SecondFactorIndex).J) : W →ₗ[ℂ] W :=
    { toFun := fun ξ ↦ star (ρ δ (star ξ))
      map_add' ξ ξ' := by rw [star_add, map_add, star_add]
      map_smul' := by simp }
  have h_inv (δ : U (stdSpace D.E D.SecondFactorIndex).J) (ξ : W) : u δ⁻¹ (u δ ξ) = ξ := by simp [u]
  have h_move (T : ColumnFilling (fun _ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus) :
      movedTightFrameVector j γ T = u γ⁻¹ (Int.cast ∘ η T) := rfl
  dsimp only
  simp only [h_move]
  refine ⟨fun ξ ↦ ?_, fun T ↦ ?_, fun T σ ↦ ?_⟩
  · have h_unitary (ξ' : W) : gramForm (u γ⁻¹ ξ') ξ = gramForm ξ' (u γ ξ) := by
      have h_conj : gramForm (u γ⁻¹ ξ') (u γ⁻¹ (u γ ξ)) =
          gramForm (star (star ξ')) (star (star (u γ ξ))) :=
        gramForm_map_weightRep (e := 0) conj γ⁻¹ (star ξ') (star (u γ ξ))
      rwa [h_inv, star_star, star_star] at h_conj
    calc ∑ T, gramForm (u γ⁻¹ (Int.cast ∘ η T)) ξ • u γ⁻¹ (Int.cast ∘ η T)
      _ = u γ⁻¹ (∑ T, gramForm (Int.cast ∘ η T) (u γ ξ) • Int.cast ∘ η T) := by simp [h_unitary]
      _ = (hookNumberMinus j : ℂ) ^ 2 • ξ := by rw [h_frame, map_smul, h_inv]
  · have h_real : star (Int.cast ∘ η T : W) = Int.cast ∘ η T := funext fun _ ↦ by simp
    simp [u, ρ, h_real]
    rfl
  · -- After `σ` the map `u` is still unitary, and `σ` fixes the integer vector `ξ`.
    let ξ : W := Int.cast ∘ η T
    have h_fix : σ ∘ ξ = ξ := funext fun i ↦ map_intCast σ (η T i)
    have h_value : (weylNormSq (σ ∘ u γ⁻¹ ξ) : ℂ) = weylNormSq (σ ∘ star (star ξ)) := by
      rw [coe_weylNormSq, coe_weylNormSq]
      exact gramForm_map_weightRep (e := 0) (σ.toRingHom.comp conj) γ⁻¹ (star ξ) (star ξ)
    rw [star_star, h_fix] at h_value
    exact (Complex.ofReal_injective h_value).le.trans (h_norm T)

open scoped Classical in
/-- The tuple is `Pi.single a.1 (movedTightFrameVector j (δ a.1.2) a.2)` with the `ℓ²` norm. -/
noncomputable def tightFrameFormTuple (j : D.LiftIndex)
    (δ : D.SecondFactorClasses → U (stdSpace D.E D.SecondFactorIndex).J)
    (a : TightFrameIndex j) : FormTuple j :=
  .toLp 2 (Pi.single a.1 (movedTightFrameVector j (δ a.1.2) a.2))

open scoped Classical in
/-- The integral coordinates at `b = a.1` are `GL.tightFrameVector a.2`. Every other component is zero. -/
noncomputable def tightFrameIntegralCoords (j : D.LiftIndex) (a : TightFrameIndex j)
    (b : ChoiceIndex j × D.SecondFactorClasses) :
    WeylIndex D.SecondFactorIndex (untwistedDescentPair j).colsMinus → ℤ :=
  if b = a.1 then GL.tightFrameVector a.2 else 0

/-- A tuple (`FormTuple j`) has one form for each `i` in the finite set `ChoiceIndex j`, given by
its values at the classes `c` in `D.SecondFactorClasses`, the double cosets of `U(V°)(𝔸_f)` by the
rational points and a principal congruence subgroup. The values are coordinate vectors, indexed by
standard fillings (`WeylIndex`), of the representation `weightRep` whose weight is the family of
Young diagrams `μ⁻ = (untwistedDescentPair j).colsMinus`. Let `δ c` be an element of the rational
unitary group of `V°` for each class `c`. For `f a = tightFrameFormTuple j δ a`, with `a` in
`TightFrameIndex j`, we have (a) `∑ a, ⟨f a, ζ⟩ f a = hk² ζ` for all `ζ`, where `hk` is the hook number of `μ⁻`; (b) `δ c`
takes the complex conjugate of the value of `f a` at `(i, c)` to an integer vector; (c) squared norm
(`formTupleNormSq`) at most `hk²` at every automorphism of `ℂ`. -/
lemma tightFrameFormTuple_spec (j : D.LiftIndex)
    (δ : D.SecondFactorClasses → U (stdSpace D.E D.SecondFactorIndex).J) :
    let f := tightFrameFormTuple j δ;
      (∀ ζ : FormTuple j,
        ∑ a : TightFrameIndex j, inner ℂ (f a) ζ • f a = (hookNumberMinus j : ℂ) ^ 2 • ζ) ∧
      (∀ (a : TightFrameIndex j) (i : ChoiceIndex j) (c : D.SecondFactorClasses),
        (stdSpace D.E D.SecondFactorIndex).weightRep (untwistedDescentPair j).colsMinus 0 (δ c)
          (star (f a (i, c))) = Int.cast ∘ tightFrameIntegralCoords j a (i, c)) ∧
      ∀ (a : TightFrameIndex j) (σ : ℂ ≃+* ℂ),
        formTupleNormSq σ (f a) ≤ (hookNumberMinus j : ℝ) ^ 2 := by
  -- The tuple `f (b, T)` is the vector `η b T` of the moved frame at `b`, and `0` elsewhere.
  classical
  intro f
  let η (b : ChoiceIndex j × D.SecondFactorClasses) := movedTightFrameVector j (δ b.2)
  have h_frame (b : ChoiceIndex j × D.SecondFactorClasses) := (movedTightFrameVector_spec j (δ b.2)).1
  have h_coord (b : ChoiceIndex j × D.SecondFactorClasses) :=
    (movedTightFrameVector_spec j (δ b.2)).2.1
  have h_norm (b : ChoiceIndex j × D.SecondFactorClasses) := (movedTightFrameVector_spec j (δ b.2)).2.2
  -- The metric of `SecondFactorFormValues` is the form of the Gram matrix.
  have h_inner (ξ ξ' : SecondFactorFormValues j) : inner ℂ ξ ξ' = gramForm ξ ξ' :=
    dotProduct_comm ..
  refine ⟨fun ζ ↦ ?_, fun a i c ↦ ?_, fun a σ ↦ ?_⟩
  · have h_coeff (a : TightFrameIndex j) : inner ℂ (f a) ζ = gramForm (η a.1 a.2) (ζ a.1) := by
      rw [← h_inner, PiLp.inner_apply, Fintype.sum_eq_single a.1 fun b hb ↦ by simp [f, tightFrameFormTuple, hb]]
      simp [f, tightFrameFormTuple, η]
    ext1 b
    calc (∑ a : TightFrameIndex j, inner ℂ (f a) ζ • f a) b
      _ = ∑ T, gramForm (η b T) (ζ b) • η b T := by
        simp only [h_coeff]
        simp [Fintype.sum_prod_type (α₁ := ChoiceIndex j × D.SecondFactorClasses), f,
          tightFrameFormTuple, η, Pi.single_apply]
      _ = ((hookNumberMinus j : ℂ) ^ 2 • ζ) b := h_frame b (ζ b)
  · rcases eq_or_ne (i, c) a.1 with hb | hb
    · simpa [f, tightFrameFormTuple, tightFrameIntegralCoords, ← hb] using h_coord (i, c) a.2
    · simp [f, tightFrameFormTuple, tightFrameIntegralCoords, hb]
  · rw [formTupleNormSq, Fintype.sum_eq_single a.1 fun b hb ↦ by simp [f, tightFrameFormTuple, hb, weylNormSq]]
    simpa [f, tightFrameFormTuple, η] using h_norm a.1 a.2 σ

/-- Let `ϑ` be a twist (a tame character of `U(1)`, ramified at a finite set `Q` of places), `p` a
prime that does not divide the product `ϑ.normQ` of the norms of the places in `Q`, and `ι` a ring
homomorphism `ℂ → ℂ_[p]`. A form on `V_j`, the target of the `j`-th lift, is integral at `ι`
(`IntegralForm ι`) if for every `g` the vector `g⁻¹ ι (φ g)` has coordinates of norm at most `1`.
The operator `comparisonOp j L ϑ`, an integer multiple of the gluing map `glue j ϑ L` after its adjoint,
takes integral forms to integral forms. -/
lemma comparisonOp_mem_integralForm (bases : D.ShortRowBases)
    (h_bases : bases.IsShort) {j : D.LiftIndex} {ϑ : D.Twist} {p : ℕ} [Fact p.Prime]
    (L : GluingLattices j) (hL : ∀ s, (splittingV j 1).IsGlued s (L s)) (ι : PadicPlace p) (hp : p.Coprime ϑ.normQ) {φ : (D.descentPair ϑ j).FormV}
    (hφ : φ ∈ IntegralForm ι) :
    comparisonOp (bases := bases) j L ϑ φ ∈ IntegralForm ι := by
  -- Take the frame `f` at representatives that are integral above `p`. The forms `φ′ = glue (f a)`
  -- are integral at `ι` and at its conjugate, so the coefficients `n_Aut ⟨φ′, φ⟩` are integral.
  have h_exists (c : D.SecondFactorClasses) : ∃ γ : U (stdSpace D.E D.SecondFactorIndex).J,
      (stdSpace D.E D.SecondFactorIndex).embFin γ * c.out ∈ integralAbove D.SecondFactorIndex p :=
    (exists_mul_mem_integralAbove p c.out 1).imp fun _ ↦ And.left
  choose δ hδ using h_exists
  let f := tightFrameFormTuple j δ
  obtain ⟨h_frame, h_coord, -⟩ := tightFrameFormTuple_spec j δ
  have h_int (ι' : PadicPlace p) (a : TightFrameIndex j) :
      glue (bases := bases) j ϑ L (f a) ∈ IntegralForm ι' := by
    refine glue_mem_integralForm (bases := bases) (h_bases := h_bases) j ϑ L hL ι' hp fun b ↦ ?_
    have hz := h_coord a b.1 b.2
    -- The gauge at a rational translate is the gauge of the translated vector.
    rw [← weylGauge_embFin, weylGauge_le_one_iff (ι := ⟨ι'.ιₚ.comp conj⟩) _ (hδ b.2), hz]
    simp [IsUltrametricDist.norm_intCast_le_one]
  simpa only [comparisonOp] using
    ThetaLift.DescentPair.smul_comp_adjoint_apply_mem_integralForm
      (D.descentPair ϑ j) (glue (bases := bases) j ϑ L) f D.chosenGroupOrder h_frame
      (D.card_classAut_dvd_chosenGroupOrder (card_rowIndex_sum_fin_le_two_mul_n D) levelOf_le_stdLevel)
      ι (h_int ι) (h_int ⟨ι.ιₚ.comp conj⟩) hφ

/-- A tuple of forms on the definite space `V°` has one value for each pair of an index in
`ChoiceIndex j` and a class in `D.SecondFactorClasses`. The number of these pairs, times the square
of `#(TightFrameIndex j) n_Aut hk²`, is at most `exp (2 f m b log² b)`. Here `TightFrameIndex j` is
the set of such pairs together with a filling with increasing columns of the Young diagrams `μ⁻`
that give the weight of the forms on `V°`, `hk = hookNumberMinus j` is the hook number of `μ⁻` and
`n_Aut = D.chosenGroupOrder` is a multiple of the orders of all stabilisers; `f = D.f` is the number
of infinite places, `m = D.m` the number of lifts in the chain and `b = D.b`, with `log b = D.logB`,
the weight at the infinite places in `D.bPlaces`. -/
lemma card_prod_mul_card_tightFrameIndex_mul_sq_le (j : D.LiftIndex) :
    Fintype.card (ChoiceIndex j × D.SecondFactorClasses) *
        (Fintype.card (TightFrameIndex j) * (D.chosenGroupOrder * hookNumberMinus j ^ 2) : ℝ) ^ 2 ≤
      exp (2 * (D.f * D.m * D.b * D.logB ^ 2)) := by
  set A : ℝ := D.f * D.m * D.b * D.logB ^ 2 with hA
  set N : ℝ := Nat.cast (Fintype.card (ChoiceIndex j × D.SecondFactorClasses))
  have h_aut : (1 : ℝ) ≤ D.chosenGroupOrder := mod_cast NeZero.one_le
  have h_classes : (N * D.chosenGroupOrder) ^ 2 ≤ exp A := by
    have hM : (1 : ℝ) ≤ D.M := mod_cast NeZero.one_le
    have hb : 1 ≤ exp D.b := one_le_exp (exp_pos _).le
    -- `M_pow_denominatorExponent_sq_mul_le_exp` has further factors `M` and `exp b`, all of which
    -- are at least `1`.
    calc (N * D.chosenGroupOrder) ^ 2
      _ = (1 ^ (splittingV j 1).denominatorExponent) ^ 2 *
        (1 * (N * (1 * D.chosenGroupOrder)) ^ 2) := by simp
      _ ≤ (D.M ^ (splittingV j 1).denominatorExponent) ^ 2 *
          (exp D.b * (N * (exp D.b * D.chosenGroupOrder)) ^ 2) := by gcongr
      _ ≤ exp A := M_pow_denominatorExponent_sq_mul_le_exp j
  have h_root : N * D.chosenGroupOrder ≤ exp (A / 2) := by
    refine le_of_sq_le_sq ?_ (exp_pos _).le
    rwa [← exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero]
  have h_card : N ≤ exp (A / 2) := (le_mul_of_one_le_right (Nat.cast_nonneg _) h_aut).trans h_root
  calc
    _ = N * (N * D.chosenGroupOrder) ^ 2 * (Nat.card (ColumnFilling (fun _ ↦ D.SecondFactorIndex)
        (untwistedDescentPair j).colsMinus) * hookNumberMinus j ^ 2) ^ 2 := by
      rw [Fintype.card_prod _ (ColumnFilling _ _), Nat.card_eq_fintype_card, Nat.cast_mul]
      ring
    _ ≤ exp (A / 2) * exp A * exp (A / 4) ^ 2 := by
      have h_fill := card_columnFilling_mul_hookNumberMinus_sq_le j
      rw [← hA] at h_fill
      grw [h_classes, h_card, h_fill]
    _ = exp (2 * A) := by
      simp only [← exp_nat_mul, ← exp_add]
      ring_nf

/-- Let `φ` be a form on `V_j`, the target of the `j`-th lift at the trivial twist `1`, and
`φ.normSqAt σ` the weighted sum over classes of the squared norms of its values after applying an
automorphism `σ` of `ℂ`. The operator `U_1 = comparisonOp j L 1`, a multiple of the gluing map
`glue j 1 L` after its adjoint, multiplies this number by at most `exp (6 f m b log² b)`. Here
`f = D.f` is the number of infinite places, `m = D.m` the number of lifts and `b = D.b` the weight
parameter, with `log b = D.logB`. -/
lemma normSqAt_comparisonOp_le (bases : D.ShortRowBases)
    (h_bases : bases.IsShort) (j : D.LiftIndex) (L : GluingLattices j)
    (φ : (D.descentPair (1 : D.Twist) j).FormV)
    (σ : ℂ ≃+* ℂ) :
    (comparisonOp (bases := bases) j L 1 φ).normSqAt σ ≤
      exp (3 * (D.f * D.m * D.b * D.logB ^ 2)) ^ 2 * φ.normSqAt σ := by
  set A : ℝ := D.f * D.m * D.b * D.logB ^ 2
  let f := tightFrameFormTuple j 1
  obtain ⟨h_frame, -, h_norm⟩ := tightFrameFormTuple_spec j 1
  let G := glue (bases := bases) j (1 : D.Twist) L
  let hk : ℝ := hookNumberMinus j
  let σ' := (starRingAut.trans σ).trans starRingAut
  let N : ℝ := Fintype.card (TightFrameIndex j) * (D.chosenGroupOrder * hk ^ 2)
  have h_general :
      (comparisonOp (bases := bases) j L 1 φ).normSqAt σ ≤
        ((D.chosenGroupOrder : ℝ) * ∑ a, √((G (f a)).normSqAt σ) *
          √((G (f a)).normSqAt σ')) ^ 2 * φ.normSqAt σ := by
    simpa only [comparisonOp] using
      (D.descentPair (1 : D.Twist) j).normSqAt_smul_comp_adjoint_apply_le
        G f D.chosenGroupOrder h_frame σ φ
  have h_image (a : TightFrameIndex j) (τ : ℂ ≃+* ℂ) :
      (G (f a)).normSqAt τ ≤ exp (2 * A) * hk ^ 2 :=
    (normSqAt_glue_le j L (bases := bases) (h_bases := h_bases) (f a) τ).trans
      (mul_le_mul_of_nonneg_left (h_norm a τ) (exp_nonneg _))
  have h_term (a : TightFrameIndex j) :
      √((G (f a)).normSqAt σ) * √((G (f a)).normSqAt σ') ≤ exp (2 * A) * hk ^ 2 := by
    calc
      _ ≤ √(exp (2 * A) * hk ^ 2) * √(exp (2 * A) * hk ^ 2) := by
        gcongr
        · exact h_image a σ
        · exact h_image a σ'
      _ = _ := mul_self_sqrt (by positivity)
  have h_sum :
      (D.chosenGroupOrder : ℝ) * ∑ a, √((G (f a)).normSqAt σ) *
        √((G (f a)).normSqAt σ') ≤ exp (2 * A) * N := by
    calc
      _ ≤ (D.chosenGroupOrder : ℝ) *
          ∑ _a : TightFrameIndex j, exp (2 * A) * hk ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ h_term a) (Nat.cast_nonneg _)
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, N]; ring
  have hN_sq : N ^ 2 ≤ exp (2 * A) := by
    refine le_trans ?_ (card_prod_mul_card_tightFrameIndex_mul_sq_le j)
    by_cases h_zero : Fintype.card (ChoiceIndex j × D.SecondFactorClasses) = 0
    · have hz : Fintype.card (TightFrameIndex j) = 0 := by
        rw [Fintype.card_prod _ (ColumnFilling _ _), h_zero, zero_mul]
      simp [N, hz]
    · have h_one : (1 : ℝ) ≤ Fintype.card (ChoiceIndex j × D.SecondFactorClasses) :=
        Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 h_zero)
      exact le_mul_of_one_le_left (sq_nonneg _) h_one
  have h_sq :
      ((D.chosenGroupOrder : ℝ) * ∑ a, √((G (f a)).normSqAt σ) *
        √((G (f a)).normSqAt σ')) ^ 2 ≤ exp (3 * A) ^ 2 := by
    calc
      _ ≤ (exp (2 * A) * N) ^ 2 := pow_le_pow_left₀ (by positivity) h_sum _
      _ = exp (2 * A) ^ 2 * N ^ 2 := mul_pow _ _ _
      _ ≤ exp (2 * A) ^ 2 * exp (2 * A) := mul_le_mul_of_nonneg_left hN_sq (sq_nonneg _)
      _ = _ := by simp only [← exp_nat_mul, ← exp_add]; ring_nf
  exact h_general.trans (mul_le_mul_of_nonneg_right h_sq (normSqAt_nonneg φ σ))

/-- The comparison pairing at a twist is the Hecke-value ratio times the untwisted
pairing. The untwisted Hecke value is nonzero and the untwisted pullback is positive
on nonzero good forms. -/
theorem comparisonOp_pairing (bases : D.ShortRowBases) (j : D.LiftIndex)
    (h_source : finrank ℂ (D.GoodForm (D.spaceW j)) ≠ 0) (L : GluingLattices j)
    (hL : ∀ s, (splittingV j 1).IsGlued s (L s)) :
    heckeValueProd j 1 ≠ 0 ∧
    let U := comparisonOp (bases := bases) j L
    let U₀ := untwistedComparison j U
    (∀ y : D.GoodForm (D.spaceW j), y ≠ 0 → 0 < inner ℂ y (U₀ y)) ∧
    ∀ (ϑ : D.Twist) (y' y : D.GoodForm (D.spaceW j)),
      inner ℂ (D.goodLift ϑ j y') (U ϑ (D.goodLift ϑ j y)) =
        heckeValueProd j ϑ / heckeValueProd j 1 * inner ℂ y' (U₀ y) := by
  obtain ⟨C, c, hc⟩ := exists_mul_thirdExchangeLeftSide_eq_traceDatumCarrierPeriod (bases := bases) j
  have h_series ϑ := (hc ϑ).2
  have h_norm ϑ := (hc ϑ).1
  have h_period := periodLift_injective (bases := bases) j L hL h_series
  have h_adjoint (ϑ : D.Twist) :=
    MatrixAlgebra.ne_zero_and_adjoint_apply_eq_inv_smul_of_smul_comp_eq
      (D.goodLift ϑ j) (glue (bases := bases) j ϑ L) (periodLift (bases := bases) j L (c 1))
      h_source h_period (twistFactor_smul_adjoint_glue_comp (bases := bases) j ϑ L hL h_series)
  have h_ne (ϑ : D.Twist) := (h_adjoint ϑ).1
  have h_constant_ne : C ≠ 0 := fun h_zero ↦ by simpa [h_zero, h_ne 1] using h_norm 1
  have h_ratio (ϑ : D.Twist) :
      heckeValueProd j ϑ / heckeValueProd j 1 = (‖c 1‖ : ℂ) ^ 2 / (‖c ϑ‖ : ℂ) ^ 2 := by
    rw [h_norm 1, h_norm ϑ, div_div_div_cancel_left' _ _ h_constant_ne]
  have h_one : heckeValueProd j 1 ≠ 0 := fun h_zero ↦ by
    simpa [h_zero, h_ne 1] using h_norm 1
  have h_untwisted (y' y : D.GoodForm (D.spaceW j)) :
      inner ℂ y' (untwistedComparison j (comparisonOp (bases := bases) j L) y) =
        inner ℂ (D.goodLift (1 : D.Twist) j y') (comparisonOp (bases := bases) j L 1 (D.goodLift (1 : D.Twist) j y)) :=
    (D.goodLift (1 : D.Twist) j).adjoint_inner_right _ _
  let A : ℝ := D.chosenGroupOrder * hookNumberMinus j ^ 2
  have hA : 0 < A :=
    mul_pos (Nat.cast_pos.2 (NeZero.pos _)) (sq_pos_of_pos (Int.cast_pos.2 hookNumber_pos))
  have h_pairing (ϑ : D.Twist) :=
    MatrixAlgebra.inner_smul_comp_adjoint_pos_and_ratio
      (D.goodLift ϑ j) (D.goodLift (1 : D.Twist) j) (glue (bases := bases) j ϑ L)
      (glue (bases := bases) j 1 L) (periodLift (bases := bases) j L (c 1))
      h_period A hA (h_ne 1) (h_adjoint ϑ).2 (h_adjoint 1).2
  refine ⟨h_one, fun y hy ↦ ?_, fun ϑ y' y ↦ ?_⟩
  · rw [h_untwisted]
    simpa only [comparisonOp, A, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_intCast] using (h_pairing 1).1 y hy
  · rw [h_untwisted, h_ratio ϑ]
    simpa only [comparisonOp, A, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_intCast] using (h_pairing ϑ).2 y' y

/-- The comparison operator sends the range of the lift to forms orthogonal to the false lifts.
Here the adjoint of the gluing map on a lift is determined by the common period map. -/
theorem comparisonOp_isOrthogonalToFalseLifts (bases : D.ShortRowBases) (j : D.LiftIndex)
    (h_source : finrank ℂ (D.GoodForm (D.spaceW j)) ≠ 0) (L : GluingLattices j)
    (hL : ∀ s, (splittingV j 1).IsGlued s (L s)) (ϑ : D.Twist)
    (z : (D.goodLift ϑ j).range) :
    IsOrthogonalToFalseLifts (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).rangeᗮ
      (comparisonOp (bases := bases) j L ϑ z) := by
  obtain ⟨_, c, hc⟩ := exists_mul_thirdExchangeLeftSide_eq_traceDatumCarrierPeriod (bases := bases) j
  have h_series t := (hc t).2
  let period := periodLift (bases := bases) j L (c 1)
  have h_period : Injective period := periodLift_injective (bases := bases) j L hL h_series
  have h_adjoint := MatrixAlgebra.ne_zero_and_adjoint_apply_eq_inv_smul_of_smul_comp_eq
    (D.goodLift ϑ j) (glue (bases := bases) j ϑ L) period h_source h_period
    (twistFactor_smul_adjoint_glue_comp (bases := bases) j ϑ L hL h_series)
  exact (D.descentPair ϑ j).isOrthogonalToFalseLifts_smul_comp_adjoint (D.goodLift ϑ j)
    (glue (bases := bases) j ϑ L) period (D.chosenGroupOrder * hookNumberMinus j ^ 2 : ℂ)
    D.e₀ h_adjoint.2 (isOrthogonalToFalseLifts_glue_periodLift (bases := bases) j ϑ L hL h_series) z

end Gluing

end New.Data
