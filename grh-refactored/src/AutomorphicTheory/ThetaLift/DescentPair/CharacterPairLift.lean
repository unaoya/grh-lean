module

public import AutomorphicTheory.ThetaLift.Weil.CompactLift.DefiniteThetaLift
public import AutomorphicTheory.ThetaFunction.SpaceTheta.ResolutionProducts
public import AutomorphicTheory.ThetaLift.DescentPair.VectorKernel
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.DeterminantTwistedSchur
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurMatrix

/-!
# Pair lift of critical characters

The data of a critical character and the resulting theta lift and its kernel form.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Weil


open Exchange

open Exchange

noncomputable section

namespace ThetaLift

open NumberField (InfinitePlace)

/-!
## The lift and the descent

The lemmas `AutomorphicForm.LevelPlaces.LevelForm.inner_eq_petersson` and
`ThetaLift.LValueData.hookNumber_eq_prod_factorial` give constants in the norm of the lift.
-/

section CharacterLift

open «GL» MvPolynomial Matrix Fintype Space Exchange Rows DescentPair

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

variable [WeilData E]

/-- The one-point type `Unit` embeds in every non-empty type. -/
lemma nonempty_unit_embedding {α : Type} [h : Nonempty α] : Nonempty (Unit ↪ α) :=
  h.map Function.Embedding.punit

/-- For non-empty `n`, an arbitrary embedding of the one-point type `Unit` into `n`, that is, an
arbitrary index. -/
def arbitraryIndexEmbedding [h : Nonempty n] : Unit ↪ n := (nonempty_unit_embedding (h := h)).some

/-! ### The data and the theta kernel -/

variable (E n) in
/-- AdmissibleData for a lift from `U(1)` to the definite unitary group of rank `card n > 1`: two finite
families of finite places (`AutomorphicForm.LevelPlaces`), the chosen places, which give the level, and the
places of the twist; row lengths `rowLength τ`; and a character of weight
`-(rowLength τ + ⌊card n / 2⌋)` whose tame part is trivial off these places. -/
structure LValueData extends LevelPlaces E where
  /-- The length of the one row of the weight at `τ`; it is the order of the derivatives taken. -/
  rowLength : NumberField.InfinitePlace E → ℕ
  /-- The character of `U(1)` over the adeles that enters the lift. -/
  u1Char : AutChar E
  /-- The tame part of `u1Char`: a character of the residue field at each finite place. -/
  tamePart : (w : FinPlace E) → MulChar (ResField w) ℂ
  /-- `u1Char` has weight `-(rowLength τ + ⌊card n / 2⌋)` at `τ` and tame part `tamePart`. -/
  hasWeight : u1Char.HasWeight (fun τ : NumberField.InfinitePlace E ↦
    -(rowLength τ + card n / 2 : ℕ)) tamePart
  /-- The rank `card n` is at least `2`. -/
  one_lt_card : 1 < card n
  /-- The tame part is trivial off `toLevelPlaces.places`, the places of the two families. -/
  unramified : ∀ w ∉ toLevelPlaces.places, tamePart w = 1

namespace LValueData

section Definitions

variable (X : LValueData E n)

/-- The descent datum (`ThetaLift.DescentPair`) attached to `X`: the source `W` is the standard definite
line, and the weight has one row of length `rowLength τ` at each `τ`. The abbreviation lets the
type of its block datum reduce to data for the hom space between the two standard spaces. -/
abbrev descentPair : DescentPair E Unit n :=
  DescentPair.mk X.toLevelPlaces (signs := 1) (W := stdSpace E Unit)
    (incl := arbitraryIndexEmbedding (h := card_pos_iff.1 X.one_lt_card.le)) (numbering := 0)
    (colsPlus := fun τ ↦ Pi.single 1 (X.rowLength τ)) (colsMinus := 0) (u1Char := X.u1Char)
    (weight := fun τ ↦ -(X.rowLength τ + card n / 2 : ℕ)) (tamePart := X.tamePart)
      (hasWeight := X.hasWeight)
    (tame_eq_one := X.unramified) (rank_lt := X.one_lt_card)

section

omit [WeilData E]

omit [DecidableEq n] in
/-- At the place `τ` the weight `colsPlus` of `X.descentPair` has `rowLength τ` columns of height
one and no column of any other height. -/
lemma descentPair_colsPlus_apply (τ : NumberField.InfinitePlace E) (k : ℕ) :
    X.descentPair.colsPlus τ k = if k = 1 then X.rowLength τ else 0 :=
      Pi.single_apply 1 (X.rowLength τ) k

/-- The vector of derivatives, for the one-row weight of `X` and with variables scaled by `c`, of
the theta function of the datum `ω(g, h) f`, for a finite point `(g, h)` of `U(1) × U(n)`. -/
def kernelValue (c : ℂ) (f : 𝒮 (X.descentPair.W.hom (stdSpace E n))) (g : Gf E Unit) (h : Gf E n) :
    WeylIndexFamily (fun _ : NumberField.InfinitePlace E ↦ n) X.descentPair.columnCount → ℂ :=
  schurJet X.descentPair.columnCount (jetSeries (X.descentPair.W.hom (stdSpace E n)) c
    (X.descentPair.pairThetaKernel.ω ((1, g), 1, h) f)) *ᵥ 1

omit [DecidableEq n] in
/-- The weight `X.descentPair.columnCount` with exponent `0` in rank `1` goes up to rank `card n`
along the exponent `-rowLength τ` (`ThetaLift.IsLiftWeight`): it has no column of height strictly between
`1` and `card n`, `1 < card n`, and its `rowLength τ` columns of height `1` make up the difference
of the two exponents. -/
lemma isLiftWeight : IsLiftWeight Unit n X.descentPair.columnCount (-X.rowLength ·) 0 := by
  have h_one_lt : 1 < card n := X.one_lt_card
  refine ⟨?_, by simpa using h_one_lt, ?_⟩
  · simp_all [FitsRanks, le_of_lt, ne_of_gt]
  · simp [funext_iff, DescentPair.columnCount, mixedWeight]

/-- The character `X.descentPair.charW`, the power of the splitting character of the Weil
representation whose exponent is the number of negative signs of the source, has trivial tame part
and weight `X.descentPair.detExp`, the exponent of the determinant in the weight on `V`. The source
is definite and the weight has no `colsMinus`, so both exponents are `0`. -/
instance charW_hasWeight : X.descentPair.charW.HasWeight X.descentPair.detExp 1 :=
  (WeilData.hasWeight_upsilonU1_pow _).of_weight_eq (by simp [funext_iff])

/-- The character `X.descentPair.charV`, which is `X.u1Char` times the power `⌊card n / 2⌋` of
`WeilData.upsilonU1`, has weight `-rowLength τ` at each infinite place `τ` and tame part
`X.tamePart`. -/
instance charV_hasWeight : X.descentPair.charV.HasWeight (-X.rowLength ·) X.tamePart :=
  X.hasWeight.hasWeight_rankTwist.of_weight_eq (by simp)

/-- The theta kernel `ThetaLift.thetaKernel` between the standard spaces of ranks `1` and `card n`, for
the weight and the characters of `X`, with derivatives scaled by `1`. As a `ThetaLift.Kernel` it is an
action of the finite points of both groups on Schwartz functions, with a jet map to vectors of the
weight, of exponent `0` in rank `1` and `detExp` in rank `card n`. The construction of
`kernelForm` uses its equivariance, which holds for all finite points. The abbreviation lets the
action and jet map in `Kernel.equivariant` reduce to the ones in `kernelValue`. The kernel is taken
with subgroup `⊤`, whereas `Kernel.lift` requires an open subgroup contained in `stdLevel` (`IsLevel`).
The class sum defining `pairLift` uses `X.chosenLevel`; its relation to the theta lift is given by
`LValueData.pairLift_eq_smul_thetaLiftOfOne` in `CharacterLiftNorm`. -/
abbrev liftKernel :
    Kernel Unit n X.descentPair.columnCount 0 X.descentPair.detExp ⊤
      ↥((stdSpace E Unit).hom (stdSpace E n)).finitePart :=
  thetaKernel X.isLiftWeight 1 X.charW_hasWeight X.charV_hasWeight ⊤

omit [DecidableEq n] in
/-- Every point `x` of the archimedean unitary group `GInf E X.descentPair.signs` of the definite
line acts trivially: `conjWeylRep` of the weight `X.descentPair.columnCount` with exponent `0` sends
`x` to `1`. -/
@[simp]
lemma conjWeylRep_eq_one (x : GInf E X.descentPair.signs) :
    conjWeylRep X.descentPair.columnCount 0 x = 1 := by
  simp_all [conjWeylRep, schur_eq_one, weylRep]

end

omit [DecidableEq n] in
/-- The splitting character of the source in the rank-one pair is trivial because the
standard definite line has no negative signs. -/
lemma descentPair_charW_eq_one : X.descentPair.charW = 1 := by
  simp [DescentPair.charW]

/-! ### The kernel as a form on `V`, and the lift -/

/-- For a finite point `g` of `U(1)`, the function `h ↦ X.kernelValue 1 f g h` as an algebraic
form on the standard space `V` of rank `card n`. Here `f = X.descentPair.blockDatum` is the block
datum at the places of `X` times the vacuum. -/
def kernelForm (g : Gf E Unit) : X.descentPair.FormV :=
  -- The level acts through its character, by the law `DescentPair.omega_blockDatum_eq_smul`; so the
  -- function is smooth.
  have h_level (k : X.descentPair.levelGroup) :
      rightRegular ℂ (Gf E n) _ k.1 (X.kernelValue 1 X.descentPair.blockDatum g) =
        X.descentPair.residueLevelChar.comp (levelOf.reduction ..) k •
          X.kernelValue 1 X.descentPair.blockDatum g := by
    ext h' i
    have h_omega : X.descentPair.pairThetaKernel.ω ((1, 1), 1, k.val) X.descentPair.blockDatum.val =
        X.descentPair.residueLevelChar.comp (levelOf.reduction ..) k •
          X.descentPair.blockDatum.val := by
      simpa using X.descentPair.omega_blockDatum_eq_smul 1 ⟨k, levelOf_le_stdLevel k.2⟩
        (levelOf.reduction _ _ k) (by simp [levelOf.reduction]; rfl)
    -- The jets are linear in the datum, and `ω` is multiplicative.
    simpa [kernelValue, rep_apply_apply, smul_mulVec] using
      congr_fun (congr_fun (congr_arg (X.kernelValue 1 · g) h_omega) h') i
  -- Equivariance under the rational points of `V` is that of the theta kernel.
  ⟨⟨X.kernelValue 1 X.descentPair.blockDatum g,
    mem_smoothFunctions_of_eigen _ isOpen_levelOf h_level,
      fun γ h ↦ by simpa [Kernel.omega_omega] using!
        X.liftKernel.equivariant 1 γ (X.liftKernel.ω (g, h) X.descentPair.blockDatum) 1⟩,
    fun k ↦ Subtype.ext (h_level k)⟩

/-- The value of the algebraic kernel form is the jet kernel of the block datum at scale one. -/
lemma kernelForm_apply (g : Gf E Unit) (h : Gf E n) :
    X.kernelForm g h = X.kernelValue 1 X.descentPair.blockDatum g h := rfl

/-- The principal level of the finite adelic U(1) at the places `chosenPlace`: integral elements
that reduce to 1 at each of these places. The class sum uses this `levelOf` directly, and the proof
of right invariance uses its reduction map. -/
abbrev chosenLevel : Subgroup (Gf E Unit) := levelOf (n := Unit) X.chosenPlace ⊥

/-- The lift of the character of `X`: the class sum of the kernel `ThetaLift.LValueData.kernelForm` over
`U(1)` at the principal level at the chosen places. It is a multiple of the theta lift of the
constant function `1`. -/
def pairLift : X.descentPair.FormV := stdClassSum X.chosenLevel X.kernelForm

end Definitions

/-- Let `X` be data for a lift from `U(1)`. The theta kernel `X.kernelForm` is a function from the
finite adelic points `g` of `U(1)` to algebraic forms on the definite space of rank `card n`. It is
invariant under rational points on the left and, on the right, under `X.chosenLevel`, the integral
points that reduce to `1` at the places `X.chosenPlace`, one of the two finite families of places
in `X`. -/
lemma kernelForm_invariant (X : LValueData E n) :
    stdRatPoints.FixesLeft X.kernelForm ∧ X.chosenLevel ≤ rightStabilizer X.kernelForm := by
  constructor
  · -- Left invariance is the equivariance of the theta kernel; `U(1)` acts trivially on the weight.
    rintro _ ⟨γ, hγ⟩ g
    refine Subtype.ext (Subtype.ext (funext fun h ↦ ?_))
    simpa [kernelForm_apply, hγ, weightRep, Kernel.omega_omega] using!
      X.liftKernel.equivariant γ 1 (X.liftKernel.ω (g, h) X.descentPair.blockDatum) 1
  · -- By `omega_blockDatum_eq_smul` at `(k, 1)`, `k` multiplies `blockDatum` by a character of its
    -- reduction at the places `chosenPlace`, and that is `1`.
    rintro _ ⟨k, hk : stdLevel.reduceFamily _ k = 1, rfl⟩ g
    refine Subtype.ext (Subtype.ext (funext fun h ↦ ?_))
    have h_omega : X.descentPair.pairThetaKernel.ω ((1, k.val), 1, 1) X.descentPair.blockDatum.val =
        X.descentPair.blockDatum.val := by
      simpa [hk] using X.descentPair.omega_blockDatum_eq_smul k 1 1 (by simp [hk])
    simpa [kernelForm_apply, kernelValue, rep_apply_apply] using
      congr_fun (congr_arg (X.kernelValue 1 · g) h_omega) h

/-- When the class stabilisers at `X.chosenLevel` are trivial, the lift is the sum of the
kernel forms at any representatives `s` of the classes. -/
lemma pairLift_eq_sum_kernelForm (X : LValueData E n)
    (h_aut : ∀ g : Gf E Unit, classAut stdRatPoints X.chosenLevel g = ⊥)
    {s : StdClasses X.chosenLevel → Gf E Unit}
    (hs : ∀ c : StdClasses X.chosenLevel,
      DoubleCoset.mk (stdSpace E Unit).Γf X.chosenLevel (s c) = c) :
    X.pairLift = ∑ c : StdClasses X.chosenLevel, X.kernelForm (s c) := by
  have h_rep (c : StdClasses X.chosenLevel) : X.kernelForm c.out = X.kernelForm (s c) := by
    simpa [hs] using X.kernelForm_invariant.elim apply_doubleCoset_out (s c)
  rw [pairLift, stdClassSum, classSum, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [h_aut, h_rep]
  simp

/-- Let `X` be data for a lift from `U(1)`, and let `z` be a finite adelic point of `U(1)`. The lift
`X.pairLift` is the weighted sum (`stdClassSum`) of the theta kernel `g ↦ X.kernelForm g` over
the double cosets of the rational points and `X.chosenLevel`, the group of integral points that
reduce to `1` at the chosen places. It is also the weighted sum of the translated kernel
`g ↦ X.kernelForm (g * z)` over the same double cosets. -/
lemma pairLift_eq_stdClassSum_translate (X : LValueData E n) (z : Gf E Unit) :
    X.pairLift = stdClassSum X.chosenLevel fun g : Gf E Unit ↦ X.kernelForm (g * z) := by
  -- The group is commutative, so conjugation by `z` fixes the level, and translation by `z` only
  -- permutes the classes.
  obtain ⟨h_left : stdRatPoints.FixesLeft X.kernelForm,
    h_right : X.chosenLevel ≤ rightStabilizer X.kernelForm⟩ := X.kernelForm_invariant
  have h_out (g : Gf E Unit) :
      X.kernelForm (DoubleCoset.mk stdRatPoints X.chosenLevel (g * z)).out =
        X.kernelForm (g * z) :=
    apply_doubleCoset_out h_left h_right (g * z)
  have h_conj : X.chosenLevel.comap (MulAut.conj z : Gf E Unit →* Gf E Unit) = X.chosenLevel := by
    simp [SetLike.ext_iff, mul_comm' z]
  have h_translate :
      classSum stdRatPoints X.chosenLevel (fun g : Gf E Unit ↦ X.kernelForm (g * z)) =
        (X.chosenLevel.relIndex X.chosenLevel : ℚ) •
          classSum stdRatPoints X.chosenLevel X.kernelForm :=
    classSum_eq_relIndex_smul le_rfl z h_conj h_out
  -- The index of the level in itself is `1`.
  rw [Subgroup.relIndex_self, Nat.cast_one, one_smul] at h_translate
  exact h_translate.symm

/-! ### Adjointness of the lift and the descent -/

omit [WeilData E] in
/-- Let `X` be data for a lift from `U(1)`, and let `η` be a coordinate vector of the Weyl module
whose weight, that of the descent datum `X.descentPair`, has one row of length `X.rowLength τ` at
each infinite place `τ`. The polynomial `toPoly (fun _ ↦ n) _ η`, with rows indexed by `n` at every
place, is `∑ i, (G η) i • b i`, for the Gram matrix `G` and the basis `b` of products of minors. It
is obtained from the Fock polynomial `X.descentPair.fockPoly η` by renaming the variable at the
place `τ`, row `a` and the one column `u` to the variable with row index `⟨τ, a⟩` and column `0`. -/
lemma toPoly_eq_rename_fockPoly (X : LValueData E n)
    (η : WeylIndex n (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus) → ℂ) :
    toPoly (fun _ : NumberField.InfinitePlace E ↦ n)
        (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus) η =
      rename (fun ((τ, a, _) : NumberField.InfinitePlace E × n × Unit) ↦ (⟨τ, a⟩, 0))
        (X.descentPair.fockPoly η) := by
  -- Both sides are linear in `η`, so it suffices to compare them on the translates of the
  -- evaluation vector (`ext_schur_weylEval`), where the laws `top` and `intertwines` of the matrix
  -- `mixedCartan` compute `fockPoly`.
  refine LinearMap.congr_fun (g := (rename _).toLinearMap ∘ₗ X.descentPair.fockPoly)
    (ext_schur_weylEval (rowEquivFin _) fun g : InfinitePlace E → GL n ℂ ↦ ?_) η
  have h_intertwines := (mixedCartan n X.descentPair.colsPlus 0).intertwines g
  -- `↓rowSubst_highestPoly` has to rewrite before `rowSubst` and `highestPoly` are unfolded.
  simp_all [DescentPair.fockPoly, -mulVec_mulVec, MixedCartanEmbedding.top, letterPoly, weylKernel,
    ↓rowSubst_highestPoly, rowSubst, fockLetters, X.one_lt_card, weylRep, mixedWeight,
    Pi.single_apply, kronecker_mulVec_vec, mul_vecMulVec, vecMul_transpose, vecMulVec_mul]

omit [WeilData E] in
/-- The Fock polynomial of a coordinate vector `η` for the weight `κ` of `X.descentPair` is the
matrix coefficient `z ↦ (ηᵀ G) S_κ(z) 1` (`ThetaLift.schurCoeffPoly`) of the Schur matrix `S_κ`, where
`G = weylGramOver` is the Gram matrix of the weight. -/
lemma fockPoly_eq_schurCoeffPoly (X : LValueData E n)
    (η : WeylIndex n (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus) → ℂ) :
    X.descentPair.fockPoly η = schurCoeffPoly (η ᵥ* weylGramOver) 1 := by
  -- Compare values at `z`. By `toPoly_eq_rename_fockPoly` the left side is the value of
  -- `toPoly η` at an array `y` whose evaluation vector is the translate by `z` of the evaluation
  -- vector of rank one (`schur_mulVec_weylEval`), which is `1`.
  refine funext fun z : InfinitePlace E × n × Unit → ℂ ↦ ?_
  let y : (Σ _ : InfinitePlace E, n) × ℕ → ℂ := fun x ↦ ∑ a : Unit, z (x.1.fst, x.1.snd, a) * 1
  have h_eval_fock : eval z (X.descentPair.fockPoly η) =
      eval y (toPoly _ (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus) η) := by
    simp [y, toPoly_eq_rename_fockPoly, eval_rename, Function.comp_def]
  have h_minor (I : Fin 1 → Σ _ : InfinitePlace E, Unit) : minor ℂ I = MvPolynomial.X (I 0, 0) :=
    det_unique _
  have h_one :
      weylEval (fun _ ↦ Unit) X.descentPair.columnCount (1 : (Σ _ : InfinitePlace E, Unit) × ℕ → ℂ)
        = 1 := by
    ext
    simp +contextual [weylEval, nablaBasis_eq_one, columnCount, mixedWeight]
  -- The left side is the pairing of the translated evaluation vector with `G η`.
  rw [h_eval_fock, eval_toPoly, eval_schurCoeffPoly X.isLiftWeight]
  erw [← schur_mulVec_weylEval X.isLiftWeight.1 (fun τ a b ↦ z (τ, a, b)) 1]
  have h_gram : η ᵥ* weylGramOver = weylGramOver *ᵥ η :=
    funext fun _ ↦ by simp [mulVec, vecMul, dotProduct, weylGram_isSymm.apply, mul_comm]
  rw [h_one, dotProduct_comm, h_gram]
  simp [detPow, h_minor]
  rfl

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let `X` be data for a lift from `U(1)`. The space `X.descentPair.W.hom (stdSpace E n)` is
`Hom(W, V)`, for the standard definite spaces `W` of rank `1` and `V` of rank `card n`; `Space.θ` is
its theta functional and `ω` the Weil action of `U(W) × U(V)` on its Schwartz space. The vector
`X.descentPair.fockDatum η` is the Fock vector of the polynomial `fockPoly η` at the infinite
places, tensored with the finite datum `blockDatum`: the function `residueBlockDatum` of the
residues at the places of `X`, and the vacuum at the other finite places. The theta value of its
image under `ω((x, g), (y, h))` is the bilinear pairing, by the Gram matrix, of `η` with the vector
`X.kernelForm g h` moved by `y⁻¹`. The value does not depend on the real point `x` of `U(1)`. -/
lemma theta_pairThetaKernel_omega_fockDatum (X : LValueData E n) (x : GInf E X.descentPair.signs)
    (η : WeylIndex n (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus) → ℂ)
    (y : GInf E (1 : n → ℤˣ)) (g : Gf E Unit) (h : Gf E n) :
    Space.θ (X.descentPair.W.hom (stdSpace E n))
        (X.descentPair.pairThetaKernel.ω ((x, g), y, h) (X.descentPair.fockDatum η)) =
      gramForm (star η)
        (conjWeylRep (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus)
          X.descentPair.detExp y⁻¹
          (X.kernelForm g h)) := by
  -- Both sides are `θ` of a Fock vector tensored with `ω((1, g), (1, h)) blockDatum`: on the left
  -- the real points act on the Fock vector alone (`pairWeil_integrated_all`); on the right the
  -- pairing is the jet along a polynomial `schurCoeffPoly` (`dotProduct_schurJet_mulVec`).
  -- `erw`, since `fockDatum`, `kernelForm` and `gramForm` have to be unfolded for these rewrites.
  erw [pairWeil_integrated_all, gramForm_apply, mulVec_mulVec, dotProduct_mulVec,
    dotProduct_schurJet_mulVec]
  -- The simp lemma `jet_jetSeries_eq_theta` turns the jet into a theta value. Then compare the
  -- vectors: `y⁻¹` moves the covector, and `x` acts trivially.
  simp [fockPoly_eq_schurCoeffPoly, realPairWeil_schurCoeffPoly X.isLiftWeight]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `X` be data for a lift from `U(1)` with all row lengths `0`, so that the weight is trivial
and no derivative is taken. Then every coordinate of the vector valued theta kernel
`X.kernelForm g h` is the value of the scalar theta kernel `modKernel W V a b 𝔪 Ψ P`, the function
`(g, h) ↦ θ (ω(g, h) f)` for the datum `f` made of a function `Ψ` on matrices modulo `𝔪` and the
Fock vector of a polynomial `P`, at the adelic points `(1, g)` and `(1, h)` with trivial real parts.
The characters that twist `ω` are `a = 1` and `b = X.descentPair.charV`, which is `X.u1Char` times
the power `⌊card n / 2⌋` of the character `WeilData.upsilonU1`, and `P = 1`. The modulus
`𝔪 = X.levelModulus 2` is the square of the product of the chosen places times the product of the
places of the twist. The function `Ψ` reduces a matrix at each of these places (`levelResidueAt`)
and applies `residueBlockDatum`: this is `0` unless the reductions at the chosen places are the
basis vector `incl ()`, and then the product, over the places of the twist, of the tame characters
at the entry in the row `incl ()`. -/
lemma kernelForm_of_rowLength_eq_zero (X : LValueData E n) (g : Gf E Unit) (h : Gf E n)
    (h_rowLength : X.rowLength = 0) (i : WeylIndex n X.descentPair.columnCount) :
    X.kernelForm g h i = modKernel (stdSpace E Unit) (stdSpace E n) 1
      X.descentPair.charV (X.levelModulus 2) (fun Y : Matrix n Unit (X.levelModulus 2).ResidueRing ↦
        X.descentPair.residueBlockDatum fun j :
          X.descentPair.ChosenIndex ⊕ X.descentPair.TwistIndex ↦
          Y.map (levelResidueAt j)) 1 (1, g) (1, h) := by
  -- The coordinate `i` is the jet along the sum of row `i` of the Schur matrix, so it is the theta
  -- value of the datum with that polynomial (`jet_jetSeries_eq_theta`).
  simp only [kernelForm_apply, kernelValue, columnCount, mulVec_apply_eq_sum, Pi.one_apply, mul_one]
  -- `erw`, since `schurJet` has to be unfolded to a linear map in each entry.
  erw [← LinearMap.sum_apply, ← map_sum, jet_jetSeries_eq_theta, ← pairWeil_integrated_fin,
    X.descentPair_charW_eq_one]
  congr
  -- In degree zero all basis polynomials are `1`, so `sum_schur_smul_nablaBasis` says that the
  -- row sums to `1`.
  apply C_injective ((Σ _ : InfinitePlace E, Unit) × ℕ)
  simpa [nablaBasis_eq_one, schurDetExp, h_rowLength, smul_eq_C_mul, columnCount, mixedWeight,
    detPow] using sum_schur_smul_nablaBasis X.isLiftWeight.1 _ i

/-- The form `X.kernelForm g` is the kernel `ThetaLift.DescentPair.vectorKernelForm` of the pair
`X.descentPair` at the point `(x, g)` of `U(1)`, for every real component `x`. -/
lemma kernelForm_eq_vectorKernelForm (X : LValueData E n) (x : GInf E X.descentPair.signs)
    (g : Gf E Unit) :
    X.kernelForm g = X.descentPair.vectorKernelForm (x, g) := by
  refine Subtype.ext (Subtype.ext (funext fun h ↦ ext_gramForm_left fun ζ ↦ ?_))
  change gramForm ζ (X.kernelForm g h) = gramForm ζ (X.descentPair.vectorKernel (x, g) h)
  rw [gramForm_vectorKernel, pairTheta]
  simpa using (X.theta_pairThetaKernel_omega_fockDatum x (star ζ) 1 g h).symm

/-- The descent `ThetaLift.DescentPair.normalizedDescent` of a form `y` on `V`, at the point `(x, g)` of
`U(1)`, is the inner product of the kernel `X.kernelForm g` with `y`. -/
lemma normalizedDescent_eq_inner_kernelForm (X : LValueData E n) (x : GInf E X.descentPair.signs)
    (y : X.descentPair.FormV) (g : Gf E Unit) :
    X.descentPair.normalizedDescent y (x, g) = inner ℂ (X.kernelForm g) y := by
  rw [X.kernelForm_eq_vectorKernelForm x, normalizedDescent_eq_inner_vectorKernelForm]

/-- For a form `y` on `V` and a finite point `z` of `U(1)`, the inner product of the lift
`X.pairLift` with `y` is the class sum over `U(1)`, at the principal level at the chosen places,
of `g ↦ θ y (g z)`, where `θ` is the descent `ThetaLift.DescentPair.normalizedDescent`. -/
lemma inner_pairLift (X : LValueData E n) (z : Gf E Unit) (y : X.descentPair.FormV) :
    inner ℂ X.pairLift y =
      stdClassSum X.chosenLevel fun g : Gf E Unit ↦
        X.descentPair.normalizedDescent y (1, g * z) := by
  simp_rw [X.pairLift_eq_stdClassSum_translate z, X.normalizedDescent_eq_inner_kernelForm]
  -- The inner product with `y` is additive in its first argument, so commutes with class sums.
  simpa using map_classSum (innerSLFlip ℂ y) fun g : Gf E Unit ↦ X.kernelForm (g * z)

/-! ### The hook number of the weight -/

omit [DecidableEq n] [WeilData E] in
/-- The hook number (the Fock pairing of the highest weight polynomial with itself) of the weight
`κ` of `X.descentPair`, in rank `card n` at every place, is the product of the `(rowLength τ)!`. -/
lemma hookNumber_eq_prod_factorial (X : LValueData E n) :
    hookNumber X.descentPair.columnCount (rankAt fun _ ↦ n) =
      ∏ τ : NumberField.InfinitePlace E, (X.rowLength τ).factorial := by
  -- The weight has one row at each place, of length `rowLength`.
  have h_weight (τ : InfinitePlace E) (j : ℕ) :
      X.descentPair.columnCount τ j = if j = 1 then X.rowLength τ else 0 := by
        simp [columnCount, mixedWeight, Pi.single_apply]
  rw [hookNumber_one_row (fun _ ↦ X.one_lt_card) fun τ j hj _ ↦ by simp [h_weight, hj.ne']]
  simp [h_weight]

/-- Let `X` be data for a lift from `U(1)`, with row lengths `X.rowLength τ`. Let `pairWeil` be the
Weil action `ω` of `U(1) × U(n)`, twisted by `charW` and `charV`, and let `blockDatum` be the
finite datum that is given by residues at the places of `X` and is the vacuum elsewhere. The jet
series `jetSeries _ c f` is the Taylor series `F` of the theta function of `f` in the variable
multiplied by `c`, and `schurJet κ F` is the matrix of the `P(∂) F` at `0`, for `P` the entries of
the Schur matrix of the weight `κ`. For `f = ω(g, h) blockDatum` its row sums are
`c ^ ∑ τ, X.rowLength τ` times the coordinates of `X.kernelForm g h`, the row sums at `c = 1`. -/
lemma schurJet_jetSeries_eq_kernelForm (X : LValueData E n) (c : ℂ) (g : Gf E Unit) (h : Gf E n)
    (i : WeylIndex n X.descentPair.columnCount) :
    (schurJet X.descentPair.columnCount (jetSeries ((stdSpace E Unit).hom (stdSpace E n)) c
        (pairWeil (stdSpace E Unit) (stdSpace E n) X.descentPair.charW X.descentPair.charV
          ((1, g), 1, h)
          X.descentPair.blockDatum)) *ᵥ 1) i =
      c ^ (∑ τ : NumberField.InfinitePlace E, X.rowLength τ) * X.kernelForm g h i := by
  have h_boxes : boxes X.descentPair.columnCount (card n) = ∑ τ : InfinitePlace E,
    X.rowLength τ := by
    simp [boxes, DescentPair.columnCount, mixedWeight, Pi.single_apply, X.one_lt_card]
  rw [schurJet_jetSeries_eq_smul X.isLiftWeight c, h_boxes, smul_mulVec]
  rfl

end LValueData

end CharacterLift

/-! ## The parameter of the line and a Hecke operator -/

section DescentPairHecke

variable {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r] [Fintype n]

omit [WeilData E] in
/-- On a line, the weight of `X.descentPair` with determinant exponent `0` has the Harish-Chandra
parameter `0`. -/
lemma LValueData.isHCParam_zero (X : LValueData E n) :
    IsHCParam X.descentPair.columnCount 0 (0 : NumberField.InfinitePlace E → Unit → ℤ) := by
  have h_empty : Finset.Ioo 0 1 = (∅ : Finset ℕ) := rfl
  exact fun w ↦ ⟨Function.injective_of_subsingleton _, fun _ ↦
    ⟨0, by simp, by simp [hcParameter, diagramWeight_apply, h_empty]⟩⟩

omit [WeilData E] in
/-- Let `X` be data for a lift from `U(1)`. Its descent datum `X.descentPair` goes from the standard
positive definite space `W` of rank `1` to the standard space `V` of rank `card n`, with a weight
that has one row at each infinite place. The parameter `0` on `W` fits this datum. It corresponds
under the block rule to `paramV`, twice the Harish-Chandra parameter of the weight of the forms on
`V`. The index `numbering` of the one basis vector of `W` is `0`, its position in the order by the
parameter. The partitions `colsPlus` and `colsMinus` have no column higher than the number of basis
vectors of `W` with sign `1` and `-1`. -/
lemma LValueData.fitsParams_descentPair (X : LValueData E n) : X.descentPair.FitsParams 0 := by
  classical
  -- Both spaces are definite, and the weight `0` on the line goes up to the weight on `V`.
  have h_correspond :
      ParamsCorrespond X.descentPair.detExp (-X.rowLength ·) 0 X.descentPair.paramV 1 1 :=
    (X.isHCParam_zero.paramsCorrespond_iff X.isLiftWeight).2 X.descentPair.isHCParam_paramV
  have h_detExp : (fun _ : InfinitePlace E ↦ (Exchange.negCount X.descentPair.signs : ℤ)) =
      X.descentPair.detExp := by simp [funext_iff, DescentPair.detExp, Exchange.negCount]
  -- The other conditions are clear on a line (only columns of height `1` occur).
  exact
    { paramsCorrespond := by simpa [← h_detExp] using h_correspond
      numbering_eq := by simp
      colsPlus_eq_zero τ i h_gt := by
        have h_ne : i ≠ 1 := by simpa using h_gt.ne'
        rw [X.descentPair_colsPlus_apply, ite_eq_right h_ne]
      colsMinus_eq_zero := by simp }

end DescentPairHecke

end ThetaLift

end
