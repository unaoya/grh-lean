module

public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts.DescentPointActions

/-!
# Descent pairings and finite averages

Theta pairings with residue data, their equivariance, and the hyperplane sums on the form space.

## Relation to the literature

Source: undetermined. The identities relate descent pairings to finite averages of kernels.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil Weil

@[expose] public section

open ThetaLift

open Exchange

open PoincareMap

open FiniteGL

noncomputable section

namespace ThetaLift

open Matrix NumberField Finset IsLocalRing Valued Space stdLevel Gf SiegelWeil Fock Rows Filter

end ThetaLift
namespace ThetaLift.DescentPair
open Matrix NumberField Finset IsLocalRing Valued Space stdLevel Gf SiegelWeil Fock Rows Filter

variable {E r n : Type} [Field E] [CMType E] [DecidableEq n] [Fintype n]
  [Fintype r] [DecidableEq r] {O : DescentPair E r n}

variable [WeilData E] (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ)
  (P : MvPolynomial (InfinitePlace E × n × r) ℂ) (g : G E O.signs)

/-- In `B(Ψ, y) = descentPairing u P g Ψ y`, conjugate the matrix coefficient `u` of `y`, then
take its theta lift at `g` with datum `v_P ⊗ Ψ ⊗ vac`. Here `v_P` is the Fock vector of `P`.
The pairing is linear in `Ψ` and conjugate linear in `y`. -/
def descentPairing : ((n × r → 𝔸f E) → ℂ) →ₗ[ℂ] O.FormV →ₗ⋆[ℂ] ℂ :=
  let datum : ((n × r → 𝔸f E) → ℂ) →ₗ[ℂ] 𝒮 (O.W.hom (stdSpace E n)) :=
    ((O.W.hom (stdSpace E n)).integrated (polyVector (realSigns E (homSigns O.signs 1)) P) ∘L
      .apply ℂ (𝒮 (O.W.hom (stdSpace E n))) (vacElem (O.W.hom (stdSpace E n)))).toLinearMap ∘ₗ
      schrodingerOp (O.W.hom (stdSpace E n)) O.places
  let coeff : O.FormV →ₗ⋆[ℂ] (stdSpace E n).RapidAutomorphicForm.toSubmodule :=
    .codRestrict (stdSpace E n).RapidAutomorphicForm.toSubmodule
      ((starLinearEquiv ℂ).toLinearMap ∘ₛₗ (algFormCoeff 1 u).domRestrict _)
      fun y : O.FormV ↦ (isAutomorphic_star_algFormCoeff u y).mem_rapidAutomorphicForm fun _ _ ↦ rfl
  (((pairThetaKer O.W (stdSpace E n) O.charW 1).swap.liftBilin ∘ₗ datum).compr₂ (.proj g)).compl₂
    coeff

/-- The pairing `B(Ψ, y)` is the value at `g` of the theta lift from `U(V)` to `U(W)`, with datum
`v_P ⊗ Ψ ⊗ vac`, of the conjugate of the matrix coefficient `u` of `y`. -/
lemma descentPairing_apply (Ψ : (n × r → 𝔸f E) → ℂ) (y : O.FormV) :
    descentPairing u P g Ψ y = lift (pairThetaKer O.W (stdSpace E n) O.charW 1).swap
      (integrated (O.W.hom (stdSpace E n)) (polyVector (realSigns E (homSigns O.signs 1)) P)
        (schrodingerOp (O.W.hom (stdSpace E n)) O.places Ψ (vacElem (O.W.hom (stdSpace E n)))))
      (star (algFormCoeff 1 u y.val)) g := rfl

/-- The descent to `W` of the matrix coefficient `u` of the form `y` by the datum
`v_P ⊗ Ψ_bl ⊗ vac` vanishes, where `Ψ_bl ⊗ vac` is the block datum `O.blockDatum`. -/
def BlockDescentVanishes (y : O.FormV) : Prop :=
  lift (pairThetaKer O.W (stdSpace E n) O.charW 1).swap
    (integrated (O.W.hom (stdSpace E n)) (polyVector (realSigns E (homSigns O.signs 1)) P)
      O.blockDatum.val) (star (algFormCoeff 1 u y.val)) = 0

omit [WeilData E] [DecidableEq n] in
/-- No place of the descent pair `O` is the conjugate of itself or of another place of `O`. -/
lemma isConjDisjoint_places : O.places.IsConjDisjoint := by
  grind [O.apart.star_ne]

/-- Let `O` be a descent pair with spaces `W` and `V`, and `O.FormV` the forms on `V` of weight
`(O.columnCount, O.detExp)` and of the level of `O`. For a linear functional `u` on the values of
these forms, a polynomial `P` and an adelic point `g` of `U(W)`, let
`B(Ψ, y) = descentPairing u P g Ψ y`. It is the conjugate of the value at `g` of the descent of the
matrix coefficient `u` of `y` by a datum: the Fock vector of `P` at infinity, `Ψ` at the places
`O.places`, and the vacuum elsewhere. Let `k` be in the maximal level `stdLevel E n`, let `Ψ` be
Schwartz–Bruhat at `O.places`, and let `y'` be the right translate of `y` by `k` (the action
`algFormRep`). Then `B(Ψ(k⁻¹ ·), y') = B(Ψ, y)`. -/
lemma descentPairing_translate (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (P : MvPolynomial (InfinitePlace E × n × r) ℂ) (g : G E O.signs) (k : stdLevel E n)
    (Ψ : (n × r → 𝔸f E) → ℂ) [IsSchwartzBruhat O.places Ψ] {y y' : O.FormV}
    (h_translate : y'.val = algFormRep O.columnCount O.detExp k y.val) :
    descentPairing u P g (fun x : n × r → 𝔸f E ↦ Ψ (leftMul E r n k.val⁻¹ x)) y' =
      descentPairing u P g Ψ y := by
  -- The lift is equivariant under `k`, which moves `Ψ` and fixes `v_P` and the vacuum. The element
  -- `((1, 1), 1, k)` of `U(W) × U(V)` is `k` at the finite places of `U(V)` and `1` elsewhere.
  let K := (pairThetaKer O.W (stdSpace E n) O.charW 1).swap
  let v : fockSpace (realSigns E (homSigns O.signs 1)) := polyVector _ P
  let vac : 𝒮 (O.W.hom (stdSpace E n)) := vacElem _
  have h_form : star (algFormCoeff 1 u y'.val) =
      fun x ↦ star (algFormCoeff 1 u y.val) (x * (1, k.val)) :=
    funext fun x ↦ by simp [h_translate, algFormCoeff_algFormRep]
  have h_vac : pairWeil O.W (stdSpace E n) O.charW 1 ((1, 1), 1, k.val) vac = vac := by
    rw [pairWeil_eq_smul_of_projOn_eq ⊤ (by simp [vac]) (one_mem _) (by simp)]
    simp
  have h_datum : K.ω ((1, k.val), 1) (integrated _ v (schrodingerOp _ O.places Ψ vac)) =
      integrated _ v (schrodingerOp _ O.places (fun x ↦ Ψ (leftMul E r n k.val⁻¹ x)) vac) := by
    change pairWeil O.W (stdSpace E n) O.charW 1 ((1, 1), 1, k.val) _ = _
    rw [pairWeil_integrated_fin, pairWeil_schrodingerOp_of_mem isConjDisjoint_places (one_mem _)
      k.prop,
      h_vac]
    simp [leftMul_apply]
  rw [descentPairing_apply, descentPairing_apply, h_form, ← h_datum,
    ← K.lift_equivariant (isAutomorphic_star_algFormCoeff u y), mul_one]

/-- The rule `B(c Ψ(h⁻¹ ·), y) = B(Ψ, y)` for the pairing `B = descentPairing u P g` and `h` in the
level group. Here `c` is the conjugate of the level character at `h`, and `O.levelTranslate h Ψ` is
the function `c Ψ(h⁻¹ ·)`. -/
lemma descentPairing_levelTranslate (h : O.levelGroup) (Ψ : (n × r → 𝔸f E) → ℂ)
    [IsSchwartzBruhat O.places Ψ] (y : O.FormV) :
    descentPairing u P g (O.levelTranslate h Ψ) y = descentPairing u P g Ψ y := by
  let Ψ' (x : n × r → 𝔸f E) : ℂ := Ψ (leftMul E r n h.val⁻¹ x)
  let k : stdLevel E n := ⟨h, levelOf_le_stdLevel h.prop⟩
  have h_level : (O.levelChar h • y).val = algFormRep O.columnCount O.detExp k y.val :=
    (y.prop h).symm
  calc _ = descentPairing u P g (star (O.levelChar h) • Ψ') y := rfl
    _ = descentPairing u P g Ψ' (O.levelChar h • y) := by simp
    _ = descentPairing u P g Ψ y := descentPairing_translate u P g k Ψ h_level

/-- The block datum `O.blockDatum` is the vector `Ψ_bl ⊗ vac` with the function
`Ψ_bl = residueDatum O.placeAt O.residueBlockDatum` at the places of `O` and the vacuum
elsewhere. -/
lemma blockDatum_val :
    O.blockDatum.val = schrodingerOp (O.W.hom (stdSpace E n)) O.places
      (residueDatum O.placeAt O.residueBlockDatum) (vacElem (O.W.hom (stdSpace E n))) := by
  have h_places : (O.levelModulus 2).places = O.places := places_levelModulus
  rw [← liftFn_eq_residueDatum h_places, ← h_places]
  rfl

/-- Let `O` be a descent pair, `W = O.W` its hermitian space of rank `r` and `V = stdSpace E n` the
standard space of rank `n`. The group `U(W) × U(V)` acts by the Weil representation `pairWeil`,
twisted by the character `O.charW` of `U(1)`, on data on `Hom(W, V)`; the argument `((1, A), 1, 1)`
is the finite adelic point `A` of `U(W)`. The block datum `O.blockDatum` is `Ψ_bl ⊗ vac`, that is
`schrodingerOp` of a function `Ψ_bl` of the components at the places of `O` applied to the vacuum
`vacElem`. If `A` is `1` away from these places and their conjugates, it sends `Ψ_bl ⊗ vac` to a
nonzero multiple of `Ψ_bl(· A) ⊗ vac`, with `Ψ_bl(· A) = O.translatedBlockFn A`. The multiplier
is the inverse space-character value at `detOn O.places A.val` times the square root of the
idele norm of that determinant raised to `card n`. The former name `blockDatumPhase` referred
to its occurrence as a scalar in this Weil translation. -/
noncomputable def blockDatumTranslateScalar (O : DescentPair E r n) (A : Gf E r) : ℂ :=
  (((1 : AutChar E).spaceChar (Fintype.card n)).val (detOn O.places A.val) : ℂ)⁻¹ *
    √(ideleAbs (detOn O.places A.val)) ^ Fintype.card n

/-- The finite Weil action by `A` sends `O.blockDatum` to the datum of `O.translatedBlockFn A`
times the nonzero scalar `blockDatumTranslateScalar O A`. -/
lemma blockDatumTranslateScalar_spec {A : Gf E r} (hA : A ∈ supportedOn r O.places) :
    let c := blockDatumTranslateScalar O A
    c ≠ 0 ∧ pairWeil O.W (stdSpace E n) O.charW 1 ((1, A), 1, 1) O.blockDatum.val =
      c • schrodingerOp (O.W.hom (stdSpace E n)) O.places (O.translatedBlockFn A)
        (vacElem (O.W.hom (stdSpace E n))) := by
  have := isSchwartzBruhat_residueDatum_residueBlockDatum (O := O)
  -- The multiple is a character value at `det A` times a power of the idele norm of `det A`.
  dsimp only [blockDatumTranslateScalar]
  refine ⟨by simp, ?_⟩
  rw [blockDatum_val, pairWeil_schrodingerOp_of_mem_supportedOn isConjDisjoint_places hA
    (one_mem _)]
  unfold translatedBlockFn
  simp

/-- Let `O` be a descent pair with spaces `W` (rank `r`) and `V` (rank `n`), `u` a linear functional
on the values of the forms on `V`, `P` a polynomial with Fock vector `v_P`, and `g` an adelic point
of `U(W)`. For a form `y` on `V`, the number `B(Ψ, y) = descentPairing u P g Ψ y` is the value at
`g` of the theta lift to `U(W)`, with datum `v_P ⊗ Ψ ⊗ vac` (`vac` is the vacuum), of the conjugate
of the matrix coefficient `algFormCoeff 1 u y`. The function `Ψ_bl` of `O.blockDatum = Ψ_bl ⊗ vac`
is supported on the matrices that are integral at the places of `O` and, at the chosen places,
`≡ (1, 0)ᵀ` (rows `O.incl` the identity, other rows zero). There it is
`∏_{w ∈ Q} χ_w(det x' mod w)`, for `Q` the other places of `O`, `χ_w = O.tamePart w` and `x'` the
rows `O.incl`. Suppose that the lift for `Ψ = Ψ_bl` is zero at all points, and that the finite
adelic point `A` of `U(W)` is `1` away from the places of `O` and their conjugates. Then
`B(Ψ_bl(· A), y) = 0`. Translation by `A` contributes the nonzero multiplier
`blockDatumTranslateScalar O A`. -/
lemma descentPairing_translatedBlockFn_eq_zero (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (P : MvPolynomial (InfinitePlace E × n × r) ℂ) (g : G E O.signs) {y : O.FormV}
    (h_datum : BlockDescentVanishes u P y) {A : Gf E r} (hA : A ∈ supportedOn r O.places) :
    descentPairing u P g (O.translatedBlockFn A) y = 0 := by
  -- The descent by the block datum at `g A` is a nonzero multiple of `B(Ψ_bl(· A), y)`.
  let K := (pairThetaKer O.W (stdSpace E n) O.charW 1).swap
  let v : fockSpace (realSigns E (homSigns O.signs 1)) := polyVector _ P
  let Y : G E (1 : n → ℤˣ) → ℂ := star (algFormCoeff 1 u y.val)
  have spec := blockDatumTranslateScalar_spec hA
  set c := blockDatumTranslateScalar O A
  obtain ⟨hc, h_move⟩ := spec
  let L := K.liftFunctional Y
  have hL : ∀ φ h, lift K φ Y h = L h φ :=
    K.liftFunctional_apply ((isAutomorphic_star_algFormCoeff u y).mem_rapidAutomorphicForm fun _ _ ↦ rfl)
  have h_act : K.ω (1, (1, A)) (integrated _ v O.blockDatum.val) =
      c • integrated _ v (schrodingerOp _ O.places (O.translatedBlockFn A) (vacElem _)) := by
    change pairWeil O.W (stdSpace E n) O.charW 1 ((1, A), 1, 1) _ = _
    rw [pairWeil_integrated_fin, h_move, map_smul]
  refine (mul_eq_zero_iff_left hc).1 ?_
  calc c * descentPairing u P g (O.translatedBlockFn A) y
      = lift K (K.ω (1, (1, A)) (integrated _ v O.blockDatum.val)) Y g := by
        rw [h_act, descentPairing_apply, hL, hL, map_smul, smul_eq_mul]
    _ = lift K (integrated _ v O.blockDatum.val) Y (g * (1, A)) := by rw [lift_mul_right]
    _ = 0 := congrFun h_datum _

omit [WeilData E] in
/-- If `Ψ` is Schwartz–Bruhat at the places of `O`, its translates under the level group read only
the components at these places; `idem O.places • x` is the part of `x` at these places. -/
lemma levelTranslate_idem_smul (h : O.levelGroup) (Ψ : (n × r → 𝔸f E) → ℂ)
    [IsSchwartzBruhat O.places Ψ] (x : n × r → 𝔸f E) :
    O.levelTranslate h Ψ (idem O.places • x) = O.levelTranslate h Ψ x := by
  rw [levelTranslate_apply, levelTranslate_apply, map_smul, IsSchwartzBruhat.idem_smul (Ψ := Ψ)]

/-- **Points with an integral block ratio at every place.** Let `u` be a linear functional on the
values of the forms on `V`, `P` a polynomial with Fock vector `v_P`, and `g` an adelic point of
`U(W)`, for a descent pair `O` with spaces `W` and `V`. For a form `y`, let
`B(Ψ, y) = descentPairing u P g Ψ y` be the value at `g` of the descent of the conjugate of the
matrix coefficient `u` of `y` by the datum `v_P ⊗ Ψ ⊗ vac`. Suppose that this descent vanishes for
the block datum `Ψ_bl ⊗ vac`. Let `z` have an integral block ratio at every place of `O`: the block
`z'` of the rows `O.incl` is invertible, and for the other rows `z''` the matrix `z'' z'⁻¹` is
integral, and `≡ 0` at the chosen places. Then `B(1_C, y) = 0` for large `i`, where `1_C` is the
indicator of the class `C` of `z` modulo `i!` at the places of `O` and `factorialIdele E i` is the
number `i!` as a finite idele. -/
lemma eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio
    (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (P : MvPolynomial (InfinitePlace E × n × r) ℂ) (g : G E O.signs) {y : O.FormV}
    (h_datum : BlockDescentVanishes u P y) {z : n × r → 𝔸f E}
    (hz : ∀ j : O.ChosenIndex ⊕ O.TwistIndex,
      HasIntegralBlockRatio O.incl j.isLeft (matrixAt (O.placeAt j) z)) :
    ∀ᶠ i : ℕ in atTop,
      descentPairing u P g (cosetIndicator O.places (factorialIdele E i) z) y = 0 := by
  -- Let `A` be `z'⁻¹` as a point of `U(W)`, and `Ψ₀ = Ψ_bl(· A)`. The mean `Ψ₁` of the translates
  -- of `1_C` has `B(Ψ₁, y) = B(1_C, y)` and is a multiple of `Ψ₀`, and `B(Ψ₀, y) = 0`.
  let g' j := (GeneralLinearGroup.mk'' _ (hz j).isUnit_det)⁻¹
  let A := O.assembleAtPlaces g'
  obtain ⟨hA_on, hA⟩ : A ∈ supportedOn r O.places ∧ ∀ j, A.atPlace (O.placeAt j) = g' j :=
    assembleAtPlaces_spec g'
  have h_one : O.translatedBlockFn A z = 1 :=
    translatedBlockFn_eq_one_of_hasIntegralBlockRatio hz fun j ↦ by simp [hA j, g']
  filter_upwards [IsSchwartzBruhat.eventually_const (S := O.places) (O.translatedBlockFn A) z]
    with i h_const
  let C : (n × r → 𝔸f E) → ℂ := cosetIndicator O.places (factorialIdele E i) z
  let Ψ₁ := finiteOrbitMean O.levelTranslate (finite_range_levelTranslate i z)
  obtain ⟨h_inv, h_mean⟩ := finiteOrbitMean_spec O.levelTranslate (finite_range_levelTranslate i z)
  have h_pairing : descentPairing u P g Ψ₁ y = descentPairing u P g C y :=
    h_mean ((descentPairing u P g).flip y) _ fun h ↦ descentPairing_levelTranslate u P g h C y
  have h_idem (x : n × r → 𝔸f E) : Ψ₁ (idem O.places • x) = Ψ₁ x :=
    sub_eq_zero.1 <| h_mean (.proj (idem O.places • x) - .proj x) 0 fun h ↦
      sub_eq_zero.2 (levelTranslate_idem_smul h C x)
  -- The support of `Ψ₀` contains `C` and is stable under the level group, so it contains the
  -- support of `Ψ₁`.
  have h_supp (x : n × r → 𝔸f E) (hx : O.translatedBlockFn A x = 0) : Ψ₁ x = 0 := by
    refine h_mean (.proj x) 0 fun h ↦ ?_
    have h_zero : O.translatedBlockFn A (leftMul E r n h.val⁻¹ x) = 0 := by
      simpa [hx] using translatedBlockFn_leftMul A h⁻¹ x
    have h_out : leftMul E r n h.val⁻¹ x - z ∉ factorialBox (n × r) O.places i := fun h_mem ↦ by
      simpa [h_zero, h_one] using h_const _ h_mem
    simp only [LinearMap.proj_apply, levelTranslate_apply, cosetIndicator_factorialIdele,
      ite_eq_right h_out, mul_zero]
  rw [← h_pairing, eq_smul_translatedBlockFn h_one h_idem h_inv h_supp, map_smul,
    LinearMap.smul_apply, descentPairing_translatedBlockFn_eq_zero u P g h_datum hA_on, smul_zero]

/-- The form `χ(s)⁻¹ s̄ y` for blocks `s` at the chosen places and the places of `Q`, where
`χ(s) = ∏ χ_w(det s_w)` over all these places and `s̄` is the part of `s` at the chosen places. -/
def blockAction (O : DescentPair E r n)
    (s : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, GL r (ResField (O.placeAt j))) (y : O.FormV) :
    O.FormV :=
  (∏ j : O.ChosenIndex ⊕ O.TwistIndex, (O.tamePart (O.placeAt j))⁻¹ (s j).val.det) •
    O.formAction (fun i : O.ChosenIndex ↦ s (Sum.inl i)) y

/-- The hyperplane sums annihilate the form `y`: for rows `λ_w` at the chosen places `w`, not all
zero, the product of the sums `∑ χ_w(det s)⁻¹ s` over the invertible `s = 1 + v λ_w` kills `y`. -/
def HyperplaneSumsAnnihilate (O : DescentPair E r n) [DecidableEq O.ChosenIndex] (y : O.FormV) :
    Prop :=
  ∀ (i : O.ChosenIndex) (l : ∀ j : O.ChosenIndex, r → ResField (O.chosenPlace j)),
    l i ≠ 0 → O.formAction.asAlgebraHom
      (piTensorElem fun j : O.ChosenIndex ↦ hyperplaneSum (O.tamePart (O.chosenPlace j)) (l j)) y =
        0

end ThetaLift.DescentPair
namespace ThetaLift
open Matrix NumberField Finset IsLocalRing Valued Space stdLevel Gf SiegelWeil Fock Rows Filter

end ThetaLift

end
