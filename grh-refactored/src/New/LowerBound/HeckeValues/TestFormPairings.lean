module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import AutomorphicTheory.ThetaFunction.IntegralVacuum
public import New.ThetaLift.PairLifts.MonomialWeylCoefficients
public import New.AutomorphicForm.Levels.ChosenLevelPlaces
public import AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness
public import New.LowerBound.CarrierForms.ClassSumExchanges
public import New.NumberTheory.Twists.TrivialTwist
public import New.NumberTheory.Twists.LValues.CriticalPairRatio
public import New.NumberTheory.Twists.CriticalPairRamification
public import New.LowerBound.RegularFamily.Statement
public import New.ThetaLift.PairLifts.CharacterLiftNorm
public import AutomorphicTheory.ThetaLift.DescentPair.PointForms
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import NumberTheory.ProductFormula.PrimePadicIso
public import New.NumberTheory.PrimeSums.PrimeSumBounds
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts.PeriodVanishing -- shake: keep
public import New.ThetaLift.PairLifts.AlgebraicPartJetBounds
public import New.LowerBound.HeckeValues.UntwistedPairNorm
public import New.ThetaLift.PairLifts.AlgebraicPartIntegrality
public import New.ThetaLift.PairLifts.AlgebraicPart
public import New.NumberTheory.Twists.LValues.LValueRatios
public import KeyTheorems.Exchange.SiegelWeil.Tower.FiniteTateIntegral
public import New.ThetaLift.PairLifts.CentralAction
public import AutomorphicTheory.AutomorphicForm.General.StandardLevelBlocks

/-!
# Local pairings with test forms
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

open PoincareMap

noncomputable section

namespace New.Data

open Matrix Fintype Real Finset IsUltrametricDist Rows LValueData Submodule CriticalPair Exchange
  AutChar

variable {P : Parameters} {D : Data P}

/-- Let `u` be a norm-one adele, rational or with integral finite part congruent to `1` at the
places of `S`, or a product of such. Let `Γ` contain the rational points of `U(1)`, and let `K`
contain the principal level at places `w i ∈ S`. Then the finite part of `u`, as a `1 × 1` matrix,
lies in `Γ ⊔ K`. -/
lemma _root_.New.rationalU1_sup_integralU1_le_comap {E κ : Type} [Field E] [CMType E]
    {w : κ → FinPlace E} {S : Finset (FinPlace E)} (hS : ∀ i : κ, w i ∈ S)
    {Γ K : Subgroup (Gf E Unit)} (hΓ : stdRatPoints ≤ Γ) (hK : levelOf w ⊥ ≤ K)
    {fin : unitary (𝔸 E) →* Gf E Unit}
    (h_entry : ∀ (u : unitary (𝔸 E)) (i j : Unit), (fin u).val i j = (u : 𝔸 E).2) :
    rationalU1 ⊔ integralU1 S ≤ (Γ ⊔ K).comap fin := by
  refine sup_le ?_ ?_
  · rintro u ⟨γ, hγ⟩
    refine Γ.mem_sup_left (hΓ (mem_stdRatPoints_iff.2 fun i j ↦ ⟨γ, ?_⟩))
    exact (congrArg Prod.snd hγ).trans (h_entry u i j).symm
  · rintro u ⟨h_int, h_one⟩
    have h_mem : fin u ∈ stdLevel E Unit := mem_stdLevel.2 fun i j ↦ by rwa [h_entry]
    refine Γ.mem_sup_right (hK (mem_levelOf.2 ⟨h_mem, ?_⟩))
    have h_red (i : κ) : reduceAt (w i) ⟨(fin u).val () (), mem_stdLevel.1 h_mem () ()⟩ = 1 := by
      simpa only [h_entry] using h_one (w i) (hS i)
    ext i
    simpa using! h_red i

open QuotientGroup DoubleCoset IsMulCommutative in
/-- Orthogonality of characters on the classes of `U(1)(𝔸_f) = Gf E Unit`. Let `Γ` contain the
rational points, let `K` contain the principal level at the places `w i ∈ S`, let `K` be compact
open and `Γ \ U(1)(𝔸_f) / K` finite (`HasFiniteType`), and let all stabilisers be trivial, so that
`classSum Γ K` is the sum over chosen representatives of the classes. Let `p` be a prime and
`ι : ℂ → ℂ_p` an embedding. Then for every function `s` there are a translation `z` and a character
`χ` of weight zero, with tame part trivial off `S`, such that the class sum of
`g ↦ χ(det(g z)) · s(g z)`, divided by the class sum of `1`, has norm under `ι` at least that of
`s 1`. -/
theorem _root_.New.exists_norm_le_norm_twisted_classSum {p : ℕ} [Fact p.Prime] {E κ : Type}
    [Field E] [CMType E] (w : κ → FinPlace E)
    (S : Finset (FinPlace E)) (hS : ∀ i : κ, w i ∈ S) (ι : ℂ →+* ℂ_[p]) (s : Gf E Unit → ℂ)
    {Γ K : Subgroup (Gf E Unit)} (hΓ : stdRatPoints ≤ Γ) (hK : levelOf w ⊥ ≤ K) [HasFiniteType Γ K]
    (h_aut : ∀ g : Gf E Unit, classAut Γ K g = ⊥) :
    ∃ z : Gf E Unit, ∃ χ : tameChars S,
      ‖ι (s 1)‖ ≤ ‖ι
          (classSum Γ K (fun g : Gf E Unit ↦ χ.val.1.val (detFin 1 (g * z)) * s (g * z)) /
            classSum Γ K 1)‖ := by
  classical
  -- The group is commutative, so the double cosets are the cosets of `Γ ⊔ K`.
  have h_setoid : setoid Γ K = leftRel (Γ ⊔ K) := by
    ext x
    simp only [rel_iff, eq_comm, leftRel_apply, Γ.mem_sup, mul_left_comm x, eq_inv_mul_iff_mul_eq,
      mul_assoc]
  have : Finite (_root_.Quotient (leftRel (Γ ⊔ K))) := by
    rw [← h_setoid]
    exact HasFiniteType.finite_classes
  have : Fintype (Gf E Unit ⧸ Γ ⊔ K) := ofFinite (_root_.Quotient _)
  have h_sum (f : Gf E Unit → ℂ) : classSum Γ K f = ∑ o : Gf E Unit ⧸ Γ ⊔ K, f o.out :=
    calc classSum Γ K f = ∑ᶠ c : _root_.Quotient (setoid Γ K), f c.out := by
          simp only [classSum, h_aut, Subgroup.card_bot, Nat.cast_one, inv_one, one_smul]
          rfl
      _ = ∑ᶠ c : _root_.Quotient (leftRel (Γ ⊔ K)), f c.out := by rw [h_setoid]
      _ = ∑ o : Gf E Unit ⧸ Γ ⊔ K, f o.out := finsum_eq_sum_of_fintype _
  -- The finite part `fin` of a norm-one adele maps the rational points and the units of tame
  -- level `S` into `Γ ⊔ K`, so every character of the classes comes from a tame character.
  let fin : unitary (𝔸 E) →* Gf E Unit :=
    (scalarFin Unit).comp (Unitary.map ⟨MonoidHom.snd _ _, by simp⟩).toMonoidHom
  have h_entry (u : unitary (𝔸 E)) (i j : Unit) : (fin u).val i j = (u : 𝔸 E).2 := rfl
  have h_le : rationalU1 ⊔ integralU1 S ≤ (Γ ⊔ K).comap fin :=
    rationalU1_sup_integralU1_le_comap hS hΓ hK h_entry
  have h_det (g : Gf E Unit) : fin (detFin 1 g) = g := by
    ext
    simp [G.det, U.det, Gf.atPlace, h_entry]
    rfl
  have h_lift (ψ : AddChar (Additive (Gf E Unit ⧸ Γ ⊔ K)) ℂ) :
      ∃ χ : tameChars S, ∀ g : Gf E Unit, χ.val.1.val (detFin 1 g) = ψ (.ofMul ⟦g⟧) := by
    obtain ⟨χ, hχ⟩ : ∃ χ : tameChars S, ∀ u : unitary (𝔸 E), χ.val.1.val u = ψ (.ofMul ⟦fin u⟧) :=
      AutChar.exists_mem_tameChars (ψ.toMonoidHom.comp (QuotientGroup.map _ _ fin h_le))
    exact ⟨χ, fun g ↦ by rw [hχ, h_det]⟩
  -- Translate so that the representative of the trivial class becomes 1. By orthogonality the
  -- normalised class sums add up to `s 1`, and an ultrametric norm of a sum is at most one term's.
  let z : Gf E Unit := (1 : Gf E Unit ⧸ Γ ⊔ K).out⁻¹
  let term (ψ : AddChar (Additive (Gf E Unit ⧸ Γ ⊔ K)) ℂ) : ℂ :=
    classSum Γ K (fun g ↦ ψ (.ofMul ⟦g * z⟧) * s (g * z)) / classSum Γ K 1
  have h_orth : ∑ ψ, term ψ = s 1 := by
    simp only [term, h_sum, ← sum_div]
    rw [sum_comm]
    simp [z, ← sum_mul, AddChar.sum_apply_eq_ite]
  obtain ⟨ψ, -, hψ⟩ : ∃ ψ ∈ univ, ‖∑ ψ', ι (term ψ')‖ ≤ ‖ι (term ψ)‖ :=
    exists_norm_finsetSum_le_of_nonempty univ_nonempty fun ψ ↦ ι (term ψ)
  rw [← map_sum, h_orth] at hψ
  obtain ⟨χ, hχ⟩ := h_lift ψ
  refine ⟨z, χ, ?_⟩
  simpa only [term, hχ] using hψ

/-- Multiplicative pigeonhole. Let `V^{|G|} = ∏_χ a(χ)b(χ)` over a finite group `G`, and let `ι` be
a ring homomorphism into a normed field. Then every `ψ` has a factorisation `ψ = φχ` with
`‖ι V‖ ≤ ‖ι(a(φ)b(χ))‖`. -/
theorem exists_mul_eq_norm_map_le_norm_map_mul {G F : Type*} [Group G] [Fintype G] [NormedField F]
    (ι : ℂ →+* F) {a b : G → ℂ} {V : ℂ} (hV : V ^ Fintype.card G = ∏ χ : G, a χ * b χ) (ψ : G) :
    ∃ φ χ : G, φ * χ = ψ ∧ ‖ι V‖ ≤ ‖ι (a φ * b χ)‖ := by
  -- Take `χ` with `‖ι (a (ψ / χ) * b χ)‖` largest; `χ ↦ ψ / χ` permutes `G`, so the product of
  -- these sizes is `‖ι V‖ ^ card G`.
  obtain ⟨χ, -, h_max⟩ :=
    exists_max_image univ (fun χ ↦ ‖ι (a (ψ / χ) * b χ)‖) univ_nonempty
  refine ⟨ψ / χ, χ, div_mul_cancel ..,
    le_of_pow_le_pow_left₀ (n := card G) card_ne_zero (norm_nonneg _) ?_⟩
  calc ‖ι V‖ ^ card G = ∏ χ, ‖ι (a (ψ / χ) * b χ)‖ := by
        simp [← norm_pow, ← map_pow, hV, ← (Equiv.divLeft ψ).prod_comp a, prod_mul_distrib]
    _ ≤ ∏ _, ‖ι (a (ψ / χ) * b χ)‖ := prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) h_max
    _ = ‖ι (a (ψ / χ) * b χ)‖ ^ card G := prod_const _

/-- The point form with vector `v`, supported on one class next to the point `h`, is integral at
`j : ℂ → ℂ_p`, for a prime `p`, if `v` has gauge at most one at `h`. The gauge `weylGauge` is the
largest `p`-adic norm of a coordinate of `h⁻¹ v`, in the representation of weight `O.columnCount`
twisted by the determinant powers `O.detExp`, with coordinates indexed by
`WeylIndex n O.columnCount`. -/
theorem pointForm_mem_integralForm {p : ℕ} [Fact p.Prime] {E r n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] (j : PadicPlace p) {O : DescentPair E r n}
    {h : Gf E n} {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (.inl i)))}
    {hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective} {e : r ↪ n}
    {v : WeylIndex n O.columnCount → ℂ} (hv : weylGauge (p := p) O.columnCount O.detExp h v ≤ 1) :
    pointForm h hY e v ∈ LevelPlaces.LevelForm.IntegralForm j := by
  -- The form is supported on the class of `h * k` with `k` integral, which keeps the gauge.
  let k : stdLevel E n := pointLift hY e
  unfold pointForm classForm
  intro g
  refine (weylGauge_deltaForm_le (x := h * (k : Gf E n)) LevelPlaces.isOfFinOrder_level_char).trans ?_
  rwa [weylGauge_mul_of_mem_integralAbove h (stdLevel_le_localLevel k.2)]

section ClassSum

variable {n : Type} [Fintype n] [DecidableEq n]
  {X : LValueData D.E n} {m : ℕ} {q : D.CriticalPair}

/-- For a pair `q = (ν, z)` that is flat (`HasEmptyRow`: the character has weight `-z` at every
infinite place, and the index type has `2 z ≥ 4` elements) on `Fin m` and a function `F` on
`U(m)(𝔸_f)` with values in the forms for `X`, this is `D.chosenGroupOrder` times the class sum over
`h` of `d / N(Q) ^ (m - 1) * ⟨1, d • Ξ h⟩ • F h`. Here `Ξ = normalizedPairLift H.hasLiftRank ϑ` is the
normalised lift of `ν ϑ`, `d = q.denomBound`, `N(Q) = ϑ.normQ` is the norm of the modulus of `ϑ`,
and `⟨ , ⟩` is the pairing `gramForm`. -/
def CriticalPair.normalizedPairLiftClassSum (H : q.HasEmptyRow (Fin m)) (ϑ : D.TameChar)
    (F : Gf D.E (Fin m) → X.descentPair.FormV) : X.descentPair.FormV :=
  D.chosenGroupOrder •
    stdClassSum (lValueData H.hasLiftRank ϑ).descentPair.levelGroup fun h ↦
      (q.denomBound / ϑ.normQ ^ (m - 1) *
        gramForm 1 ((q.denomBound : ℂ) • normalizedPairLift H.hasLiftRank ϑ h)) • F h

/-- Let the pair `q = (ν, z)` be flat on `Fin m`, and fix a prime `p` with an embedding `ℂ → ℂ_p`
(`PadicPlace p`), of valuation ring `embValRing`. Let `p` be prime to the norm `ϑ.normQ` of the
modulus of `ϑ`. If `F` takes values in an `embValRing`-module `N` of forms for the lift data `X`,
then `N` contains `normalizedPairLiftClassSum hq ϑ F`, the class sum of `F` over `U(m)` weighted by the
values of the lift of `ν ϑ`. -/
theorem CriticalPair.normalizedPairLiftClassSum_mem {p : ℕ} [Fact p.Prime] {ϑ : D.TameChar}
    {F : Gf D.E (Fin m) → X.descentPair.FormV} (hq : q.HasEmptyRow (Fin m)) [PadicPlace p]
    (hp : p.Coprime ϑ.normQ) {N : Submodule embValRing X.descentPair.FormV}
    (hF : ∀ g : Gf D.E (Fin m), F g ∈ N) :
    normalizedPairLiftClassSum hq ϑ F ∈ N := by
  -- `D.chosenGroupOrder` clears the orders of the stabilisers in the class sum, so it suffices that
  -- each summand lies in `N`; its scalar is a product of two integral numbers.
  have h_rank : card (Fin m) ≤ 2 * D.n D.m := hq.2.1.trans_le D.nat_le_of_hasLogBound
  have h_unit := hp.norm_natCast_eq_one ℂ_[p]
  have h_quot : (q.denomBound / ϑ.normQ ^ (m - 1) : ℂ) ∈ embValRing := by
    generalize ϑ.normQ = Nm at h_unit
    simp [← NNReal.coe_le_coe, norm_natCast_le_one, h_unit]
  -- In jet degree zero the group acts trivially, so the vector `1` has gauge at most one.
  have h_gram (g : Gf D.E (Fin m)) :
      gramForm 1 ((q.denomBound : ℂ) • normalizedPairLift hq.2 ϑ g) ∈ embValRing :=
    gramForm_mem_embValRing _ (by simp [weylGauge, weylRep, schur_eq_one, hq])
      (denomBound_smul_normalizedPairLift_mem_integralForm hq.2 ϑ _ hp g)
  exact smul_classSum_mem N (D.card_classAut_dvd_chosenGroupOrder h_rank levelOf_le_stdLevel)
    fun g ↦
    N.smul_mem ⟨_, mul_mem h_quot (h_gram g)⟩ (hF g)

/-- A conjugate-linear form applied to a weighted lift class sum is the class sum of its values
on the weighted forms. -/
private theorem apply_normalizedPairLiftClassSum (hq : q.HasEmptyRow (Fin m)) (ϑ : D.TameChar)
    (F : Gf D.E (Fin m) → X.descentPair.FormV) (L : X.descentPair.FormV →L⋆[ℂ] ℂ) :
    L (normalizedPairLiftClassSum hq ϑ F) =
      D.chosenGroupOrder •
        stdClassSum (lValueData hq.hasLiftRank ϑ).descentPair.levelGroup fun h ↦
          L ((q.denomBound / ϑ.normQ ^ (m - 1) *
            gramForm 1 ((q.denomBound : ℂ) • normalizedPairLift hq.hasLiftRank ϑ h)) • F h) := by
  rw [normalizedPairLiftClassSum, map_nsmul, map_classSum]

/-- The squared norm of the pair lift is the class sum of its pairing with the theta kernel.
The pairing is constant on the rank-one group by central invariance. -/
private theorem pairLift_norm_sq_eq_const_classSum (Y : LValueData D.E (Fin m)) (g : Gf D.E Unit) :
    (‖Y.pairLift‖ : ℂ) ^ 2 = stdClassSum Y.chosenLevel fun _ ↦
      starRingEnd ℂ (inner ℂ (Y.kernelForm g) Y.pairLift) := by
  have h_const (k : Gf D.E Unit) :
      inner ℂ (Y.kernelForm (k * g)) Y.pairLift = inner ℂ (Y.kernelForm g) Y.pairLift := by
    rw [mul_comm' k g, ← normalizedCentralOp_kernelForm, ← inner_normalizedCentralOp,
      normalizedCentralOp_pairLift]
  simpa [map_classSum, normalizedDescent_eq_inner_kernelForm, h_const] using
    congrArg (starRingEnd ℂ) (Y.inner_pairLift g Y.pairLift)

-- Keeps definitional checks from unfolding the finite sums.
/-- Let `ϑ` be a tame character, `g` a point of `Gf D.E Unit`, and `F` a map from `Gf D.E (Fin m)`
to the forms `X.descentPair.FormV`. Let the pair `q = (ν, z)` have an empty row on `Fin m`. Let a
conjugate-linear form `L` take at `F h` the value `B * (A * kernelForm g h i)`, for every `h` and
every coordinate `i` of the theta kernel at `(g, h)` of the lift data `lValueData` of `ν ϑ`. Then
`N * P.vacuumScale D.towerExp ^ m` times the value of `L` at the class sum
`normalizedPairLiftClassSum hq ϑ F` is `B * integralAlgebraicPart * A`. Here
`N = stdClassSum chosenLevel 1` is the class sum of `1` on `U(1)` at the chosen level. -/
theorem CriticalPair.smul_apply_normalizedPairLiftClassSum {ϑ : D.TameChar}
    {F : Gf D.E (Fin m) → X.descentPair.FormV} (hq : q.HasEmptyRow (Fin m)) (g : Gf D.E Unit)
    {A B : ℂ} {L : X.descentPair.FormV →L⋆[ℂ] ℂ}
    (h_pair : ∀ (h : Gf D.E (Fin m))
      (i : WeylIndex (Fin m) (lValueData hq.hasLiftRank ϑ).descentPair.columnCount),
      L (F h) = B * (A * (lValueData hq.hasLiftRank ϑ).kernelForm g h i)) :
    ((stdClassSum (lValueData hq.hasLiftRank ϑ).chosenLevel 1 * P.vacuumScale D.towerExp ^ m) • L)
        (normalizedPairLiftClassSum hq ϑ F) =
      B * integralAlgebraicPart hq.hasLiftRank ϑ * A := by
  rw [_root_.smul_apply, apply_normalizedPairLiftClassSum]
  have h_norm := pairLift_norm_sq_eq_const_classSum (lValueData hq.hasLiftRank ϑ) g
  -- Compare the coordinate sums using the value of the pairing at each class.
  simp [inner, LevelPlaces.LevelForm.innerAt_eq_stdClassSum, integralAlgebraicPart,
    algPart_eq_norm_sq_div, normalizedPairLift, norm_smul, mul_pow, h_norm,
    ← Complex.mul_conj', apply_eq_evalForm, map_classSum,
    ↓classSum_mul, mul_classSum, division_def, hq.1, gramForm_apply, mul_sum, sum_mul,
    dot_mulVec_eq_sum_sum, -norm_pow]
  congr! 6 with _ h
  rw [h_pair h]
  ring!

end ClassSum

/-- Let the pair `q = (ν, z)` be flat on `Fin m`, let `ϑ` be a tame character and `lValueData` the
data of the lift of `ν ϑ` from `U(1)` to `U(m)`. Every coordinate of its kernel at `(g, h)` is the
theta kernel `modKernelStdSpace`, with polynomial `1` and character `charV = ν ϑ υ ^ z` (`υ` the
splitting character), of the function `residueBlockDatum`, read modulo any multiple `𝔪` of
`levelModulus 2` through the residues `levelResidueAt`. This function is zero unless the residue at
each chosen place is the standard column, and is then the product over the twist places `w` of the
tame part at `w` of the determinant of the chosen row. -/
lemma CriticalPair.kernelForm_eq_modKernelStdSpace_of_hasEmptyRow {q : D.CriticalPair} {m : ℕ}
    (hq : q.HasEmptyRow (Fin m)) (ϑ : D.TameChar) {𝔪 : Modulus D.E}
    (h_le : 𝔪.ideal ≤ ((lValueData hq.hasLiftRank ϑ).levelModulus 2).ideal) (g : Gf D.E Unit)
    (h : Gf D.E (Fin m))
    (i : WeylIndex (Fin m) (lValueData hq.hasLiftRank ϑ).descentPair.columnCount) :
    (lValueData hq.hasLiftRank ϑ).kernelForm g h i =
      modKernelStdSpace (stdSpace D.E Unit) 1 (lValueData hq.hasLiftRank ϑ).descentPair.charV 𝔪
        (fun T : Matrix (Fin m) Unit 𝔪.ResidueRing ↦
          (lValueData hq.hasLiftRank ϑ).descentPair.residueBlockDatum
          fun w : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex ↦
            (T.map (Ideal.Quotient.factor h_le)).map (levelResidueAt w)) 1 (1, g) h := by
  have h_deg : (lValueData hq.hasLiftRank ϑ).rowLength = 0 := funext fun τ ↦ by simp [hq.1 τ]
  rw [kernelForm_of_rowLength_eq_zero _ _ _ h_deg, ← modKernel_factor h_le]

section Seesaw

variable {mainPair q q₂ q₃ : D.CriticalPair}

/-- Embed the selected basis vector into the second of the four blocks of `RankOneIndex z`.
Formerly `twistRow`, this is the row of the block that carries the twist. -/
def secondBlockBasisEmbedding (z : ℕ) : Unit ↪ RankOneIndex z :=
  arbitraryIndexEmbedding.trans (.trans .inl (.trans .inr .inl))

open LevelPlaces in
/-- For a main pair `mainPair` and a chosen place `i`, the column over the residue field at `i`, with rows
`RankOneIndex mainPair.z`, made of the residue of `x₀` on the first block, of size `12`, and of a standard
basis vector on each of the other three blocks. The former name `testColumn` referred to
its use in the point forms testing the main lift. -/
def stackWithBasisColumns (H : q.HasEmptyRow (Fin (2 * mainPair.z - 20))) {j : ℕ} (hE : mainPair.IsMainPair j) (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hE.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    (i : (lValueData hE.hasLiftRank ϑ).ChosenIndex) :
    Matrix (RankOneIndex mainPair.z) Unit
      (ResField ((lValueData hE.hasLiftRank ϑ).descentPair.placeAt (.inl i))) :=
  fromRows
    (fromRows (x₀.map (modulusResidue _ (places_levelModulus_false.ge ⟨_, rfl⟩)))
      (fromRows (inclMatrix _ arbitraryIndexEmbedding) (inclMatrix _ arbitraryIndexEmbedding)))
    (inclMatrix _ (lValueData H.hasLiftRank .one).descentPair.incl)

/-- The column `stackWithBasisColumns` is injective as a linear map, since its last block is a standard basis
vector. -/
lemma stackWithBasisColumns_injective (hq : q.HasEmptyRow (Fin (2 * mainPair.z - 20))) {j : ℕ} (hMainPair : mainPair.IsMainPair j)
    (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hMainPair.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    (i : (lValueData hMainPair.hasLiftRank ϑ).ChosenIndex) :
    (stackWithBasisColumns hq hMainPair ϑ x₀ i).mulVec.Injective := by
  intro v v' h_eq
  simp only [stackWithBasisColumns, fromRows_mulVec] at h_eq
  exact inclMatrix_mulVecLin_injective _ _ (funext fun k ↦ congrFun h_eq (.inr k))

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
open MvPolynomial Ideal.Quotient Selmer Nat LevelPlaces in
/-- Seesaw factorisation at one point. Let `X` be the lift data of a main pair `mainPair`, with point
`z = mainPair.z`, at the twist `ϑ`; its `2 z` indices form blocks of sizes `12`, `4`, `4`, `2 z - 20`. Let
`q₂`, `q₃`, `q` be flat on the last three blocks; `q₂` is taken at `ϑ`, the other two at the trivial
character. Take the point form, supported on one class of `U(2 z)(𝔸_f)`, at the block diagonal point
`diag (1, h₂, h₃, h₁)`. Its datum is `stackWithBasisColumns` (`x₀` on the first block) at the chosen places and
reads the row `secondBlockBasisEmbedding` of the second block at the places of the modulus of `ϑ`. Its vector `c` has
as polynomial `a` times the monomial `α` in the first block. If `χ` and the characters of the last
three blocks multiply to the character of `X`, then the inner product of the point form with the
theta kernel `X.kernelForm g`, for `g ∈ U(1)(𝔸_f)`, is `a` times a product of four theta kernels at
`g`, one for each block. The first, `modKernel`, belongs to `χ`, the indicator of `x₀` and `α`. -/
theorem inner_pointForm_kernelForm (hq : q.HasEmptyRow (Fin (2 * mainPair.z - 20)))
    (hq₂ : q₂.HasEmptyRow (Fin 4)) (hq₃ : q₃.HasEmptyRow (Fin 4)) {j : ℕ}
    {α : NumberField.InfinitePlace D.E × Fin 12 × Unit →₀ ℕ} {χ : AutChar D.E}
    (hMainPair : mainPair.IsMainPair j) (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hMainPair.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    {c : WeylIndex (RankOneIndex mainPair.z) (lValueData hMainPair.hasLiftRank ϑ).descentPair.columnCount → ℤ}
    {a : ℂ}
    (h_pol : (lValueData hMainPair.hasLiftRank ϑ).descentPair.fockPoly (star ((↑) ∘ c)) =
      a • renameRowsCols (Function.Embedding.trans .inl .inl : Fin 12 ↪ RankOneIndex mainPair.z) id
        (monomial α 1))
    (h_char : χ * ((lValueData hq₂.hasLiftRank ϑ).descentPair.charV *
        (lValueData hq₃.hasLiftRank .one).descentPair.charV) *
          (lValueData hq.hasLiftRank .one).descentPair.charV =
      (lValueData hMainPair.hasLiftRank ϑ).descentPair.charV)
    (g : Gf D.E Unit) (h₁ : Gf D.E (Fin (2 * mainPair.z - 20))) (h₂ h₃ : Gf D.E (Fin 4))
    (i₁ : WeylIndex (Fin (2 * mainPair.z - 20)) (lValueData hq.hasLiftRank .one).descentPair.columnCount)
    (i₂ : WeylIndex (Fin 4) (lValueData hq₂.hasLiftRank ϑ).descentPair.columnCount)
    (i₃ : WeylIndex (Fin 4) (lValueData hq₃.hasLiftRank .one).descentPair.columnCount) :
    let X : LValueData D.E (RankOneIndex mainPair.z) := lValueData hMainPair.hasLiftRank ϑ
    let u : D.TameChar := TameChar.one
    innerSLFlip ℂ (X.kernelForm g)
        (pointForm (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (h₂, h₃)), h₁))
          (stackWithBasisColumns_injective hq hMainPair ϑ x₀) (secondBlockBasisEmbedding mainPair.z) ((↑) ∘ c)) =
      a * (modKernel (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 1 χ (X.levelModulus 1 false)
          (Pi.single x₀ 1) (monomial α 1) (1, g) (1, 1) *
        (lValueData hq₂.hasLiftRank ϑ).kernelForm g h₂ i₂ *
        (lValueData hq₃.hasLiftRank u).kernelForm g h₃ i₃ *
        (lValueData hq.hasLiftRank u).kernelForm g h₁ i₁) := by
  classical
  intro X u
  have h_not_chosen (i : X.TwistIndex) : ¬D.IsChosen (X.twistPlace i) :=
    (D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl i.2)).2.1
  have h_no_twist : IsEmpty (D.levelPlaces u).TwistIndex := ⟨nofun⟩
  -- Read the data of the four blocks modulo the same `𝔪`.
  let 𝔪 : Modulus D.E := X.levelModulus 2
  have h_first : 𝔪.ideal ≤ (X.levelModulus 1 false).ideal := by
    simp [𝔪, AutomorphicForm.LevelPlaces.levelModulus, sq, Ideal.mul_le_left.trans]
  have h_untwisted : 𝔪.ideal ≤ ((D.levelPlaces u).levelModulus 2).ideal := by
    simp +instances [𝔪, AutomorphicForm.LevelPlaces.levelModulus, levelPlaces, X, ↓prod_of_isEmpty,
      Ideal.mul_le_left.trans]
  let Ψ₀ (T : Matrix (Fin 12) Unit 𝔪.ResidueRing) : ℂ :=
    Pi.single (M := fun _ ↦ ℂ) x₀ 1 (T.map (Ideal.Quotient.factor h_first))
  let Ψ₂ (T : Matrix (Fin 4) Unit 𝔪.ResidueRing) : ℂ :=
    (lValueData hq₂.hasLiftRank ϑ).descentPair.residueBlockDatum fun w ↦
      (T.map (Ideal.Quotient.factor le_rfl)).map (levelResidueAt w)
  let Ψ₃ (T : Matrix (Fin 4) Unit 𝔪.ResidueRing) : ℂ :=
    (lValueData hq₃.hasLiftRank u).descentPair.residueBlockDatum fun w ↦
      (T.map (Ideal.Quotient.factor h_untwisted)).map (levelResidueAt w)
  let Ψ₁ (T : Matrix (Fin (2 * mainPair.z - 20)) Unit 𝔪.ResidueRing) : ℂ :=
    (lValueData hq.hasLiftRank u).descentPair.residueBlockDatum fun w ↦
      (T.map (Ideal.Quotient.factor h_untwisted)).map (levelResidueAt w)
  -- The datum of the point form is the product of the data of the four blocks.
  have h_datum (T : Matrix (RankOneIndex mainPair.z) Unit 𝔪.ResidueRing) :
      pointFormDatum (O := X.descentPair) (stackWithBasisColumns hq hMainPair ϑ x₀) (secondBlockBasisEmbedding mainPair.z)
          (fun i ↦ T.map (levelResidueAt i)) =
        Ψ₀ (T.submatrix (.inl ∘ .inl) id) *
          (Ψ₂ (T.submatrix ((.inl ∘ .inr) ∘ .inl) id) *
            Ψ₃ (T.submatrix ((.inl ∘ .inr) ∘ .inr) id)) *
          Ψ₁ (T.submatrix .inr id) := by
    obtain ⟨T, rfl⟩ := mk_surjective.comp_left.comp_left T
    -- Both sides are the same product over the twist places under a condition, block by block.
    simp [Modulus.matrix_eq_iff_map_modulusResidue_eq X.isConjApart_chosenPlace.injective
      X.ideal_levelModulus_one_false, ← ext_iff, DescentPair.residueBlockDatum, pointFormDatum, X,
        𝔪, Ψ₀, Ψ₁,
      Ψ₂, Ψ₃, Pi.single_apply, stackWithBasisColumns, secondBlockBasisEmbedding, tamePart_eq_one, h_not_chosen, univ_eq_empty,
      forall_and, ← ite_and]
    congr! 1
    tauto
  rw [innerSLFlip_apply_apply, ← inner_conj_symm, ← X.normalizedDescent_eq_inner_kernelForm 1]
  -- Specialize the descent formula to the same level before splitting its four blocks.
  have h_descent := normalizedDescent_pointForm (O := X.descentPair)
    (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (h₂, h₃)), h₁))
    (stackWithBasisColumns_injective hq hMainPair ϑ x₀) (secondBlockBasisEmbedding mainPair.z)
    ((↑) ∘ c) (1, g)
  rw [h_descent, h_pol, ← modKernelBilin_apply]
  rw [mul_assoc (modKernel ..), ← h_char, ← modKernel_factor h_first,
    kernelForm_eq_modKernelStdSpace_of_hasEmptyRow hq₂ ϑ (𝔪 := 𝔪) le_rfl,
    kernelForm_eq_modKernelStdSpace_of_hasEmptyRow hq₃ u h_untwisted,
    kernelForm_eq_modKernelStdSpace_of_hasEmptyRow hq u h_untwisted]
  -- Join the four kernels by the seesaw identity.
  simp_rw [← modKernelStdSpace_block (.refl _)]
  rw [Complex.conj_conj, map_smul, smul_eq_mul, modKernelBilin_apply]
  congr! 3
  · simp [DescentPair.charW]
  · exact h_datum _
  · simp only [map_one, mul_one, rename_rename]
    rfl

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
open MvPolynomial Ideal.Quotient Selmer Nat LevelPlaces in
/-- Let `p` be a prime, `mainPair` a main pair for `j` with point `z = mainPair.z`, whose `2 z` indices form
blocks of sizes `12`, `4`, `4`, `2 z - 20`, and `ϑ` a twist. Let `q` be flat on the last block. Take
the point forms at the block diagonal points `diag (1, h₂, h₃, h₁)` of `U(2 z)(𝔸_f)` whose datum is
`stackWithBasisColumns` at the chosen places and reads the row `secondBlockBasisEmbedding` of the second block at the twist
places. Let their integer vector `c` be fixed by `weylRep`, the representation of weight
`columnCount` twisted by the powers `detExp` of the determinant, at every family `g` over the
infinite places `D.Φ`, over a field of characteristic zero, whose columns in the first block are
those of the identity. Then their class sum `normalizedPairLiftClassSum` over `h₁`, weighted by the
values of the normalized, untwisted lift of `q`, is integral above `p` and orthogonal to the false
lifts, so it is a test form (`IsTestForm`). These lie in the kernel of the descent to `U(1)` and the image of
the mean over the residue units at the chosen places, and are killed by the Hecke polynomial
of a split place `w` at `liftHeckeRoot w`. -/
theorem isTestForm_normalizedPairLiftClassSum_pointForm {p : ℕ} [Fact p.Prime]
    (hq : q.HasEmptyRow (Fin (2 * mainPair.z - 20))) {j : ℕ} (hMainPair : mainPair.IsMainPair j) (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hMainPair.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    {c : WeylIndex (RankOneIndex mainPair.z) (lValueData hMainPair.hasLiftRank ϑ).descentPair.columnCount → ℤ}
    (h_fix : ∀ {R : Type} [Field R] [CharZero R] {g : D.Φ → GL (RankOneIndex mainPair.z) R},
      (∀ (τ : D.Φ) (a : Fin 12) (b : RankOneIndex mainPair.z),
        (g τ).val b (.inl (.inl a)) = if b = .inl (.inl a) then 1 else 0) →
      weylRep (lValueData hMainPair.hasLiftRank ϑ).descentPair.columnCount
        (lValueData hMainPair.hasLiftRank ϑ).descentPair.detExp
        g *ᵥ ((↑) ∘ c) = (↑) ∘ c)
    (h₂ h₃ : Gf D.E (Fin 4)) :
    (lValueData hMainPair.hasLiftRank ϑ).descentPair.IsTestForm p
      (normalizedPairLiftClassSum hq .one fun h₁ : Gf D.E (Fin (2 * mainPair.z - 20)) ↦
        pointForm (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (h₂, h₃)), h₁))
          (stackWithBasisColumns_injective hq hMainPair ϑ x₀) (secondBlockBasisEmbedding mainPair.z) ((↑) ∘ c)) := by
  classical
  let X : LValueData D.E (RankOneIndex mainPair.z) := lValueData hMainPair.hasLiftRank ϑ
  let u : D.TameChar := TameChar.one
  have h_not_chosen (i : X.TwistIndex) : ¬D.IsChosen (X.twistPlace i) :=
    (D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl i.2)).2.1
  have h_large : 45 < 2 * mainPair.z := by
    have hz_gt : D.m < mainPair.z := hMainPair.z_mem.1
    have hm : 10000 ≤ D.m := D.ten_thousand_le_m
    omega
  have hu : p.Coprime u.normQ := .prod_right nofun
  have h_no_twist : IsEmpty (D.levelPlaces u).TwistIndex := ⟨nofun⟩
  have h_inj (i : X.ChosenIndex) : (stackWithBasisColumns hq hMainPair ϑ x₀ i).mulVec.Injective :=
    stackWithBasisColumns_injective hq hMainPair ϑ x₀ i
  let e : Unit ↪ RankOneIndex mainPair.z := secondBlockBasisEmbedding mainPair.z
  let F (h₁ : Gf D.E (Fin (2 * mainPair.z - 20))) : X.descentPair.FormV :=
    pointForm (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (h₂, h₃)), h₁)) h_inj e ((↑) ∘ c)
  change X.descentPair.IsTestForm p (normalizedPairLiftClassSum hq u F)
  -- `F` is integral: the point is `1` on the first block, so it fixes the integral vector `c`.
  have h_int (v : PadicPlace p) (h₁ : Gf D.E (Fin (2 * mainPair.z - 20))) :
      F h₁ ∈ LevelForm.IntegralForm v := by
    refine pointForm_mem_integralForm v ?_
    -- the coefficients are rational integers, and the point fixes them
    have h_cast : v.ιₚ ∘ Int.cast ∘ c = Int.cast ∘ c := funext fun i ↦ map_intCast v.ιₚ (c i)
    erw [weylGauge, h_cast, h_fix]
    · simp [pi_norm_le_iff_of_nonneg, norm_intCast_le_one]
    · simp [← map_inv, U.sum, Matrix.one_apply]
  refine ⟨fun v ↦ normalizedPairLiftClassSum_mem hq hu (h_int v), fun w hw hS y hy ↦
    inner_eq_zero_symm.1 ?_⟩
  -- Pair the sum with a `y` in the image of the idempotent that the Hecke polynomial and the
  -- descent kill.
  -- Expanding `normalizedPairLift` over `U(1)` gives a sum of periods, and these vanish.
  obtain ⟨⟨⟨y₀, h_good⟩, h_hecke⟩, h_theta⟩ := hy
  let X₁ : LValueData D.E (Fin (2 * mainPair.z - 20)) := lValueData hq.2 u
  have h_period (g : Gf D.E Unit) :
      stdClassSum X₁.descentPair.levelGroup (fun x ↦
        starRingEnd ℂ (gramForm 1 (evalForm x (X₁.kernelForm g))) *
          innerSLFlip ℂ y (F x)) = 0 := by
    refine stdClassSum_period_eq_zero X.fitsParams_descentPair
      (by simpa [X, tamePart_eq_one, h_not_chosen] using! fun i ↦ ϑ.tamePart_ne_one _ i.2)
          (fun i v hv ↦ ?_)
        h_theta
      h_hecke (by simpa using by omega) (.refl _) h_inj
      (.toSpanSingleton _ _ ((↑) ∘ c) ∘ₛₗ (gramForm (κ := X₁.descentPair.columnCount)).flip 1)
      (fun g g' ζ hg ↦ ?_) (b := X₁.descentPair.charV) (𝔪 := X₁.levelModulus 2) ?_ (e' := e)
      (Ψ := fun T ↦ X₁.descentPair.residueBlockDatum fun i ↦ T.map (Rows.levelResidueAt i))
        (g := (1, g))
      (h₁ := U.blockSumOne (1, U.blockSumOne (h₂, h₃))) (one_mem _) (fun x ↦ ?_) rfl fun k hk ↦ ?_
    · -- `y` is killed by the hyperplane sums, since a main pair is ramified at the chosen places
      have h_chosen (i : X.descentPair.ChosenIndex) :
        X.descentPair.tamePart (X.descentPair.chosenPlace i) ≠ 1 := by
        have h_place : D.IsChosen (X.descentPair.chosenPlace i) :=
          D.isChosen_levelPlaces_chosenPlace ϑ i
        simpa [X, ϑ.toTameChar.tamePart_eq_one_of_isChosen h_place] using (hMainPair.isRamified _).2
          h_place
      exact hyperplaneSum_apply_eq_zero_of_rank_one h_chosen ⟨y₀, h_good⟩ i v hv
    · -- equivariance: `g` fixes `c`, and `g'` acts trivially in weight zero
      suffices h_triv : gramForm ζ 1 = gramForm (conjWeylRep X₁.descentPair.columnCount 0 g' ζ) 1 by
        simp [conjWeylRep, X, h_fix, hg, Matrix.one_apply, h_triv]
      simp [conjWeylRep, weylRep, schur_eq_one, hq.1, X₁]
    · simp [places_levelModulus, X, X₁, u, levelPlaces, toAutChar_one_and_toTwist_one_and_Q_one]
    · -- in weight zero every coordinate of `kernelForm` is the same theta constant
      simp [X₁, kernelForm_of_rowLength_eq_zero, kernelVector, nablaBasis_eq_one, hq.1,
        _root_.funext_iff, gramForm_apply, ← apply_eq_evalForm, dot_mulVec_eq_sum_sum, ← mul_sum,
        ← sum_mul, DescentPair.charW]
      have h_block (a : Gf D.E (Fin 12 ⊕ Fin 4 ⊕ Fin 4)) :
          U.blockSumOne (a, x) = U.block (.refl _) (a, x) := rfl
      unfold F
      rw [h_block]
      ring
    · -- an element of the level fixes the unit column at the chosen places, hence both data
      have h_col (i : X₁.descentPair.ChosenIndex) :
          (stdLevel.reduceFamily X₁.descentPair.placeAt k (.inl i)).1 * inclMatrix _
            X₁.descentPair.incl =
            inclMatrix _ X₁.descentPair.incl :=
        mem_stabilizer_col_iff.1 ((mem_levelOf.1 hk).2 (.inl i) ⟨⟩)
      refine ⟨?_, by simpa using block_mem_stdLevel _ 1 k, fun i ↦ ?_⟩
      · simp [X₁, DescentPair.residueBlockDatum, ↓Matrix.map_mul, ↓reductionGL_map_modulusResidue,
          inv_mul_eq_iff_eq_mul_of_invertible, univ_eq_empty, -Sum.elim_inl]
        intro T
        congr! 3
        exact h_col _
      · simp
        erw [map_stdLevel_block _ _ 1 k, fromBlocks_mul_fromRows]
        simpa +instances [stackWithBasisColumns, fromRows_ext_iff] using! h_col i
  -- Pull out the scalars and exchange the two class sums; the inner sums are the periods.
  simp [normalizedPairLiftClassSum, CriticalPair.normalizedPairLift, apply_eq_evalForm, LValueData.pairLift,
    map_classSum, mul_assoc,
    ← mul_classSum, classSum_comm (K' := levelOf _ ⊥), ← innerSLFlip_apply_apply]
  simp only [X₁, h_period]
  simp [classSum]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
open MvPolynomial Ideal.Quotient Selmer Nat LevelPlaces in
/-- Point form in the three variable blocks, for the given monomial. -/
noncomputable def monomialBlockForm (hq : q.HasEmptyRow (Fin (2 * mainPair.z - 20))) {j : ℕ}
    (hMainPair : mainPair.IsMainPair j) (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hMainPair.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    (α : NumberField.InfinitePlace D.E × Fin 12 × Unit →₀ ℕ)
    (h₁ : Gf D.E (Fin (2 * mainPair.z - 20))) (h₂ h₃ : Gf D.E (Fin 4)) :
    (lValueData hMainPair.hasLiftRank ϑ).descentPair.FormV :=
  let X := lValueData hMainPair.hasLiftRank ϑ
  let c := integralWeylCoefficients X (.trans .inl .inl) α
  pointForm (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (h₂, h₃)), h₁))
    (stackWithBasisColumns_injective hq hMainPair ϑ x₀) (secondBlockBasisEmbedding mainPair.z) ((↑) ∘ c)

/-- Sum the point form against the three auxiliary lifts. -/
noncomputable def monomialKernelTestForm (hq : q.HasEmptyRow (Fin (2 * mainPair.z - 20)))
    (hq₂ : q₂.HasEmptyRow (Fin 4)) (hq₃ : q₃.HasEmptyRow (Fin 4)) {j : ℕ}
    (hMainPair : mainPair.IsMainPair j) (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hMainPair.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    (α : NumberField.InfinitePlace D.E × Fin 12 × Unit →₀ ℕ) :
    (lValueData hMainPair.hasLiftRank ϑ).descentPair.FormV :=
  normalizedPairLiftClassSum hq₂ ϑ fun h₂ ↦ normalizedPairLiftClassSum hq₃ .one fun h₃ ↦
    normalizedPairLiftClassSum hq .one fun h₁ ↦ monomialBlockForm hq hMainPair ϑ x₀ α h₁ h₂ h₃

seal Finset.sum Finset.prod Finset.univ in
open MvPolynomial Ideal.Quotient Selmer Nat LevelPlaces in
/-- Seesaw factorisation. Let `p` be a prime with a chosen embedding `ℂ → ℂ_p`. Let `mainPair` be a main
pair for `j` with point `z = mainPair.z`, and let `X` be the lift data of `mainPair` at the twist `ϑ`, with `p`
prime to `ϑ.normQ`. Let `q₂`, `q₃`, `q` have empty row on blocks of sizes `4`, `4` and `2 z - 20`:
`q₂` is taken at `ϑ`, the other two at the trivial character. Let the monomial `α` have degree
`X.rowLength τ` at each infinite place `τ`, and let `χ` and the characters of the three blocks
multiply to that of `X`. The test form `Ξ = monomialKernelTestForm … α` is the class sum of
the point form weighted successively by the lifts of `q₂`, `q₃` and `q`. Its inner product with
the theta kernel `X.kernelForm g`, for `g ∈ U(1)(𝔸_f)`, times
`N ^ 3 * vacuumScale ^ (2 z - 20 + 8)`, is `∏ (X.rowLength τ)! / α!` times the three numbers
`integralAlgebraicPart` and the theta kernel `modKernel` of `χ`, the indicator of `x₀` and `α`. Here
`integralAlgebraicPart` is `chosenGroupOrder * denomBound ^ 2 * ‖φ‖² / N(Q) ^ (2 z' - 1)` for the
normalised lift `φ` of a pair with point `z'` at a twist of norm `N(Q)`, `N` is the class sum of `1`
over `X.chosenLevel`, `vacuumScale` scales the vacuum vector of the Weil representation of rank one
to integral values, and `x₀` is read modulo `X.levelModulus 1 false`, the product of the chosen
places. The coefficient vector of the point form is `integralWeylCoefficients` for `α`. -/
theorem monomialKernelTestForm_spec {p : ℕ} [Fact p.Prime]
    (hq : q.HasEmptyRow (Fin (2 * mainPair.z - 20))) (hq₂ : q₂.HasEmptyRow (Fin 4))
    (hq₃ : q₃.HasEmptyRow (Fin 4)) {j : ℕ}
    {α : NumberField.InfinitePlace D.E × Fin 12 × Unit →₀ ℕ} {χ : AutChar D.E} [PadicPlace p]
    (hMainPair : mainPair.IsMainPair j) (ϑ : D.Twist) (hp : p.Coprime ϑ.normQ)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hMainPair.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    (hα : ∀ τ : NumberField.InfinitePlace D.E,
      ∑ i : Fin 12, α (τ, i, ()) = (lValueData hMainPair.hasLiftRank ϑ).rowLength τ)
    (h_char : χ * ((lValueData hq₂.hasLiftRank ϑ).descentPair.charV *
        (lValueData hq₃.hasLiftRank .one).descentPair.charV) *
          (lValueData hq.hasLiftRank .one).descentPair.charV =
      (lValueData hMainPair.hasLiftRank ϑ).descentPair.charV) :
    let X : LValueData D.E (RankOneIndex mainPair.z) := lValueData hMainPair.hasLiftRank ϑ
    let u : D.TameChar := TameChar.one
    let Ξ := monomialKernelTestForm hq hq₂ hq₃ hMainPair ϑ x₀ α
    -- the pairing with the kernel of `X` is a product over the four blocks
    (∀ g : Gf D.E Unit,
      inner ℂ Ξ (X.kernelForm g) *
          (stdClassSum X.chosenLevel 1 ^ 3 * P.vacuumScale D.towerExp ^ (2 * mainPair.z - 20 + 8)) =
        (∏ τ : NumberField.InfinitePlace D.E, (X.rowLength τ)! : ℕ) /
          α.prod (fun _ (k : ℕ) ↦ (k ! : ℂ)) * q.integralAlgebraicPart hq.hasLiftRank u *
          q₃.integralAlgebraicPart hq₃.hasLiftRank u *
          q₂.integralAlgebraicPart hq₂.hasLiftRank ϑ *
          modKernel (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 1 χ (X.levelModulus 1 false)
            (Pi.single x₀ 1) (monomial α 1) (1, g) (1, 1)) ∧
    -- `Ξ` is an integral test form
    X.descentPair.IsTestForm p Ξ := by
  classical
  -- The form is the class sum, against the lifts of the last three blocks, of a point form `F`
  -- whose vector `c` reads the coefficient of the monomial `α` in the first block.
  intro X u
  have hu : p.Coprime u.normQ := .prod_right nofun
  have spec := integralWeylCoefficients_spec X (.trans .inl .inl) hα
  set c := integralWeylCoefficients X (.trans .inl .inl) α
  obtain ⟨h_pol, h_fix⟩ := spec
  let F (h₁ : Gf D.E (Fin (2 * mainPair.z - 20))) (h₂ h₃ : Gf D.E (Fin 4)) : X.descentPair.FormV :=
    pointForm (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (h₂, h₃)), h₁))
      (stackWithBasisColumns_injective hq hMainPair ϑ x₀) (secondBlockBasisEmbedding mainPair.z) ((↑) ∘ c)
  -- The pairing of `F` with the kernel of `X` factors over the four blocks.
  have h_pair (g : Gf D.E Unit) (h₁ : Gf D.E (Fin (2 * mainPair.z - 20))) (h₂ h₃ : Gf D.E (Fin 4))
      (i₁ : WeylIndex (Fin (2 * mainPair.z - 20)) (lValueData hq.2 u).descentPair.columnCount)
      (i₂ : WeylIndex (Fin 4) (lValueData hq₂.2 ϑ).descentPair.columnCount)
      (i₃ : WeylIndex (Fin 4) (lValueData hq₃.2 u).descentPair.columnCount) :
      innerSLFlip ℂ (X.kernelForm g) (F h₁ h₂ h₃) =
        (∏ τ, (X.rowLength τ)! : ℕ) / α.prod (fun _ k ↦ (k ! : ℂ)) *
          (modKernel (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 1 χ (X.levelModulus 1 false)
              (Pi.single x₀ 1) (monomial α 1) (1, g) (1, 1) *
            (lValueData hq₂.2 ϑ).kernelForm g h₂ i₂ * (lValueData hq₃.2 u).kernelForm g h₃ i₃ *
            (lValueData hq.2 u).kernelForm g h₁ i₁) := by
    unfold F X u
    exact inner_pointForm_kernelForm hq hq₂ hq₃ hMainPair ϑ x₀ h_pol h_char g h₁ h₂ h₃ i₁ i₂ i₃
  -- The class sum over the last block is a test form, and the two outer class sums keep both
  -- integrality and orthogonality to the false lifts.
  have h_test (h₂ h₃ : Gf D.E (Fin 4)) :
      X.descentPair.IsTestForm p (normalizedPairLiftClassSum hq u fun h₁ ↦ F h₁ h₂ h₃) :=
    isTestForm_normalizedPairLiftClassSum_pointForm hq hMainPair ϑ x₀ h_fix h₂ h₃
  dsimp only [monomialKernelTestForm]
  change (∀ g, inner ℂ (normalizedPairLiftClassSum hq₂ ϑ fun h₂ ↦ normalizedPairLiftClassSum hq₃ u fun h₃ ↦
    normalizedPairLiftClassSum hq u fun h₁ ↦ F h₁ h₂ h₃) (X.kernelForm g) * _ = _) ∧ _
  refine ⟨fun g ↦ ?_,
    fun v ↦ normalizedPairLiftClassSum_mem hq₂ hp fun h₂ ↦ normalizedPairLiftClassSum_mem hq₃ hu fun h₃ ↦
      (h_test h₂ h₃).1 v,
    fun w hw hS ↦ (restrictScalars_mem embValRing ..).1 <|
      normalizedPairLiftClassSum_mem hq₂ hp fun h₂ ↦ normalizedPairLiftClassSum_mem hq₃ hu fun h₃ ↦
        (h_test h₂ h₃).2 w hw hS⟩
  -- Sum out the three blocks one after the other.
  refine .trans ?_ (smul_apply_normalizedPairLiftClassSum hq₂ g fun h₂ i₂ ↦
    smul_apply_normalizedPairLiftClassSum hq₃ g fun h₃ i₃ ↦
    smul_apply_normalizedPairLiftClassSum hq g fun h₁ i₁ ↦ h_pair g h₁ h₂ h₃ i₁ i₂ i₃)
  simp [-classSum_mul]
  ring!

end Seesaw

/-- The theta kernel `modKernel` of the datum given by a function `Ψ` modulo `𝔪` and a polynomial
`Q`, with the characters `a` and `b` that twist the action, is multiplied at `(g, h)` by
`ψ (det g)` when `b`, the character of the first group, is divided by `ψ`. -/
lemma modKernel_div_apply {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] {s : r → ℤˣ} {s' : n → ℤˣ} (S : Space E r s)
    (T : Space E n s') (a b ψ : AutChar E) (𝔪 : Modulus E) (Ψ : Matrix n r 𝔪.ResidueRing → ℂ)
    (Q : MvPolynomial (NumberField.InfinitePlace E × n × r) ℂ) (g : G E s) (h : G E s') :
    modKernel S T a (b / ψ) 𝔪 Ψ Q g h = ψ.val g.det * modKernel S T a b 𝔪 Ψ Q g h := by
  simpa [div_eq_mul_inv] using modKernel_twist S T a b 𝔪 1 ψ⁻¹ Ψ Q g h

/-- For an embedding `ι` of `ℂ` in a normed field and `ρ ≠ 0`, the bound
`‖ι (V * ρ)‖ * a ≤ ‖ι y‖` is the bound `‖ι V‖ * a ≤ ‖ι (y / ρ)‖`. -/
lemma norm_map_mul_le_iff_le_div {F : Type*} [NormedField F] (ι : ℂ →+* F) {V y ρ : ℂ} {a : ℝ}
    (hρ : ρ ≠ 0) : ‖ι (V * ρ)‖ * a ≤ ‖ι y‖ ↔ ‖ι V‖ * a ≤ ‖ι (y / ρ)‖ := by
  have h_pos : 0 < ‖ι ρ‖ := norm_pos_iff.2 ((map_ne_zero ι).2 hρ)
  rw [map_mul, map_div₀, norm_mul, norm_div, le_div_iff₀ h_pos, mul_right_comm]

/-- The principal `N`-th root of the product of the two untwisted integral algebraic parts for
each tame character, with `N` the number of those characters. The former name `algebraicPartMean`
referred to this multiplicative mean. -/
noncomputable def integralAlgebraicPartGeometricMean {n : Type} [Fintype n] [DecidableEq n]
    [Fintype (tameChars D.finite_isChosen.toFinset)]
    {q₁ q₃ : tameChars D.finite_isChosen.toFinset → D.CriticalPair}
    (hq₁ : ∀ χ : tameChars D.finite_isChosen.toFinset, (q₁ χ).HasEmptyRow n)
    (hq₃ : ∀ χ : tameChars D.finite_isChosen.toFinset, (q₃ χ).HasEmptyRow (Fin 4)) : ℂ :=
  (∏ χ : tameChars D.finite_isChosen.toFinset,
          (q₃ χ).integralAlgebraicPart (hq₃ χ).hasLiftRank .one *
            (q₁ χ).integralAlgebraicPart (hq₁ χ).hasLiftRank .one) ^ ((card (tameChars D.finite_isChosen.toFinset) : ℂ)⁻¹)

/-- Let `χ` run over the finite group `tameChars` of characters of `U(1)(𝔸)` of weight zero whose
tame part is trivial off the chosen places. Let the critical pairs `q₁ χ` and `q₃ χ` have empty row
(`HasEmptyRow`) on `n` and on `Fin 4`. Let `L = integralAlgebraicPartGeometricMean hq₁ hq₃`,
the principal `N`-th root of the product of their untwisted values `integralAlgebraicPart`.
Then `L ≠ 0`, its `N`-th power is that product, and each conjugate has norm at most
`exp (x ^ 34) ^ 2`. -/
lemma integralAlgebraicPartGeometricMean_spec {n : Type} [Fintype n] [DecidableEq n]
    [Fintype (tameChars D.finite_isChosen.toFinset)]
    {q₁ q₃ : tameChars D.finite_isChosen.toFinset → D.CriticalPair}
    (hq₁ : ∀ χ : tameChars D.finite_isChosen.toFinset, (q₁ χ).HasEmptyRow n)
    (hq₃ : ∀ χ : tameChars D.finite_isChosen.toFinset, (q₃ χ).HasEmptyRow (Fin 4)) :
    let L := integralAlgebraicPartGeometricMean hq₁ hq₃
    L ≠ 0 ∧
      L ^ card (tameChars D.finite_isChosen.toFinset) =
        ∏ χ : tameChars D.finite_isChosen.toFinset,
          (q₃ χ).integralAlgebraicPart (hq₃ χ).hasLiftRank .one *
            (q₁ χ).integralAlgebraicPart (hq₁ χ).hasLiftRank .one ∧
      ∀ σ : ℂ ≃+* ℂ, ‖σ L‖ ≤ exp (D.x ^ 34) ^ 2 := by
  let L := integralAlgebraicPartGeometricMean hq₁ hq₃
  have hL_pow : L ^ card (tameChars D.finite_isChosen.toFinset) =
      ∏ χ, (q₃ χ).integralAlgebraicPart (hq₃ χ).hasLiftRank .one *
        (q₁ χ).integralAlgebraicPart (hq₁ χ).hasLiftRank .one :=
    Complex.cpow_nat_inv_pow _ card_ne_zero
  have h_pow_ne : L ^ card (tameChars D.finite_isChosen.toFinset) ≠ 0 := by
    simp [hL_pow, prod_eq_zero_iff]
  refine ⟨ne_zero_pow card_ne_zero h_pow_ne, hL_pow, fun σ ↦ ?_⟩
  -- By the pigeonhole principle `‖σ L‖` is bounded by a product of values at two characters.
  obtain ⟨φ, χ, -, h_le : ‖σ L‖ ≤
      ‖σ ((q₃ φ).integralAlgebraicPart (hq₃ φ).hasLiftRank .one *
        (q₁ χ).integralAlgebraicPart (hq₁ χ).hasLiftRank .one)‖⟩ :=
    exists_mul_eq_norm_map_le_norm_map_mul (σ : ℂ →+* ℂ) hL_pow 1
  grw [h_le, map_mul, norm_mul, norm_map_integralAlgebraicPart_le (hq₃ φ),
    norm_map_integralAlgebraicPart_le (hq₁ χ), sq]

/-- The rank of the last block is even and lies in the range for empty-row pairs. -/
lemma testFormLastBlock_rank {j : D.LiftIndex} {p : D.CriticalPair} (hp : p.IsMainPair j) :
    4 ≤ card (Fin (2 * p.z - 20)) ∧ card (Fin (2 * p.z - 20)) ≤ D.t ∧
      2 ∣ card (Fin (2 * p.z - 20)) := by
  have hm := D.ten_thousand_le_m
  obtain ⟨hz_gt, hz_le⟩ := hp.z_mem
  simp only [Fintype.card_fin, Data.t]
  exact ⟨by omega, by omega, ⟨p.z - 10, by omega⟩⟩

/-- Rank four lies in the range for the empty-row construction. -/
lemma testFormFour_le (D : Data P) : card (Fin 4) ≤ D.t :=
  (Fintype.card_fin 4).trans_le D.nat_le_of_hasLogBound

/-- The last block of the test form uses the empty-row pairs of rank `2 * p.z - 20`. -/
noncomputable def testFormLastBlock {j : D.LiftIndex} {p : D.CriticalPair} (hp : p.IsMainPair j) :=
  D.emptyRowPair (Fin (2 * p.z - 20)) (testFormLastBlock_rank hp).1 (testFormLastBlock_rank hp).2.1

/-- Character and empty row of the last-block pair. -/
lemma testFormLastBlock_spec {j : D.LiftIndex} {p : D.CriticalPair} (hp : p.IsMainPair j)
    (χ : tameChars D.finite_isChosen.toFinset) :
    (rankTwist (testFormLastBlock hp χ).character (Fin (2 * p.z - 20)) = χ.val.1 ∧
      (testFormLastBlock hp χ).tamePart = χ.val.2) ∧ (testFormLastBlock hp χ).HasEmptyRow (Fin (2 * p.z - 20)) :=
  D.emptyRowPair_spec _ _ _ (testFormLastBlock_rank hp).2.2 χ

/-- The third block of the test form uses the empty-row pairs of rank four. -/
noncomputable def testFormThirdBlock (D : Data P) :=
  D.emptyRowPair (Fin 4) (by simp) (testFormFour_le D)

/-- Character and empty row of the third-block pair. -/
lemma testFormThirdBlock_spec (D : Data P) (χ : tameChars D.finite_isChosen.toFinset) :
    (rankTwist (testFormThirdBlock D χ).character (Fin 4) = χ.val.1 ∧
      (testFormThirdBlock D χ).tamePart = χ.val.2) ∧ (testFormThirdBlock D χ).HasEmptyRow (Fin 4) :=
  D.emptyRowPair_spec _ _ _ (by simp) χ

/-- The test-form multiplier is the sharpness scale at `y`, times the untwisted value of the
twist block and the mean of the values of the last two blocks. -/
noncomputable def testFormMultiplier (p : D.CriticalPair)
    (y : Fin 12 × Unit → 𝔸f D.E) (twistBlockValue lastBlockMean : ℂ) : ℂ :=
  sharpnessVacuumScale P D.towerExp D.M D.lossFactorCount (fun τ ↦ p.negWeight τ - p.z) y * twistBlockValue * lastBlockMean

/-- At the supplied point `y`, the test-form coefficient is the product of the sharpness
vacuum scale, the untwisted empty-row block value, and the character mean of the last two blocks. -/
noncomputable def mainPairTestCoefficient {j : D.LiftIndex} {mainPair q₂ : D.CriticalPair}
    (hMainPair : mainPair.IsMainPair j) (hq₂ : q₂.HasEmptyRow (Fin 4))
    (y : Fin 12 × Unit → 𝔸f D.E) : ℂ :=
  letI : Fintype (tameChars D.finite_isChosen.toFinset) := ofFinite _
  testFormMultiplier mainPair y (q₂.integralAlgebraicPart hq₂.hasLiftRank .one)
    (integralAlgebraicPartGeometricMean (fun χ ↦ (testFormLastBlock_spec hMainPair χ).2)
      (fun χ ↦ (testFormThirdBlock_spec D χ).2))

/-- If `y` is a nonzero point of the integral vacuum, the test coefficient is nonzero,
has the stated bound at infinity, and bounds a test-form pairing at each prime and twist
of coprime modulus. The coefficient is the product of the vacuum scale at `y`, the untwisted
value of the second block, and the geometric mean of the values of the third and fourth
blocks over the tame characters. The test form uses the weighted derivative in the first block
and the empty-row pair lifts in the other three blocks. Local sharpness and the character sum
give the bound on its pairing. -/
theorem mainPairTestCoefficient_spec {j : D.LiftIndex} {mainPair q₂ : D.CriticalPair}
    (hMainPair : mainPair.IsMainPair j) (hq₂ : q₂.HasEmptyRow (Fin 4))
    (y : Fin 12 × Unit → 𝔸f D.E) (hy : Parameters.intVacuum (ThetaFunction.V₁₂ P D.towerExp) (Weil.finVec y) ≠ 0) :
    let c₀ := mainPairTestCoefficient hMainPair hq₂ y
    c₀ ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ c₀‖ ≤ exp (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (ϑ : D.Twist), p.Coprime ϑ.normQ →
        ∃ Ξ : (lValueData hMainPair.hasLiftRank ϑ).descentPair.FormV,
          (lValueData hMainPair.hasLiftRank ϑ).descentPair.IsTestForm p Ξ ∧
          ‖ιₚ (c₀ * q₂.ratio ϑ)‖ * (p : ℝ) ^ (-D.localPrimeSumTotal p) ≤
            ‖ιₚ (inner ℂ Ξ (CriticalPair.normalizedPairLift hMainPair.hasLiftRank ϑ))‖ := by
  -- Split the `2 z` indices of `mainPair` into blocks of sizes 12 (the derivative), 4 (the twist), 4 and
  -- `2 z - 20` (the two factors of a character `ψ` of the classes of `U(1)`). A test form built on
  -- these blocks pairs with `normalizedPairLift` to a sum of derivatives on the first block, weighted by
  -- `ψ`, times values of pairs with empty row on the other three. `c₀` is the product of the
  -- factor `t` of `sharpnessVacuumScale`, the untwisted value `L_twist`
  -- of the second block and the geometric mean `L` of the values of the last two blocks.
  let : Fintype (tameChars D.finite_isChosen.toFinset) := ofFinite _
  have h_free : ∀ g : Gf D.E Unit, classAut stdRatPoints D.chosenLevel g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl (card_unit.trans_le D.nat_le_of_hasLogBound)
  let q₁ := testFormLastBlock hMainPair
  let q₃ := testFormThirdBlock D
  have hχ₁ χ : rankTwist (q₁ χ).character (Fin (2 * mainPair.z - 20)) = χ.val.1 ∧ (q₁ χ).tamePart = χ.val.2 :=
    (testFormLastBlock_spec hMainPair χ).1
  have hq₁ (χ) : (q₁ χ).HasEmptyRow (Fin (2 * mainPair.z - 20)) := (testFormLastBlock_spec hMainPair χ).2
  have hχ₃ χ : rankTwist (q₃ χ).character (Fin 4) = χ.val.1 ∧ (q₃ χ).tamePart = χ.val.2 :=
    (testFormThirdBlock_spec D χ).1
  have hq₃ (χ) : (q₃ χ).HasEmptyRow (Fin 4) := (testFormThirdBlock_spec D χ).2
  let degree := fun τ ↦ mainPair.negWeight τ - mainPair.z
  let t := sharpnessVacuumScale P D.towerExp D.M D.lossFactorCount degree y
  obtain ⟨ht_ne : t ≠ 0, ht, h_depth⟩ := D.sharpnessVacuumScale_spec degree
    (fun τ ↦ Set.mem_Icc.1 (hMainPair.negWeight_sub_z_mem_Icc τ)) y hy
  let L := integralAlgebraicPartGeometricMean hq₁ hq₃
  obtain ⟨hL_ne : L ≠ 0, hL_pow, hL_le⟩ := integralAlgebraicPartGeometricMean_spec hq₁ hq₃
  let L_twist : ℂ := q₂.integralAlgebraicPart hq₂.2 .one
  have hc₀ : mainPairTestCoefficient hMainPair hq₂ y = t * L_twist * L := rfl
  dsimp only
  rw [hc₀]
  refine ⟨by simp [L_twist, ht_ne, hL_ne], fun σ ↦ ?_, ?_⟩
  · calc ‖σ (t * L_twist * L)‖ = ‖σ t‖ * ‖σ L_twist‖ * ‖σ L‖ := by
          simp only [map_mul, norm_mul]
      _ ≤ exp (D.f * D.m / D.k * D.b) * exp (D.x ^ 34) * exp (D.x ^ 34) ^ 2 := by
          gcongr
          exacts [ht σ, norm_map_integralAlgebraicPart_le hq₂ σ, hL_le σ]
      _ = exp (D.f * D.m / D.k * D.b + 3 * D.x ^ 34) := by
          simp only [sq, ← exp_add]
          ring_nf
  intro p _ _ ϑ hp
  let N : ℕ := Nat.card (StdClasses (n := Unit) D.chosenLevel)
  -- On the first block `h_depth` gives a point `x₀` and a monomial `α`; `s` is their kernel.
  let χ₀ : AutChar D.E :=
    (lValueData hMainPair.hasLiftRank ϑ).descentPair.charV / (lValueData hq₂.2 ϑ).descentPair.charV
  obtain ⟨α, x₀, hα, h_coeff⟩ :=
    h_depth (D.twistModulus ϑ 1 false) (D.ideal_untwistedModulus_eq_span.trans (by simp)) p
  let s (g : Gf D.E Unit) : ℂ :=
    modKernel (stdSpace ..) (stdSpace ..) 1 χ₀ _ (Pi.single x₀ 1) (.monomial α 1) (1, g) 1
  -- Averaging: a character `ψ` whose twisted mean of `s` is as large as `s 1`, and a
  -- factorisation `ψ = ψ₃ ψ₁` whose product of values is as large as `L`.
  have h_chosen (i : (D.levelPlaces ϑ).ChosenIndex) :
      (D.levelPlaces ϑ).chosenPlace i ∈ D.finite_isChosen.toFinset :=
    D.finite_isChosen.mem_toFinset.2 (D.isChosen_levelPlaces_chosenPlace ϑ i)
  obtain ⟨z, ψ, h_avg⟩ := exists_norm_le_norm_twisted_classSum (D.levelPlaces ϑ).chosenPlace _
    h_chosen ιₚ s le_rfl le_rfl h_free
  obtain ⟨ψ₃, ψ₁, hψ, hL_l⟩ := exists_mul_eq_norm_map_le_norm_map_mul ιₚ hL_pow ψ
  -- The characters of the four blocks multiply to that of the lift data of `mainPair`, as `ψ = ψ₃ ψ₁`.
  let Ξ := monomialKernelTestForm (hq₁ ψ₁) hq₂ (hq₃ ψ₃) hMainPair ϑ x₀ α
  obtain ⟨h_pair, h_test⟩ := monomialKernelTestForm_spec (hq₁ ψ₁) hq₂ (hq₃ ψ₃)
    (χ := χ₀ / ψ.1.1) hMainPair ϑ hp x₀ hα
    (by simp [χ₀, DescentPair.charV, ← hψ, hχ₁, hχ₃, toAutChar_one_and_toTwist_one_and_Q_one,
      div_div, mul_assoc])
  refine ⟨Ξ, h_test, ?_⟩
  have hN : stdClassSum (lValueData hMainPair.hasLiftRank ϑ).chosenLevel 1 = (N : ℂ) := by
    change stdClassSum D.chosenLevel 1 = _
    simp [classSum, h_free, N, ↓ finsum_eq_sum_of_fintype]
    rfl
  -- The scaled Taylor coefficient bounded below in `h_coeff` is `s 1` times the scalar `c`.
  let c : ℂ := P.vacuumScale D.towerExp ^ 12 / t * (∏ τ, (mainPair.negWeight τ - mainPair.z).factorial :) *
    ((starRingEnd ℂ D.piMBar.1.1 * P.jetScale D.towerExp) ^ α.degree / α.prod fun _ k ↦
      (k.factorial : ℂ))
  have h_lower : (p : ℝ) ^ (-D.localPrimeSumTotal p) ≤ ‖ιₚ c‖ * ‖ιₚ (s 1)‖ := by
    simpa [c, s, MvPowerSeries.coeff_apply, Space.jetSeries_apply, modKernel, pairTheta, pairWeil,
      modDatum, mul_assoc, Prod.mk_one_one] using! h_coeff
  set W : ℂ := (q₃ ψ₃).integralAlgebraicPart (hq₃ ψ₃).2 .one * (q₁ ψ₁).integralAlgebraicPart
    (hq₁ ψ₁).2 .one
  set A : ℂ :=
    stdClassSum (lValueData hMainPair.hasLiftRank ϑ).chosenLevel
        (fun g ↦ ψ.1.1.1 (detFin 1 (g * z)) * s (g * z)) /
      stdClassSum (lValueData hMainPair.hasLiftRank ϑ).chosenLevel 1
  -- By adjointness the pairing with `normalizedPairLift` is the class sum of the pairings of `h_pair`,
  -- whose kernels are `ψ` times `s`. The factor `t` cancels the `/ t` of `c`, and dividing by
  -- `q₂.ratio` turns the twisted value `q₂.integralAlgebraicPart hq₂.2 ϑ` into the untwisted value
  -- `L_twist`.
  have h_inner : t * L_twist * W * (c * A) =
      N ^ 2 * inner ℂ Ξ (CriticalPair.normalizedPairLift hMainPair.hasLiftRank ϑ) / q₂.ratio ϑ := by
    let V : ℂ := P.vacuumScale D.towerExp
    let J : ℂ := (starRingEnd ℂ D.piMBar.1.1 * P.jetScale D.towerExp) ^ mainPair.rowLengthSum
    let T : ℂ := (∏ τ, (mainPair.negWeight τ - mainPair.z).factorial :) / α.prod fun _ k ↦ (k.factorial : ℂ)
    let I : ℂ := inner ℂ Ξ (lValueData hMainPair.hasLiftRank ϑ).pairLift
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    -- Each pairing with the kernel is a constant times `ψ (det g) * s g`; sum over the classes.
    have h_term (g : Gf D.E Unit) :
        inner ℂ Ξ ((lValueData hMainPair.hasLiftRank ϑ).kernelForm g) * (N ^ 3 * V ^ (2 * mainPair.z - 20 + 8)) =
          T * W * q₂.integralAlgebraicPart hq₂.2 ϑ * (ψ.1.1.1 (detFin 1 g) * s g) := by
      rw [← hN, h_pair, modKernel_div_apply, mul_assoc (_ / _),
        mul_comm (integralAlgebraicPart (hq₁ ψ₁).2 _)]
      rfl
    have h_sum : I * (N ^ 3 * V ^ (2 * mainPair.z - 20 + 8)) =
        T * W * q₂.integralAlgebraicPart hq₂.2 ϑ * (A * N) := by
      have h_adjoint : I = stdClassSum (lValueData hMainPair.hasLiftRank ϑ).chosenLevel fun g ↦
          inner ℂ Ξ ((lValueData hMainPair.hasLiftRank ϑ).kernelForm (g * z)) := by
        unfold I
        rw [pairLift_eq_stdClassSum_translate _ z]
        exact map_classSum (innerSL ℂ Ξ) _
      rw [← hN, div_mul_cancel₀ _ (hN.trans_ne hN_ne), hN, h_adjoint, classSum_mul, mul_classSum]
      simp only [h_term]
    -- The scalars of `c` and of `normalizedPairLift` agree up to `T / t` and a power of `V`.
    have h_c : c = V ^ 12 / t * T * J := by
      have h_degree : α.degree = mainPair.rowLengthSum := by
        simp [α.degree_eq_sum, sum_prod_type, hα, degree]
      simp only [c, V, T, J, h_degree]
      ring
    have h_lift : inner ℂ Ξ (CriticalPair.normalizedPairLift hMainPair.hasLiftRank ϑ) =
        V ^ 12 * V ^ (2 * mainPair.z - 20 + 8) * J * I := by
      have h_card : card (RankOneIndex mainPair.z) = 12 + (2 * mainPair.z - 20 + 8) := by
        simp only [card_sum, Fintype.card_fin]
        ring
      rw [CriticalPair.normalizedPairLift, inner_smul_right, h_card, pow_add]
      rfl
    have h_twist_ne : q₂.integralAlgebraicPart hq₂.2 ϑ ≠ 0 := by simp
    rw [ratio_eq_integralAlgebraicPart_div hq₂.2, h_lift, h_c, div_div_eq_mul_div,
      eq_div_iff h_twist_ne]
    apply mul_left_cancel₀ hN_ne
    linear_combination -(L_twist * V ^ 12 * J) * h_sum +
      N * L_twist * W * V ^ 12 * T * J * A * q₂.integralAlgebraicPart hq₂.2 ϑ *
        mul_inv_cancel₀ ht_ne
  rw [norm_map_mul_le_iff_le_div ιₚ (q₂.ratio_ne_zero ϑ 1)]
  calc ‖ιₚ (t * L_twist * L)‖ * (p : ℝ) ^ (-D.localPrimeSumTotal p)
      ≤ ‖ιₚ (t * L_twist)‖ * ‖ιₚ W‖ * (‖ιₚ c‖ * ‖ιₚ A‖) := by
        grw [map_mul, norm_mul, h_lower, hL_l, h_avg]
    _ = ‖ιₚ (N ^ 2 * inner ℂ Ξ (CriticalPair.normalizedPairLift hMainPair.hasLiftRank ϑ) / q₂.ratio ϑ)‖ := by
        simp only [← h_inner, map_mul, norm_mul]
    _ ≤ ‖ιₚ (inner ℂ Ξ (CriticalPair.normalizedPairLift hMainPair.hasLiftRank ϑ) / q₂.ratio ϑ)‖ := by
        -- the class number `N` is an integer
        rw [mul_div_assoc, ← Nat.cast_pow, map_mul, norm_mul, map_natCast]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one ..)


end New.Data

end
