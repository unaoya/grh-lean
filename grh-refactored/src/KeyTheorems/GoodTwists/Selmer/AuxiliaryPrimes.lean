module

public import NumberTheory.CyclotomicTower.ClassField.Global.CMSplittingCharacters
public import NumberTheory.ClassField.Global.Chebotarev
public import NumberTheory.ClassField.Global.ExistenceTheorem
public import NumberTheory.NumberFields.General.NumberTheory.FrobeniusOrbits
public import KeyTheorems.GoodTwists.Auxiliary.PrimeSets

/-!
# Auxiliary primes, anticyclotomic characters, slopes and ties

The setting is a CM field `E` and anticyclotomic characters of `Gal(Ω/E)` with values in `ℤ/q`. The
file defines data at auxiliary primes and sets of auxiliary primes. Chebotarev's theorem yields
auxiliary primes carrying such data.

## Main definitions and results

* `GoodTwists.IsAuxPrimeDataAt`: a prime `P ≠ P̄` of norm `≡ 1 mod q` outside `T`, with a Frobenius
  element, a generator of tame inertia and a character to `ℤ/q` that comes from an idele class
  character of level `P` (`CyclotomicTower.IsFromU1`).
* `GoodTwists.IsAuxiliary`: finite sets of primes of prime norm, disjoint from their conjugates, with
  neither the primes nor their conjugates in `S`.
* `GoodTwists.Selmer.anticyclotomicLift`: a Galois character that sends the tame
  generator above a prime `P` to the generator `1 ∈ ℤ/q` and comes from an idele class character of
  level `P`.
* `GoodTwists.Selmer.exists_isAuxPrimeDataAt`: an auxiliary prime `P` of `E` of prime norm with data
  `GoodTwists.Selmer.AuxPrimeData`. These include a Frobenius element close to a given element of the
  normal closure of the inertia groups at the places of a finite set `R` outside `S ∪ S̄` and not
  above `p`, and a character of `Gal(Ω/E)` to `ℤ/p^N` that is trivial at this Frobenius element. The
  data satisfy `GoodTwists.IsAuxPrimeDataAt` for every `T` contained in `S ∪ {v ∣ p}`.
* `GoodTwists.Selmer.IsTiedPrimes`: a set `J` of auxiliary primes with their data (place, tame generator
  `γ = tameGenerator`, Frobenius `φ = frob`, character, slopes) and a first prime `P₀`.
* `GoodTwists.Selmer.tieRelations`: the relations `z γ = s • z φ` imposed on cocycles at the primes of `J`
  and their conjugates.

Notions from other files:
* `NumberFields.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `NumberFields.IsPlaceOver.tameGenerator`: a chosen generator of tame inertia at a place above `w`, as an
  element of the inertia group.
* `CyclotomicTower.idOrConjInv`: `g` if `b` is true, and `g^{-c} = (conjGal g)⁻¹` if `b` is false.

## Relation to the literature

Source: new. AdmissibleData at auxiliary primes, anticyclotomic characters, slopes and ties, defined for this
proof.

See `GoodTwists.Twisting.TwistingTheorem` and `KeyTheorems.GoodTwists.Selmer.Descent` for related work.
-/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups

namespace GoodTwists.Selmer
end GoodTwists.Selmer

@[expose] public section


open Rows

open GoodTwists

noncomputable section

/-!
## Auxiliary prime data and auxiliary sets of primes
-/

namespace GoodTwists

/-- The data at an auxiliary prime of a CM field `E` inside `Ω`, the algebraic closure of `ℚ`: a
place `place` of `Ω`, two elements `tameGenerator` and `frob` of `Gal(Ω/E)`, and a homomorphism
`character` from `Gal(Ω/E)` to `ℤ/q`. -/
structure Selmer.AuxPrimeData (E : Type*) [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] (q : ℕ) where
  /-- A place of `Ω`, meant to lie over the auxiliary prime. -/
  place : ClosurePlace
  /-- The element meant to be the tame generator of inertia at `place`. -/
  tameGenerator : Gal(Ω/E)
  /-- The element meant to be a Frobenius at `place`. -/
  frob : Gal(Ω/E)
  /-- The character to `ℤ / q` attached to the prime. -/
  character : Gal(Ω/E) →* Multiplicative (ZMod q)

/-- For auxiliary prime data `l`: `P ≠ P̄` has norm `≡ 1 mod q` and lies outside `T`, `l.frob` is a
Frobenius and `l.tameGenerator` the chosen tame generator at the place `l.place` over `P`, and the
character `l.character` to `ℤ/q` comes from an idele class character of level `P` (`CyclotomicTower.IsFromU1`
for `T` and `{P}`) and takes the value `1 ∈ ℤ/q` at `l.tameGenerator`. -/
structure IsAuxPrimeDataAt {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] (T : Set (FinPlace E))
    (P : FinPlace E) {q : ℕ} (l : Selmer.AuxPrimeData E q) :
      Prop extends IsFromU1 T {P} l.character where
  /-- The norm of `P` is congruent to `1` modulo `q`. -/
  norm_modEq : P.q ≡ 1 [MOD q]
  /-- The valuation subring `l.place` of `Ω` lies over `P`. -/
  isPlaceOver : IsPlaceOver l.place P
  /-- `l.frob` is an arithmetic Frobenius at `l.place`: it stabilises `l.place` and acts on residues
  as the power `P.q`. -/
  isFrob : IsFrob l.place P.q l.frob
  /-- The prime `P` does not lie in `T`. -/
  notMem : P ∉ T
  /-- The prime `P` is not its own conjugate. -/
  star_ne : star P ≠ P
  /-- `l.tameGenerator` lies in the inertia group of `l.place`, `l.character` sends it to
  `1 ∈ ℤ/q`, and it is the chosen generator of tame inertia at `l.place`. -/
  tame_gen :
      l.tameGenerator ∈ inertiaGroup Gal(Ω/E) l.place ∧
      l.character l.tameGenerator = Multiplicative.ofAdd 1 ∧
      isPlaceOver.tameGenerator = l.tameGenerator

end GoodTwists

/-!
## An anticyclotomic character ramified at a new prime with prescribed Frobenius

`P` comes from Chebotarev's theorem so that, for a suitable finite set `T` of places, all `T`-units
are `p^N`-th powers modulo `P`. The discrete logarithm at `P` then descends to idele classes.
-/

section AnticyclotomicChar

open NeZero Nat Subgroup QuotientGroup MonoidHom Valued Multiplicative
open scoped Pointwise

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer in
/-- Remove the uniformizer power prescribed by the valuation of a nonzero local-field element. -/
noncomputable def GoodTwists.Selmer.localUnitPart {E : Type*} [Field E] [NumberField E] {P : FinPlace E} :
    (LocField P)ˣ →* (LocInt P).unitGroup :=
  have h_unit_mem (t : (LocField P)ˣ) :
      t * uniformizer P ^ (v t.val).log ∈ (LocInt P).unitGroup := by
    refine (v.mem_unitGroup_iff ..).mpr ?_
    have h_cancel : v t.val * WithZero.exp (-(v t.val).log) = 1 := by
      rw [WithZero.exp_neg, WithZero.exp_log (by simp), mul_inv_cancel₀ (by simp)]
    simpa [v_uniformizer, ← WithZero.exp_zsmul] using h_cancel
  .mk' (fun t ↦ ⟨t * uniformizer P ^ (v t.val).log, h_unit_mem t⟩) <| by
    intro t t'
    have h_log : (v (t * t').val).log = (v t.val).log + (v t'.val).log := by simp
    ext1
    simp only [Subgroup.coe_mul, h_log, zpow_add]
    exact mul_mul_mul_comm ..

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer in
/-- Reduce the unit part in the residue field. -/
noncomputable def GoodTwists.Selmer.localResidueOfUnitPart {E : Type*} [Field E] [NumberField E] {P : FinPlace E} :
    (LocField P)ˣ →* (IsLocalRing.ResidueField (LocInt P))ˣ :=
  (LocInt P).unitGroupToResidueFieldUnits.comp localUnitPart

private lemma orderOf_residue_generator {E : Type*} [Field E] [NumberField E] {P : FinPlace E}
    {q k : ℕ} (hk : P.q = 1 + q * k) {u : (LocField P)ˣ} (hu : u ∈ (LocInt P).unitGroup)
    (h_gen : ∀ z : (IsLocalRing.ResidueField (LocInt P))ˣ,
      z ∈ zpowers ((LocInt P).unitGroupToResidueFieldUnits ⟨u, hu⟩)) :
    orderOf ((LocInt P).unitGroupToResidueFieldUnits ⟨u, hu⟩) = q * k := by
  rw [orderOf_eq_card_of_forall_mem_zpowers h_gen, card_units, ← tsub_eq_of_eq_add_rev hk,
    ← card_ResField P]
  rfl

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer in
/-- Reduce the unit part of `t` in the residue field, then take the discrete logarithm
with base the residue of `u`, modulo `q`. The residue of `u` generates the unit group
of order `q * k`. -/
noncomputable def GoodTwists.Selmer.localDiscreteLog {E : Type*} [Field E] [NumberField E] {P : FinPlace E}
    {q k : ℕ} (hk : P.q = 1 + q * k) {u : (LocField P)ˣ}
    (hu : u ∈ (LocInt P).unitGroup)
    (h_gen : ∀ z : (IsLocalRing.ResidueField (LocInt P))ˣ,
      z ∈ zpowers ((LocInt P).unitGroupToResidueFieldUnits ⟨u, hu⟩)) :
    (LocField P)ˣ →* Multiplicative (ZMod q) :=
  let g : (IsLocalRing.ResidueField (LocInt P))ˣ := (LocInt P).unitGroupToResidueFieldUnits ⟨u, hu⟩
  let residueUnit := localResidueOfUnitPart (P := P)
  have h_order : orderOf g = q * k := by
    exact orderOf_residue_generator hk hu h_gen
  have h_order_dvd : orderOf (ofAdd (1 : ZMod q)) ∣ orderOf g := by simp [h_order]
  (monoidHomOfForallMemZpowers h_gen h_order_dvd).comp residueUnit

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer in
/-- In additive notation the discrete logarithm sends `u` to `1` and sends `t` to `0`
if `t ≡ 1` or `t ^ k ≡ 1` modulo `P`. -/
lemma GoodTwists.Selmer.localDiscreteLog_spec {E : Type*} [Field E] [NumberField E] {P : FinPlace E}
    {q k : ℕ} (hp : P.q.Prime) (hk : P.q = 1 + q * k) {u : (LocField P)ˣ}
    (hu : u ∈ (LocInt P).unitGroup)
    (h_gen : ∀ z : (IsLocalRing.ResidueField (LocInt P))ˣ,
      z ∈ zpowers ((LocInt P).unitGroupToResidueFieldUnits ⟨u, hu⟩)) :
    let lg := GoodTwists.Selmer.localDiscreteLog hk hu h_gen
    lg u = ofAdd 1 ∧
      (∀ t : (LocField P)ˣ, v (t.val - 1) < 1 → lg t = 1) ∧
      ∀ t : (LocField P)ˣ, v ((t ^ k).val - 1) < 1 → lg t = 1 := by
  set g : (IsLocalRing.ResidueField (LocInt P))ˣ := (LocInt P).unitGroupToResidueFieldUnits ⟨u, hu⟩
  have hu_unit : v u.val = 1 := (v.mem_unitGroup_iff _ u).mp hu
  have h_residue_one (t : (LocField P)ˣ) (ht : v (t.val - 1) < 1) : localResidueOfUnitPart t = 1 := by
    have ht_unit : v t.val = 1 := by simpa using v.map_one_add_of_lt ht
    exact Units.ext (residue_eq_iff_valuation_sub_lt_one.mpr (by
      simpa [localResidueOfUnitPart, localUnitPart, ht_unit]))
  have h_order : orderOf g = q * k := by
    exact orderOf_residue_generator hk hu h_gen
  let lg := localDiscreteLog hk hu h_gen
  have hlg_u : lg u = ofAdd 1 := by
    simp [lg, localDiscreteLog, localResidueOfUnitPart, localUnitPart, hu_unit]
  change lg u = ofAdd 1 ∧
      (∀ t : (LocField P)ˣ, v (t.val - 1) < 1 → lg t = 1) ∧
      ∀ t : (LocField P)ˣ, v ((t ^ k).val - 1) < 1 → lg t = 1
  refine ⟨hlg_u, fun t ht ↦ by simp [lg, localDiscreteLog, h_residue_one t ht], fun t ht ↦ ?_⟩
  -- The residue of `t` is `g ^ e` and its `k`-th power is `1`, so `q * k` divides `e * k`.
  obtain ⟨e, he⟩ : ∃ e : ℤ, g ^ e = localResidueOfUnitPart t := h_gen (localResidueOfUnitPart t)
  have h_residue_pow : localResidueOfUnitPart t ^ k = 1 := by simpa using h_residue_one _ ht
  have h_dvd : (q * k : ℤ) ∣ e * k := by
    simpa [← he, ← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, h_order]
      using h_residue_pow
  have hk_ne : k ≠ 0 := fun h ↦ hp.one_lt.ne' (by simpa [h] using hk)
  have hq_dvd : (q : ℤ) ∣ e := Int.dvd_of_mul_dvd_mul_right (Int.natCast_ne_zero.2 hk_ne) h_dvd
  simpa [lg, localDiscreteLog, ← he, ← orderOf_dvd_iff_zpow_eq_one, g] using hq_dvd

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer in
/-- Let `σ` be a Frobenius at a place above `P`, with `P.q = 1 + n * k`. If `σ` fixes an `n`-th root
of a `T`-unit `u`, where `P ∉ T`, then `u ^ k ≡ 1` modulo `P`. -/
lemma GoodTwists.Selmer.valuation_pow_sub_one_lt_one_of_isFrob {E : Type*} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E]
    {A : ClosurePlace} {P : FinPlace E} (hA : IsPlaceOver A P) {σ : Gal(Ω/E)} (hσ : IsFrob A P.q σ)
    {n k : ℕ} [NeZero n] (hk : P.q = 1 + n * k) {T : Set (FinPlace E)} (hPT : P ∉ T) {u : Eˣ}
    (hu : u ∈ T.unit E) {y : Ω} (hy : y ^ n = algebraMap E Ω u) (hy_fix : σ • y = y) :
    v ((ideleAt P (principalIdele u) ^ k).val - 1) < 1 := by
  have hy_unit : A y = 1 := by
    simpa [ne, ← hy, valuationVia] using hA.valuationVia_eq_one_iff.mpr (hu P hPT)
  -- `y = σ y ≡ y ^ P.q = y * u ^ k`, and `y` is a unit at `A`
  have h_cong : A (algebraMap E Ω (u ^ k - 1)) < 1 := by
    have h_res : A (y - y * algebraMap E Ω (u : E) ^ k) < 1 := by
      simpa [hy_fix, hk, hy, pow_add, pow_mul] using hσ.2 y hy_unit.le
    simpa [hy_unit, ← mul_one_sub, Valuation.map_sub_swap] using h_res
  change v ((algebraMap E (LocField P) u) ^ k - 1) < 1
  simpa using (v_algebraMap_eq_valuation _).trans_lt (hA.isEquiv.lt_one_iff_lt_one.mp h_cong)

namespace GoodTwists.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer

/-- Restrict the quotient map by the principal ideles to the ideles that are units off `T`. -/
def idelesUnitOffToPrincipalQuotient {E : Type*} [Field E] [NumberField E]
    (T : Set (FinPlace E)) : idelesUnitOff T →* (𝔸f E)ˣ ⧸ principalIdele.range :=
  (QuotientGroup.mk' principalIdele.range).domRestrict (idelesUnitOff T)

/-- The restricted quotient map is surjective when the two groups of ideles generate. -/
lemma idelesUnitOffToPrincipalQuotient_surjective {E : Type*} [Field E] [NumberField E]
    {T : Set (FinPlace E)} (h_gen : principalIdele.range ⊔ idelesUnitOff T = ⊤) :
    Function.Surjective (idelesUnitOffToPrincipalQuotient T) :=
  range_eq_top.mp (comap_injective (mk'_surjective _) (by
    simpa [idelesUnitOffToPrincipalQuotient] using h_gen))

/-- A local character trivial on the `T`-units vanishes on the kernel of the restricted quotient. -/
lemma idelesUnitOffToPrincipalQuotient_ker_le {E : Type*} [Field E] [NumberField E]
    {T : Set (FinPlace E)} {P : FinPlace E} {C : Type*} [CommGroup C] {lg : (LocField P)ˣ →* C}
    (hlg_unit : ∀ x ∈ T.unit E, lg (ideleAt P (principalIdele x)) = 1) :
    (idelesUnitOffToPrincipalQuotient T).ker ≤ ((lg.comp (ideleAt P)).domRestrict (idelesUnitOff T)).ker := by
  rintro ⟨a, ha⟩ h1
  obtain ⟨x, rfl⟩ : a ∈ principalIdele.range := (eq_one_iff a).mp h1
  exact hlg_unit x (principalIdele_mem_idelesUnitOff.mp ha)

/-- When the principal ideles and the `T`-ideles generate, the character of the `T`-ideles
`a ↦ lg (ideleAt P a)` descends to the quotient by principal ideles if `lg` kills the
`T`-units. Pull it back to the finite ideles. -/
noncomputable def ideleClassCharOfLocal {E : Type*} [Field E] [NumberField E]
    {T : Set (FinPlace E)} (h_gen : principalIdele.range ⊔ idelesUnitOff T = ⊤) {P : FinPlace E}
    {C : Type*} [CommGroup C] {lg : (LocField P)ˣ →* C}
    (hlg_unit : ∀ x ∈ T.unit E, lg (ideleAt P (principalIdele x)) = 1) :
    (𝔸f E)ˣ →* C :=
  let π := idelesUnitOffToPrincipalQuotient T
  let lgT := (lg.comp (ideleAt P)).domRestrict (idelesUnitOff T)
  let η := π.liftOfSurjective (idelesUnitOffToPrincipalQuotient_surjective h_gen)
    ⟨lgT, idelesUnitOffToPrincipalQuotient_ker_le hlg_unit⟩
  η.comp (QuotientGroup.mk' principalIdele.range)

/-- If `lg` is continuous, its extension `θ` to the idele classes is continuous.
It is trivial on principal ideles and equals `lg (ideleAt P a)` on the `T`-ideles. -/
lemma ideleClassCharOfLocal_spec {E : Type*} [Field E] [NumberField E]
    {T : Set (FinPlace E)} (h_gen : principalIdele.range ⊔ idelesUnitOff T = ⊤) {P : FinPlace E}
    {C : Type*} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] {lg : (LocField P)ˣ →* C}
    (hlg_cont : Continuous lg) (hlg_unit : ∀ x ∈ T.unit E, lg (ideleAt P (principalIdele x)) = 1) :
    let θ := GoodTwists.Selmer.ideleClassCharOfLocal h_gen hlg_unit
    Continuous θ ∧
      (∀ x : Eˣ, θ (principalIdele x) = 1) ∧
      ∀ a ∈ idelesUnitOff T, θ a = lg (ideleAt P a) := by
  let θ := ideleClassCharOfLocal h_gen hlg_unit
  have hθ_rat (x : Eˣ) : θ (principalIdele x) = 1 := by
    have h_quot : QuotientGroup.mk' principalIdele.range (principalIdele x) = 1 := (eq_one_iff _).mpr ⟨x, rfl⟩
    simp only [θ, ideleClassCharOfLocal, MonoidHom.comp_apply, h_quot, map_one]
  have hθ (a : (𝔸f E)ˣ) (ha : a ∈ idelesUnitOff T) : θ a = lg (ideleAt P a) :=
    (idelesUnitOffToPrincipalQuotient T).liftOfRightInverse_comp_apply _
      (Function.rightInverse_surjInv (idelesUnitOffToPrincipalQuotient_surjective h_gen))
      ⟨_, idelesUnitOffToPrincipalQuotient_ker_le hlg_unit⟩ ⟨a, ha⟩
  have hθ_cont_on : ContinuousOn θ (SetLike.coe (idelesUnitOff T)) :=
    (hlg_cont.comp_continuousOn (by fun_prop)).congr hθ
  exact ⟨continuous_of_continuousAt_one _
    (hθ_cont_on.continuousAt ((isOpen_idelesUnitOff T).mem_nhds (one_mem _))), hθ_rat, hθ⟩

end GoodTwists.Selmer

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer in
/-- If Frobenius fixes a `q`-th root of each generator of the `T`-units, then
`lg (ideleAt P (principalIdele x)) = 1` for every `T`-unit `x`, where `lg` is the local discrete
logarithm at `P`. -/
lemma GoodTwists.Selmer.localDiscreteLog_eq_one_of_frob_fixes_roots {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {q k : ℕ} [NeZero q] {T : Set (FinPlace E)}

    {s : Finset (Additive (T.unit E))}
    (hs : Submodule.span ℤ (s : Set (Additive (T.unit E))) = ⊤) {P : FinPlace E}
    (hp : P.q.Prime) (hk : P.q = 1 + q * k) (hPT : P ∉ T)
    {A : ClosurePlace} (hA : IsPlaceOver A P) {σ : Gal(Ω/E)} (hσ : IsFrob A P.q σ)
    (h_fix : ∀ u ∈ s, ∃ y : Ω, y ^ q = algebraMap E Ω (u.toMul : Eˣ) ∧ σ • y = y)
    {u₀ : (LocField P)ˣ} (hu₀ : hA.IsTameUnit u₀) :
    ∀ x ∈ T.unit E, localDiscreteLog hk hu₀.mem_unitGroup hu₀.mem_zpowers_residue
      (ideleAt P (principalIdele x)) = 1 := by
  let lg := localDiscreteLog hk hu₀.mem_unitGroup hu₀.mem_zpowers_residue
  have hlg_pow := (localDiscreteLog_spec hp hk hu₀.mem_unitGroup hu₀.mem_zpowers_residue).2.2
  have hlg_gen (u : Additive (T.unit E)) (hu : u ∈ s) :
      lg (ideleAt P (principalIdele u.toMul)) = 1 := by
    obtain ⟨y, hy, hy_fix⟩ := h_fix u hu
    exact hlg_pow _ (valuation_pow_sub_one_lt_one_of_isFrob hA hσ hk hPT u.toMul.property hy hy_fix)
  let lgT : T.unit E →* Multiplicative (ZMod q) :=
    (lg.comp (ideleAt P)).comp (principalIdele.domRestrict (T.unit E))
  have h_ker : lgT.ker.toAddSubgroup.toIntSubmodule = ⊤ := by
    rw [eq_top_iff, ← hs]
    exact Submodule.span_le.2 hlg_gen
  have hlg_unit (x : Eˣ) (hx : x ∈ T.unit E) : lg (ideleAt P (principalIdele x)) = 1 :=
    Submodule.eq_top_iff'.1 h_ker (Additive.ofMul ⟨x, hx⟩)
  exact hlg_unit

namespace GoodTwists.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] {q : ℕ}

/-- The character of finite ideles that sends `x` to `θ (x / star x)`. -/
noncomputable def anticyclotomicIdeleCharacter (θ : (𝔸f E)ˣ →* Multiplicative (ZMod q)) :
    (𝔸f E)ˣ →* Multiplicative (ZMod q) :=
  θ.comp (.id _ / starMulAut.toMonoidHom)

lemma anticyclotomicIdeleCharacter_apply (θ : (𝔸f E)ˣ →* Multiplicative (ZMod q)) (x : (𝔸f E)ˣ) :
    anticyclotomicIdeleCharacter θ x = θ (x / star x) := rfl

/-- The anticyclotomic idele character is continuous whenever `θ` is continuous. -/
lemma continuous_anticyclotomicIdeleCharacter (θ : (𝔸f E)ˣ →* Multiplicative (ZMod q))
    (hθ_cont : Continuous θ) : Continuous (anticyclotomicIdeleCharacter θ) :=
  hθ_cont.comp (continuous_id.div' continuous_star)

/-- A character trivial on principal ideles remains trivial there after taking the conjugate
quotient, since conjugation preserves principal ideles. -/
lemma anticyclotomicIdeleCharacter_principal (θ : (𝔸f E)ˣ →* Multiplicative (ZMod q))
    (hθ_rat : ∀ x : Eˣ, θ (principalIdele x) = 1) (x : Eˣ) :
    anticyclotomicIdeleCharacter θ (principalIdele x) = 1 := by
  have h_conj : star (principalIdele x) = principalIdele (star x) := by
    ext1
    simp [principalIdele]
  rw [anticyclotomicIdeleCharacter_apply, h_conj, ← map_div, hθ_rat]

/-- Lift `θ` through reciprocity so that its value at the Artin symbol of `x` is
`θ (x / star x)`. -/
noncomputable def anticyclotomicLift
    (θ : (𝔸f E)ˣ →* Multiplicative (ZMod q)) (hθ_cont : Continuous θ)
    (hθ_rat : ∀ x : Eˣ, θ (principalIdele x) = 1) :
    Gal(Ω/E) →* Multiplicative (ZMod q) :=
  artinMapLiftOfPrincipal Gal(Ω/E) (anticyclotomicIdeleCharacter θ)
    (continuous_anticyclotomicIdeleCharacter θ hθ_cont)
    (anticyclotomicIdeleCharacter_principal θ hθ_rat)

/-- The lift is continuous and evaluates on an Artin symbol by the anticyclotomic idele formula. -/
lemma anticyclotomicLift_spec
    (θ : (𝔸f E)ˣ →* Multiplicative (ZMod q)) (hθ_cont : Continuous θ)
    (hθ_rat : ∀ x : Eˣ, θ (principalIdele x) = 1) :
    Continuous (anticyclotomicLift θ hθ_cont hθ_rat) ∧
      ∀ (x : (𝔸f E)ˣ) (g : Gal(Ω/E)), artinMap Gal(Ω/E) x = g →
        anticyclotomicLift θ hθ_cont hθ_rat g = θ (x / star x) :=
  artinMapLiftOfPrincipal_spec Gal(Ω/E) (anticyclotomicIdeleCharacter θ)
    (continuous_anticyclotomicIdeleCharacter θ hθ_cont)
    (anticyclotomicIdeleCharacter_principal θ hθ_rat)

end GoodTwists.Selmer

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer in
/-- The supplied tame unit gives the normalization `χ(τ) = 1` in additive notation, where
`τ` is the tame generator. On an Artin symbol of `x`, the value of `χ` is `θ(x / star x)`
in multiplicative notation. -/
lemma GoodTwists.Selmer.anticyclotomicChar_of_frob_fixes_roots_spec {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {q k : ℕ} [NeZero q] {T : Set (FinPlace E)}
    (h_gen : principalIdele.range ⊔ idelesUnitOff T = ⊤) {s : Finset (Additive (T.unit E))}
    (hs : Submodule.span ℤ (s : Set (Additive (T.unit E))) = ⊤) {P : FinPlace E}
    (hp : P.q.Prime) (hk : P.q = 1 + q * k) (hPT : P ∉ T) (hP_ne_star : star P ≠ P)
    {A : ClosurePlace} (hA : IsPlaceOver A P) {σ : Gal(Ω/E)} (hσ : IsFrob A P.q σ)
    (h_fix : ∀ u ∈ s, ∃ y : Ω, y ^ q = algebraMap E Ω (u.toMul : Eˣ) ∧ σ • y = y)
    {u₀ : (LocField P)ˣ} (hu₀ : hA.IsTameUnit u₀) :
    let lg := localDiscreteLog hk hu₀.mem_unitGroup hu₀.mem_zpowers_residue
    let hlg_unit := localDiscreteLog_eq_one_of_frob_fixes_roots hs hp hk hPT hA hσ h_fix hu₀
    let hlg_cont : Continuous lg :=
      .of_isOpen_ker lg (isOpen_of_forall_pow_mem index_ne_zero_of_finite lg.ker.pow_index_mem)
    let θ := ideleClassCharOfLocal h_gen hlg_unit
    let hθ := ideleClassCharOfLocal_spec h_gen hlg_cont hlg_unit
    let χ := anticyclotomicLift θ hθ.1 hθ.2.1
    Continuous χ ∧
    χ hA.tameGenerator = ofAdd 1 ∧
    (∀ x : Eˣ, θ (principalIdele x) = 1) ∧
    (∀ a ∈ idelesUnitOff T, v ((ideleAt P a).val - 1) < 1 → θ a = 1) ∧
    ∀ (x : (𝔸f E)ˣ) (g : Gal(Ω/E)), artinMap Gal(Ω/E) x = g → χ g = θ (x / star x) := by
  dsimp only
  set lg := localDiscreteLog hk hu₀.mem_unitGroup hu₀.mem_zpowers_residue
  have spec := localDiscreteLog_spec hp hk hu₀.mem_unitGroup hu₀.mem_zpowers_residue
  have hlg_unit := localDiscreteLog_eq_one_of_frob_fixes_roots hs hp hk hPT hA hσ h_fix hu₀
  have hlg_cont : Continuous lg :=
    .of_isOpen_ker lg (isOpen_of_forall_pow_mem index_ne_zero_of_finite lg.ker.pow_index_mem)
  set θ := ideleClassCharOfLocal h_gen hlg_unit
  obtain ⟨hlg_u₀, hlg_one, -⟩ := spec
  have specθ := ideleClassCharOfLocal_spec h_gen hlg_cont hlg_unit
  obtain ⟨hθ_cont, hθ_rat, hθ⟩ := specθ
  obtain ⟨hχ_cont, hχ⟩ := anticyclotomicLift_spec θ hθ_cont hθ_rat
  refine ⟨hχ_cont, ?_, hθ_rat, fun a ha ha_one ↦ (hθ a ha).trans (hlg_one _ ha_one), hχ⟩
  -- the tame generator is the Artin symbol of `u₀` at `P`; its conjugate has component `1` at `P`
  have h_art : artinMap Gal(Ω/E) (locIdele P u₀) = hA.tameGenerator.1 := by
    rw [artinMap_locIdele, hA.artinAt_eq_of_localArtin_eq hu₀.localArtin_eq]
  have h_conj_mem : star (locIdele P u₀) ∈ idelesUnitOff T := by
    rw [star_locIdele]
    exact locIdele_mem_idelesUnitOff (by simpa using hu₀.valuation_eq_one)
  have hθ_conj : θ (star (locIdele P u₀)) = 1 := by
    rw [hθ _ h_conj_mem]
    simp [star_locIdele, hP_ne_star.symm]
  rw [hχ _ _ h_art]
  change θ (locIdele P u₀ / star (locIdele P u₀)) = ofAdd 1
  rw [map_div, hθ_conj, div_one, hθ _ (locIdele_mem_idelesUnitOff hu₀.valuation_eq_one)]
  simpa using hlg_u₀

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer in
/-- If `R` lies off `T` and `q` is a unit off `T`, the normal closure of the inertia groups
above `R` fixes the `q`-th roots of unity and the specified `q`-th roots of the `T`-units in `s`. -/
lemma GoodTwists.Selmer.mem_ker_inf_stabilizer_of_mem_normalClosure {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E]
    {q : ℕ} [NeZero q] {T R : Set (FinPlace E)} (hRT : ∀ w ∈ R, w ∉ T)
    (hq : ∀ (w : FinPlace E) (A : ClosurePlace), w ∉ T → IsPlaceOver A w → A (q : Ω) = 1)
    (s : Finset (Additive (T.unit E))) {y : s → Ω}
    (hy : ∀ u : s, y u ^ q = algebraMap E Ω (u.val.toMul : Eˣ))
    {z : Gal(Ω/E)} (hz_mem : z ∈ normalClosure (inertiaAbove R)) :
    z ∈ (cyclotomicCharMod Ω q).ker ⊓
      ⨅ u : s, MulAction.stabilizer Gal(Ω/E) (y u) := by
  let U : Subgroup Gal(Ω/E) :=
    (cyclotomicCharMod Ω q).ker ⊓ ⨅ u : s, MulAction.stabilizer Gal(Ω/E) (y u)
  -- the inertia groups in question lie in `U` together with all their conjugates
  have h_ine : inertiaAbove R ⊆ U.normalCore := by
    rintro g ⟨w, hw, A, hA, hg⟩ b
    have hA_conj : IsPlaceOver (b • A) w := hA.smul b
    have hq_unit : (b • A) (q : Ω) = 1 := hq w _ (hRT w hw) hA_conj
    refine ⟨cyclotomicCharMod_eq_one_of_mem_inertiaGroup (hg.conj b) hq_unit,
      mem_iInf.2 fun u ↦ ?_⟩
    -- `u` is a unit at `w`, so inertia above `w` fixes its `q`-th roots
    have hu_unit : w.valuation E (u.val.toMul : Eˣ) = 1 := u.val.toMul.property w (hRT w hw)
    exact Cohomology.inertia_fixes_root_of_unit (hg.conj b) hq_unit (hy u)
      (hA_conj.valuationVia_eq_one_iff.2 hu_unit) (by simp)
  exact U.normalCore_le (U.normalCore.normalClosure_le_normal h_ine hz_mem)

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer in
/-- Replace `σ` by `σ * τ ^ (χ σ⁻¹).toAdd.val`, where `τ` is the tame generator at `A`. -/
def GoodTwists.Selmer.auxiliaryPrimeDataOfChar {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {P : FinPlace E} {A : ClosurePlace}
    (hA : IsPlaceOver A P) (σ : Gal(Ω/E)) {q : ℕ}
    (χ : Gal(Ω/E) →* Multiplicative (ZMod q)) : AuxPrimeData E q where
  place := A
  tameGenerator := hA.tameGenerator
  frob := σ * hA.tameGenerator.1 ^ (χ σ⁻¹).toAdd.val
  character := χ

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer in
/-- If `σ` is a Frobenius and `χ τ = ofAdd 1` for the tame generator `τ`, the corrected
element is a Frobenius with character value `1`. -/
lemma GoodTwists.Selmer.auxiliaryPrimeDataOfChar_spec {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {P : FinPlace E} {A : ClosurePlace}
    (hA : IsPlaceOver A P) {σ : Gal(Ω/E)} (hσ : IsFrob A P.q σ) {q : ℕ} [NeZero q]
    (χ : Gal(Ω/E) →* Multiplicative (ZMod q)) (hχ : χ hA.tameGenerator = ofAdd 1) :
    IsFrob A P.q (auxiliaryPrimeDataOfChar hA σ χ).frob ∧
      χ (auxiliaryPrimeDataOfChar hA σ χ).frob = 1 := by
  exact ⟨by simpa [auxiliaryPrimeDataOfChar] using
    hσ.mul_iff.2 (pow_mem hA.tameGenerator.2 (χ σ⁻¹).toAdd.val),
    by simp [auxiliaryPrimeDataOfChar, hχ, ← ofAdd_nsmul]⟩

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer in
/-- Chebotarev gives auxiliary primes with prescribed Frobenius. Let `E` be a CM field in `Ω`, the
algebraic closure of `ℚ`, `p` a prime (`NumberFields.ThePrime`), `S` and `R` finite sets of places of `E`,
and `W` a neighbourhood of an element `z` of the normal closure of the inertia groups at the places
of `R` that are outside `S ∪ S̄` and not above `p`. Then there are a prime `P ∉ R ∪ R̄` of prime
norm and data `auxData`, made of a place `place` of `Ω`, elements `tameGenerator` and `frob` of
`Gal(Ω/E)` and a `character` to `ℤ / p ^ N`, such that (a) `frob ∈ W` and `character` is trivial at
`frob`, and (b) `GoodTwists.IsAuxPrimeDataAt` holds for every `T ⊆ S ∪ {v ∣ p}`. -/
lemma GoodTwists.Selmer.exists_isAuxPrimeDataAt {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {p : ℕ}
    [ThePrime p] (N : ℕ) (S : Finset (FinPlace E)) {R : Set (FinPlace E)} (hR_fin : R.Finite)
    {z : Gal(Ω/E)} {W : Set Gal(Ω/E)}
    (hz_mem : z ∈ normalClosure (inertiaAbove (R \ (Set.conjClosure S ∪ placesDividing E p))))
    (hW : W ∈ nhds z) :
    ∃ P : FinPlace E, P ∉ R.conjClosure ∧
      P.q.Prime ∧
      ∃ auxData : AuxPrimeData E (p ^ N),
        -- (a)
        auxData.frob ∈ W ∧ auxData.character auxData.frob = 1 ∧
        -- (b)
        ∀ T : Set (FinPlace E), T ⊆ ↑S ∪ placesDividing E p → IsAuxPrimeDataAt T P auxData := by
  -- Take a finite `T` containing `S`, its conjugate and the places above `p`, but no other place of
  -- `R`, whose ideles map onto the idele classes. The open group `U` fixing the `p ^ N`-th roots of
  -- the `T`-units contains `z`; Chebotarev gives `P` with its Frobenii in `U` and in `W`. This
  -- gives the character `χ`; correct the Frobenius by tame inertia so that `χ` is trivial at it.
  obtain ⟨T, hT, hST, hRT, h_gen⟩ :=
    exists_sup_idelesUnitOff_eq_top (↑S ∪ placesDividing E p).toFinite.conjClosure R hR_fin
  -- `p` is a unit above the places off `T`
  have hℓ {w : FinPlace E} {A : ClosurePlace} (hw : w ∉ T) (hA : IsPlaceOver A w) :
      A (p ^ N : ℕ) = 1 := by
    have hℓw : ↑p ∉ w.asIdeal := fun h ↦ hw (hST (.inl (.inr h)))
    simp [hA.valuation_natCast_eq_one_iff, hℓw]
  -- the `T`-units are finitely generated, say by `s`
  obtain ⟨h_finite, -⟩ := SUnit.dirichlet_unit_theorem (K := E) hT
  obtain ⟨s, hs⟩ : ∃ s : Finset (Additive (T.unit E)),
      Submodule.span ℤ (s : Set (Additive (T.unit E))) = ⊤ := h_finite.fg_top
  have h_root (u : s) : ∃ y : Ω, y ^ p ^ N = algebraMap E Ω (u.val.toMul : Eˣ) :=
    Variety.IsAbsIntegrallyClosed.exists_pow_eq (p ^ N) (algebraMap E Ω (u.val.toMul : Eˣ))
  choose y hy using h_root
  -- `U` fixes the roots of unity of order `p ^ N` and the roots of the generators of the `T`-units
  let U : Subgroup Gal(Ω/E) :=
    (cyclotomicCharMod Ω (p ^ N)).ker ⊓
      ⨅ u : s, MulAction.stabilizer Gal(Ω/E) (y u)
  have hU_open : IsOpen (SetLike.coe U) := isOpen_ker_cyclotomicCharMod.1.inter
    (by simp [isOpen_iInter_of_finite, stabilizer_isOpen_of_isIntegral])
  -- the inertia groups in question sit at places off `T`, so `z` lies in `U`
  have hz : z ∈ U := by
    refine mem_ker_inf_stabilizer_of_mem_normalClosure ?_ (fun _ _ ↦ hℓ) s hy hz_mem
    rintro w ⟨hwR, hw⟩ hwT
    have hw_conj : w ∈ (↑S ∪ placesDividing E p).conjClosure := hRT w hwR hwT
    simp_all
  -- Chebotarev: `P ≠ P̄` off `T ∪ R ∪ R̄` of prime norm, `A` over `P` and a Frobenius `σ` at `A`;
  -- every Frobenius at `A` lies in `U` and has `W` as a neighbourhood (`h_frob`)
  obtain ⟨P, hP, hp, A, hA, σ, ⟨⟨hσ_cyc, hσ_root⟩, -⟩, hσ, h_frob⟩ := chebotarev
    (hU_open.inter (isOpen_setOfPred_eventually_nhds (p := (· ∈ W)))) ⟨z, hz, hW⟩
    ((hT.union hR_fin.conjClosure).union (finite_prime_q_star_eq E))
  have hPT : P ∉ T := fun h ↦ hP (.inl (.inl h))
  have hP_ne_star : star P ≠ P := fun h ↦ hP (.inr ⟨hp, h⟩)
  -- `σ` fixes the roots of unity, so the norm of `P` is `1` modulo `p ^ N`
  have h_norm : P.q ≡ 1 [MOD p ^ N] := (hσ.mem_ker_cyclotomicCharMod_iff (hℓ hPT hA)).1 hσ_cyc
  obtain ⟨k, hk⟩ : ∃ k : ℕ, P.q = 1 + p ^ N * k := (modEq_iff_exists_eq_add hp.pos).1 h_norm.symm
  obtain ⟨u₀, hu₀⟩ := hA.exists_isTameUnit
  have h_fix (u : Additive (T.unit E)) (hu : u ∈ s) :
      ∃ z : Ω, z ^ p ^ N = algebraMap E Ω (u.toMul : Eˣ) ∧ σ • z = z :=
    ⟨y ⟨u, hu⟩, hy ⟨u, hu⟩, mem_iInf.1 hσ_root ⟨u, hu⟩⟩
  have h_chars := anticyclotomicChar_of_frob_fixes_roots_spec
    h_gen hs hp hk hPT hP_ne_star hA hσ h_fix hu₀
  dsimp only at h_chars
  obtain ⟨hχ_cont, hχ_tg, hθ_rat, hθ_one, hχ⟩ := h_chars
  let lg := localDiscreteLog hk hu₀.mem_unitGroup hu₀.mem_zpowers_residue
  have hlg_unit := localDiscreteLog_eq_one_of_frob_fixes_roots hs hp hk hPT hA hσ h_fix hu₀
  have hlg_cont : Continuous lg :=
    .of_isOpen_ker lg (isOpen_of_forall_pow_mem index_ne_zero_of_finite lg.ker.pow_index_mem)
  let θ := ideleClassCharOfLocal h_gen hlg_unit
  have hθ := ideleClassCharOfLocal_spec h_gen hlg_cont hlg_unit
  let χ := anticyclotomicLift θ hθ.1 hθ.2.1
  let aux := auxiliaryPrimeDataOfChar hA σ χ
  obtain ⟨hτ, hχτ⟩ := auxiliaryPrimeDataOfChar_spec hA hσ χ hχ_tg
  obtain ⟨-, hτW⟩ := h_frob aux.frob hτ
  have hχ_lc : IsLocallyConstant χ := fun V ↦ hχ_cont.isOpen_preimage V (isOpen_discrete V)
  refine ⟨P, fun h ↦ hP (.inl (.inr h)), hp, aux, hτW.self_of_nhds, hχτ,
    fun T' hT' ↦ ?_⟩
  have hT'T : T'.conjClosure ⊆ T :=
    (Set.union_subset_union hT' (Set.preimage_mono hT')).trans hST
  refine ⟨⟨hχ_lc, θ, hθ_rat, fun a ha ha_one ↦ ?_, hχ⟩, h_norm, hA, hτ,
    fun h ↦ hPT (hT'T (.inl h)), hP_ne_star, hA.tameGenerator.2, hχ_tg, rfl⟩
  -- an idele that is a unit off `T'.conjClosure ⊆ T` and `≡ 1` at `P` is killed by `θ`
  exact hθ_one a (idelesUnitOff_mono hT'T ha) (ha_one P ⟨rfl, fun h ↦ hPT (hT'T h)⟩)

end AnticyclotomicChar

/-!
## Auxiliary primes with slopes, and ties

Statements about a prime and its conjugate are indexed by `b : Bool` through `CyclotomicTower.idOrConjInv`.

* `GoodTwists.Selmer.pointChar`: the character `g ↦ ∏ j, y j ^ h j g` for `q`-th roots of unity `y j`.
-/

namespace GoodTwists.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer

open IsDiscreteValuationRing Module Fintype Matrix.Module

open scoped Classical in
/-- The set `S ∪ J ∪ J̄` of places, for finite sets `S` and `J`. -/
@[grind] def unionWithConj {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    (S J : Finset (FinPlace E)) :
    Finset (FinPlace E) :=
  S ∪ (J ∪ J.image star)

open scoped Classical in
/-- On sets of places, `unionWithConj S J` adds the conjugation closure of `J` to `S`. -/
lemma coe_unionWithConj {E : Type} [Field E] [EmbeddedNumberField E]
    [NumberField.IsCMField E] (S J : Finset (FinPlace E)) :
    (unionWithConj S J : Set (FinPlace E)) = (S : Set (FinPlace E)) ∪ Set.conjClosure ↑J := by
  have h_star (v : FinPlace E) : v ∈ J.image star ↔ star v ∈ J := by
    rw [Finset.mem_image]
    refine ⟨?_, fun hv ↦ ⟨star v, hv, star_star v⟩⟩
    rintro ⟨w, hw, rfl⟩
    simpa only [star_star] using hw
  ext v
  simp only [unionWithConj, Finset.mem_coe, Finset.mem_union, h_star, Set.conjClosure,
    Set.mem_union, Set.mem_preimage]

/-- Enlarging the auxiliary set also enlarges its union with the base set and both conjugate sides. -/
lemma unionWithConj_mono_right {E : Type} [Field E] [EmbeddedNumberField E]
    [NumberField.IsCMField E] (S : Finset (FinPlace E)) {J₁ J₂ : Finset (FinPlace E)}
    (hJ : J₁ ⊆ J₂) : unionWithConj S J₁ ⊆ unionWithConj S J₂ := by
  classical
  exact Finset.union_subset_union (fun _ h ↦ h)
    (Finset.union_subset_union hJ (Finset.image_subset_image hJ))

open scoped Classical in
/-- A place removed when replacing `J` by `R` lies outside the base and comes from a prime of
`J \ R` on one of its two conjugate sides. -/
lemma exists_auxiliary_pair_of_mem_sdiff_unionWithConj
    {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    {S J R : Finset (FinPlace E)} {v : FinPlace E}
    (hv : v ∈ (unionWithConj S J : Set (FinPlace E)) \ unionWithConj S R) :
    v ∉ S ∧ ∃ w ∈ J \ R, v = w ∨ v = star w := by
  simp only [coe_unionWithConj, Set.conjClosure, Set.mem_sdiff, Set.mem_union,
    Set.mem_preimage, Finset.mem_coe] at hv
  have hS : v ∉ S := fun h ↦ hv.2 (.inl h)
  refine ⟨hS, ?_⟩
  rcases hv.1.resolve_left hS with hJ | hJ
  · exact ⟨v, Finset.mem_sdiff.2 ⟨hJ, fun h ↦ hv.2 (.inr (.inl h))⟩, .inl rfl⟩
  · exact ⟨star v, Finset.mem_sdiff.2 ⟨hJ, fun h ↦ hv.2 (.inr (.inr h))⟩, .inr (star_star v).symm⟩

/-- The character `g ↦ ∏ j, y j ^ h j g` of `G`, for characters `h j` to `ℤ/q` and `q`-th roots of
unity `y j`. -/
@[simps] def pointChar {G O σ : Type} [CommRing O] [Fintype σ] [Monoid G] {q : ℕ} [NeZero q]
    (h : σ → G →* Multiplicative (ZMod q)) (y : σ → O) (hy : ∀ j : σ, y j ^ q = 1) : G →* O where
  toFun g := ∏ j : σ, y j ^ (h j g).toAdd.val
  map_one' := by simp
  map_mul' := by simp [ZMod.val_add, ← pow_eq_pow_mod, hy, pow_add, Finset.prod_mul_distrib]

/-- The point character is the product of the finite characters composed with root evaluation. -/
lemma pointChar_eq_prod_comp_zmodChar {G O σ : Type} [CommRing O] [Fintype σ]
    [Monoid G] {q : ℕ} [NeZero q] (h : σ → G →* Multiplicative (ZMod q))
    (y : σ → O) (hy : ∀ j : σ, y j ^ q = 1) :
    pointChar h y hy = ∏ j : σ, (AddChar.zmodChar q (hy j)).toMonoidHom.comp (h j) :=
  MonoidHom.ext fun g ↦ by simp [AddChar.zmodChar_apply]

/-- The reduction of the matrix representation `ρ` modulo `l ^ M`. -/
def reduceModPow {G O n : Type} [CommRing O] [Fintype n] [DecidableEq n] [Monoid G] (l M : ℕ)
    (ρ : G →* Matrix n n O) : G →* Matrix n n (QuotSpan (l ^ M : O)) :=
  (algebraMap O (QuotSpan (l ^ M : O))).mapMatrix.toMonoidHom.comp ρ

/-- Reducing a coefficient change modulo `p ^ M` is the same as mapping the already reduced
matrix through the induced map on quotient rings. -/
lemma map_reduceModPow {G O O' n : Type} [Monoid G] [CommRing O] [CommRing O']
    [Fintype n] [DecidableEq n] (p M : ℕ) (ρ : G →* Matrix n n O) (e : O →+* O') (g : G) :
    (reduceModPow p M ρ g).map (Ideal.quotientMap (Ideal.span {(p ^ M : O')}) e (by simp)) =
      ((ρ g).map e).map (Ideal.Quotient.mk (Ideal.span {(p ^ M : O')})) := by
  ext i j
  simp [reduceModPow]

/-- An element congruent to the identity modulo `p ^ M` acts trivially on a module killed by
`p ^ M`. -/
lemma smul_eq_self_of_reduceModPow_eq_one_on_torsion {G O n : Type} [Monoid G] [CommRing O]
    [Fintype n] [DecidableEq n] {B : Type*} [AddCommGroup B] [Module O B]
    {p M : ℕ} {ρ : G →* Matrix n n O} (hB : IsTorsionBy O B (p ^ M : O)) {g : G}
    (hg : reduceModPow p M ρ g = 1) (b : n → B) :
    ρ g • b = b := by
  let : Module (QuotSpan (p ^ M : O)) B := IsTorsionBy.module hB
  calc
    ρ g • b = reduceModPow p M ρ g • b := rfl
    _ = b := by rw [hg, one_smul]

/-- The orbit map of a vector in a module killed by `p ^ M` is locally constant whenever the
representation modulo `p ^ M` is locally constant. -/
lemma isLocallyConstant_smul_of_reduceModPow {G O n : Type} [Monoid G] [TopologicalSpace G]
    [CommRing O] [Fintype n] [DecidableEq n] {B : Type*} [AddCommGroup B] [Module O B]
    {p M : ℕ} {ρ : G →* Matrix n n O} (hB : IsTorsionBy O B (p ^ M : O))
    (hρ : IsLocallyConstant (reduceModPow p M ρ)) (b : n → B) :
    IsLocallyConstant fun g : G ↦ ρ g • b := by
  let : Module (QuotSpan (p ^ M : O)) B := IsTorsionBy.module hB
  exact hρ.comp fun m : Matrix n n (QuotSpan (p ^ M : O)) ↦ m • b

open scoped Classical in
/-- A set of tied primes for the finite set `S₀` of places records the auxiliary primes chosen so
far: a set `J` that consists of a first prime `P₀`, whose Frobenius element lies in `W`, and later
primes. Each prime `v ∈ J` carries the data `(x v).1` (place, Frobenius element, tame generator,
character to `ℤ / p ^ N`) and a slope `(x v).2 i` for each datum `i`. One set `J` serves all data:
the primes chosen for datum `i` are those with a nonzero slope, and there the Frobenius elements
satisfy the given condition `U i` (typically: they act trivially on the datum `i`). -/
structure IsTiedPrimes (p : ℕ) {E ι O : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] [CommRing O]
    (S₀ : Finset (FinPlace E)) (U : ι → Gal(Ω/E) → Prop) (W : Set Gal(Ω/E)) (N : ℕ)
    (P₀ : FinPlace E) (J : Finset (FinPlace E))
    (x : FinPlace E → AuxPrimeData E (p ^ N) × (ι → O)) : Prop where
  /-- `J` is a set of auxiliary primes for `S₀`. -/
  auxiliary : IsAuxiliary S₀ J
  /-- The first prime `P₀` lies in `J`. -/
  first_mem : P₀ ∈ J
  /-- At each `v ∈ J` the first component is a place over `v`, a Frobenius, the tame generator
  and the character attached to them. -/
  isAuxPrimeDataAt : ∀ v ∈ J, IsAuxPrimeDataAt (placesDividing E p) v (x v).1
  /-- For `v ≠ P₀` in `J`, the Frobenius at `v` has value `1` in `ℤ / p ^ N` under the character of
  `P₀` and value `0` under the characters of the other primes of `J`. -/
  char_frob_eq_ite : ∀ v ∈ J, v ≠ P₀ → ∀ w ∈ J,
    (x w).1.character (x v).1.frob = if w = P₀ then Multiplicative.ofAdd 1 else 1
  /-- The Frobenius element of the first prime lies in `W`. -/
  first_frob_mem : (x P₀).1.frob ∈ W
  /-- The first prime has slope `0` for every datum. -/
  first_slope : (x P₀).2 = 0
  /-- The primes of `S₀` and the later primes do not divide the norm of the first prime, so that the
  Greenberg–Wiles count can choose its extra primes away from the first prime. -/
  notMem_placesDividing : ∀ v : FinPlace E, v ∈ S₀ ∨ v ∈ J ∧ v ≠ P₀ → v ∉ placesDividing E P₀.q
  /-- Where the slope for datum `i` at `v` is not zero, `U i` holds at `φ_v = (x v).1.frob` and at
  `φ_v^{-c}`. -/
  frob_of_slope_ne_zero : ∀ v ∈ J, ∀ i : ι,
    (x v).2 i ≠ 0 → U i (x v).1.frob ∧ U i (conjGal (x v).1.frob)⁻¹

/-- If a tied prime has a nonzero slope, its Frobenius `φ_v` and the inverse `φ_v^{-c}` of its
conjugate satisfy the chosen condition. -/
lemma IsTiedPrimes.apply_idOrConjInv_of_slope_ne_zero {p : ℕ} {E ι O : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E]
    [CommRing O] {S₀ : Finset (FinPlace E)} {U : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {N : ℕ}
    {P₀ : FinPlace E} {J : Finset (FinPlace E)}
    {x : FinPlace E → AuxPrimeData E (p ^ N) × (ι → O)} (hJ : IsTiedPrimes p S₀ U W N P₀ J x)
    {v : FinPlace E} (hv : v ∈ J) {i : ι} (h_slope : (x v).2 i ≠ 0) (b : Bool) :
    U i (idOrConjInv b (x v).1.frob) := by
  obtain ⟨h_frob, h_conj⟩ := hJ.frob_of_slope_ne_zero v hv i h_slope
  cases b
  exacts [h_conj, h_frob]

/-- The ties `z(γ_w) = s • z(φ_w)` of datum `i`, for `v ∈ J` with slope `s = (x v).2 i` and
`w = v, v̄`, as formal combinations of group elements with matrix coefficients, where
`γ_v = (x v).1.tameGenerator` and `φ_v = (x v).1.frob`; at `v̄` the elements are `γ_v^{-c}` and
`φ_v^{-c}`. -/
def tieRelations {E ι O n : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    [CommRing O] [DecidableEq n] {q : ℕ}
    (J : Finset (FinPlace E)) (x : FinPlace E → AuxPrimeData E q × (ι → O)) (i : ι) :
    Set (Gal(Ω/E) →₀ Matrix n n O) :=
  Set.range fun index : J × Bool ↦
    Finsupp.single (idOrConjInv index.2 (x index.1).1.tameGenerator) 1 -
      Finsupp.single (idOrConjInv index.2 (x index.1).1.frob) ((x index.1).2 i • 1)

open scoped Classical in
/-- Inserting `P` with new data preserves the old ties and adjoins the relations for the tame
generator and Frobenius at `P` and at its conjugate. -/
lemma tieRelations_insert_update
    {E ι O n : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    [CommRing O] [DecidableEq n] {q : ℕ}
    {J : Finset (FinPlace E)} {P : FinPlace E} (hP : P ∉ J)
    (x : FinPlace E → AuxPrimeData E q × (ι → O)) (l : AuxPrimeData E q)
    (s : ι → O) (i : ι) :
    tieRelations (n := n) (insert P J) (Function.update x P (l, s)) i =
      tieRelations J x i ∪ Set.range (fun side : Bool ↦
        Finsupp.single (idOrConjInv side l.tameGenerator) 1 -
          Finsupp.single (idOrConjInv side l.frob) (s i • 1)) := by
  ext r
  constructor
  · rintro ⟨⟨⟨v, hv⟩, side⟩, rfl⟩
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact .inr ⟨side, by simp⟩
    · exact .inl ⟨(⟨v, hv⟩, side), by simp [ne_of_mem_of_not_mem hv hP]⟩
  · rintro (⟨⟨⟨v, hv⟩, side⟩, rfl⟩ | ⟨side, rfl⟩)
    · exact ⟨(⟨v, Finset.mem_insert_of_mem hv⟩, side), by simp [ne_of_mem_of_not_mem hv hP]⟩
    · exact ⟨(⟨P, Finset.mem_insert_self P J⟩, side), by simp⟩

/-- After applying `e` to the coefficients, each tie equates the value at the tame generator to
the value at the Frobenius element multiplied by the image of the slope. This applies both at
the original elements and at their conjugate inverses. -/
lemma mem_obeying_mapRel_tieRelations_iff
    {E ι O O' n B : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    [CommRing O] [CommRing O'] [Fintype n] [DecidableEq n] [AddCommGroup B] [Module O' B]
    {q : ℕ} {J : Finset (FinPlace E)}
    {x : FinPlace E → AuxPrimeData E q × (ι → O)} {i : ι}
    (e : O →+* O') {c : Gal(Ω/E) → n → B} :
    c ∈ obeying (mapRel e '' tieRelations J x i) B ↔ ∀ v ∈ J, ∀ side : Bool,
      c (idOrConjInv side (x v).1.tameGenerator) =
        e ((x v).2 i) • c (idOrConjInv side (x v).1.frob) := by
  rw [mem_obeying, tieRelations, ← Set.range_comp, Set.forall_mem_range]
  simp [mapRel, Finsupp.mapRange_sub', Matrix.map_smul', sub_eq_zero]

/-- If `τ` is inertial at a place over `P` and `S` contains `P` and its conjugate, then `τ` and
`τ^{-c}` (the two values of `CyclotomicTower.idOrConjInv b τ`) lie in inertia groups above `S`. -/
lemma idOrConjInv_mem_inertiaAbove {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {A : ClosurePlace}
    {P : FinPlace E} {S : Set (FinPlace E)} {τ : Gal(Ω/E)} (hA : IsPlaceOver A P)
    (hτ : τ ∈ inertiaGroup Gal(Ω/E) A) (hS : P ∈ S ∧ star P ∈ S) (b : Bool) :
    idOrConjInv b τ ∈ inertiaAbove S := by
  cases b
  · -- The element `τ^c` is inertial at the conjugate place, over `star P`; so is its inverse.
    exact ⟨star P, hS.2, conjPlace A, hA.conjPlace_star, inv_mem hτ.conjPlace_conjGal⟩
  · exact ⟨P, hS.1, A, hA, hτ⟩

end GoodTwists.Selmer

end
