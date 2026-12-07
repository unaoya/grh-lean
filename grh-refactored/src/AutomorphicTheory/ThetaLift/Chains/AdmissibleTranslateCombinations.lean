module

public import AutomorphicTheory.ThetaLift.Chains.AdmissibleCombinations
public import AutomorphicTheory.ThetaFunction.SpaceTheta.StandardDataStability
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import AutomorphicTheory.Weil.DualPair.TwoEdges
public import AutomorphicTheory.ThetaFunction.Weil.Construction.AlgebraicMultiplier

/-!
# Admissible combinations of translates

The lattice of weighted translates and the vacuum and Schrödinger operators give
admissible combinations of Weil vectors.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

section LatticeAndTorsionDefs

open Matrix Valued

namespace ThetaLift

variable {E R X' ι : Type*} [DecidableEq X'] [Field E] [CMType E] [Fintype ι]
  [DecidableEq ι] {ε : ι → ℤˣ} {s : ℕ} {N : E} [CommRing R] [StarRing R] {V : Space E ι ε}

namespace Seesaw
open Weil.Seesaw

section

variable {E : Type*} [Field E] [NumberField E]

/-- The group of finite adelic vectors `x` such that `d i * x i` is integral at every place `w` not
dividing `q`, for every index `i`. There is no condition at the places dividing `q`. -/
def weightedTranslations (q : ℕ) (d : ι → 𝔸f E) : AddSubgroup (ι → 𝔸f E) where
  carrier := {x : ι → 𝔸f E | ∀ (i : ι) (w : FinPlace E), ↑q ∉ w.asIdeal → v ((d i * x i) w) ≤ 1}
  add_mem' {x y} hx hy i w hw := by simpa [mul_add] using v.map_add_le (hx i w hw) (hy i w hw)
  zero_mem' := by simp
  neg_mem' := by simp

omit [Fintype ι] [DecidableEq ι] in
/-- Adding a translation supported over `N` preserves weighted integrality away from `q * N`. -/
lemma add_mem_weightedTranslations_mul_of_eq_zero {q N : ℕ} {d t z : ι → 𝔸f E}
    (ht : t ∈ weightedTranslations q d)
    (hz : ∀ (i : ι) (w : FinPlace E), ↑N ∉ w.asIdeal → z i w = 0) :
    t + z ∈ weightedTranslations (q * N) d := by
  intro i w hw
  rw [Nat.cast_mul, w.isPrime.mul_mem_iff_mem_or_mem, not_or] at hw
  simpa [hz i w hw.2] using ht i w hw.1

/-- The group of finite adelic vectors `x` indexed by `ι` such that `d * x i` is integral at every
place `w` not dividing `q`, for every index `i`. -/
abbrev translations (ι : Type*) (q : ℕ) (d : 𝔸f E) : AddSubgroup (ι → 𝔸f E) :=
  weightedTranslations (E := E) q fun _ : ι ↦ d

/-- Chains of translations whose components are integral away from `q` after multiplication by
`d`. -/
def weightedChainTranslations (I : ℕ → Type*) (q : ℕ) (d : 𝔸f E) :
    Set (∀ j, I (j + 1) × I j → 𝔸f E) :=
  {t | ∀ j, t j ∈ translations (I (j + 1) × I j) q d}

@[simp] lemma mem_weightedChainTranslations {I : ℕ → Type*} {q : ℕ} {d : 𝔸f E}
    {x : ∀ j, I (j + 1) × I j → 𝔸f E} :
    x ∈ weightedChainTranslations I q d ↔ ∀ j, x j ∈ translations (I (j + 1) × I j) q d :=
  Iff.rfl

variable {I : ℕ → Type*}

/-- Translation tuples whose components vanish outside the specified places. -/
def translationsSupportedOn (I : ℕ → Type*) (S : Set (FinPlace E)) :
    Set (∀ j, I (j + 1) × I j → 𝔸f E) :=
  {t | ∀ j i w, w ∉ S → t j i w = 0}

lemma mem_translationsSupportedOn {S : Set (FinPlace E)} {t : ∀ j, I (j + 1) × I j → 𝔸f E} :
    t ∈ translationsSupportedOn I S ↔ ∀ j i w, w ∉ S → t j i w = 0 := Iff.rfl

/-- Keep the components of each translation at the places in `S`. -/
def restrictChainTranslation (S : Set (FinPlace E)) (x : ∀ j, I (j + 1) × I j → 𝔸f E) :
    ∀ j, I (j + 1) × I j → 𝔸f E :=
  fun j ↦ idem S • x j

lemma restrictChainTranslation_eq_smul (S : Set (FinPlace E)) (x : ∀ j, I (j + 1) × I j → 𝔸f E) :
    restrictChainTranslation S x = fun j ↦ idem S • x j := rfl

end

end Seesaw

end ThetaLift

end LatticeAndTorsionDefs

namespace ThetaLift

variable {E : Type} [Field E] [CMType E] {q p : ℕ} {n : Type} [Fintype n] [DecidableEq n]
open Weil.Seesaw in
/-- If `p` is coprime to `q`, a finite adelic unitary point that is integral at all places not
dividing `q` is integral at the places above `p`. -/
lemma Seesaw.localLevel_le_integralAbove_of_coprime (hp : p.Coprime q) :
    localLevel n {w : FinPlace E | ↑q ∉ w.asIdeal} ≤ integralAbove n p :=
  -- A place above `p` is not above `q`.
  fun _ hg w hw ↦ hg w (w.isPrime.notMem_of_isCoprime_of_mem hp.cast hw)

end ThetaLift

section VacuumCombination

open Matrix Complex AddSubgroup Finset

open Weil.Seesaw in
/-- Let `E` be a CM field with Weil data, `V` a hermitian space over `E` with coordinates `n` and
signs `s`, and `ω` its Weil representation. Let `g` be a finite adelic unitary matrix, and factor as
`c * C` its multiplier `finMultiplier g = υ(det u) |det u|^(-1/2)`, with `υ` the splitting character
of the Weil data and `u Ôⁿ = Ôⁿ ∩ g⁻¹ Ôⁿ`. Translate the vacuum `vacElem` by `x`, with the
Heisenberg operator `finHeisenbergOp x`, and apply `ω (1, g)`. The result is a finite sum
`∑ r y • C • finHeisenbergOp y vacElem` over `y` in `A`, for any set `A` that contains all
`g (x + z)` with `z` in the lattice `Ôⁿ`. If `d c / ‖finMultiplier g‖ ^ 2` is integral at the primes
coprime to `q`, so is each `d * r y`. The proposition `p` is arbitrary: if under `p` all conjugates
`σ c` have absolute value at most `1`, then under `p` all `∑ ‖σ (r y)‖ ≤ 1`. -/
lemma ThetaLift.Seesaw.isAdmissibleCombination_weil_vacElem {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s) {q d : ℕ} {g : Gf E n} {x : n → 𝔸f E}
    {A : Set (n → 𝔸f E)} {p : Prop} {C c : ℂ} (hcC : c * C = finMultiplier g)
    (h_mem : ∀ z ∈ stdLattice E n, (g : Matrix n n (𝔸f E)) *ᵥ (x + z) ∈ A)
    (h_int : (d : ℂ) * (c / (‖finMultiplier g‖ : ℂ) ^ 2) ∈ integralAway q)
    (h_size : p → ∀ σ : ℂ ≃+* ℂ, ‖σ c‖ ≤ 1) :
    IsAdmissibleCombination (fun y : n → 𝔸f E ↦ C • V.finHeisenbergOp y V.vacElem) A q d p 1
      (V.ω (1, g) (V.finHeisenbergOp x V.vacElem)) := by
  -- Let `H` be the group of lattice vectors that `g` keeps in the lattice. Its index is
  -- `‖finMultiplier g‖ ^ 2`, and `ω g vacElem` is a multiple of the sum of the translates of
  -- `vacElem` by `g z`, over representatives `z` of the classes modulo `H`.
  let M : Matrix n n (𝔸f E) := g
  let L : AddSubgroup (n → 𝔸f E) := stdLattice E n
  let H : AddSubgroup L := (L.comap M.mulVecLin).addSubgroupOf L
  have h_index : ‖finMultiplier g‖ ^ 2 = H.index := norm_finMultiplier_sq g
  have h_index_ne : H.index ≠ 0 := fun h_zero ↦ by simp [h_zero, finMultiplier_ne_zero] at h_index
  have : Fintype (L ⧸ H) := fintypeOfIndexNeZero h_index_ne
  -- `ζ z` is the root of unity in the product of the translations by `g x` and `g z`.
  let ζ (z : L ⧸ H) : ℂ :=
    stdLattice.selfDualAddChar E (star stdLattice.traceOneAdele * star (M *ᵥ z.out) ⬝ᵥ M *ᵥ x)
  set a : ℂ := c / (‖finMultiplier g‖ : ℂ) ^ 2 with ha
  have h_sum : V.ω (1, g) (V.finHeisenbergOp x V.vacElem) =
      ∑ z : L ⧸ H, a • ζ z • C • V.finHeisenbergOp (M *ᵥ (x + z.out)) V.vacElem := by
    rw [V.omega_finHeisenbergOp, V.omega_vacElem_sum, finsum_eq_sum_of_fintype, map_smul, map_sum,
      smul_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [V.finHeisenbergOp_finHeisenbergOp, mulVec_add, smul_comm (ζ z), smul_smul _ C,
      div_mul_eq_mul_div c, hcC]
  -- There are `‖finMultiplier g‖ ^ 2` terms, so the absolute sum of the coefficients is `‖σ c‖`.
  have h_total (hp : p) (σ : ℂ ≃+* ℂ) : ∑ _z : L ⧸ H, ‖σ a‖ ≤ 1 := by
    calc ∑ _z : L ⧸ H, ‖σ a‖
        = H.index * (‖σ c‖ / H.index) := by
          simp [ha, ← ofReal_pow, h_index, ← Nat.card_eq_fintype_card, ← H.index_eq_card]
      _ = ‖σ c‖ := mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h_index_ne)
      _ ≤ 1 := h_size hp σ
  have h_comb : IsAdmissibleCombination
      (fun z : L ⧸ H ↦ ζ z • C • V.finHeisenbergOp (M *ᵥ (x + z.out)) V.vacElem)
      (univ : Finset (L ⧸ H)) q d p 1 (V.ω (1, g) (V.finHeisenbergOp x V.vacElem)) := by
    simpa only [h_sum] using .of_sum (fun _ _ ↦ h_int) h_total
  exact h_comb.of_eq_isOfFinOrder_smul fun z _ ↦
    ⟨ζ z, isOfFinOrder_ψf _, M *ᵥ (x + z.out), h_mem _ z.out.property, rfl⟩

end VacuumCombination

namespace ThetaLift.Seesaw
open Weil.Seesaw

open Ideal Fintype NumberField Modulus

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- Let `𝔪` be a modulus of `E` (a nonzero ideal of `𝓞 E` prime to its conjugate) that divides
`g q`, for `g` in `𝓞 E` and a natural number `q`. Then the number of vectors over `𝓞 E / 𝔪` divides
a power of `q` times `N(g) ^ card n`, where `N(g)` is the absolute norm of the ideal `(g)`. -/
lemma card_residueRing_pi_dvd {g : 𝓞 E} {q : ℕ} (𝔪 : Modulus E) (hg : g * q ∈ 𝔪.ideal) :
    card (n → 𝔪.ResidueRing) ∣
      absNorm (span {g}) ^ card n * q ^ (Module.finrank ℤ (𝓞 E) * card n) := by
  have h_norm : absNorm (span {g * q}) = absNorm (span {g}) * q ^ Module.finrank ℤ (𝓞 E) := by
    rw [← span_singleton_mul_span_singleton, map_mul, absNorm_span_natCast]
  have h_card : card 𝔪.ResidueRing = absNorm 𝔪.ideal := by
    simp [absNorm_apply, Submodule.cardQuot_apply]
  rw [card_fun, h_card, pow_mul, ← mul_pow, ← h_norm]
  exact pow_dvd_pow_of_dvd (map_dvd absNorm (dvd_span_singleton.2 hg)) (card n)

omit [Fintype n] [DecidableEq n] in
/-- Let `𝔪` be a modulus of the CM field `E`, with `𝔪.places` the primes dividing it,
`𝔪.reduction : Ô → 𝓞 E / 𝔪` the reduction of integral finite adeles and `𝔪.generator` a chosen
finite idele generating its kernel. Divide a vector `z` of integral finite adeles by `𝔪.generator`,
set the components outside `𝔪.places` to `0` (multiplication by the idempotent `idem 𝔪.places`), and
apply complex conjugation `star`. If `d q ≡ 0` modulo `𝔪`, the result times `star d` is integral at
all places not dividing `q`. -/
lemma star_idem_smul_mem_translations {q : ℕ} (𝔪 : Modulus E) {d : Ô E}
    (hd : 𝔪.reduction (d * q) = 0) (z : n → Ô E) :
    star (idem 𝔪.places • (↑𝔪.generator⁻¹ : 𝔸f E) • (↑) ∘ z : n → 𝔸f E) ∈
      translations n q (star (d : 𝔸f E)) := by
  intro i w hw
  have h_dq : (↑𝔪.generator⁻¹ : 𝔸f E) * (d * q) ∈ Ô E := by
    simpa using (𝔪.reduction_eq_zero_iff_generator_inv_mul_mem (d * q)).1 hd
  -- Let `t` be `star d` times the entry. Then `q t` is the conjugate of an integral adele, and
  -- `q` is a unit at `w`.
  let t : 𝔸f E := star (d : 𝔸f E) * star (idem 𝔪.places * (↑𝔪.generator⁻¹ * (z i : 𝔸f E)))
  have h_eq : q * t = star (idem 𝔪.places * (↑𝔪.generator⁻¹ * (d * q) * (z i : 𝔸f E))) := by
    simp only [t, star_mul', star_natCast]
    ring
  have h_int : q * t ∈ Ô E := by
    simpa only [h_eq] using star_mem_Ô (mul_mem (idem_mem_Ô _) (mul_mem h_dq (z i).2))
  have h_unit : Valued.v ((q : 𝔸f E) w) = 1 := by simpa using v_algebraMap_eq_one hw
  calc Valued.v (t w) = Valued.v ((q : 𝔸f E) w * t w) := by rw [map_mul, h_unit, one_mul]
    _ ≤ 1 := mem_Ô.1 h_int w

/-- Let `E` be a CM field with Weil data (the choices that fix the Weil representation), `V` a
hermitian space over `E` with coordinates `n` and signs `s`, and `𝒮 V` the space of its Weil
representation, on which a finite adelic vector `y` acts by the Heisenberg operator
`finHeisenbergOp y`. Let the modulus `𝔪` divide `g q` and `d q`. Let `v` be the image of `u` under
`projOn 𝔪.places`, the mean of the `finHeisenbergOp y` over the integral `y` supported at the primes
dividing `𝔪` and their conjugates. Let `Ψ` be a function on vectors modulo `𝔪` with values integral
away from `q`, read on finite adelic vectors by `liftFn`. The operator `V.schrodingerOp` attached to
it sends `u` to a finite sum `∑ r y • finHeisenbergOp y v` over vectors `y` with `star d • y`
integral away from `q`. Each `N(g) ^ card n * r y` is integral away from `q`, with `N(g)` the
absolute norm of `(g)`. If under the proposition `p` all `∑ ‖σ (Ψ x)‖ ≤ B`, for the automorphisms
`σ` of `ℂ`, then under `p` all `∑ ‖σ (r y)‖ ≤ B`. -/
lemma isAdmissibleCombination_schrodingerOp_of_reduction {g : 𝓞 E} {q : ℕ} [WeilData E]
    {s : n → ℤˣ} (V : Space E n s) (𝔪 : Modulus E) {Ψ : (n → 𝔪.ResidueRing) → ℂ} {p : Prop}
    {B : ℝ} {u v : 𝒮 V} (hg : g * q ∈ 𝔪.ideal)
    (hΨ_int : ∀ x : n → 𝔪.ResidueRing, Ψ x ∈ integralAway q)
    (hΨ_size : p → ∀ σ : ℂ ≃+* ℂ, ∑ x : n → 𝔪.ResidueRing, ‖σ (Ψ x)‖ ≤ B)
    (huv : V.projOn 𝔪.places u = v) {d : Ô E} (hd : 𝔪.reduction (d * q) = 0) :
    IsAdmissibleCombination (fun y : n → 𝔸f E ↦ V.finHeisenbergOp y v)
      (translations n q (star (d : 𝔸f E))) q
      (absNorm (span {g}) ^ card n) p B (V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) u) := by
  -- Expand `Ψ` in indicators of points. The vector `δ a` given by the indicator of `a` is a mean
  -- of roots of unity times translates of `v` (`schrodingerOp_single_eq_mean_translate_projOn`).
  obtain ⟨z, hz⟩ : ∃ z : (n → 𝔪.ResidueRing) → n → Ô E, ∀ b, 𝔪.reduction ∘ z b = b :=
    𝔪.reduction_surjective.comp_left.hasRightInverse
  have h_root (c : 𝔪.ResidueRing) : IsOfFinOrder (𝔪.primAddChar c) := by
    obtain ⟨x, rfl⟩ := 𝔪.reduction_surjective c
    simpa only [primAddChar_reduction, stdLattice.selfDualAddChar_apply] using isOfFinOrder_ψf _
  let δ (a : n → 𝔪.ResidueRing) : 𝒮 V := V.schrodingerOp 𝔪.places (𝔪.liftFn (Pi.single a 1)) u
  let y (b : n → 𝔪.ResidueRing) : n → 𝔸f E :=
    star (idem 𝔪.places • (↑𝔪.generator⁻¹ : 𝔸f E) • (↑) ∘ z b)
  have hy (b : n → 𝔪.ResidueRing) : y b ∈ translations n q (star (d : 𝔸f E)) :=
    star_idem_smul_mem_translations 𝔪 hd (z b)
  let c : ℂ := (card (n → 𝔪.ResidueRing) : ℂ)⁻¹
  have hc_int : ↑(absNorm (span {g}) ^ card n) * c ∈ integralAway q :=
    div_mem_integralAway (card_residueRing_pi_dvd 𝔪 hg)
  have h_point (a : n → 𝔪.ResidueRing) :
      IsAdmissibleCombination (fun y ↦ V.finHeisenbergOp y v) (translations n q (star (d : 𝔸f E))) q
        (absNorm (span {g}) ^ card n) p 1 (δ a) := by
    let w (b : n → 𝔪.ResidueRing) : 𝒮 V := 𝔪.primAddChar (-a ⬝ᵥ b) • V.finHeisenbergOp (y b) v
    have h_mean : δ a = ∑ b : n → 𝔪.ResidueRing, c • w b := by
      simp only [δ, c, w, y, 𝔪.schrodingerOp_single_eq_mean_translate_projOn V u a hz, huv]
    have h_comb : IsAdmissibleCombination w (Finset.univ : Finset (n → 𝔪.ResidueRing)) q
        (absNorm (span {g}) ^ card n) p 1 (δ a) := by
      simpa only [h_mean] using .of_sum (fun _ _ ↦ hc_int) (by simp [c])
    exact h_comb.of_eq_isOfFinOrder_smul fun b _ ↦
      ⟨𝔪.primAddChar (-a ⬝ᵥ b), h_root _, y b, hy b, rfl⟩
  have h_sum : V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) u = ∑ a : n → 𝔪.ResidueRing, Ψ a • δ a := by
    conv_lhs => rw [pi_eq_sum_univ' Ψ]
    simp [δ]
  have h_comb : IsAdmissibleCombination δ (Finset.univ : Finset (n → 𝔪.ResidueRing)) q 1 p B
      (V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) u) := by
    simpa only [h_sum] using .of_sum (by simpa using fun a ↦ hΨ_int a) hΨ_size
  exact h_comb.bind _ 1 (fun a _ ↦ h_point a) (by simp) (by simp)

/-- The case `d = g` of `isAdmissibleCombination_schrodingerOp_of_reduction`. Let `V` be a hermitian
space over the CM field `E`, `u` a vector of its Weil representation `𝒮 V`, and `𝔪` a modulus that
divides `g q`. Let `v` be the mean `projOn 𝔪.places u` of the Heisenberg translates
`finHeisenbergOp y u` over the integral `y` supported at the primes dividing `𝔪` and their
conjugates. Let `Ψ` be a function on vectors modulo `𝔪` with values integral away from `q`. The
operator `V.schrodingerOp` attached to `Ψ` sends `u` to a finite sum `∑ r y • finHeisenbergOp y v`
over vectors `y` with `star g • y` integral away from `q`, and each `N(g) ^ card n * r y` is
integral away from `q`, with `N(g)` the absolute norm of `(g)`. If under the proposition `p` all
`∑ ‖σ (Ψ x)‖ ≤ B`, for the automorphisms `σ` of `ℂ`, then under `p` all `∑ ‖σ (r y)‖ ≤ B`. -/
lemma isAdmissibleCombination_schrodingerOp {g : 𝓞 E} {q : ℕ} [WeilData E] {s : n → ℤˣ}
    (V : Space E n s) (𝔪 : Modulus E) {Ψ : (n → 𝔪.ResidueRing) → ℂ} {p : Prop} {B : ℝ} {u v : 𝒮 V}
    (hg : g * q ∈ 𝔪.ideal) (hΨ_int : ∀ x : n → 𝔪.ResidueRing, Ψ x ∈ integralAway q)
    (hΨ_size : p → ∀ σ : ℂ ≃+* ℂ, ∑ x : n → 𝔪.ResidueRing, ‖σ (Ψ x)‖ ≤ B)
    (huv : V.projOn 𝔪.places u = v) :
    IsAdmissibleCombination (fun y : n → 𝔸f E ↦ V.finHeisenbergOp y v)
      (translations n q (star (algebraMap (𝓞 E) (Ô E) g : 𝔸f E))) q
      (absNorm (span {g}) ^ card n) p B (V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) u) :=
  isAdmissibleCombination_schrodingerOp_of_reduction V 𝔪 hg hΨ_int hΨ_size huv
    (by simpa using Quotient.eq_zero_iff_mem.2 hg)

end ThetaLift.Seesaw

end

@[expose] public section

noncomputable section

namespace ThetaLift.Seesaw
open Weil.Seesaw

open Matrix Space Weil Valued
section Denominators

open NumberField

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {q : ℕ}

/-- The denominators allowed on `X⁻ ⊕ X''`: the integral adele `β` on the first block of indices
and its conjugate on the second. -/
def selfOrConj {ι κ : Type*} (β : Ô E) (j : ι ⊕ κ) : 𝔸f E :=
  if j.isLeft then (β : 𝔸f E) else star (β : 𝔸f E)

omit [IsCMField E] in
/-- A vector `x` lies in `weightedTranslations q d` if and only if, for each index `i` and each
finite place `w` not dividing `q`, the absolute values `v` at `w` of `d i` and `x i` have product at
most one. -/
lemma mem_weightedTranslations {ι : Type*} {d x : ι → 𝔸f E} :
    x ∈ weightedTranslations q d ↔
      ∀ (i : ι) (w : FinPlace E), ↑q ∉ w.asIdeal → v (d i w) * v (x i w) ≤ 1 := by
  simp [weightedTranslations]

/-- If `x` lies in `weightedTranslations q d`, then `i ↦ c * star (x (f i))` lies in
`weightedTranslations q` for `i ↦ star (d (f i))`. Here `c` is integral (`hc`) and `f` is any change
of indices. -/
lemma star_mem_weightedTranslations {ι X : Type*} {c : 𝔸f E} (hc : c ∈ Ô E) {d x : ι → 𝔸f E}
    (hx : x ∈ weightedTranslations q d) (f : X → ι) :
    (fun i : X ↦ c * star (x (f i))) ∈ weightedTranslations q fun i : X ↦ star (d (f i)) := by
  refine mem_weightedTranslations.2 fun i w hw ↦ ?_
  calc v (star (d (f i)) w) * v ((c * star (x (f i))) w)
      = v (c w) * v ((d (f i) * x (f i)) (star w)) := by simp [mul_left_comm]
    _ ≤ 1 := mul_le_one' (mem_Ô.1 hc w) (hx (f i) (star w) (by simpa using hw))

end Denominators


variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {q : ℕ} {g : Gf E n}
  {d : 𝔸f E} {x : n → 𝔸f E}

/-- An element `g` of the finite adelic unitary group that is integral away from `q` preserves the
group of vectors `x` with `d x` integral away from `q`. -/
lemma mulVec_mem_translations (hg : g ∈ localLevel n {w : FinPlace E | ↑q ∉ w.asIdeal})
    (hx : x ∈ translations n q d) : (g : Matrix n n (𝔸f E)) *ᵥ x ∈ translations n q d := by
  let M : Matrix n n (𝔸f E) := g
  have h_cols : M *ᵥ x = ∑ j : n, fun i : n ↦ M i j * x j :=
    funext fun i ↦ by rw [Finset.sum_apply, mulVec, dotProduct]
  rw [h_cols]
  refine sum_mem fun j _ i w hw ↦ ?_
  calc v ((d * (M i j * x j)) w)
    _ = v (M i j w) * v ((d * x j) w) := by rw [mul_left_comm, finAdele_mul_apply, map_mul]
    _ ≤ 1 := mul_le_one' ((hg w hw).isIntMatrix i j) (hx j w hw)

omit [Fintype n] [DecidableEq n] in
/-- If `d` is an integral adele and `x` lies in the standard lattice of integral vectors, then
`d x` is integral away from `q`. -/
lemma mem_translations_of_mem_stdLattice (hd : d ∈ Ô E) (hx : x ∈ stdLattice E n) :
    x ∈ translations n q d :=
  fun i w _ ↦ mem_Ô.1 (mul_mem hd (hx i)) w

variable [WeilData E]

/-- Let `g` in the finite adelic unitary group `Gf E n` be integral away from `q`, let `d` be an
integral adele, and let `d x` be integral away from `q`. Then `V.ω (1, g)`, with archimedean
component `1`, takes the translate of the vacuum by `x` to a finite combination of translates by
vectors `y` with `d y` integral away from `q`. The coefficients are integral away from `q`. If `bounded`
holds, which forces `q = 1`, the absolute sum of their images under any automorphism of `ℂ` is at
most `1`. -/
lemma isAdmissibleCombination_weil_of_mem_localLevel {s : n → ℤˣ} (V : Space E n s) {bounded : Prop}
    (hg : g ∈ localLevel n {w : FinPlace E | ↑q ∉ w.asIdeal}) (hd : d ∈ Ô E)
    (hx : x ∈ translations n q d) (hbounded : bounded → q = 1) :
    IsAdmissibleCombination (fun y : n → 𝔸f E ↦ V.finHeisenbergOp y V.vacElem) (translations n q d)
      q 1 bounded 1 (V.ω (1, g) (V.finHeisenbergOp x V.vacElem)) := by
  have h_mem (z : n → 𝔸f E) (hz : z ∈ stdLattice E n) :
      (g : Matrix n n (𝔸f E)) *ᵥ (x + z) ∈ translations n q d :=
    mulVec_mem_translations hg (add_mem hx (mem_translations_of_mem_stdLattice hd hz))
  -- The coefficients are roots of unity times `(finMultiplier g⁻¹)⁻¹`, a unit away from `q`.
  have h_coeff : finMultiplier g / (‖finMultiplier g‖ : ℂ) ^ 2 = (finMultiplier g⁻¹)⁻¹ := by
    rw [finMultiplier_inv, ← Complex.mul_conj', div_mul_cancel_left₀ (finMultiplier_ne_zero g)]
  have h_int :
      ((1 : ℕ) : ℂ) * (finMultiplier g / (‖finMultiplier g‖ : ℂ) ^ 2) ∈ integralAway q := by
    intro p _ hp ι
    rw [Nat.cast_one, one_mul, h_coeff, map_inv₀, norm_inv, Parameters.norm_finMultiplier_eq_one
      (localLevel_le_integralAbove_of_coprime hp (inv_mem hg)), inv_one]
  -- If `q = 1` then `g` is integral at all places, so its multiplier is `1`.
  have h_size (h_p : bounded) (σ : ℂ ≃+* ℂ) : ‖σ (finMultiplier g)‖ ≤ 1 := by
    have hg_int : g ∈ stdLevel E n :=
      mem_stdLevel_iff.2 fun w ↦ hg w (by simp [hbounded h_p, Ideal.one_notMem])
    simp [finMultiplier_eq_one_of_mem hg_int]
  simpa only [one_smul] using
    isAdmissibleCombination_weil_vacElem V (mul_one (finMultiplier g)) h_mem h_int h_size

/-- The product `arrowProduct` of the translates by `t₁` and `t₂` of the vacua of
`Hom(V, V')` and `Hom(V', V'')` is a root of unity times a translate of the vacuum of
`Hom(V', V⁻ ⊕ V'')`, where `V⁻ ⊕ V''` is `flipSum V V''`. If `star β` times each of the two
translations is integral away from `q`, then the joined translation `z` becomes integral away from
`q` after multiplication by `β` on the block of `V⁻` and by `star β` on the block of `V''`
(`selfOrConj β`). -/
noncomputable def arrowTranslation {ι ι' ι'' : Type} (t₁ : ι' × ι → 𝔸f E) (t₂ : ι'' × ι' → 𝔸f E) :
    (ι ⊕ ι'') × ι' → 𝔸f E
  | (.inl a, l) => -(normNegOne (E := E) : 𝔸f E) * star (t₁ (l, a))
  | (.inr b, l) => t₂ (b, l)

/-- The inverse square of the semicharacter of the first translation block of `z`. -/
noncomputable def arrowTranslationPhase {ι ι' ι'' : Type} [Fintype ι] [Fintype ι']
    (z : (ι ⊕ ι'') × ι' → 𝔸f E) : ℂ :=
  (stdLattice.semichar (fun i : ι' × ι ↦ z (.inl i.2, i.1)) ^ 2)⁻¹

/-- The product of the translated vacua is `ζ` times the vacuum translated by
`z = arrowTranslation t₁ t₂`, where `ζ = arrowTranslationPhase z` is a root of unity. -/
lemma arrowTranslation_spec {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι'']
    {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ}
    (V : Space E ι ε) (V' : Space E ι' ε') (V'' : Space E ι'' ε'') {β : Ô E} {t₁ : ι' × ι → 𝔸f E}
    {t₂ : ι'' × ι' → 𝔸f E} (ht₁ : t₁ ∈ translations (ι' × ι) q (star (β : 𝔸f E)))
    (ht₂ : t₂ ∈ translations (ι'' × ι') q (star (β : 𝔸f E))) :
    let z := arrowTranslation t₁ t₂
    let ζ := arrowTranslationPhase z
    IsOfFinOrder ζ ∧ z ∈ weightedTranslations q (fun i : (ι ⊕ ι'') × ι' ↦ selfOrConj β i.1) ∧
        arrowProduct ((V.hom V').finHeisenbergOp t₁ (V.hom V').vacElem)
            ((V'.hom V'').finHeisenbergOp t₂ (V'.hom V'').vacElem) =
          ζ • (V'.hom (flipSum V V'')).finHeisenbergOp z (V'.hom (flipSum V V'')).vacElem := by
  -- The first block of `z` is `-c` times the adjoint of `t₁`, where `c` has norm `-1`; the second
  -- block is `t₂`.
  let c : 𝔸f E := normNegOne (E := E)
  let z := arrowTranslation t₁ t₂
  have hz_mem : z ∈ weightedTranslations q fun i : (ι ⊕ ι'') × ι' ↦ selfOrConj β i.1 := by
    rintro ⟨a | b, l⟩
    · have hc_mem : -c ∈ Ô E := neg_mem (SetLike.coe_mem (normNegOne (E := E) : Ô E))
      simpa [selfOrConj, z, arrowTranslation, c] using star_mem_weightedTranslations hc_mem ht₁ id (l, a)
    · simpa [selfOrConj, z, arrowTranslation] using ht₂ (b, l)
  have hz_source : (fun i : ι' × ι ↦ c * star (z (.inl i.2, i.1))) = t₁ := by
    funext i
    calc c * star (-c * star (t₁ i)) = -(star c * c) * t₁ i := by
          rw [star_mul', star_neg, star_star]
          ring
      _ = t₁ i := by rw [star_normNegOne_mul_self, neg_neg, one_mul]
  let ζ := (arrowTranslationPhase z)⁻¹
  have hζ : IsOfFinOrder ζ := by
    simpa [ζ, arrowTranslationPhase] using (stdLattice.isOfFinOrder_semichar
      (fun i : ι' × ι ↦ z (.inl i.2, i.1))).pow (n := 2)
  have h_split : (V'.hom (flipSum V V'')).finHeisenbergOp z (V'.hom (flipSum V V'')).vacElem =
      ζ • arrowProduct ((V.hom V').finHeisenbergOp t₁ (V.hom V').vacElem)
        ((V'.hom V'').finHeisenbergOp t₂ (V'.hom V'').vacElem) := by
    rw [← arrowProduct_vacElem, finHeisenbergOp_arrowProduct, hz_source]
    simp only [ζ, arrowTranslationPhase, inv_inv, z, arrowTranslation]
  have h_phase : arrowTranslationPhase z = ζ⁻¹ := by simp [ζ]
  refine ⟨?_, hz_mem, ?_⟩
  · rw [h_phase]
    exact invMonoidHom.isOfFinOrder hζ
  · rw [h_phase, h_split, inv_smul_smul₀ hζ.isUnit.ne_zero]

/-- The product of two adjacent theta data has the joined denominator
condition. Its coefficient denominator is the product of the individual
denominators, and its coefficient bound is the product of the individual
bounds. -/
theorem isAdmissibleCombination_arrowProduct
    {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι'']
    {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ}
    {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''}
    {β : Ô E} {d₁ d₂ : ℕ} {bounded : Prop} {B₁ B₂ : ℝ}
    {f : 𝒮 (V.hom V')} {f' : 𝒮 (V'.hom V'')}
    (h₁ : IsAdmissibleCombination
      (fun t ↦ (V.hom V').finHeisenbergOp t (V.hom V').vacElem)
      (translations (ι' × ι) q (star (β : 𝔸f E))) q d₁ bounded B₁ f)
    (h₂ : IsAdmissibleCombination
      (fun t ↦ (V'.hom V'').finHeisenbergOp t (V'.hom V'').vacElem)
      (translations (ι'' × ι') q (star (β : 𝔸f E))) q d₂ bounded B₂ f') :
    IsAdmissibleCombination
      (fun t ↦ (V'.hom (flipSum V V'')).finHeisenbergOp t (V'.hom (flipSum V V'')).vacElem)
      (weightedTranslations q fun t : (ι ⊕ ι'') × ι' ↦ selfOrConj β t.1)
      q (d₁ * d₂) bounded (B₁ * |B₂|) (arrowProduct f f') := by
  refine (h₁.map_bilinear arrowProduct.toLinearMap₁₂ h₂).of_eq_isOfFinOrder_smul
    (fun _ ⟨hx, hx'⟩ ↦ ?_)
  obtain ⟨hζ, hz, heq⟩ := arrowTranslation_spec V V' V'' hx hx'
  exact ⟨_, hζ, _, hz, heq⟩

end ThetaLift.Seesaw

end
