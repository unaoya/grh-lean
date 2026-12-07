module

public import KeyTheorems.GoodTwists.AuxiliaryHecke.AuxiliaryNormFamily

/-!
# Clearing denominators using the top coefficient at auxiliary places

Use the first-order norm family to show that the top coefficient of a Ribet polynomial
clears the denominator of the projection to the lifts. The congruence indicator restricts
the polynomial to the Hecke systems congruent to the given system.

## Relation to the literature

Source: new. The top coefficient of a Ribet polynomial clears the denominator of the projection to
the lifts; shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace GoodTwists.Patching
end GoodTwists.Patching
namespace Selmer.Patching.BaseLevel
end Selmer.Patching.BaseLevel

@[expose] public section


open Rows

open GoodTwists

open Pi Fintype Polynomial Nat Group Submodule ComplexOrder

attribute [local instance low] Fintype.ofFinite

attribute [local instance 1100] RingHomClass.toAddMonoidHomClass MonoidHomClass.toMulHomClass

namespace GoodTwists
namespace Patching
open AutomorphicForm.Patching Selmer.Patching
end GoodTwists.Patching
namespace Selmer.Patching.BaseLevel
open Patching
end Selmer.Patching.BaseLevel
namespace GoodTwists.Patching
end Patching
end GoodTwists

namespace GoodTwists
namespace Patching
section  -- declarations of `Patching.BaseLevel`
open Selmer.Patching.BaseLevel
open AutomorphicForm.Patching Selmer.Patching
open Selmer.Patching.BaseLevel

variable {p : ℕ} [ThePrime p] [PadicIso p] {E : Type} [Field E] [CMType E]
  [Algebra E Ω] {n : Type} [Fintype n] [DecidableEq n]
  [Nonempty n] {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] [DecidableEq J] {ν c : ℕ}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (p ^ ν)) {N : Isotypic V κ → GalRep p E n}
  [V.IsStd] [WeilData E] {a : Gal(Ω/E) →* EllAdicIntegers}

section

omit [Nonempty n] [V.IsStd] [WeilData E]

/-! ### From the top coefficient to the denominator -/

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
omit [DecidableEq J] [Fintype J] in
/-- For `A` and `δ₀` in the Hecke algebra, an integral scalar `n₀` and the constant `c` of the base
data, `δ₀ - n₀` divides `(c² A δ₀) ^ k - (n₀ c²) ^ k A ^ k` in the Hecke algebra. -/
lemma _root_.Selmer.Patching.BaseLevel.sub_dvd_pow_sub_smul_pow [Finite J]
    (A δ₀ : D.heckeAlgebra Q.place) (n₀ : EllAdicIntegers) (k : ℕ) :
    δ₀ - algebraMap EllAdicIntegers (D.heckeAlgebra Q.place) n₀ ∣
      (c ^ 2 • (A * δ₀)) ^ k - (n₀ * c ^ 2) ^ k • A ^ k := by
  have h_base : c ^ 2 • (A * δ₀) - (n₀ * c ^ 2) • A =
      (δ₀ - algebraMap EllAdicIntegers (D.heckeAlgebra Q.place) n₀) * c ^ 2 • A := by
    simp only [Algebra.smul_def, map_mul, map_pow, map_natCast, eq_natCast]
    ring
  rw [← _root_.smul_pow]
  exact (Dvd.intro _ h_base.symm).trans (sub_dvd_pow_sub_pow ..)

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
omit [DecidableEq J] [Fintype J] in
set_option synthInstance.maxHeartbeats 200000 in
/-- Let `A`, `δ₀` and `s` be in the Hecke algebra, which acts on forms through `heckeAction`, and
let `c` be the common multiple of the stabiliser orders in the base data `D`. If `δ₀ y = n₀ y` for
a form `y`, then `(c² A δ₀) ^ i s y = (n₀ c²) ^ i A ^ i s y`. -/
lemma _root_.Selmer.Patching.BaseLevel.heckeAction_pow_apply [Finite J]
    {A δ₀ : D.heckeAlgebra Q.place} {n₀ : EllAdicIntegers}
    {y : D.FormOfLevel Q.place} (hy : (heckeAction δ₀).val y = n₀ • y) (i : ℕ)
    (s : D.heckeAlgebra Q.place) :
    (heckeAction ((c ^ 2 • (A * δ₀)) ^ i * s)).val y =
      (n₀ * c ^ 2) ^ i • (heckeAction (A ^ i * s)).val y := by
  obtain ⟨v, hv⟩ := sub_dvd_pow_sub_smul_pow Q A δ₀ n₀ i
  have split : (c ^ 2 • (A * δ₀)) ^ i * s = (n₀ * c ^ 2) ^ i • (A ^ i * s) +
      v * s * (δ₀ - algebraMap _ _ n₀) := by
    rw [eq_add_of_sub_eq hv]
    simp only [Algebra.smul_def]
    ring
  have kill : (heckeAction (v * s * (δ₀ - algebraMap _ _ n₀))).1 y = 0 := by
    simp [map_mul, hy, Algebra.algebraMap_eq_smul_one]
  rw [split, map_add, map_smul, AddMemClass.coe_add, LinearMap.add_apply, kill, add_zero]
  rfl

end

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
omit [Nonempty n] [V.IsStd] [WeilData E] in
set_option synthInstance.maxHeartbeats 200000 in
/-- Assume that the auxiliary places are off the level of `D`. Let `Nm` be the sum of the action
`residueRep` of the finite group `∏ GL_n(𝔽_{w j})` and `δ = c² A δ₀`, with `A`, `δ₀` in the Hecke
algebra. If the forms `u`, `l`, `y` satisfy `Nm u = d c l` and `A δ₀ l = n₀ A y`, then
`Nm δ s u = n₀ c² d c A s y` for all `s` in the Hecke algebra. -/
lemma _root_.Selmer.Patching.BaseLevel.norm_mul_heckeAction_apply (hQ : ∀ j : J, D.IsOffLevel (ℓ := p) ![] (Q.place j))
    {A δ₀ : D.heckeAlgebra Q.place} {n₀ : EllAdicIntegers} {u l y : D.FormOfLevel Q.place} {d : ℕ}
    (hu : (∑ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q g).val u =
      d • c • l)
    (h_proj : (heckeAction (A * δ₀)).val l = n₀ • (heckeAction A).val y)
    (s : D.heckeAlgebra Q.place) :
    ((∑ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q g) *
        heckeAction (c ^ 2 • (A * δ₀) * s)).val u =
      (n₀ * c ^ 2) • d • c • (heckeAction (A * s)).val y := by
  have comm : Commute (heckeAction (c ^ 2 • (A * δ₀) * s)) (∑ g, D.residueRep Q g) :=
    .sum_right _ _ _ fun g _ ↦ commute_heckeAction_residueRep Q hQ _ g
  calc ((∑ g, D.residueRep Q g) * heckeAction (c ^ 2 • (A * δ₀) * s)).1 u
      = (heckeAction (c ^ 2 • (A * δ₀) * s)).1 (d • c • l) := by
        rw [← comm.eq, integralEnd_mul_apply, hu]
    _ = d • c • c ^ 2 • (heckeAction s).1 ((heckeAction (A * δ₀)).1 l) := by
        rw [map_nsmul, map_nsmul, smul_mul_assoc, mul_comm _ s, map_nsmul, map_mul _ s,
          AddSubmonoidClass.coe_nsmul, LinearMap.smul_apply, integralEnd_mul_apply]
    _ = d • c • c ^ 2 • n₀ • (heckeAction (A * s)).1 y := by
        rw [h_proj, LinearMap.map_smul_of_tower, mul_comm A, map_mul, integralEnd_mul_apply]
    _ = (n₀ * c ^ 2) • d • c • (heckeAction (A * s)).1 y := by
        simp only [← cast_smul_eq_nsmul EllAdicIntegers, smul_smul]
        push_cast
        ring_nf

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
omit [Nonempty n] [V.IsStd] [WeilData E] in
open Finset in
/-- In the sum over subsets, the term indexed by `univ` supplies the norm at the top coefficient.
Assume that the auxiliary places are off the level of `D`, whose common multiple of stabiliser orders is `c`. Let `Nm` be the sum of `residueRep`,
`δ = c² A δ₀`, and let `Y ∅ = δ ^ i`. If `Nm u = d c l`, `A δ₀ l = n₀ A y`, `δ₀ y = n₀ y` and the
Hecke elements `coef S` kill `y` for `S ≠ J`, then `∑ S, Y Sᶜ Nm δ (coef S)` sends `u` to
`(n₀ c²) ^ (i + 1) d c A ^ (i + 1) (coef J) y`. -/
lemma _root_.Selmer.Patching.BaseLevel.sum_mul_residueRep_apply_eq_smul (h_offLevel : ∀ j : J, D.IsOffLevel (ℓ := p) ![] (Q.place j))
    {A δ₀ : D.heckeAlgebra Q.place} {n₀ : EllAdicIntegers} {u l y : D.FormOfLevel Q.place}
    {d i : ℕ}
    (hu : (∑ g : (j : J) → GL (Fin (Fintype.card n)) (ResField (Q.place j)),
      D.residueRep Q g).val u = d • c • l)
    (h_proj : (heckeAction (A * δ₀)).val l = n₀ • (heckeAction A).val y)
    (h_lift : (heckeAction δ₀).val y = n₀ • y) {Y : Finset J → D.integralEnd Q.place}
    (Y_empty : Y ∅ = heckeAction (c ^ 2 • (A * δ₀)) ^ i) {coef : Finset J → D.heckeAlgebra Q.place}
    (h_low : ∀ S : Finset J, S ≠ univ → (heckeAction (coef S)).val y = 0) :
    (∑ S : Finset J, Y Sᶜ *
        ((∑ g : (j : J) → GL (Fin (Fintype.card n)) (ResField (Q.place j)), D.residueRep Q g) *
          heckeAction (c ^ 2 • (A * δ₀) * coef S))).val u =
      (n₀ * c ^ 2) ^ (i + 1) • d • c • (heckeAction (A ^ (i + 1) * coef univ)).val y := by
  let δ : D.heckeAlgebra Q.place := c ^ 2 • (A * δ₀)
  let n₁ : EllAdicIntegers := n₀ * c ^ 2
  have term (S : Finset J) :
      (Y Sᶜ * ((∑ g, D.residueRep Q g) * heckeAction (δ * coef S))).1 u =
        n₁ • d • c • (Y Sᶜ).1 ((heckeAction (A * coef S)).1 y) := by
    rw [integralEnd_mul_apply, norm_mul_heckeAction_apply Q h_offLevel hu h_proj,
      LinearMap.map_smul_of_tower, map_nsmul, map_nsmul]
  -- `Y ∅ = δ ^ i` acts as `(n₁ A) ^ i` on `y`.
  have on_y : (Y ∅).1 ((heckeAction (A * coef univ)).1 y) =
      n₁ ^ i • (heckeAction (A ^ (i + 1) * coef univ)).1 y := by
    rw [Y_empty, _root_.pow_succ A, mul_assoc, ← heckeAction_pow_apply Q h_lift,
      map_mul _ (δ ^ i), map_pow, integralEnd_mul_apply]
  have lower_zero (S : Finset J) (_ : S ∈ univ) (hS : S ≠ univ) :
      (Y Sᶜ * ((∑ g, D.residueRep Q g) * heckeAction (δ * coef S))).1 u = 0 := by
    rw [term, map_mul, integralEnd_mul_apply, h_low S hS]
    simp only [map_zero, smul_zero]
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply,
    sum_eq_single_of_mem univ (mem_univ _) lower_zero]
  calc _ = n₁ • d • c • (Y ∅).1 ((heckeAction (A * coef univ)).1 y) := by rw [term, compl_univ]
    _ = n₁ • d • c • n₁ ^ i • (heckeAction (A ^ (i + 1) * coef univ)).1 y := by rw [on_y]
    _ = n₁ ^ (i + 1) • d • c • (heckeAction (A ^ (i + 1) * coef univ)).1 y := by
      rw [smul_comm c, smul_comm d, smul_smul, ← _root_.pow_succ']

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
open Finset in
set_option synthInstance.maxHeartbeats 200000 in
omit [DecidableEq J] in
/-- The top coefficient `𝒟_J` clears denominators. Assume that the places `Q.place j` are off the
level of `D`, and `N x` is the twist of `x.galRep` by a character `a` that is trivial at the tame
generators. Let `c` be the common multiple of the stabiliser orders in `D`, let `p ^ ν` divide
`q - 1` at each place (part of `Q`), and let `𝔞 ⊆ 𝕋[α]` be the ideal `tiedIdeal` over the Hecke
algebra `𝕋`, generated by the `p ^ ν tr[g]` and `tr[(γ j - 1 - α j (φ j - 1) H j (φ j)) g]` for the
tame generators `γ j` and Frobenius elements `φ j`, where `g` runs over the Galois group and
`tr[g]` is the function `x ↦ tr (N x g)`. Let `𝒟 ∈ 𝕋[α]`, with coefficients `𝒟_S` at
`∏_{j ∈ S} α j`, satisfy `(δ₀ - n₀) 𝒟 ∈ 𝔞`, and suppose that at each `Q.place j`, with residue
field of order `q`, the Hecke polynomial of every system of base level where `A δ₀` does not vanish
is, after scaling by `1 / a(φ j)`, a chain of roots `1, q, …, q ^ (t - 1)`, with `t ≠ 0`, times a
divisor of `H j` (`HasRootChain`). Let `l` be a form of base level with `d l` integral, and let `y`
satisfy `A δ₀ l = n₀ A y`, `δ₀ y = n₀ y` and `𝒟_S y = 0` for `S ≠ J`. If `2 n! (n₀ c²) ^ i₀`
divides `p ^ ν`, where `i₀ = #J + 1`, then `d c A ^ i₀ 𝒟_J y` is integral. In the application `𝒟`
is Ribet's element, `A` is the indicator function of the congruent systems (so `A ^ i₀ = A`), and
`y` is the projection of `l` to the lifts. -/
theorem _root_.Selmer.Patching.BaseLevel.smul_top_coeff_mem_ellIntegralForm (hQ : ∀ j : J, D.IsOffLevel (ℓ := p) ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    {H : J → EllAdicIntegers[X]} {t : ℕ} (ht : t ≠ 0) (A δ₀ : D.heckeAlgebra Q.place)
    (n₀ : EllAdicIntegers)
    (h_chain : ∀ (j : J) (x : D.Eigensystem Q.place), x.val ∈ D.Eigensystem ![] →
      (A * δ₀).val x ≠ 0 →
      HasRootChain (x.val.heckePolyAt (Q.place j)) ((H j).map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t)
    (h_dvd : (2 * (Fintype.card n)! : ℕ) * (n₀ * c ^ 2) ^ (Fintype.card J + 1) ∣ p ^ ν)
    {𝒟 : MvPolynomial J (D.heckeAlgebra Q.place)}
    (h𝒟 : .C (δ₀ - algebraMap EllAdicIntegers (D.heckeAlgebra Q.place) n₀) * 𝒟 ∈ tiedIdeal Q hN H)
    {l y : D.FormOfLevel Q.place} (hl : l.val ∈ D.FormOfLevel ![]) {d : ℕ}
    (hd : d • l.val ∈ EllIntegralForm)
    (h_proj : (heckeAction (A * δ₀)).val l = n₀ • (heckeAction A).val y)
    (h_lift : (heckeAction δ₀).val y = n₀ • y)
    (h_low : ∀ S : Finset J, S ≠ univ →
      (heckeAction (𝒟.coeff (∑ j ∈ S, .single j 1))).val y = 0) :
    d • c • ((heckeAction (A ^ (Fintype.card J + 1) * 𝒟.coeff (∑ j : J, .single j 1))).val y :
      V.AlgebraicForm κ) ∈ EllIntegralForm := by
  let : DecidableEq J := Classical.decEq J
  -- Put `δ = c² A δ₀`, `n₁ = n₀ c²` and `i₀ = i + 1`, and let `G` be the coefficient of `∏ α j` in
  -- `𝒩 𝒟`. Modulo `p ^ ν / (2 n!)`, a multiple of `n₁ ^ i₀`, we have
  -- `n₁ ^ i₀ A ^ i₀ G ≡ δ ^ i₀ G = (δ ^ i 𝒩) (δ 𝒟) ≡ ∑ Y Sᶜ Nm δ 𝒟_S`. Apply both sides to
  -- the integral form `u = Ψ (d l)`, whose norm is `d c l`, and cancel `n₁ ^ i₀`.
  set i : ℕ := Fintype.card J
  let δ : D.heckeAlgebra Q.place := c ^ 2 • (A * δ₀)
  let n₁ : EllAdicIntegers := n₀ * c ^ 2
  let coef (S : Finset J) : D.heckeAlgebra Q.place := 𝒟.coeff (∑ j ∈ S, .single j 1)
  obtain ⟨μ', hμ'⟩ := h_dvd
  have modulus : (2 * (Fintype.card n)! : ℕ) * (n₁ ^ (i + 1) * μ') = (p ^ ν : ℕ) := by
    rw [← mul_assoc, cast_pow, hμ']
  let σ := Ideal.Quotient.mk (scalarReductionIdeal (D.integralEnd Q.place) (n₁ ^ (i + 1) * μ'))
  obtain ⟨hσ, ker⟩ : IsReductionMod σ (p ^ ν) (2 * (Fintype.card n)!) ∧ _ :=
    scalarReduction_spec modulus (isSMulRegular_integralEnd (D := D) Q (by positivity))
  -- The family `𝒩` kills `𝔞` under `σ`, with `δ ^ i 𝒩 S ≡ Y S Nm` and `Y ∅ = δ ^ i`.
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : D.integralEnd Q.place, ∑ g,
    D.residueRep Q g⁻¹ * Ψ * D.residueRep Q g = c :=
    exists_higman_operator hQ (.id _) Function.injective_id
  obtain ⟨𝒩, Y, comm, -, tied, factor, Y_empty⟩ :=
    exists_deformed_norm_family_of_higman Q hQ hN ha ht (A * δ₀) h_chain hσ hΨ
  rw [← map_nsmul] at factor Y_empty
  let G : D.integralEnd Q.place := ∑ S, 𝒩 Sᶜ * heckeAction (coef S)
  let G' : D.integralEnd Q.place := ∑ S, Y Sᶜ * ((∑ g, D.residueRep Q g) * heckeAction (δ * coef S))
  have mul_G (s : D.heckeAlgebra Q.place) : heckeAction s * G =
      ∑ S, 𝒩 Sᶜ * heckeAction ((.C s * 𝒟).coeff (∑ j ∈ S, .single j 1)) := by
    simp only [G, coef, mul_sum, MvPolynomial.coeff_C_mul, map_mul, ← mul_assoc, (comm _ _).eq]
  have congr_ideal : σ (n₁ ^ (i + 1) • (heckeAction (A ^ (i + 1)) * G)) =
      σ (heckeAction δ ^ (i + 1) * G) := by
    obtain ⟨v, hv⟩ := sub_dvd_pow_sub_smul_pow Q A δ₀ n₀ (i + 1)
    have mem : .C (δ ^ (i + 1) - n₁ ^ (i + 1) • A ^ (i + 1)) * 𝒟 ∈ tiedIdeal Q hN H := by
      rw [hv, mul_comm _ v, map_mul, mul_assoc]
      exact Ideal.mul_mem_left _ _ h𝒟
    have kill : σ (heckeAction (δ ^ (i + 1) - n₁ ^ (i + 1) • A ^ (i + 1)) * G) = 0 := by
      rw [mul_G, tied _ mem]
    rw [map_sub, sub_mul, map_sub, sub_eq_zero, map_smul, smul_mul_assoc, map_pow _ δ] at kill
    exact kill.symm
  have congr_factor : σ (heckeAction δ ^ (i + 1) * G) = σ G' := by
    rw [mul_sum, map_sum, map_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    calc σ (heckeAction δ ^ (i + 1) * (𝒩 Sᶜ * heckeAction (coef S)))
        = σ (heckeAction δ ^ i * 𝒩 Sᶜ * heckeAction (δ * coef S)) := by
          apply congrArg σ
          rw [pow_succ, map_mul _ δ, mul_assoc, ← mul_assoc (heckeAction δ), (comm δ Sᶜ).eq]
          simp only [mul_assoc]
      _ = σ (Y Sᶜ * ((∑ g, D.residueRep Q g) * heckeAction (δ * coef S))) := by
          rw [σ.map_mul, factor, ← σ.map_mul, mul_assoc]
  obtain ⟨W, hW⟩ := ker _ _ (congr_ideal.trans congr_factor)
  let u : D.FormOfLevel Q.place := Ψ.1 (d • l)
  have norm_u : (∑ g, D.residueRep Q g).1 u = d • c • l := by
    rw [← integralEnd_mul_apply, map_nsmul, norm_apply_eq_smul_spec Q hΨ l hl]
  -- Only the term for `S = J` remains.
  have top : G'.1 u = n₁ ^ (i + 1) • d • c • (heckeAction (A ^ (i + 1) * coef univ)).1 y :=
    sum_mul_residueRep_apply_eq_smul Q hQ norm_u h_proj h_lift Y_empty h_low
  have n₁_ne : algebraMap EllAdicIntegers ℂ (n₁ ^ (i + 1)) ≠ 0 := fun h ↦ by
    simpa [n₁, h, (Fact.out : p.Prime).ne_zero] using congrArg (algebraMap EllAdicIntegers ℂ) hμ'
  have integral : d • c • (heckeAction (A ^ (i + 1) * coef univ)).1 y =
      (heckeAction (A ^ (i + 1)) * G - μ' • W).1 u := by
    refine smul_right_injective _ n₁_ne ?_
    simp only [algebraMap_smul]
    rw [← top, ← sub_sub_cancel (n₁ ^ (i + 1) • _) G', hW, mul_smul, ← smul_sub, SetLike.val_smul,
      LinearMap.smul_apply]
  change (d • c • (heckeAction (A ^ (i + 1) * coef univ)).1 y).1 ∈ EllIntegralForm
  rw [integral]
  exact (heckeAction (A ^ (i + 1)) * G - μ' • W).2 u (Ψ.2 (d • l) hd)

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
omit [Fintype J] [DecidableEq J] in
/-- If `f` multiplies every `β i` into the ideal `I`, it multiplies
`∏ k, (value k - β (g k)) - ∏ k, value k` into `I`: that difference lies in the ideal spanned by
the `β i`. -/
private lemma _root_.Selmer.Patching.BaseLevel.C_prod_sub_prod_mul_mem {R : Type*} [CommRing R] {ι K : Type*} [Fintype K]
    {I : Ideal (MvPolynomial J R)} {f : MvPolynomial J R} {β : ι → R}
    (hI : ∀ i : ι, .C (β i) * f ∈ I) (g : K → ι) (value : K → R) :
    .C (∏ k, (value k - β (g k)) - ∏ k, value k) * f ∈ I := by
  -- The elements that `f` multiplies into `I` form an ideal modulo which every `β i` is zero.
  suffices h_mem : ∏ k, (value k - β (g k)) - ∏ k, value k ∈ (I.colon {f}).comap MvPolynomial.C by
    simpa [Submodule.mem_colon_singleton] using h_mem
  have h_zero_mod (i : ι) : Ideal.Quotient.mk ((I.colon {f}).comap MvPolynomial.C) (β i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (by simpa [Submodule.mem_colon_singleton] using hI i)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simp [map_prod, h_zero_mod]

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
omit [Nonempty n] [DecidableEq J] [V.IsStd] [WeilData E] in
/-- A Hecke polynomial evaluated coefficientwise at each system. -/
noncomputable def _root_.Selmer.Patching.BaseLevel.heckePolynomialFamily : MvPolynomial J (D.heckeAlgebra Q.place) →ₐ[EllAdicIntegers]
    D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl p) :=
  AlgHom.pi fun x ↦
    MvPolynomial.mapAlgHom ((evalAlgHom _ _ x).comp (D.heckeAlgebra Q.place).val)

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
omit [DecidableEq J] in
/-- A representative in the tied ideal of the evaluated family `β * f` is the polynomial
`C β * f`, since evaluation at all systems determines each Hecke coefficient. -/
lemma _root_.Selmer.Patching.BaseLevel.C_mul_mem_tiedIdeal_of_eval_eq (hN : IsGalRepTwist N a) (H : J → EllAdicIntegers[X])
    {β : D.heckeAlgebra Q.place} {F f : MvPolynomial J (D.heckeAlgebra Q.place)}
    (hF : F ∈ tiedIdeal Q hN H)
    (h_at : ∀ x, heckePolynomialFamily Q F x =
      MvPolynomial.C (β.val x) * heckePolynomialFamily Q f x) :
    MvPolynomial.C β * f ∈ tiedIdeal Q hN H := by
  have h_eq : F = MvPolynomial.C β * f := by
    refine MvPolynomial.ext _ _ fun d ↦ Subtype.ext (funext fun x ↦ ?_)
    simpa [heckePolynomialFamily, MvPolynomial.coeff_map] using
      congrArg (·.coeff d) (h_at x)
  rwa [← h_eq]

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
omit [DecidableEq J] in
open Function Finset Selmer in
/-- A trace ideal (`IsTraceIdeal`) is a module `𝒥` of families of polynomials, one for each system,
over an algebra `S` that contains the variables `α j` and the coefficients of the characteristic
polynomials of the `N x`, such that `𝒥` contains, for all `g` in the Galois group, the families
`x ↦ p ^ ν tr (N x g)` and the tied relations `tr[(γ j - 1 - α j (φ j - 1) H j (φ j)) g]` for the
tame generators `γ j` and Frobenius elements `φ j`. A common Ribet element (`IsCommonRibetElement`)
for the `δ i` is an `f ∈ S` that multiplies every `δ i` into `𝒥` and has no term below `∏ α j` on
`𝓧`, where the `δ i` lie in `S` and vanish on `𝓧`; `r` is its coefficient of `∏ α j` at `π`.

Let `N x` be the twist of `x.galRep` by the character `a` (`hN`), let `m` be any fixed scalar in
`PadicAlgCl p`, and suppose that every trace ideal has a common Ribet element with
`v (m r) ≤ bound`, where `v = ellVal`. Then each `δ i` is the function of some `β i` of the Hecke
algebra `𝕋`, and one polynomial `f` over `𝕋` multiplies every `β i` into `tiedIdeal`, the ideal of
`𝕋[α]` spanned by the same two kinds of traces. On `𝓧` the `δ i` and the coefficients of `f` below
`∏ α j` vanish, and the top coefficient of `f` at `π` satisfies the same bound. -/
lemma _root_.Selmer.Patching.BaseLevel.exists_heckeAlgebra_ribetElement (hN : IsGalRepTwist N a) {ι : Type}
    (δ : ι → D.Eigensystem Q.place → PadicAlgCl p)
    (𝓧 : Set (D.Eigensystem Q.place)) (π : 𝓧) (H : J → EllAdicIntegers[X]) {m : PadicAlgCl p}
    {bound : ENNReal}
    (h_ribet :
      ∀ (S : Subalgebra EllAdicIntegers (D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl p)))
      (𝒥 : Submodule S (D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl p))),
      IsTraceIdeal (S := S) (Y := D.Eigensystem Q.place) 𝒥
        (fun (x : D.Eigensystem Q.place) (σ : Gal(Ω/E)) ↦ (N x σ).val)
        (p ^ ν : EllAdicIntegers) (fun (j : J) ↦ (Q.frobData j).isPlaceOver.tameGenerator)
        (fun (j : J) ↦ (Q.frobData j).frob) (fun (j : J) ↦ j) H →
      ∃ r : PadicAlgCl p, IsCommonRibetElement 𝒥 δ π r ∧ ellVal (m * r) ≤ bound) :
    ∃ (β : ι → D.heckeAlgebra Q.place) (f : MvPolynomial J (D.heckeAlgebra Q.place)),
      (∀ i : ι, (β i).val = δ i) ∧
      (∀ i : ι, .C (β i) * f ∈ tiedIdeal Q hN H) ∧
      (∀ (i : ι) (x : D.Eigensystem Q.place), x ∈ 𝓧 → δ i x = 0) ∧
      (∀ x ∈ 𝓧, ∀ d < ∑ j : J, Finsupp.single j 1, (f.coeff d).val x = 0) ∧
      ellVal (m * (f.coeff (∑ j : J, Finsupp.single j 1)).val π) ≤ bound := by
  -- Read polynomials over the Hecke algebra as families of polynomials, one for each system.
  let ψ : MvPolynomial J (D.heckeAlgebra Q.place) →ₐ[EllAdicIntegers]
      D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl p) := heckePolynomialFamily Q
  let 𝒥 : Submodule ψ.range (D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl p)) :=
    ⟨(tiedIdeal Q hN H).1.map ψ, by
      rintro ⟨_, s, rfl⟩ _ ⟨F, hF, rfl⟩
      exact ⟨s * F, smul_mem _ s hF, map_mul ..⟩⟩
  have h_ideal : IsTraceIdeal 𝒥 (fun (x : D.Eigensystem Q.place) (g : Gal(Ω/E)) ↦ (N x.1 g).1)
      (p ^ ν : EllAdicIntegers) (fun j : J ↦ (Q.frobData j).isPlaceOver.tameGenerator)
      (fun j : J ↦ (Q.frobData j).frob) (fun j : J ↦ j) H := by
    refine ⟨fun j ↦ ?_, fun g i ↦ ?_, fun g ↦ ?_, fun g j ↦ ?_⟩
    · exact ⟨.X j, by simp [ψ, heckePolynomialFamily, funext_iff]⟩
    · let val : D.heckeAlgebra Q.place :=
        ⟨fun x ↦ (N x.1 g).1.charpoly.coeff i, charpoly_coeff_mem_heckeAlgebra hN g i⟩
      exact ⟨.C val, by simp [ψ, heckePolynomialFamily, val, funext_iff]⟩
    · -- The images of the two kinds of generators of `tiedIdeal`.
      exact ⟨_, subset_span ⟨g, .inl rfl⟩,
        by simp [ψ, heckePolynomialFamily, traceElement, map_pow, Algebra.smul_def, funext_iff]⟩
    · exact ⟨_, subset_span ⟨g, .inr ⟨j, rfl⟩⟩,
        by simp [ψ, heckePolynomialFamily, traceElement, funext_iff]⟩
  obtain ⟨_, ⟨h_mem, h_zero, ⟨_, f, rfl⟩, hf_mem, h_low, rfl⟩, h_top⟩ :=
    h_ribet ψ.range 𝒥 h_ideal
  -- Each `δ i` is the constant coefficient of an element of `ψ.range`.
  have hβ_mem (i : ι) : δ i ∈ D.heckeAlgebra Q.place := by
    obtain ⟨F, hF⟩ := h_mem i
    have h_coeff : F.constantCoeff.val = δ i := funext fun x ↦ by
      simpa [ψ, heckePolynomialFamily] using congrArg MvPolynomial.constantCoeff (congrFun hF x)
    rw [← h_coeff]
    exact F.constantCoeff.property
  let β (i : ι) : D.heckeAlgebra Q.place := ⟨δ i, hβ_mem i⟩
  have h_mul_mem (i : ι) : .C (β i) * f ∈ tiedIdeal Q hN H := by
    obtain ⟨F, hF, hF_map⟩ := hf_mem i
    refine C_mul_mem_tiedIdeal_of_eval_eq Q hN H hF fun x ↦ ?_
    exact (congrFun hF_map x).trans (mul_comm _ _)
  exact ⟨β, f, fun _ ↦ rfl, h_mul_mem, fun i x hx ↦ h_zero i ⟨x, hx⟩,
    fun x hx ↦ h_low ⟨x, hx⟩, h_top⟩

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
omit [Nonempty n] in
open Finset Selmer in
/-- The top coefficient of the specified Ribet polynomial, restricted by the congruence indicator. -/
noncomputable def _root_.Selmer.Patching.BaseLevel.tiedTopCoefficient (hN : IsGalRepTwist N a)
    (h_int : ∀ (x : D.Eigensystem Q.place) (σ : Gal(Ω/E)) (i : ℕ),
      ‖(N x σ).val.charpoly.coeff i‖ ≤ 1)
    (π : D.Eigensystem Q.place) (f : MvPolynomial J (D.heckeAlgebra Q.place)) :
    D.heckeAlgebra Q.place :=
  let A : D.heckeAlgebra Q.place :=
    ⟨congruenceIndicator (N := N) π, congruenceIndicator_spec hN h_int π⟩
  A ^ (card J + 1) * f.coeff (∑ j : J, Finsupp.single j 1)

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
open Finset Selmer in
set_option synthInstance.maxHeartbeats 200000 in
omit [DecidableEq J] in
/-- The top coefficient of the given polynomial satisfies the valuation bound at `π` and
clears the denominator of the projection onto the lifted forms. -/
lemma _root_.Selmer.Patching.BaseLevel.tiedTopCoefficient_spec (hQ : ∀ j : J, D.IsOffLevel (ℓ := p) ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    {ι : Type} (δ : ι → D.Eigensystem Q.place → PadicAlgCl p)
    {K : Type} [Fintype K] (sel : K → ι) (liftValue : K → EllAdicIntegers)
    (𝓧 : Set (D.Eigensystem Q.place)) (π : 𝓧) (H : J → EllAdicIntegers[X]) {t : ℕ} (ht : t ≠ 0)
    (h_int : ∀ (x : D.Eigensystem Q.place) (σ : Gal(Ω/E)) (i : ℕ),
      ‖(N x σ).val.charpoly.coeff i‖ ≤ 1)
    (h_chain : ∀ (j : J) (x : D.Eigensystem Q.place), x.val ∈ D.Eigensystem ![] →
      ∏ k, (algebraMap EllAdicIntegers (PadicAlgCl p) (liftValue k) - δ (sel k) x) ≠ 0 →
      IsCongruent N x ((π : D.Eigensystem Q.place) : Isotypic V κ) →
      HasRootChain (x.val.heckePolyAt (Q.place j)) ((H j).map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t)
    (h_dvd : (2 * (card n)! : ℕ) * ((∏ k, liftValue k) * c ^ 2) ^ (card J + 1) ∣ p ^ ν)
    {m : PadicAlgCl p} {bound : ENNReal}
    (β : ι → D.heckeAlgebra Q.place) (f : MvPolynomial J (D.heckeAlgebra Q.place))
    (hβ : ∀ i, (β i).val = δ i) (hI : ∀ i, .C (β i) * f ∈ tiedIdeal Q hN H)
    (h_zero : ∀ (i : ι) (x : D.Eigensystem Q.place), x ∈ 𝓧 → δ i x = 0)
    (h_low : ∀ x ∈ 𝓧, ∀ d < ∑ j : J, Finsupp.single j 1, (f.coeff d).val x = 0)
    (h_top : ellVal (m * (f.coeff (∑ j : J, Finsupp.single j 1)).val π) ≤ bound) :
    let s := tiedTopCoefficient Q hN h_int π f
    ellVal (m * s.val π) ≤ bound ∧
      ∀ l ∈ D.FormOfLevel ![], ∀ d : ℕ, d • l ∈ EllIntegralForm → ∀ y ∈ D.FormOfLevel ![],
        -- `y` is supported on `𝓧`
        (∀ u : D.Eigensystem Q.place → PadicAlgCl p, (∀ x ∈ 𝓧, u x = 0) → diagOp u y = 0) →
        -- `y` agrees with `l` at the systems where `δ₀` is not zero
        (∀ u : D.Eigensystem Q.place → PadicAlgCl p, (∀ x : D.Eigensystem Q.place,
          ∏ k, (algebraMap EllAdicIntegers (PadicAlgCl p) (liftValue k) - δ (sel k) x) = 0 →
          u x = 0) →
          diagOp u l = diagOp u y) →
        d • c • diagOp s.val y ∈ EllIntegralForm := by
  let : DecidableEq J := Classical.decEq J
  intro s
  -- Apply `smul_top_coeff_mem_ellIntegralForm` with `δ₀ = ∏ k, (liftValue k - β (sel k))`, `n₀`,
  -- where `β i` in the Hecke algebra has the values `δ i`, and with the indicator function `A` of
  -- the systems congruent to `π`.
  let A : D.heckeAlgebra Q.place :=
    ⟨congruenceIndicator (N := N) π, congruenceIndicator_spec hN h_int π⟩
  have A_one (x : D.Eigensystem Q.place) (hx : IsCongruent N x π) : A.val x = 1 := by
    simp [A, congruenceIndicator, hx]
  have A_zero (x : D.Eigensystem Q.place) (hx : ¬IsCongruent N x π) : A.val x = 0 := by
    simp [A, congruenceIndicator, hx]
  let δ₀ : D.heckeAlgebra Q.place := ∏ k, (algebraMap EllAdicIntegers _ (liftValue k) - β (sel k))
  let n₀ : EllAdicIntegers := ∏ k, liftValue k
  have hδ₀_apply (x : D.Eigensystem Q.place) :
      δ₀.1 x = ∏ k, (algebraMap EllAdicIntegers (PadicAlgCl p) (liftValue k) - δ (sel k) x) := by
    simp [δ₀, hβ, Finset.prod_apply]
  -- `δ₀ - n₀` lies in the ideal spanned by the `β i`, which `f` multiplies into the tied ideal.
  have h_mul_mem : .C (δ₀ - algebraMap _ _ n₀) * f ∈ tiedIdeal Q hN H := by
    simpa [δ₀, n₀, map_prod] using
      C_prod_sub_prod_mul_mem hI sel fun k ↦ algebraMap EllAdicIntegers _ (liftValue k)
  have h_coefficient_eq :
      s = A ^ (card J + 1) * f.coeff (∑ j : J, Finsupp.single j 1) := rfl
  let ev : D.heckeAlgebra Q.place →ₐ[EllAdicIntegers] PadicAlgCl p :=
    (evalAlgHom _ _ (π : D.Eigensystem Q.place)).comp (D.heckeAlgebra Q.place).val
  have h_at : ev A = 1 := A_one π fun g i ↦ by simp
  have h_eval : ev s = ev (f.coeff (∑ j : J, Finsupp.single j 1)) := by
    rw [h_coefficient_eq, map_mul ev, map_pow ev, h_at, one_pow, one_mul]
  refine ⟨(congrArg (fun x : PadicAlgCl p ↦ ellVal (m * x)) h_eval).le.trans h_top,
    fun l hl d hd y hy y_supp y_eq ↦ ?_⟩
  lift l to D.FormOfLevel Q.place using formOfLevel_base_le _ hl
  lift y to D.FormOfLevel Q.place using formOfLevel_base_le _ hy
  have kill_y (s : D.heckeAlgebra Q.place) (hs : ∀ x ∈ 𝓧, s.1 x = 0) : (heckeAction s).1 y = 0 :=
    Subtype.ext (y_supp s hs)
  -- Every `δ i` vanishes on `𝓧`, so `δ₀` acts on `y` as `n₀`.
  have h_lift : (heckeAction δ₀).1 y = n₀ • y := by
    simpa [sub_eq_zero, Algebra.algebraMap_eq_smul_one] using kill_y (δ₀ - algebraMap _ _ n₀)
      fun x hx ↦ by simp [hδ₀_apply, h_zero _ x hx, n₀, map_prod]
  have h_proj : (heckeAction (A * δ₀)).1 l = n₀ • (heckeAction A).1 y :=
    calc _ = (heckeAction (A * δ₀)).1 y := Subtype.ext (y_eq _ fun x hx ↦ by simp [hδ₀_apply, hx])
      _ = n₀ • (heckeAction A).1 y := by
          rw [map_mul, integralEnd_mul_apply, h_lift, LinearMap.map_smul_of_tower]
  have h_lt_top (S : Finset J) (hS : S ≠ univ) :
      ∑ j ∈ S, Finsupp.single j 1 < ∑ j : J, Finsupp.single j 1 := by
    obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by simpa [eq_univ_iff_forall] using hS
    exact sum_lt_sum_of_subset (subset_univ S) (mem_univ j) hj (by simp [pos_iff_ne_zero]) (by simp)
  rw [h_coefficient_eq]
  refine smul_top_coeff_mem_ellIntegralForm Q hQ hN ha ht A δ₀ n₀ (fun j x hx h_ne ↦ ?_) h_dvd
    h_mul_mem hl hd h_proj h_lift fun S hS ↦ kill_y _ fun x hx ↦ h_low x hx _ (h_lt_top S hS)
  obtain ⟨hA_ne, hδ₀_ne⟩ := mul_ne_zero_iff.1 h_ne
  exact h_chain j x hx (by rwa [← hδ₀_apply]) (by_contra fun h_far ↦ hA_ne (A_zero x h_far))

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
open Finset Selmer in
omit [DecidableEq J] in
/-- Assume that the places `Q.place j` are off the level of `D`, and `N x` is the twist of
`x.galRep` by a character `a` that is trivial at the tame generators. Let `c` be the common multiple
of the stabiliser orders in `D` and `n` the index type of `V`, of cardinality also written `n`. Take
functions `δ i` on the systems, finitely many of them `δ (sel k)` and p-adic integers `liftValue k`,
and put `δ₀ = ∏ k, (liftValue k - δ (sel k))` and `n₀ = ∏ k, liftValue k`. Suppose that the `N x`
have integral characteristic polynomials; that at each `Q.place j`, with residue field of order `q`,
every system `x` of base level congruent to `π` with `δ₀ x ≠ 0` has a Hecke polynomial that, after
scaling by `1 / a(φ)` with `φ` the Frobenius element at `Q.place j`, is a chain of roots
`1, q, …, q ^ (t - 1)`, with `t ≠ 0`, times a divisor of `H j` (`HasRootChain`); that
`2 n! (n₀ c²) ^ (#J + 1)` divides `p ^ ν`; and that, for a fixed scalar `m`, every trace ideal of
the `N x` has a common Ribet element for the `δ i` at `π` whose coefficient `r` has
`v (m r) ≤ bound` (`v = ellVal`; both notions are described at `exists_heckeAlgebra_ribetElement`).
Then there is a function `s` on systems with `v (m s π) ≤ bound` such that, for every natural number
`d`, the form `d c s y` is integral whenever `l` and `y` are forms of base level, `d l` is integral,
`y` is supported on `𝓧` and agrees with `l` at the systems where `δ₀ ≠ 0`. -/
lemma _root_.Selmer.Patching.BaseLevel.exists_diagOp_mem_ellIntegralForm (hQ : ∀ j : J, D.IsOffLevel (ℓ := p) ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    {ι : Type} (δ : ι → D.Eigensystem Q.place → PadicAlgCl p)
    {K : Type} [Fintype K] (sel : K → ι) (liftValue : K → EllAdicIntegers)
    (𝓧 : Set (D.Eigensystem Q.place)) (π : 𝓧) (H : J → EllAdicIntegers[X]) {t : ℕ} (ht : t ≠ 0)
    (h_int : ∀ (x : D.Eigensystem Q.place) (σ : Gal(Ω/E)) (i : ℕ),
      ‖(N x σ).val.charpoly.coeff i‖ ≤ 1)
    (h_chain : ∀ (j : J) (x : D.Eigensystem Q.place), x.val ∈ D.Eigensystem ![] →
      ∏ k, (algebraMap EllAdicIntegers (PadicAlgCl p) (liftValue k) - δ (sel k) x) ≠ 0 →
      IsCongruent N x ((π : D.Eigensystem Q.place) : Isotypic V κ) →
      HasRootChain (x.val.heckePolyAt (Q.place j)) ((H j).map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t)
    (h_dvd : (2 * (card n)! : ℕ) * ((∏ k, liftValue k) * c ^ 2) ^ (card J + 1) ∣ p ^ ν)
    {m : PadicAlgCl p} {bound : ENNReal}
    (h_ribet :
      ∀ (S : Subalgebra EllAdicIntegers (D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl p)))
      (𝒥 : Submodule S (D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl p))),
      IsTraceIdeal (S := S) (Y := D.Eigensystem Q.place) 𝒥
        (fun (x : D.Eigensystem Q.place) (σ : Gal(Ω/E)) ↦ (N x σ).val)
        (p ^ ν : EllAdicIntegers) (fun (j : J) ↦ (Q.frobData j).isPlaceOver.tameGenerator)
        (fun (j : J) ↦ (Q.frobData j).frob) (fun (j : J) ↦ j) H →
      ∃ r : PadicAlgCl p, IsCommonRibetElement 𝒥 δ π r ∧ ellVal (m * r) ≤ bound) :
    ∃ s : D.Eigensystem Q.place → PadicAlgCl p, ellVal (m * s π) ≤ bound ∧
      ∀ l ∈ D.FormOfLevel ![], ∀ d : ℕ, d • l ∈ EllIntegralForm → ∀ y ∈ D.FormOfLevel ![],
        -- `y` is supported on `𝓧`
        (∀ u : D.Eigensystem Q.place → PadicAlgCl p, (∀ x ∈ 𝓧, u x = 0) → diagOp u y = 0) →
        -- `y` agrees with `l` at the systems where `δ₀` is not zero
        (∀ u : D.Eigensystem Q.place → PadicAlgCl p, (∀ x : D.Eigensystem Q.place,
          ∏ k, (algebraMap EllAdicIntegers (PadicAlgCl p) (liftValue k) - δ (sel k) x) = 0 →
          u x = 0) →
          diagOp u l = diagOp u y) →
        d • c • diagOp s y ∈ EllIntegralForm := by
  let : DecidableEq J := Classical.decEq J
  obtain ⟨β, f, hβ, hI, h_zero, h_low, h_top⟩ :=
    exists_heckeAlgebra_ribetElement Q hN δ 𝓧 π H h_ribet
  exact ⟨(tiedTopCoefficient Q hN h_int π f).val,
    tiedTopCoefficient_spec Q hQ hN ha δ sel liftValue 𝓧 π H ht h_int h_chain h_dvd
      β f hβ hI h_zero h_low h_top⟩

end
end Patching
end GoodTwists
