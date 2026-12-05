module

public import AutomorphicTheory.AutomorphicForm.General.GaugeBounds
import AutomorphicTheory.ThetaLift.Chains.ChainGauge
import AutomorphicTheory.ThetaLift.Chains.EndomorphismTransport
public import New.AutomorphicForm.SourceForms.LevelPrimeColength
public import New.UpperBound.Divisibility.PrimeLossTotals
public import New.UpperBound.Divisibility.LevelPrime.ValuationAtLevel
public import New.NumberTheory.PrimeSums.PrimeLossBounds
public import New.NumberTheory.PrimeSums.PrimeSumRemainder
public import New.YoungDiagram.Grids.TargetParameter

/-!
# The divisibility of the composite lift at each prime

This file bounds the gauge of the composite lift `New.Data.compositeLift` at a prime p, for a fixed
embedding ι : ℂ → ℂ_p. For p ≠ N it expands the glued datum into chains of `m` lifts and applies
`ThetaLift.restrictWeightedChainSum`. At the exceptional primes the gauge bound uses the full mark
to describe the local source module.

A form *has valuation at least* `v` if its gauge at the base point `1` is at most `p ^ (-v)`. The
*a-places* (`New.Data.aPlaces`) are the infinite places ≡ 1 modulo q₀. At a non-split prime `p < x₁`
that is not *exceptional* (`New.Data.IsExceptional`), the loss pays for all collisions between
a-places. For an exceptional prime `p < x₁`, a *full mark* is a choice `Λ` of one prime from each
conjugate pair induced by the a-places; the places *inducing* `Λ` are those that induce a prime of
`Λ`, the *odd* places those that induce the conjugate of one.

With `m` the number of lifts, `f` the number of infinite places of `E` and `a` the length of a long
row, the exponents below are built from the following numbers.

* `D.heckeScalingExponent l` is `a` times the number of a-places that induce the prime `l`.
* `D.collisionExponent p`, written `j_p`, is the ceiling of `2 m f a / p`.
* `D.collisionSum p ev` is the sum of `a / p ^ e` over the collisions `(τ, e)` outside the set of
  places `ev` (`New.Data.IsCollision`).

## Main definitions and results

* `CyclotomicTower.Parameters.mem_raises_one_of_standardData_of_prime_ne`: for p different from N and d, the chain
  of lifts keeps integrality.
* `ThetaLift.gaugeLe_weightedChainSum_of_empty_diagram_comparison`: at a nonsplit prime
  `p < x₁`, the chain has valuation at least the gain less the diagram and collision losses.
* `ThetaLift.gaugeLe_of_marked_diagram_comparison`: for a full mark Λ, the bound
  for the terminal form on the image of the m-th power of the product of the operators
  `AutomorphicForm.scaledSplitHeckeAtLevel`.
* `New.Data.localSourceModule_gauge`: the local source module gives the valuation bound
  `gain p - allowedLoss p` on its ramified source forms.

Notions from other files:
* `AutomorphicForm.GaugeLe d c φ`: for every `g`, the p-adic gauge of the value `φ g` at `g * d` is at most `c`.
* `MatrixAlgebra.ColengthDvd M N z`: the index of `N` in `M` divides `z`, that is, each finite family in `M`
  has combinations in `N` by a matrix whose determinant divides `z`.
* `MatrixAlgebra.IsOntoUpToColength p M n y c`: the endomorphism `y` keeps `M`, and `y (M) + p ^ n • M` has
  index dividing `p ^ l` in `M` for some natural number `l ≤ c`.
* `New.Data.allowedLoss`: the collision and diagram losses at an ordinary small nonsplit prime,
  the diagram, marked-neighbor and colength losses at an exceptional prime, the glued weights and
  Fourier denominators at the level prime, and zero elsewhere.
* `New.Data.gain`: the divisibility asked of the chain of lifts at p.

## Relation to the literature

For each prime p and twist of conductor prime to p, the chain of theta lifts is divisible by the
predicted power of p, less an error, on a submodule of the ramified source forms whose colength per
dimension is at most that error. The errors times log p have a small sum, which gives the
divisibility side of the bound. p-integrality of single theta lifts is known in the literature.
Related work: X. Zhang, Non-vanishing mod p of theta lifts for (O(2n+1),Mp(4n)), 2022; Berger,
Arithmetic properties of similitude theta lifts, 2009; Prasanna, Integrality of a ratio of Petersson
norms, 2006.

At an inert prime p pairing two a-places, each lift may lose divisibility. Outside a sparse set of
such p, the chain regains the predicted power of p, up to about one lift's loss, on the image of
scaled Hecke operators above p applied once per lift. Once enlarged by a p-power multiple of all
source forms, this image has small colength. Hecke operators passing through theta lifts, p-power
scaling by weight and p-adapted lifts at ordinary p are known in the literature. Related work:
Rallis, Langlands' functoriality and the Weil representation, 1982; V. Lafforgue, Estimées pour les
valuations p-adiques des valeurs propres des opérateurs de Hecke, 2011; Z. Liu, Test Schwartz
functions at p for theta lifts of Hida families, arXiv 2510.21644, 2025.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Module Finset Submodule Real Matrix GeneralLinearGroup

namespace AutomorphicForm

/-- If `dual * δ = d`, the standard classes have representatives `r` with
`r c * dual` and `δ⁻¹ * (r c * d)` both integral above `p`. -/
lemma exists_integralAbove_classRepresentatives
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] (K : Subgroup (Gf E n)) {d dual δ : Gf E n}
    (h_point : dual * δ = d) :
    ∃ γ : StdClasses K → U (stdSpace E n).J,
      (∀ c, stdEmbFin (γ c) * c.out * dual ∈ integralAbove n p) ∧
      (∀ c, δ⁻¹ * (stdEmbFin (γ c) * c.out * d) ∈ integralAbove n p) := by
  classical
  subst d
  have h_adapt (c : StdClasses K) : ∃ γ : U (stdSpace E n).J,
      stdEmbFin γ * c.out * dual ∈ integralAbove n p ∧
        δ⁻¹ * (stdEmbFin γ * c.out * (dual * δ)) ∈ integralAbove n p := by
    obtain ⟨γ, h_dual, h_diagonal⟩ :=
      exists_mul_mem_integralAbove p (c.out * dual) δ⁻¹
    exact ⟨γ, by simpa only [mul_assoc] using h_dual,
      by simpa only [inv_inv, mul_assoc] using h_diagonal⟩
  choose γ h_dual h_diagonal using h_adapt
  exact ⟨γ, h_dual, h_diagonal⟩

open scoped Classical Pointwise in
/-- The local module at an exceptional small prime is the image of the operator to the given
power, enlarged by the scalar power of the integral module. Outside the small primes, use
the supplied level module at the level prime and the integral module at every other prime. -/
noncomputable def localSourceModuleAt {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (p level : ℕ) (small : Finset ℕ) (exceptional : Prop) (integral : Submodule R V)
    (T : p ∈ small → exceptional → Module.End R V) (depth cut : ℕ)
    (atLevel : p = level → Submodule R V) : Submodule R V :=
  if hp : p ∈ small then
    if he : exceptional then integral.map (T hp he ^ depth) ⊔ (p : R) ^ cut • integral
    else integral
  else if h : p = level then atLevel h else integral

/-- Away from the level prime and the exceptional small primes, the local
source module is the original integral module. -/
lemma localSourceModuleAt_eq_integral
    {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    {p level : ℕ} {small : Finset ℕ} {exceptional : Prop} (integral : Submodule R V)
    (T : p ∈ small → exceptional → Module.End R V) (depth cut : ℕ)
    (atLevel : p = level → Submodule R V) (hp : p ≠ level)
    (h : ¬(p ∈ small ∧ exceptional)) :
    localSourceModuleAt p level small exceptional integral T depth cut atLevel = integral := by
  classical
  by_cases hpS : p ∈ small
  · have he : ¬exceptional := fun he ↦ h ⟨hpS, he⟩
    simp [localSourceModuleAt, hpS, he]
  · simp [localSourceModuleAt, hpS, hp]

end AutomorphicForm

namespace ThetaFunction

/-- A split prime or a prime above the weight threshold contributes no gain in the lift tower. -/
lemma gainAtPrime_eq_zero_of_split_or_le {Φ : Type*} [Fintype Φ] [Mul Φ]
    (d p m k a : ℕ) [Fact d.Prime] (aPlaces : Finset Φ)
    (partner : ℕ → Φ) (weight : Φ → ℕ) {x₁ : ℝ} (hx : 1 ≤ x₁)
    (h_low : ∀ v, (a : ℝ) / x₁ ≤ weight v) (h_high : ∀ v, (weight v : ℝ) ≤ a)
    (hp : chiK d p = 1 ∨ x₁ ≤ p) :
    gainAtPrime d p m k a aPlaces partner weight = 0 := by
  have h_local {y : ℝ} (hy : y ≤ a) (v : Φ) : localPrimeSum d p partner weight y v = 0 := by
    rcases hp with h_split | h_large
    · simp [localPrimeSum, positivePartnerExponents_of_split h_split]
    · exact localPrimeSum_eq_zero_of_le d p partner weight hx h_large h_low hy v
  simp [gainAtPrime, localPrimeSumTotal, h_local le_rfl, fun v ↦ h_local (h_high v) v]

end ThetaFunction

namespace ThetaLift

/-- A weighted chain with free levels, jointly invariant data, and p-integral coefficients. -/
structure IsIntegralWeightedChain
    {E : Type} [Field E] [CMType E] [WeilData E]
    {n S : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : ℕ → NumberField.InfinitePlace E → ℤ}
    {K : ∀ j, Subgroup (Gf E (n j))} [∀ j, IsLevel (K j)]
    (ker : ∀ j, Kernel (n j) (n (j + 1)) κ (e j) (e (j + 1)) (K j) (S j))
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {X : Type}
    (m : ℕ) (Ψ : X →₀ ℂ) (datum : X → ∀ j, S j) : Prop where
  /-- Each nonterminal level has trivial class stabilizers. -/
  free : ∀ j < m, ∀ g : Gf E (n j), classAut stdRatPoints (K j) g = ⊥
  /-- The coefficients and data are jointly invariant under the intermediate levels. -/
  invariant : IsJointlyInvariant ker m Ψ.support (fun x ↦ Ψ x • LinearMap.id) datum
  /-- The p-adic norm of each coefficient in the support is at most one. -/
  coeffIntegral : ∀ x ∈ Ψ.support, ‖ιₚ (Ψ x)‖ ≤ 1

section StandardChain

variable {P : Parameters} {s p m : ℕ} [Fact p.Prime] [PadicPlace p]
  {n : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  {κ : P.Φ s → ℕ → ℕ} {e η : ℕ → P.Φ s → ℤ}
  {K : ∀ j, Subgroup (Gf (P.E s) (n j))} [∀ j, IsLevel (K j)]
  {α β : ℕ → AutChar (P.E s)}
  {χ ψ : ℕ → (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
  (hκ : ∀ j, IsLiftWeight (n j) (n (j + 1)) κ (η j) (e j))
  (ha : ∀ j, (α j).HasWeight (e (j + 1)) (χ j))
  (hb : ∀ j, (β j).HasWeight (η j) (ψ j))
  {X : Type} {Ψ : X →₀ ℂ}
  {datum : X → ∀ j, ((stdSpace (P.E s) (n j)).hom
    (stdSpace (P.E s) (n (j + 1)))).finitePart}

local notation "kernels" =>
  fun c j ↦ thetaKernel (hκ j) (c * P.jetScale s) (ha j) (hb j) (K j)

/-- At `p ≠ d`, the weighted chain with standard data at `δ` and scale
`star δ * jetScale` preserves the gauge bound `1` at the identity. -/
lemma gaugeLe_weightedChainSum_of_standardData_of_prime_ne
    {δ : NumberField.RingOfIntegers P.K} (hδ : δ ≠ 0) (hd : p ≠ P.d)
    (h_chain : IsIntegralWeightedChain (p := p) (kernels (star (δ : ℂ))) m Ψ datum)
    (h_standard : ∀ x ∈ Ψ.support, ∀ j < m, (datum x j).val ∈
      Parameters.standardData ((stdSpace (P.E s) (n j)).hom
        (stdSpace (P.E s) (n (j + 1)))) δ)
    {v : AlgForm (n 0) κ (e 0)} (h_level : v ∈ levelSpace (algFormRep κ (e 0)) (K 0))
    (hv : GaugeLe (p := p) 1 1 v) :
    GaugeLe 1 1 (weightedChainSum (kernels (star (δ : ℂ))) Ψ datum m v) := by
  simpa only [sum_const_zero, rpow_zero] using
    (gaugeLe_weightedChainSum (kernels (star (δ : ℂ))) (r := fun _ ↦ 0)
      h_chain.free h_chain.invariant h_chain.coeffIntegral (fun _ ↦ 1)
      (fun x hx j hj ↦ by
        simpa only [rpow_zero] using
          P.mem_raises_one_of_standardData_of_prime_ne hδ hd (h_standard x hx j hj))
      h_level hv)

/-- At a small nonsplit prime, standard data at `1` give the gauge bound
`p ^ (collision loss + diagram comparison loss - gain)`. -/
lemma gaugeLe_weightedChainSum_of_standardData_of_nonsplit
    {k a : ℕ} (W : P.Φ s → ℕ) (A : Finset (P.Φ s)) {x₁ ε : ℝ}
    (hm : (m : ℝ) ≠ 0) (hp_small : (p : ℝ) < x₁) (h_nonsplit : chiK P.d p ≠ 1)
    (hε : 0 ≤ ε)
    (h_diagram : ∀ j < m, DiagramWeightBounds κ W A (Fintype.card (n (j + 1))) k a x₁ ε)
    {c : ℂ} (hc : ‖ιₚ c‖ ≤ 1)
    (h_chain : IsIntegralWeightedChain (p := p) (kernels c) m Ψ datum)
    (h_standard : ∀ x ∈ Ψ.support, ∀ j < m, (datum x j).val ∈
      Parameters.standardData ((stdSpace (P.E s) (n j)).hom
        (stdSpace (P.E s) (n (j + 1)))) 1)
    {v : AlgForm (n 0) κ (e 0)} (h_level : v ∈ levelSpace (algFormRep κ (e 0)) (K 0))
    (hv : GaugeLe (p := p) 1 1 v) :
    let partner (i : ℕ) := P.placeOfInt s (-p ^ i)
    let loss := New.ordinaryPrimeLoss P.d p m (fun j ↦ Fintype.card (n (j + 1))) κ
      (fun i ↦ Equiv.mulLeft (partner i)) x₁ ε (m * collisionSum P.d p a A ∅ partner)
    GaugeLe 1 ((p : ℝ) ^ (loss - gainAtPrime P.d p m k a A partner W))
      (weightedChainSum (kernels c) Ψ datum m v) := by
  exact gaugeLe_weightedChainSum_of_empty_diagram_comparison (kernels c)
    (fun j ↦ Fintype.card (n (j + 1))) W A x₁ ε hm hp_small h_nonsplit hε h_diagram
    h_chain.free h_chain.invariant h_chain.coeffIntegral
    (fun x hx j hj ↦
      mem_raises_neg_divisibilityBound_of_standardData (ha j) (hb j) (hκ j)
        h_nonsplit hc (h_standard x hx j hj))
    h_level hv

end StandardChain

open scoped Classical in
/-- Transfer the ordered split Hecke product through every lift of a jointly invariant chain.
The initial gauge is multiplied by the neighbor cost and the net scaling cost of each step. -/
lemma gaugeLe_weightedChainSum_scaledSplitHeckeAtLevelProduct_pow
    {E : Type} [Field E] [CMType E] [WeilData E]
    {n S : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : ℕ → NumberField.InfinitePlace E → ℤ}
    {K : ∀ j, Subgroup (Gf E (n j))} [∀ j, IsLevel (K j)]
    (ker : ∀ j, Kernel (n j) (n (j + 1)) κ (e j) (e (j + 1)) (K j) (S j))
    {p m : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace E)} (L : List Λ) (hL : L.Nodup)
    (h_disjoint : ∀ l ∈ Λ, star l ∉ Λ) (h_split : ∀ l : Λ, l.val.IsSplit)
    (h_level : ∀ l : Λ, maxCompactAt (n 0) l.val ≤ K 0)
    (order transfer : ℕ) (scaling : Λ → ℕ) (coeff : ℕ → Λ → ℕ → ℂ) (baseCost : ℕ → ℝ)
    {X : Type} {Ψ : X →₀ ℂ} {data : X → ∀ j, S j}
    (h_free : ∀ j < m, ∀ g : Gf E (n j), classAut stdRatPoints (K j) g = ⊥)
    (h_inv : IsJointlyInvariant ker m Ψ.support (fun x ↦ Ψ x • LinearMap.id) data)
    (h_int : ∀ x ∈ Ψ.support, ‖ιₚ (Ψ x)‖ ≤ 1)
    (h_sph : ∀ x ∈ Ψ.support, ∀ j (l : Λ) b, b ∈ maxCompactAt (n (j + 1)) l.val →
      (ker j).ω (1, b) (data x j) = data x j)
    (h_raise : ∀ x ∈ Ψ.support, ∀ j (g : (l : Λ) → GL (n (j + 1)) (LocField l.val)),
      (∀ l : Λ, ∃ i ≤ order, g l ∈ basicDoubleCoset (n (j + 1)) l.val i) →
      (ker j).ω (1, ofSplitPlaces h_disjoint g) (data x j) ∈ (ker j).raises 1 1 (p ^ baseCost j))
    (h_transfer : ∀ x ∈ Ψ.support, ∀ j (l : Λ) v,
      v ∈ sphericalAt (algFormRep κ (e 0)) l.val →
      ∑ i ≤ order, coeff j l i • heckeSplit (algFormRep κ (e (j + 1))) (h_split l) i
        (chain ker (data x) (j + 1) v) =
      (p : ℂ) ^ transfer • chain ker (data x) (j + 1)
        (heckeSplit (algFormRep κ (e 0)) (h_split l) order v))
    (h_integral : ∀ j < m, ∀ (l : Λ) i, i ≤ order → coeff j l i ∈ embValRing)
    (v : levelSpace (algFormRep κ (e 0)) (K 0)) (hv : GaugeLe 1 1 v.val) :
    let Y := scaledSplitHeckeAtLevelProduct (p := p) (algFormRep κ (e 0)) (K 0)
      IsLevel.le L (fun l ↦ l.val) h_level h_split order scaling
    GaugeLe 1 (p ^ ∑ j ∈ range m, ((L.map fun l : Λ ↦ (transfer - scaling l : ℝ)).sum + baseCost j))
      (weightedChainSum ker Ψ data m ((Y ^ m) v).val) := by
  classical
  intro Y
  let t (j : ℕ) :=
    (ker j).weightedHeckeSplitListProduct (fun l : Λ ↦ l.val) h_split (Iic order)
      (fun l i ↦ coeff j l i * ((p : ℂ) ^ scaling l / (p : ℂ) ^ transfer)) L
  have h_move (j : ℕ) (x : X) (hx : x ∈ Ψ.support) :=
    (ker j).weightedHeckeSplitListProduct_transfer_spec (p := p) (J := K 0) IsLevel.le
      h_disjoint h_split h_level order transfer scaling (coeff j) (baseCost j) (data x j)
      (chain ker (data x) j) (chain ker (data x) (j + 1))
      (by intro y; simp [chain, compUpTo]) (h_sph x hx j) (h_raise x hx j)
      (h_transfer x hx j) hL
  refine ThetaLift.gaugeLe_weightedChainSum_endPow_of_step ker Y
    (levelSpace (algFormRep κ (e 0)) (K 0)).subtype (v := v)
    (datum := data) (moved := fun x j ↦ t j (data x j))
    (fun x hx j y ↦ (h_move j x hx).2.1 y) h_free
    (ThetaLift.IsJointlyInvariant.map_commuting ker h_inv t (fun j x hx a b ↦ (h_move j x hx).1 a b (IsLevel.le b.prop)))
    h_int (fun _ ↦ 1) ?_ v.prop hv
  intro x hx j hj
  have h_identity (l : Λ) : (1 : GL (n (j + 1)) (LocField l.val)) ∈
      basicDoubleCoset (n (j + 1)) l.val 0 := by
    have h_diag : diagGL (fun _ : n (j + 1) ↦ (1 : (LocField l.val)ˣ)) = 1 := map_one _
    simpa only [Finset.notMem_empty, ite_false, Finset.card_empty, h_diag] using
      diagGL_ite_mem_basicDoubleCoset (NumberFields.v_uniformizer l.val) (∅ : Finset (n (j + 1)))
  have h := (h_move j x hx).2.2 (h_integral j hj) 1 (by
    intro l
    by_cases hl : l ∈ L
    · simp [hl]
    · simpa only [hl, ite_false, Pi.one_apply] using ⟨0, Nat.zero_le order, h_identity l⟩)
  simpa [t, Prod.mk_one_one] using h

open scoped Pointwise in
/-- On the sum of the transferred lattice and the collision precision lattice,
the gauge is at most `p ^ (diagram loss + max 0 neighbor loss - gain)`. -/
lemma gaugeLe_of_mem_markedSource
    {P : Parameters} {s p m k a : ℕ} [Fact p.Prime] [PadicPlace p]
    {n V : Type} [Fintype n] [DecidableEq n] [AddCommGroup V] [Module ℂ V]
    {κ : P.Φ s → ℕ → ℕ} {e : P.Φ s → ℤ}
    (F : V →ₗ[ℂ] AlgForm (E := P.E s) n κ e)
    {M : Submodule embValRing V} {T : Module.End embValRing V} {cut : ℕ}
    (Λ : Finset (FinPlace (P.E s))) (S A : Finset (P.Φ s))
    (rank : ℕ → ℕ) (order transfer : ℕ) (W : P.Φ s → ℕ) (x₁ ε : ℝ)
    (hm : (m : ℝ) ≠ 0) (hp_small : (p : ℝ) < x₁) (h_nonsplit : chiK P.d p ≠ 1)
    (hε : 0 ≤ ε) (h_ne : p ≠ P.d)
    (h_noCollision : collisionSum P.d p a A S (fun i ↦ P.placeOfInt s (-p ^ i)) = 0)
    (h_diagram : ∀ j < m, DiagramWeightBounds κ W A (rank j) k a x₁ ε) :
    let partner (i : ℕ) := P.placeOfInt s (-p ^ i)
    let comparison := diagramComparisonLossSum P.d p m rank κ
      (fun i ↦ Equiv.mulLeft (partner i)) ∅ x₁ ε
    let neighbor := markedNeighborLoss (E := P.E s) Λ S A κ rank m order transfer (a / x₁)
    let collision := m * collisionSum P.d p a A ∅ partner
    let gain := gainAtPrime P.d p m k a A partner W
    (∀ v ∈ M, GaugeLe 1 ((p : ℝ) ^ ∑ j ∈ range m,
      ((#Λ : ℝ) * transfer + neighborLiftGaugeExponent (E := P.E s) P.d p S κ
        (P.partner s p) (rank j) order)) (F (T v))) →
    (∀ v ∈ M, GaugeLe 1 ((p : ℝ) ^ (collision + comparison - gain)) (F v)) →
    collision ≤ cut →
    ∀ v ∈ M.map T ⊔ (p : embValRing) ^ cut • M,
      GaugeLe 1 ((p : ℝ) ^ (comparison + max 0 neighbor - gain)) (F v) := by
  intro partner comparison neighbor collision gain h_marked h_ordinary h_paid v hv
  refine GaugeLe.rpow_of_mem_map_sup_smul_of_collision_le F
    (loss := comparison) (marked := neighbor) (collision := collision) (gain := gain)
    ?_ ?_ h_paid hv
  · intro u hu
    exact gaugeLe_of_marked_diagram_comparison (P := P) (s := s) (k := k) (a := a)
      Λ S A rank order transfer W x₁ ε hm hp_small h_nonsplit hε h_ne
      h_noCollision h_diagram (h_marked u hu)
  · intro u hu
    rw [add_comm comparison collision]
    exact h_ordinary u hu

end ThetaLift

namespace New

/-- At an inert prime the partner exponents are odd, so the induced places of
partners are conjugate. A conjugate-separated family with uniformizer `p`
therefore has the support required for the neighbor estimates. -/
lemma IsConjugateNeighborSupport.of_inert
    {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Λ : Finset (FinPlace (P.E s))} (hp : chiK P.d p = -1)
    (h_star : ∀ l ∈ Λ, star l ∉ Λ)
    (h_val : ∀ l ∈ Λ, l.valuation (P.E s) p = WithZero.exp (-1)) :
    IsConjugateNeighborSupport (p := p) Λ := by
  refine ⟨h_star, h_val, fun i hi τ ↦ ?_⟩
  have h_odd : Odd i := by rwa [partnerExponents_of_inert hp] at hi
  exact CyclotomicTower.Parameters.inducedPlace_neg_pow_mul_of_odd hp h_odd τ

end New

/-! ## Standard data -/

namespace New.Data

open scoped Classical Pointwise in
/-- At an exceptional prime below `x₁`, the local source module is `Y ^ m M + p ^ j_p M`. Here `M`
is the integral source and `Y` is the scaled Hecke product for the full mark. The exponent
`j_p` is `collisionExponent p`. At the level prime the module is the pullback of
`UpIntegralForm`, and at the remaining primes it is the integral source. -/
noncomputable def localSourceModule {P : Parameters} (D : Data P) (p : ℕ) [hp : Fact p.Prime]
    [pl : PadicPlace p] : Submodule embValRing D.SourceForm :=
  localSourceModuleAt p D.N D.smallNonsplitPrimes (D.IsExceptional p) D.IntegralSourceForm
    (fun hm he ↦
      let marks :=
        letI := D.cyclotomicPlaceOrder
        D.aPlaces.firstConjugateImage (inducedPlace (p := p))
      let hΛ : D.IsFullMark marks := D.fullMark_spec (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hm).1 he
      scaledSplitHeckeAtLevelProduct (p := p)
        (algFormRep D.liftColumnCounts (D.lastEntry 0))
        (D.levelX 0) IsLevel.le marks.attach.toList (fun l : marks ↦ l.val)
        (fun l ↦ maxCompactAt_le_of_prime_not_dvd_congruenceNorms
          (J := D.levelX 0) (u := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
          D.piM_mul_star D.piN_mul_star (fun ⟨_, _, hw, _⟩ ↦ hw)
          (hΛ.toIsMarked.not_dvd_M_mul_N).2.2 (hΛ.toIsMarked.natCast_mem_asIdeal l.2) le_rfl)
        (fun l ↦ hΛ.toIsMarked.isSplit l.2) (p.clog D.m)
        (fun l ↦ D.heckeScalingExponent l.val))
    D.m (D.collisionExponent p) fun hn ↦
      match p, hn, hp, pl with
      | _, rfl, _, _ => D.UpIntegralForm.comap (D.SourceForm.subtype.restrictScalars embValRing)

/-- At primes outside the level and the exceptional small primes, the
standard local source module is the integral source module. -/
lemma localSourceModule_eq_integralSourceForm {P : Parameters} (D : Data P) (p : ℕ)
    [Fact p.Prime] [PadicPlace p] (hN : p ≠ D.N)
    (h_except : ¬(p ∈ D.smallNonsplitPrimes ∧ D.IsExceptional p)) :
    D.localSourceModule p = D.IntegralSourceForm := by
  unfold localSourceModule
  exact localSourceModuleAt_eq_integral _ _ _ _ _ hN h_except

/-- For `p` prime to the twist modulus norm `ϑ.normQ`, the composite lift of a ramified form
in the local source module satisfies `GaugeLe 1 (p ^ (allowedLoss p - gain p))` for the
chain datum. -/
theorem localSourceModule_gauge {P : Parameters} {D : Data P} {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] :
    ∀ (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (Ψ : D.Translations →₀ ℂ) {bound : ℝ},
      IsChainDatum ϑ Ψ bound → p.Coprime ϑ.normQ →
      ∀ φ ∈ D.localSourceModule p, φ ∈ D.RamifiedSourceForm →
        GaugeLe 1 (p ^ (D.allowedLoss p - D.gain p)) (compositeLift ϑ Ψ φ) := by
  classical
  intro ϑ Ψ bound hΨ hQ φ hφ h_ram
  let columnHom (j : ℕ) := (stdSpace D.E (D.X j)).hom (stdSpace D.E (D.X (j + 1)))
  let translatedDatum (x : D.Translations) (j : ℕ) : (columnHom j).finitePart :=
    (columnHom j).heisenbergFinPart (x j) ⟨P.intVacuum (columnHom j), SMulMemClass.smul_mem _ (by simp)⟩
  have h_characterWeight (j : ℕ) :
      (ThetaLift.liftChar D.chiZero D.chiM D.gap (ϑ.pow j) j).HasWeight
        (fun v : D.Φ ↦ -D.liftWeight j v) (ThetaLift.liftTamePart D.chiMLocal (ϑ.pow j) j) := by
    simpa only [← D.liftWeight_add 0, Nat.zero_add] using
      ThetaLift.liftChar_hasWeight D.chiZero_hasWeight D.chiM_hasWeight D.gap (ϑ.pow j) j
  let columns := D.liftColumnCounts
  let kernel (j : ℕ) : Kernel (D.X j) (D.X (j + 1)) columns (D.lastEntry j) (D.lastEntry (j + 1))
      (D.levelX j) (columnHom j).finitePart :=
    ThetaLift.thetaKernel (D.isLiftWeight_columnCount j) (star ↑D.piMBar * P.jetScale D.towerExp)
      (((h_characterWeight j.succ).hasWeight_rankTwist (n := D.X j)).of_weight_eq
        (by grind [lastEntry, lastWeightEntryAt, card_X]))
      (h_characterWeight j.succ).hasWeight_rankTwist (D.levelX j)
  have h_kernel : D.liftKernel ϑ = kernel := rfl
  let collisionLoss : ℝ := D.m * ThetaFunction.collisionSum P.d p D.a D.aPlaces ∅
    (fun e ↦ D.placeOfInt (-p ^ e))
  have h_finish {d : Gf D.E (D.X D.m)} {terminal : D.FormX D.m}
      (h_lift : compositeLift ϑ Ψ φ = D.restrictToY terminal)
      (h_diag : ∀ τ : D.Φ,
        Matrix.GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) d.val =
          diagGL fun i : D.X D.m ↦ if i.isLeft then 1 else
            if star (inducedPlace τ) ∈ D.piNPlaces then Units.mk0 (D.N : ℂ_[p]) NeZero.out else 1)
      (h_bound : GaugeLe (p := p) (κ := D.liftColumnCounts) (e := D.lastEntry D.m)
        d (p ^ (D.allowedLoss p - D.gain p)) terminal) :
      GaugeLe 1 (p ^ (D.allowedLoss p - D.gain p)) (compositeLift ϑ Ψ φ) := by
    rw [h_lift]
    exact GaugeLe.restrictToY_of_diag D h_diag h_bound
  have h_gain (hp : chiK P.d p = 1 ∨ D.x₁ ≤ p) : D.gain p = 0 :=
    ThetaFunction.gainAtPrime_eq_zero_of_split_or_le P.d p D.m D.k D.a D.aPlaces
      (fun e ↦ D.placeOfInt (-p ^ e)) D.weight D.le_of_hasLogBound
      (fun v ↦ (D.weight_mem_Icc v).1) (fun _ ↦ D.le_of_hasLogBound) hp
  by_cases hN : p = D.N
  · -- At the level prime use the glued tensor and the diagonal base point.
    subst p
    let : IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N :=
      P.isSplitLevel_conjugateInducedPlaces D.towerExp D.N
        (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq)
    let diag (j : ℕ) : Gf D.E (D.X j) :=
      IsSplitLevel.levelDiagonalPoint (P.conjugateInducedPlaces D.towerExp D.N) (D.InitIndex j) D.piNPlaces
    have h_mem : D.N ∉ D.smallNonsplitPrimes := by
      intro hm
      exact (not_lt_of_ge (D.le_of_hasLogBound : D.x₁ ≤ D.N))
        (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hm).1
    simp only [localSourceModule, localSourceModuleAt, h_mem, ↓reduceDIte] at hφ
    let terminal : D.FormX D.m :=
      cast (congrArg (fun j : ℕ ↦ ↥(D.FormX j)) D.m_eq_two_mul_varrho_add_two.symm)
        (pairedTensorLift kernel (D.ϱ + 1) φ
          (ThetaLift.Seesaw.gluedScaledVacuumTensorSum (fun j ↦ stdSpace D.E (D.X j))
            (ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex D.piNPlaces D.N)
            (P.vacuumScale D.towerExp) (D.ϱ + 1) Ψ))
    refine h_finish (d := diag D.m) (terminal := terminal) ?_ ?_ ?_
    · have h_cast {l : ℕ} (hl : l = D.m) (f : D.FormX l) :
          LinearEquiv.cast (R := ℂ) (M := fun j ↦ D.FormX j) hl f =
            cast (congrArg (fun j : ℕ ↦ ↥(D.FormX j)) hl) f := by
        subst l
        rfl
      rw [compositeLift, h_cast, h_kernel]
    · intro τ
      have h_place : placeOfEmb (weightEmbedding ιₚ τ) = star (inducedPlace τ) := by
        simp [inducedPlace, placeOfEmb_comp_star]
      have hw : placeOfEmb (weightEmbedding ιₚ τ) ∈ P.conjugateInducedPlaces D.towerExp D.N :=
        h_place.symm ▸ P.star_inducedPlace_mem_conjugateInducedPlaces D.towerExp D.N τ
      simpa only [diag, h_place] using IsSplitLevel.map_adeleExtension_levelDiagonalPoint
        (P.conjugateInducedPlaces D.towerExp D.N) (D.InitIndex D.m) D.piNPlaces (weightEmbedding ιₚ τ) hw
    · simp only [allowedLoss, New.primeLossByKind, h_mem, ↓reduceDIte, ite_true, terminal]
      rw [h_gain (.inl (Parameters.chiK_eq_one_of_modEq_one (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq))), sub_zero]
      let ψ₀ : D.FormX 0 := (IsSplitLevel.upOperator (D.formRepAtN 0) ^ (D.ϱ + 1)) φ
      obtain ⟨h_source, h_integral⟩ : ψ₀ ∈ D.SourceForm ∧ GaugeLe (diag 0) 1 ψ₀ := hφ
      let ψ : D.SourceForm := ⟨ψ₀, h_source⟩
      let direct (x : D.Translations) (j : ℕ) : (columnHom j).finitePart :=
        D.schrodingerOpAtN ϑ j IsSplitLevel.directDatum (translatedDatum x j)
      -- All lifts become direct, at the cost of a scalar `c` and of replacing `φ` by `ψ`.
      let c := IsSplitLevel.gluedDoubleLiftChainFactor
        (P.conjugateInducedPlaces D.towerExp D.N) D.N D.X
        (fun i ↦ (D.gluedFactor ϑ i : ℂ)) (fun j ↦ (D.upCommutationFactor ϑ j : ℂ)) (D.ϱ + 1)
      have h_chain := (D.gluedDoubleLiftChainFactor_spec ϑ).2
      have h_term (x : D.Translations) (hx : x ∈ Ψ.support) :
          pairedTensorLift kernel (D.ϱ + 1) φ
              (ThetaLift.Seesaw.gluedScaledVacuumTensor (fun j ↦ stdSpace D.E (D.X j))
                (ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex D.piNPlaces D.N)
                (P.vacuumScale D.towerExp) (D.ϱ + 1) x) =
            c • chain kernel (direct x) (2 * (D.ϱ + 1)) ψ := by
        have h_transport := h_chain (translatedDatum x) φ h_ram
        simp only [h_kernel] at h_transport
        rw [← h_transport]
        have h_vacuum := D.vacuumProjFinPart_translateDatum ϑ (hΨ.mem_admissibleTranslations hx)
        simp only [translateDatum] at h_vacuum
        simp only [translatedDatum, columnHom, h_vacuum]
        exact TensorChain.lift_pure ..
      have h_bound : GaugeLe (diag D.m) (D.N ^ D.levelPrimeLossAt) terminal := by
        unfold levelPrimeLossAt directLiftExponentSum terminal
        refine ThetaLift.gaugeLe_pairedTensorLift_sum_of_commuting kernel
          D.m_eq_two_mul_varrho_add_two Ψ
          (ThetaLift.Seesaw.gluedScaledVacuumTensor (fun j ↦ stdSpace D.E (D.X j))
            (ThetaLift.Seesaw.doubleLiftGluingAt D.InitIndex D.piNPlaces D.N)
            (P.vacuumScale D.towerExp) (D.ϱ + 1))
          translatedDatum (fun j ↦ D.schrodingerOpAtN ϑ j IsSplitLevel.directDatum) diag
          (φ := φ.val) (ψ := ψ₀) (c := c) (cLoss := D.gluedLiftExponent)
          (r := fun j ↦ ((2 * D.f * (D.n (j + 1) * D.n j) : ℕ) : ℝ)) h_term ?_
          hΨ.isWeakChainDatum.isJointlyInvariant
          (fun j _ _ a b ↦ D.omega_schrodingerOpAtN_directDatum ϑ j _ a b)
          (fun x _ ↦ by simpa using hΨ.isWeakChainDatum.integral x D.N ϑ.coprime.coprime_mul_left ιₚ)
          (fun x _ j _ ↦ by
            let δ := P.inducedBetaDifference D.towerExp D.N
            obtain ⟨hδ, hδ_mem⟩ := P.inducedBetaDifference_spec D.towerExp D.N
              (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq)
            have h_char := h_characterWeight j.succ
            have h_weight :
                (fun τ : D.Φ ↦ (Fintype.card (D.X j) / 2 : ℕ) - D.liftWeight (j + 1) τ : D.Φ → ℤ) =
                  D.lastEntry (j + 1) := by grind [lastEntry, lastWeightEntryAt, card_X]
            rw [schrodingerOpAtN, LinearMap.comp_apply, LinearMap.llcomp_apply]
            simp only [kernel]
            simpa only [rpow_natCast, card_X] using!
              schrodingerOpAt_directDatum_mem_raises_of_denominator_places
                (P := P) (s := D.towerExp) (p := D.N) (K := D.levelX j) (c := star (D.piMBar : ℂ))
                ((h_char.hasWeight_rankTwist (n := D.X j)).of_weight_eq h_weight)
                (h_char.hasWeight_rankTwist (n := D.X (j + 1))) (D.isLiftWeight_columnCount j) (P.conjugateInducedPlaces D.towerExp D.N) δ hδ
                (by simpa [δ, Parameters.conjugateInducedPlaces] using hδ_mem)
                (norm_padic_star_le_one_of_isIntegral D.piMBar.prop.algebraMap)
                (x j) (diag j) (diag (j + 1))) h_source h_integral ?_
        · intro j hj
          apply D.classAut_eq_bot_of_le_chosenLevel inf_le_left
          rw [card_X]
          have hjm := D.n_mono hj.le
          omega
        · simpa only [rpow_natCast] using (D.gluedDoubleLiftChainFactor_spec ϑ).1
      exact h_bound.rpow_mono D.levelPrimeLossAt_le
  · -- At the other primes use the expanded chain and base point one.
    obtain ⟨hΨ', h_expanded⟩ := hΨ.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq
    let expanded := ThetaLift.Seesaw.expandGluedChainDatum D.InitIndex D.piNPlaces D.N (D.ϱ + 1) Ψ
    refine h_finish (d := 1)
      (terminal := ThetaLift.weightedChainSum kernel expanded
        translatedDatum D.m φ.val) ?_ ?_ ?_
    · simpa only [ThetaLift.restrictWeightedChainSum, LinearMap.comp_apply, Submodule.subtype_apply,
        translatedDatum, translateDatum, columnHom, expanded, kernel, liftKernel] using! h_expanded φ
    · intro τ
      simp [Parameters.natCast_notMem_and_star_notMem_placesDividingLevelGenerator_of_ne (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star hN, p_mem_inducedPlace, Units.ext_iff]
    · have h_free (j : ℕ) (hj : j < D.m) :
          ∀ g : Gf D.E (D.X j), classAut stdRatPoints (D.levelX j) g = ⊥ := by
        apply D.classAut_eq_bot_of_le_chosenLevel inf_le_left
        rw [card_X]
        have hjm := D.n_mono hj.le
        omega
      by_cases h_mem : p ∈ D.smallNonsplitPrimes
      · have h_small : D.IsSmallNonsplit p := mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 h_mem
        obtain ⟨hp_M, hp_N, -⟩ := h_small.not_dvd_M_mul_N
        -- As `p` does not divide `D.M`, the product of the two level primes, the data are standard for
        -- every `δ`, so lift `j` raises valuations by the diagram divisibility at the empty set.
        have h_raises (x : D.Translations) (hx : x ∈ expanded.support) (j : ℕ) :
            translatedDatum x j ∈ (kernel j).raises 1 1
              (p ^ (-diagramDivisibilityAt P.d p (P.partner D.towerExp p) D.liftColumnCounts (D.n (j + 1)) ∅)) := by
          have h_exponent :
              diagramDivisibilityAt P.d p (P.partner D.towerExp p) D.liftColumnCounts (D.n (j + 1)) ∅ =
                diagramDivisibilityAt P.d p (P.partner D.towerExp p) D.liftColumnCounts
                  (Fintype.card (D.X (j + 1))) ∅ := by rw [card_X]
          rw [h_exponent]
          simp only [kernel]
          exact mem_raises_neg_divisibilityBound_of_standardData _ _ _ h_small.2
            (norm_padic_star_le_one_of_isIntegral D.piMBar.prop.algebraMap)
            (hΨ'.translateDatum_mem_standardData hQ hp_N hx j (.inr hp_M))
        let comparison := diagramComparisonLossSum P.d p D.m (fun j ↦ D.n (j + 1)) columns
          (fun i ↦ Equiv.mulLeft (D.placeOfInt (-p ^ i))) ∅ D.x₁ (D.x ^ 60)
        have h_diagram (j : ℕ) (hj : j < D.m) :
            DiagramWeightBounds columns D.weight D.aPlaces (D.n (j + 1)) D.k D.a D.x₁ (D.x ^ 60) := by
          have := D.hasLogUpper_of_le (D.n_mono hj)
          have h_weight (τ : D.Φ) : D.liftWeight 1 τ = D.weight τ + 3 * D.halfGap := by
            rw [D.liftWeight_eq, Data.gap]
            omega
          exact diagramWeightBounds_columnCountsAt D.k D.t D.halfGap D.a j D.aPlaces
            D.weight (D.liftWeight 1) D.x D.x₁
            (one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k)
            D.k_add_t_add_one_le_halfGap (fun τ ↦ ⟨(D.weight_mem_Icc τ).1, D.le_of_hasLogBound⟩)
            h_weight (fun τ ↦ D.liftWeight_le_weight_add D.nat_le_of_hasLogBound τ)
            D.le_of_hasLogBound D.le_of_hasLogBound
        have h_int (x : D.Translations) (_hx : x ∈ expanded.support) : ‖ιₚ (expanded x)‖ ≤ 1 := by
          simpa using hΨ'.integral x p hQ ιₚ
        have h_unmarked (v : D.SourceForm) (hv : v ∈ D.IntegralSourceForm) :
            GaugeLe 1 (p ^ (collisionLoss + comparison - D.gain p))
              (ThetaLift.weightedChainSum kernel expanded translatedDatum D.m v.val) :=
          ThetaLift.gaugeLe_weightedChainSum_of_empty_diagram_comparison
            (P := P) (s := D.towerExp) (p := p) (m := D.m) (k := D.k) (a := D.a) kernel
            (fun j ↦ D.n (j + 1)) D.weight D.aPlaces D.x₁ (D.x ^ 60)
            (HasLogBound.pos D).ne' h_small.1 h_small.2 (by positivity) h_diagram h_free
            hΨ'.isJointlyInvariant h_int (fun x hx j _ ↦ h_raises x hx j) v.prop hv.2
        by_cases h_exc : D.IsExceptional p
        · let Λ := letI := D.cyclotomicPlaceOrder
                   D.aPlaces.firstConjugateImage (inducedPlace (p := p))
          have hΛ : D.IsFullMark Λ := D.fullMark_spec h_small.1 h_exc
          simp only [localSourceModule, localSourceModuleAt, h_mem, h_exc, dite_true] at hφ
          simp only [allowedLoss, New.primeLossByKind, h_mem, h_exc, dite_true, ite_true]
          let markLoss := markedNeighborLoss (E := D.E) Λ (placesInducing Λ) D.aPlaces columns
            (fun j ↦ D.n (j + 1)) D.m (p.clog D.m) (D.transferExponent p) (D.a / D.x₁)
          let h_mark := hΛ.toIsMarked
          have h_sph (l : Λ) : maxCompactAt (D.X 0) l.val ≤ D.levelX 0 :=
            maxCompactAt_le_of_prime_not_dvd_congruenceNorms
              (J := D.levelX 0) (u := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
              D.piM_mul_star D.piN_mul_star (fun ⟨_, _, hw, _⟩ ↦ hw)
              (h_mark.not_dvd_M_mul_N).2.2 (h_mark.natCast_mem_asIdeal l.2) le_rfl
          let Y : Module.End embValRing D.SourceForm :=
            scaledSplitHeckeAtLevelProduct (p := p) (algFormRep columns (D.lastEntry 0))
              (D.levelX 0) IsLevel.le Λ.attach.toList (fun l : Λ ↦ l.val) h_sph
              (fun l ↦ h_mark.isSplit l.2) (p.clog D.m)
              (fun l ↦ D.heckeScalingExponent l.val)
          let chainMap := (ThetaLift.weightedChainSum kernel expanded translatedDatum D.m).comp
            D.SourceForm.subtype
          let baseCost (j : ℕ) : ℝ := (∑ l ∈ Λ, D.heckeScalingExponent l) +
            neighborLiftGaugeExponent (E := D.E) P.d p (placesInducing Λ) columns (P.partner D.towerExp p)
              (D.n (j + 1)) (p.clog D.m)
          let transferCost (j : ℕ) : ℝ := (#Λ : ℝ) * D.transferExponent p +
            neighborLiftGaugeExponent (E := D.E) P.d p (placesInducing Λ) columns (P.partner D.towerExp p)
              (D.n (j + 1)) (p.clog D.m)
          have hsupport : IsConjugateNeighborSupport (p := p) Λ :=
            IsConjugateNeighborSupport.of_inert h_mark.isExceptional.1 h_mark.star_notMem
              (fun _ hl ↦ h_mark.valuation_natCast_eq_exp_neg_one hl)
          have h_base_raise (j : ℕ) (x : D.Translations) (hx : x ∈ expanded.support)
              (g : (l : Λ) → GL (D.X (j + 1)) (LocField l.val))
              (hg : ∀ l : Λ, ∃ i ≤ p.clog D.m, g l ∈ basicDoubleCoset (D.X (j + 1)) l.val i) :
              (kernel j).ω (1, ofSplitPlaces h_mark.star_notMem g) (translatedDatum x j) ∈
                (kernel j).raises 1 1 (p ^ baseCost j) := by
            have h_standard : (translatedDatum x j).val ∈ Parameters.standardData (columnHom j) 1 :=
              hΨ'.translateDatum_mem_standardData hQ hp_N hx j (.inr hp_M)
            have hbalance (l : FinPlace D.E) (hl : l ∈ Λ) :
                (∑ τ ∈ univ.filter (fun τ : D.Φ ↦ inducedPlace (p := p) τ = l), D.lastEntry (j + 1) τ) =
                (∑ τ ∈ univ.filter (fun τ : D.Φ ↦ inducedPlace (p := p) τ = star l), D.lastEntry (j + 1) τ) := by
              have h_entries :
                  (∑ τ ∈ univ.filter (fun τ : D.Φ ↦ inducedPlace (p := p) τ = l),
                    (D.lastEntry (j + 1) τ : ℝ)) =
                  (∑ τ ∈ univ.filter (fun τ : D.Φ ↦ inducedPlace (p := p) τ = star l),
                    (D.lastEntry (j + 1) τ : ℝ)) := by
                simpa only [lastEntry, lastWeightEntryAt, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] using
                  h_mark.sum_inducedPlace_eq_sum_star hl (j + 1)
                    (fun w ↦ ((D.n j / 2 - w : ℤ) : ℝ))
              exact_mod_cast h_entries
            have h_weight :
                (fun τ : D.Φ ↦ (Fintype.card (D.X j) / 2 : ℕ) - D.liftWeight (j + 1) τ : D.Φ → ℤ) =
                  D.lastEntry (j + 1) := by grind [lastEntry, lastWeightEntryAt, card_X]
            have ha := ((h_characterWeight j.succ).hasWeight_rankTwist
              (n := D.X j)).of_weight_eq h_weight
            have hb := (h_characterWeight j.succ).hasWeight_rankTwist
              (n := D.X (j + 1))
            have h := omega_ofSplitPlaces_mem_raises_of_neighbors
              (P := P) (s := D.towerExp) (r := p.clog D.m) (K := D.levelX j)
              (c := star (D.piMBar : ℂ)) ha hb (D.isLiftWeight_columnCount j) h_mark.isExceptional.1 Λ hsupport hbalance
              (norm_padic_star_le_one_of_isIntegral D.piMBar.prop.algebraMap) h_standard g hg
            have h_count :
                (∑ τ ∈ placesInducing Λ, (heightOneColumns D.liftColumnCounts (D.n (j + 1)) τ : ℝ)) =
                  (↑(∑ l ∈ Λ, heckeScalingExponent l) : ℝ) := by
              rw [sum_heckeScalingExponent]
              push_cast
              exact sum_heightOneColumns_columnCountsAt D.k D.t D.gap D.a D.aPlaces (D.liftWeight 1)
                (by grind [n_apply]) (placesInducing Λ)
            have h_set : placesInducingAt (p := p) Λ = placesInducing Λ :=
              Finset.filter_congr fun _ _ ↦ Iff.rfl
            have h_exponent :
                (∑ τ ∈ placesInducingAt (p := p) Λ,
                  (heightOneColumns D.liftColumnCounts (Fintype.card (D.X (j + 1))) τ : ℝ)) +
                  neighborLiftGaugeExponent (E := D.E) P.d p (placesInducingAt (p := p) Λ)
                    D.liftColumnCounts (P.partner D.towerExp p) (Fintype.card (D.X (j + 1))) (p.clog D.m) =
                (↑(∑ l ∈ Λ, heckeScalingExponent l) : ℝ) +
                  neighborLiftGaugeExponent (E := D.E) P.d p (placesInducing Λ)
                    D.liftColumnCounts (P.partner D.towerExp p) (D.n (j + 1)) (p.clog D.m) := by
              rw [h_set, card_X, h_count]
            dsimp only at h
            rw [h_exponent] at h
            exact h
          have h_moved_gauge (v : D.SourceForm) (hv : v ∈ D.IntegralSourceForm) :
              GaugeLe 1 (p ^ ∑ j ∈ range D.m, transferCost j) (chainMap ((Y ^ D.m) v)) := by
            have h := ThetaLift.gaugeLe_weightedChainSum_scaledSplitHeckeAtLevelProduct_pow
              (p := p) (m := D.m) kernel Λ.attach.toList Λ.attach.nodup_toList h_mark.star_notMem
              (fun l ↦ h_mark.isSplit l.2) h_sph (p.clog D.m) (D.transferExponent p)
              (fun l ↦ D.heckeScalingExponent l.val) (fun j l ↦ h_mark.heckeTransferCoeff l.2 ϑ j)
              baseCost (data := translatedDatum) h_free hΨ'.isJointlyInvariant h_int
              (fun x hx j l _ hb ↦ hΨ'.liftKernel_omega_translateDatum_of_mem_maxCompactAt hQ h_mark l.2 hx j hb)
              (fun x hx j ↦ h_base_raise j x hx)
              (fun x hx j l ↦ (hΨ'.heckeTransferCoeff_spec hQ h_mark l.val l.2 j).2 x hx)
              (fun j hj l i _ ↦ (hΨ'.heckeTransferCoeff_spec hQ h_mark l.val l.2 j).1 hj i) v hv.2
            simpa [chainMap, Y, baseCost, transferCost, ← Nat.cast_sum, sum_attach, -List.map_subtype,
              ← add_assoc] using h
          refine (GaugeLe.rpow_of_mem_map_sup_smul_of_collision_le (p := p) chainMap
            (M := D.IntegralSourceForm) (T := Y ^ D.m) (cut := D.collisionExponent p)
            (loss := comparison) (marked := markLoss) (collision := collisionLoss)
            (gain := D.gain p) ?_ ?_ mul_collisionSum_le_collisionExponent hφ).rpow_mono ?_
          · intro v hv
            have h_ne : p ≠ P.d := ne_of_chiK_ne_zero (by simp [hΛ.isExceptional.chiK_eq_neg_one])
            exact ThetaLift.gaugeLe_of_marked_diagram_comparison
              (P := P) (s := D.towerExp) (p := p) (m := D.m) (k := D.k) (a := D.a)
              Λ (placesInducing Λ) D.aPlaces (fun j ↦ D.n (j + 1))
              (p.clog D.m) (D.transferExponent p) D.weight D.x₁ (D.x ^ 60)
              (HasLogBound.pos D).ne' h_small.1 h_small.2 (by positivity) h_ne
              hΛ.collisionSum_placesInducing_eq_zero h_diagram
              (h_moved_gauge v hv)
          · intro v hv
            rw [add_comm comparison collisionLoss]
            exact h_unmarked v hv
          · exact sub_le_sub_right (D.markedGaugeLoss_le_exceptionalPrimeLoss h_small h_exc) _
        · rw [D.localSourceModule_eq_integralSourceForm p hN (fun h ↦ h_exc h.2)] at hφ
          simp only [allowedLoss, New.primeLossByKind, h_mem, h_exc, dite_true, ite_false]
          exact h_unmarked φ hφ
      · rw [D.localSourceModule_eq_integralSourceForm p hN (fun h ↦ h_mem h.1)] at hφ
        simp only [allowedLoss, New.primeLossByKind, h_mem, hN, dite_false, ite_false]
        have hd : p ≠ P.d := by
          rintro rfl
          exact h_mem (mem_smallNonsplitPrimes_iff_isSmallNonsplit.2
            ⟨D.lt_of_hasLogBound, by simp [chiK, ZMod.natCast_self]⟩)
        rw [h_gain (chiK_eq_one_or_le_of_notMem_smallNonsplitPrimes h_mem), sub_zero,
          rpow_zero]
        have h_raises (x : D.Translations) (hx : x ∈ expanded.support) (j : ℕ) :
            translatedDatum x j ∈ (kernel j).raises 1 1 (p ^ (0 : ℝ)) := by
          rw [rpow_zero]
          simp only [kernel]
          exact P.mem_raises_one_of_standardData_of_prime_ne D.piMBar_ne_zero hd
            (hΨ'.translateDatum_mem_standardData hQ hN hx j (.inl rfl))
        have h_chain := ThetaLift.gaugeLe_weightedChainSum kernel (r := fun _ ↦ 0) h_free
          hΨ'.isJointlyInvariant (fun x _ ↦ by simpa using hΨ'.integral x p hQ ιₚ)
          (fun _ ↦ 1) (fun x hx j _ ↦ h_raises x hx j) φ.prop hφ.2
        simpa only [sum_const_zero, rpow_zero, translatedDatum, translateDatum, columnHom, expanded, kernel,
          liftKernel] using! h_chain

end New.Data
