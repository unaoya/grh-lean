module

public import AutomorphicTheory.AutomorphicForm.SourceForms.MarkedHeckeOperators
import AutomorphicTheory.ThetaLift.Chains.EndomorphismTransport
public import AutomorphicTheory.ThetaLift.Divisibility.OrdinaryPrimeChainGauge
public import AutomorphicTheory.ThetaLift.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes
public import AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeNotation
public import AutomorphicTheory.ThetaLift.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation
public import AutomorphicTheory.ThetaLift.Kernels.NormalizedThetaKernel

/-! # Gauge bounds for marked chains from neighboring data -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ThetaLift

open Exchange

open Module Finset Submodule Real Matrix GeneralLinearGroup

namespace ThetaLift

open scoped Classical in
/-- Transfer the ordered split Hecke product through every lift of a jointly invariant chain.
The initial gauge is multiplied by the neighbor cost and the net scaling cost of each step. -/
private lemma gaugeLe_weightedChainSum_scaledSplitHeckeAtLevelProduct_pow
    {E : Type} [Field E] [CMType E]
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

open scoped Classical in
/-- At an inert prime the neighbor count supplies the step bound for the marked
Hecke product. The long-row heights cancel the scaling exponents. -/
lemma gaugeLe_weightedChainSum_markedHeckeProduct_pow_of_neighbors
    {P : Parameters} {s p m order transfer : ℕ} [Fact p.Prime] [PadicPlace p]
    {n : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    {κ : P.Φ s → ℕ → ℕ} {e η : ℕ → P.Φ s → ℤ}
    {K : ∀ j, Subgroup (Gf (P.E s) (n j))} [∀ j, IsLevel (K j)]
    {α β : ℕ → AutChar (P.E s)}
    {χ ψ : ℕ → (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    (hκ : ∀ j, IsLiftWeight (n j) (n (j + 1)) κ (η j) (e j))
    (ha : ∀ j, (α j).HasWeight (e (j + 1)) (χ j))
    (hb : ∀ j, (β j).HasWeight (η j) (ψ j))
    {c : ℂ} (hc : ‖ιₚ c‖ ≤ 1) (hinert : chiK P.d p = -1)
    (Λ : Finset (FinPlace (P.E s))) (hsupport : IsConjugateNeighborSupport (p := p) Λ)
    (h_split : ∀ l : Λ, l.val.IsSplit) (h_level : ∀ l : Λ, maxCompactAt (n 0) l.val ≤ K 0)
    (scaling : Λ → ℕ) (coeff : ℕ → Λ → ℕ → ℂ)
    {X : Type} {Ψ : X →₀ ℂ}
    {datum : X → ∀ j, ((stdSpace (P.E s) (n j)).hom (stdSpace (P.E s) (n (j + 1)))).finitePart}
    (h_standard : ∀ x ∈ Ψ.support, ∀ j, (datum x j).val ∈
      Parameters.standardData ((stdSpace (P.E s) (n j)).hom (stdSpace (P.E s) (n (j + 1)))) 1)
    (h_balance : ∀ j l, l ∈ Λ →
      (∑ τ ∈ univ.filter (fun τ : P.Φ s ↦ inducedPlace (p := p) τ = l), e (j + 1) τ) =
      (∑ τ ∈ univ.filter (fun τ : P.Φ s ↦ inducedPlace (p := p) τ = star l), e (j + 1) τ))
    (h_scaling : ∀ j,
      (∑ τ ∈ placesInducingAt (p := p) Λ, (heightOneColumns κ (Fintype.card (n (j + 1))) τ : ℝ)) =
        ∑ l ∈ Λ.attach, (scaling l : ℝ)) :
    let ker (j : ℕ) := P.normalizedThetaKernel (hκ j) c (ha j) (hb j) (K j)
    IsIntegralWeightedChain (p := p) ker m Ψ datum →
    (∀ x ∈ Ψ.support, ∀ j (l : Λ) b, b ∈ maxCompactAt (n (j + 1)) l.val →
      (ker j).ω (1, b) (datum x j) = datum x j) →
    (∀ x ∈ Ψ.support, ∀ j (l : Λ) v, v ∈ sphericalAt (algFormRep κ (e 0)) l.val →
      ∑ i ≤ order, coeff j l i • heckeSplit (algFormRep κ (e (j + 1))) (h_split l) i
        (chain ker (datum x) (j + 1) v) =
      (p : ℂ) ^ transfer • chain ker (datum x) (j + 1)
        (heckeSplit (algFormRep κ (e 0)) (h_split l) order v)) →
    (∀ j < m, ∀ (l : Λ) i, i ≤ order → coeff j l i ∈ embValRing) →
    ∀ v : levelSpace (algFormRep κ (e 0)) (K 0), GaugeLe 1 1 v.val →
    let Y := scaledSplitHeckeAtLevelProduct (p := p) (algFormRep κ (e 0)) (K 0)
      IsLevel.le Λ.attach.toList (fun l ↦ l.val) h_level h_split order scaling
    let neighbor (j : ℕ) := neighborLiftGaugeExponent (E := P.E s) P.d p (placesInducingAt (p := p) Λ)
      κ (P.partner s p) (Fintype.card (n (j + 1))) order
    GaugeLe 1 (p ^ ∑ j ∈ range m, ((#Λ : ℝ) * transfer + neighbor j))
      (weightedChainSum ker Ψ datum m ((Y ^ m) v).val) := by
  intro ker h_chain h_sph h_transfer h_integral v hv Y neighbor
  let baseCost (j : ℕ) := (∑ l ∈ Λ.attach, (scaling l : ℝ)) + neighbor j
  have h_raise (x : X) (hx : x ∈ Ψ.support) (j : ℕ)
      (g : (l : Λ) → GL (n (j + 1)) (LocField l.val))
      (hg : ∀ l : Λ, ∃ i ≤ order, g l ∈ basicDoubleCoset (n (j + 1)) l.val i) :
      (ker j).ω (1, ofSplitPlaces hsupport.1 g) (datum x j) ∈
        (ker j).raises 1 1 (p ^ baseCost j) := by
    have h := omega_ofSplitPlaces_mem_raises_of_neighbors (r := order) (K := K j)
      (ha j) (hb j) (hκ j) hinert Λ hsupport (h_balance j) hc (h_standard x hx j) g hg
    dsimp only at h
    rw [h_scaling j] at h
    exact h
  have h := gaugeLe_weightedChainSum_scaledSplitHeckeAtLevelProduct_pow
    ker Λ.attach.toList Λ.attach.nodup_toList hsupport.1 h_split h_level order transfer scaling coeff baseCost
    h_chain.free h_chain.invariant h_chain.coeffIntegral h_sph h_raise h_transfer h_integral v hv
  simpa [Y, baseCost, neighbor, -List.map_subtype, ← add_assoc] using h

end ThetaLift

namespace ThetaLift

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

end ThetaLift

namespace ThetaLift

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
    (hm : (m : ℝ) ≠ 0) (hp_small : IsSmallNonsplit P.d x₁ p)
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
      Λ S A rank order transfer W x₁ ε hm hp_small hε h_ne
      h_noCollision h_diagram (h_marked u hu)
  · intro u hu
    rw [add_comm comparison collision]
    exact h_ordinary u hu

end ThetaLift
