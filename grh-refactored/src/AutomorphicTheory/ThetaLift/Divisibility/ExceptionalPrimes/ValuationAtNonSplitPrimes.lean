module

public import AutomorphicTheory.AutomorphicForm.SourceForms.Integrality
public import AutomorphicTheory.ThetaLift.Weil.Unramified.HeckeTransfer
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.PadicGeneratorNorm
public import AutomorphicTheory.ThetaLift.UpperRow.ChainValuation
import AutomorphicTheory.ThetaLift.Chains.EndomorphismTransport
import AutomorphicTheory.ThetaLift.Chains.ChainGauge
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import AutomorphicTheory.AutomorphicForm.SourceForms.MarkedHeckeOperators
public import AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.DiagramComparison
public import AutomorphicTheory.ThetaLift.Kernels.SchurJetGauge
public import AutomorphicTheory.ThetaLift.Kernels.SplitHecke
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.ThetaLift.UpperRow.HeckeTransfer
public import AutomorphicTheory.ThetaLift.Divisibility.NeighborLiftValuation

/-!
# Transfer of split Hecke operators through a weighted theta chain

At a non-split rational prime, split places above it give the Hecke operators used on the
exceptional local source. The transfer takes a list of distinct places, the single-place
intertwining identities, and a bound for the original datum at the neighboring lattices.

* `ThetaLift.Kernel.weightedHeckeSplitListProduct_transfer_spec` transports the ordered
  product to a single lift, preserving commutation and bounding the translated gauge.
* `ThetaLift.gaugeLe_weightedChainSum_endPow_of_step` uses the transfer at each stage to
  bound the weighted chain on the image of a power of the source endomorphism.

The standard application is in `MainProof.UpperBound.ProjectedPoincareMinorCoordinates`.

## Relation to the literature

See `AutomorphicTheory.ThetaLift.Divisibility.LevelPrime.ValuationAtLevel` for related work.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ThetaLift

open Exchange

namespace ThetaLift.Kernel

open Finset Real Matrix GeneralLinearGroup

open scoped Classical in
/-- Move the scaled split Hecke operators on an ordered list from the source to the datum.
The transfer preserves commutation, transports the lift, and charges the prescribed
exponent at each transferred place when the transfer coefficients are integral. -/
lemma weightedHeckeSplitListProduct_transfer_spec
    {E n₀ n n' W : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n₀] [DecidableEq n₀] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    [AddCommGroup W] [Module ℂ W] {κ : NumberField.InfinitePlace E → ℕ → ℕ}
    {e₀ e e' : NumberField.InfinitePlace E → ℤ}
    {J : Subgroup (Gf E n₀)} {K : Subgroup (Gf E n)} [IsLevel K]
    (k : Kernel n n' κ e e' K W) (h_std : J ≤ stdLevel E n₀)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace E)}
    (h_disjoint : ∀ l ∈ Λ, star l ∉ Λ) (h_split : ∀ l : Λ, l.val.IsSplit)
    (h_level : ∀ l : Λ, maxCompactAt n₀ l.val ≤ J)
    (order transfer : ℕ) (scaling : Λ → ℕ) (coeff : Λ → ℕ → ℂ) (baseCost : ℝ) (datum : W)
    (prev : AlgForm (E := E) n₀ κ e₀ →ₗ[ℂ] AlgForm (E := E) n κ e)
    (next : AlgForm (E := E) n₀ κ e₀ →ₗ[ℂ] AlgForm (E := E) n' κ e')
    (h_base : ∀ y, k.lift datum (prev y) = next y)
    (h_spherical : ∀ l : Λ, ∀ b ∈ maxCompactAt n' l.val, k.ω (1, b) datum = datum)
    (h_raise : ∀ g : (l : Λ) → GL n' (LocField l.val),
      (∀ l : Λ, ∃ i ≤ order, g l ∈ basicDoubleCoset n' l.val i) →
      k.ω (1, ofSplitPlaces h_disjoint g) datum ∈ k.raises 1 1 (p ^ baseCost))
    (h_transfer : ∀ l : Λ, ∀ v ∈ sphericalAt (algFormRep κ e₀) l.val,
      ∑ i ≤ order, coeff l i • heckeSplit (algFormRep κ e') (h_split l) i (next v) =
        (p : ℂ) ^ transfer • next (heckeSplit (algFormRep κ e₀) (h_split l) order v))
    {L : List Λ} (hL : L.Nodup) :
    let t := k.weightedHeckeSplitListProduct (fun l : Λ ↦ l.val) h_split (Iic order)
      (fun l i ↦ coeff l i * ((p : ℂ) ^ scaling l / (p : ℂ) ^ transfer)) L
    (∀ a : Gf E n, ∀ b ∈ stdLevel E n', k.ω (a, b) (t datum) = t (k.ω (a, b) datum)) ∧
    (∀ y : levelSpace (algFormRep κ e₀) J,
      k.lift (t datum) (prev y.val) = next
        (scaledSplitHeckeAtLevelProduct (p := p) (algFormRep κ e₀) J h_std L
          (fun l ↦ l.val) h_level h_split order scaling y).val) ∧
    ((∀ (l : Λ) i, i ≤ order → coeff l i ∈ embValRing) →
      ∀ g : (l : Λ) → GL n' (LocField l.val),
        (∀ l : Λ, if l ∈ L then g l = 1 else ∃ i ≤ order, g l ∈ basicDoubleCoset n' l.val i) →
        k.ω (1, ofSplitPlaces h_disjoint g) (t datum) ∈
          k.raises 1 1 (p ^ ((L.map fun l : Λ ↦ (transfer - scaling l : ℝ)).sum + baseCost))) := by
  dsimp only
  induction L with
  | nil =>
    simp only [weightedHeckeSplitListProduct_nil, scaledSplitHeckeAtLevelProduct]
    refine ⟨by simp, fun y ↦ ?_, fun _ g hg ↦ ?_⟩
    · simpa using h_base y.val
    · simpa using h_raise g (by simpa using hg)
  | cons l L ih =>
    obtain ⟨hl, hL⟩ : l ∉ L ∧ L.Nodup := List.nodup_cons.1 hL
    let t := k.weightedHeckeSplitListProduct (fun l : Λ ↦ l.val) h_split (Iic order)
      (fun l i ↦ coeff l i * ((p : ℂ) ^ scaling l / (p : ℂ) ^ transfer)) L
    have htail := ih hL
    have ht : k.weightedHeckeSplitListProduct (fun l : Λ ↦ l.val) h_split (Iic order)
        (fun l i ↦ coeff l i * ((p : ℂ) ^ scaling l / (p : ℂ) ^ transfer)) L = t := rfl
    rw [ht] at htail
    have t_comm := htail.1
    have t_lift := htail.2.1
    have t_raises := htail.2.2
    let ρ : Representation ℂ (Gf E n') W :=
      k.ω.comp (.inr (Gf E n) (Gf E n'))
    let scalar : ℂ := (p : ℂ) ^ scaling l / (p : ℂ) ^ transfer
    have h_at : k.weightedHeckeSplit (h_split l) (Iic order) (fun i ↦ coeff l i * scalar) =
        ∑ i ≤ order, (coeff l i * scalar) • heckeSplit ρ (h_split l) i := rfl
    rw [weightedHeckeSplitListProduct_cons, ht, h_at]
    let newDatum : W := t datum
    have h_sph : newDatum ∈ levelSpace ρ (maxCompactAt n' l.val) := by
      simp +contextual [ρ, newDatum, t_comm, h_spherical l]
    refine ⟨fun a b hb ↦ ?_, fun y ↦ ?_, fun h_integral g hg ↦ ?_⟩
    · have h_comm (i : ℕ) : k.ω (a, b) (heckeSplit ρ (h_split l) i newDatum) =
          heckeSplit ρ (h_split l) i (k.ω (a, b) newDatum) :=
        k.omega_heckeSplit_eq (h_split l) i h_sph a hb
      simp [← t_comm, hb, h_comm, newDatum]
    · have h_lift (i : ℕ) (φ : AlgForm (E := E) n κ e) :
          k.lift (heckeSplit ρ (h_split l) i newDatum) φ =
            heckeSplit (algFormRep κ e') (h_split l) i (k.lift newDatum φ) :=
        k.lift_heckeSplit_eq (h_split l) i newDatum φ
      let z : levelSpace (algFormRep κ e₀) J := scalar •
        scaledSplitHeckeAtLevelProduct (p := p) (algFormRep κ e₀) J h_std L
          (fun l ↦ l.val) h_level h_split order scaling y
      have hz : z.val ∈ sphericalAt (algFormRep κ e₀) l.val := levelSpace_anti (h_level l) z.2
      rw [scaledSplitHeckeAtLevelProduct_cons]
      simpa [← t_lift, h_lift, newDatum, z, smul_smul, scalar, NeZero.ne,
        mul_div_cancel₀] using h_transfer l z.val hz
    · let β : ℝ := (L.map fun l : Λ ↦ (transfer - scaling l : ℝ)).sum + baseCost
      have h_coset (i : ℕ) (hi : i ≤ order) :
          k.ω (1, ofSplitPlaces h_disjoint g) (heckeSplit ρ (h_split l) i newDatum) ∈
              k.raises 1 1 (p ^ β) := by
        refine k.omega_heckeSplit_mem_raises (h_split l) i _ fun u hu ↦ ?_
        have h_single : ofSplitPlaces h_disjoint (Pi.mulSingle l u) =
            ofSplitPlace (h_split l) u := MonoidHom.noncommPiCoprod_mulSingle ..
        have h_mem := t_raises h_integral (g * Pi.mulSingle l u)
        rw [← h_single, ← map_mul]
        refine h_mem fun l' ↦ ?_
        obtain rfl | h_ne := eq_or_ne l' l
        · have h_one : g l' = 1 := by simpa using hg l'
          simpa [hl, h_one] using ⟨i, hi, hu⟩
        · simpa [h_ne] using hg l'
      have h_scalar (i : ℕ) (hi : i ≤ order) :
          ‖ιₚ (coeff l i * scalar)‖ * p ^ β ≤ p ^ (transfer - scaling l + β) := by
        have hs : ‖ιₚ scalar‖ = p ^ (transfer - scaling l : ℝ) := by
          simp [scalar, rpow_sub, NeZero.pos, norm_p_eq_inv, div_eq_mul_inv, mul_comm]
        have hc_norm : ‖ιₚ (coeff l i)‖ ≤ 1 := h_integral l i hi
        grw [map_mul, norm_mul, hc_norm, one_mul, hs, ← rpow_add (mod_cast hp.1.pos)]
      simp only [List.map_cons, List.sum_cons, Module.End.mul_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, map_sum, map_smul]
      refine sum_mem fun i hi ↦ smul_mem_raises _ (h_coset i (mem_Iic.1 hi)) ?_
      exact (h_scalar i (mem_Iic.1 hi)).trans_eq (by simp [β, add_assoc])

end ThetaLift.Kernel

namespace ThetaLift

open Finset Real

/-- If each transferred datum moves one copy of an endomorphism onto the source,
the gauge bound for the original weighted chain applies to the corresponding power
of the endomorphism on the input. -/
lemma gaugeLe_weightedChainSum_endPow_of_step
    {E : Type} [Field E] [CMType E] [WeilData E]
    {n S : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : ℕ → NumberField.InfinitePlace E → ℤ}
    {K : ∀ j, Subgroup (Gf E (n j))} [∀ j, IsLevel (K j)]
    (k : ∀ j, Kernel (n j) (n (j + 1)) κ (e j) (e (j + 1)) (K j) (S j))
    {p m : ℕ} [Fact p.Prime] [PadicPlace p]
    {R V X : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    (T : Module.End R V) (f : V → AlgForm (n 0) κ (e 0)) {v : V}
    {Ψ : X →₀ ℂ} {datum moved : X → ∀ j, S j}
    (h_step : ∀ x ∈ Ψ.support, ∀ j y,
      (k j).lift (moved x j) (chain k (datum x) j (f y)) =
        chain k (datum x) (j + 1) (f (T y)))
    (h_free : ∀ j < m, ∀ g : Gf E (n j), classAut stdRatPoints (K j) g = ⊥)
    (h_inv : IsJointlyInvariant k m Ψ.support (fun x ↦ Ψ x • LinearMap.id) moved)
    (h_int : ∀ x ∈ Ψ.support, ‖ιₚ (Ψ x)‖ ≤ 1)
    (d : ∀ j, Gf E (n j)) {r : ℕ → ℝ}
    (h_raise : ∀ x ∈ Ψ.support, ∀ j < m, moved x j ∈ (k j).raises (d j) (d (j + 1)) (p ^ r j))
    (h_level : f v ∈ levelSpace (algFormRep κ (e 0)) (K 0))
    (hv : GaugeLe (d 0) 1 (f v)) :
    GaugeLe (d m) (p ^ ∑ j ∈ range m, r j)
      (weightedChainSum k Ψ datum m (f ((T ^ m) v))) := by
  have h_chain (x : X) (hx : x ∈ Ψ.support) :
      chain k (moved x) m (f v) = chain k (datum x) m (f ((T ^ m) v)) :=
    chain_eq_chain_endPow_of_step k T f (h_step x hx) m v
  have h_sum : weightedChainSum k Ψ moved m (f v) = weightedChainSum k Ψ datum m (f ((T ^ m) v)) := by
    simp +contextual only [weightedChainSum, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, h_chain]
  rw [← h_sum]
  exact gaugeLe_weightedChainSum k h_free h_inv h_int d h_raise h_level hv

end ThetaLift

end
