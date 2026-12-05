module

public import KeyTheorems.Exchange.SiegelWeil.Tower.FiniteTateIntegral
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import New.NumberTheory.Twists.LValues.CriticalPairRatio
public import New.NumberTheory.Twists.TwistConductorPlaces
public import New.NumberTheory.Twists.TameCharacters

/-!
# Ratios of critical L-values

The local and global L-value identities used to compare the twists of a critical pair.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction UnitaryGroups Weil

@[expose] public section

open Exchange

/-!
## Products of squared L-values of a twist

The twist modulus is disjoint from the chosen places. The ratios at `1 ≤ z ≤ p.z` express the
product of squared twisted L-values in terms of the untwisted product and the norm of the twist
modulus.
-/

namespace ClassField.CriticalPair

open Finset

variable {E : Type} [Field E] [CMType E] {allowed : Set (FinPlace E)}
  {pointUpper levelModulus : ℕ} {weightUpper : ℝ}

/-- Let `p` be a pair with character `ν`, let `ϑ` be a tame character of modulus `Q` and `s` a sign.
Recall `lValueProd S χ e = ∏_{w ∈ S} q_w ^ e ^ 2 * ∏_{1 ≤ z ≤ e} |L^S(z, χ)| ^ 2`. This product up
to `p.z` for `(ν ϑ ^ s)⁻¹`, away from the allowed places and `Q`, equals a product of three factors.
The first is `ϑ.normQ ^ p.z ^ 2`. The second is the product for `ν⁻¹`, away from the allowed places.
The third is the product of the squares of the ratios `|L(z, (ν ϑ ^ s)⁻¹)| / |L(z, ν⁻¹)|` of the
pairs `p.lowerPoint z = (ν, z)` for `1 ≤ z ≤ p.z`. -/
lemma lValueProd_eq_mul_prod_ratio_sq
    (p : CriticalPair E allowed pointUpper weightUpper) (s : ℤˣ) (ϑ : TameChar E levelModulus)
    (hAllowed : allowed.Finite) (hDisjoint : Disjoint allowed (ϑ.Q : Set (FinPlace E))) :
    lValueProd (allowed ∪ ϑ.Q) (p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹ p.z
      =
      ϑ.normQ ^ p.z ^ 2 *
        (lValueProd allowed p.character⁻¹ p.z *
          ∏ z ∈ Icc 1 p.z, (p.lowerPoint z).ratio ϑ s ^ 2) := by
  have h_norm : ∏ᶠ w ∈ allowed ∪ (ϑ.Q : Set (FinPlace E)), FinPlace.q w =
      (∏ᶠ w ∈ allowed, FinPlace.q w) * ϑ.normQ := by
    rw [finprod_mem_union hDisjoint hAllowed ϑ.Q.finite_toSet,
      finprod_mem_coe_finset]
  have h_factor (z : ℕ) (hz : z ∈ Icc 1 p.z) :
      (‖(p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L (allowed ∪ ϑ.Q) z‖ : ℂ) ^ 2 =
        ‖p.character⁻¹.L allowed z‖ ^ 2 * (p.lowerPoint z).ratio ϑ s ^ 2 := by
    -- As the ratio is not zero, neither is its denominator.
    have h_ratio : (p.lowerPoint z).ratio ϑ s ≠ 0 := (p.lowerPoint z).ratio_ne_zero ϑ hAllowed s
    rw [p.ratio_lowerPoint s ϑ hz] at h_ratio ⊢
    rw [← mul_pow, mul_div_cancel₀ _ (div_ne_zero_iff.1 h_ratio).right]
  rw [lValueProd, lValueProd, h_norm]
  push_cast [prod_congr rfl h_factor, prod_mul_distrib]
  ring

end ClassField.CriticalPair

namespace ClassField.TameChar

/-- The places of a tame conductor prime to `M * N` do not divide a generator whose norm is `M`.
The former `New.Data.TameChar.disjoint_isChosen_Q` expressed this for the chosen generator. -/
lemma disjoint_divides_Q {E : Type} [Field E] [CMType E] {M N : ℕ}
    (ϑ : TameChar E (M * N)) (π : NumberField.RingOfIntegers E)
    (hπ : π * star π = (M : NumberField.RingOfIntegers E)) :
    Disjoint {w : FinPlace E | FinPlace.Divides w π} (ϑ.Q : Set (FinPlace E)) := by
  refine Set.disjoint_right.2 fun w hw ↦ ?_
  exact (normQ_mem_and_notMem_level_factors ϑ π hπ (Or.inl hw)).2.1

end ClassField.TameChar
