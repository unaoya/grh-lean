module

public import KeyTheorems.GoodTwists.Ribet.RibetLemma
public import KeyTheorems.GoodTwists.Denominators.TraceRelations

/-!
# Ribet's element for conjugate self-dual representations

This file chooses the coefficient ring: polynomials over the integers of `ℚ̄_p`, and models of the
representations, are defined over every large coefficient ring. It bounds the valuation at the lift
and counts the cocycles of the main summand at the lift by its loss and its Selmer group. It then
constructs Ribet's element for a finite family of conjugate self-dual `p`-adic representations of
the Galois group of `E`, some of which have the trace of a twisted main summand plus `t` powers of
the cyclotomic character.

## Main definitions and results

* `GoodTwists.Selmer.mainLatticeSelmerBound_spec`: with divisible coefficients, the
  cocycles of the main summand at the lift are counted by its loss, free of the level, and its
  Selmer group.
* `GoodTwists.Selmer.ribet_columns`: Ribet's element and the bound on its coefficient of `∏ X j`.

Letters: the new places are `w j`, with tame generators `τ j`, Frobenius elements `φ j` and tied
relations `τ j - 1 - X j * (φ j - 1) * H j (φ j)`. The primes `p₀ = D.levelPrime 0`
and `p₁ = D.levelPrime 1` give the principal level; `g₀` is the element of the Galois group that
separates the characters.

Notions from other files:
* `NumberFields.CoeffRing`: rings of integers of finite Galois extensions of `ℚ_p` inside `ℚ̄_p`; their
  `normLength` is length over `O`, scaled so that `O/p` has length 1.
* `GoodTwists.Selmer.IsLiftSetting`: a descent pair `V` (`ThetaLift.DescentPair`) has the places of the data and
  of the twist `ϑ`, an odd rank `card r ≤ D.r` and an odd difference of ranks `V.rankDiff ≤ D.t`.
  Its type polynomials `c i` are monic squarefree polynomials of degree `card r` over the residue
  fields at the chosen places above `p₀` and `p₁`, with conditions on their roots.
* `PadicHodge.Lift.InClass F C U`: the local lattices `Y` such that `Bmax ⊗ Y` is spanned by the periods
  fixed both near `1` and along the filter `F`, the Hodge–Tate jumps lie in the sets `U`, and every
  polynomial `Q` with `C s Q` kills the inertial element `s` on the periods.
* `GoodTwists.Selmer.IsPrimeTriangle`: a linearly ordered tame generator family `w j` with monotone
  exponents `ty j`. An even class of exponent `ty j` that kills the earlier `τ i`, and the earlier
  `φ i` of the same exponent, has its value at `τ j` killed by `p ^ h`. Finitely many test points
  and `g₀` detect the cocycles unramified off `p`, and `g₀` separates the characters up to `p ^ h`.
* `GoodTwists.Selmer.IsTameGeneratorFamily`: `w j` is not above `p`, `τ j` is the chosen tame generator at
  a place over `w j`, and `φ j` fixes the `p ^ ν`-th roots of unity.
* `Selmer.projectionDenominatorValuationBound` and `Selmer.denominatorError`, defined in
  `GoodTwists.LocalExponents`, are the bound `β_p` per unit of rank of a main summand
  and its error term `e_p`. Their estimates are in `KeyTheorems.GoodTwists.Denominators.TraceRelations`.

## Relation to the literature

Source: new. Ribet's element for the conjugate self-dual families of this proof, with tied primes
and a bounded top coefficient. The references below concern ingredients.

Ribet's method in any rank, with congruent summands and tied primes, gives a Hecke element,
polynomial in the tie parameters, that kills all determinants det (1 - u g) modulo the ties. On
lifts it has no term properly dividing the product of all parameters, and the coefficient of that
product has bounded valuation; the orders of the even classes do not enter. Fitting-ideal forms of
Ribet's method are known for distinct summands in any rank and for congruent characters in rank 2.
Related work: Dasgupta–Kakde–Silliman–Wang, The residually indistinguishable case of Ribet's method
for GL2, 2023; Bellaïche–Chenevier, Families of Galois representations and Selmer groups, 2009;
Urban, Selmer groups and the Eisenstein–Klingen ideal, 2001.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace GoodTwists.Selmer
end GoodTwists.Selmer
namespace Selmer.IsLatticeIn
end Selmer.IsLatticeIn

@[expose] public section


open Rows

open GoodTwists

open FiniteGL

namespace GoodTwists
namespace Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer
end GoodTwists.Selmer
namespace Selmer.IsLatticeIn
open Selmer
end Selmer.IsLatticeIn
namespace GoodTwists.Selmer
end Selmer
end GoodTwists

namespace GoodTwists
namespace Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer

section RibetColumns

open Matrix Polynomial Fintype Module Filter ENNReal Finset CoeffRing

open IsDiscreteValuationRing (addVal)

variable {p : ℕ} [ThePrime p]
  {K Y n r : Type} [Fintype n] [DecidableEq n] [Finite Y] [Fintype r] [DecidableEq r]

/-- A polynomial over the integers of `ℚ̄_p` is defined over every large coefficient ring. -/
lemma eventually_exists_map_eq (H : (intQpBar p)[X]) : ∀ᶠ O : CoeffRing p in atTop,
    ∃ H' : O[X], H'.map (algebraMap O (PadicAlgCl p)) = H.map (intQpBar p).subtype := by
  filter_upwards [H.finite_range_coeff.eventually_all.2 fun a _ ↦ eventually_mem a.2] with O hO
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  exact fun k ↦ ⟨⟨H.coeff k, hO _ ⟨k, rfl⟩⟩, by simp⟩

/-- Finitely many polynomials over the integers of `ℚ̄_p` with value `1` at `1` come from such
polynomials over every large coefficient ring. -/
lemma eventually_exists_map_eq_and_eval_one [Finite K] {H : K → (intQpBar p)[X]}
    (hH : ∀ j : K, (H j).eval 1 = 1) :
    ∀ᶠ O : CoeffRing p in atTop, ∃ H' : K → O[X],
      (∀ j : K, (H' j).map (algebraMap O (PadicAlgCl p)) = (H j).map (intQpBar p).subtype) ∧
      ∀ j : K, (H' j).eval 1 = 1 := by
  filter_upwards [eventually_all.2 fun j ↦ eventually_exists_map_eq (H j)] with O hO
  choose H' hH' using hO
  exact ⟨H', hH', fun j ↦ by simpa [eval_map, hH] using congrArg (eval 1) (hH' j)⟩

/-- Let `τ j` be tame generators at the places `w j` with auxiliary elements `φ j` fixing the
`p ^ ν`-th roots of unity (`IsTameGeneratorFamily ν w τ φ`), and let `H(1) = 1`. The elements `φ j`
and the inverses of their conjugates (`withConjInv φ k`) act on the character `O(-e)` by scalars
that are `1` modulo `p ^ ν`. Hence the values of `H` at these scalars are also `1` modulo
`p ^ ν`. -/
lemma IsTameGeneratorFamily.dvd_eval_cyclotomicInv_sub_one {E : Type} [Field E]
    [CMFieldWithRoot5040 E] {ν : ℕ} {w : K → FinPlace E}
    {τ φ : K → Gal(Ω/E)} {O : CoeffRing p} (hw : IsTameGeneratorFamily ν w τ φ)
    {H : O[X]} (hH : H.eval 1 = 1) (e : ℕ) (k : K × Bool) :
    (p ^ ν : ↑O) ∣ H.eval (cyclotomicInv p E O (withConjInv φ k) ^ e) - 1 := by
  have h_dvd : (p ^ ν : ↑O) ∣ cyclotomicInv p E O (withConjInv φ k) ^ e - 1 :=
    (hw.cyclotomicInv_withConjInv_eq_one_and_dvd O k).2 e
  simpa [hH] using h_dvd.trans (sub_dvd_eval_sub _ 1 H)

/-- Normalising `addVal O (p ^ m)` so that `p` has valuation `1` gives `m`. -/
lemma normLength_addVal_pow {O : CoeffRing p} (m : ℕ) :
    O.normLength (addVal O (p ^ m)) = m := by
  simp [normLength_addVal]

/-- Convert the length bound for the coefficient of the Ribet element into its
normalised valuation. The bound on `ellVal d + 2 * groupVal` is the sum of the
Selmer bound, the ramification cost, the local defect bound, and `ribetError`. -/
lemma ellVal_add_le_of_addVal_le {O : CoeffRing p}
    {t' k nTest nDetect levelPlaces oddBound groupVal separation budget : ℕ}
    (h_oddBound : oddBound ≠ 0)
    (h_points : (k + nTest) * separation ≤ budget)
    (h_detect : nDetect ≤ 2 * (k + nTest))
    {lossT selT tame : ℕ∞} {lossχ odd : Fin t' → ℕ∞} {loc sel ram : ℝ≥0∞}
    (h_loc : O.normLength lossT + ∑ e : Fin t', O.normLength (lossχ e) ≤ loc)
    (h_sel : O.normLength selT ≤ sel) (h_odd : ∀ e : Fin t', odd e ≤ addVal O oddBound)
    (h_tame : O.normLength tame ≤ 2 * ram + 2 * levelPlaces * groupVal) {d : ↑O}
    (hd : addVal O d ≤ lossT + selT + (∑ e : Fin t', (lossχ e + odd e) +
      t' * (tame + 2 * nDetect * addVal O (p ^ separation)) + (k + 1) * addVal O (p ^ separation))) :
    ellVal d.1 + 2 * groupVal ≤ sel + 2 * t' * ram + loc +
      ribetError t' levelPlaces (padicValNat p oddBound) groupVal separation budget := by
  have h_odd_val (e : Fin t') : O.normLength (odd e) ≤ padicValNat p oddBound :=
    (normLength_mono (h_odd e)).trans_eq (by simp [ellVal_natCast (h_oddBound)])
  have h_val : ellVal d.1 ≤ sel + loc + (t' * padicValNat p oddBound +
      t' * (O.normLength tame + 2 * nDetect * (separation : ℕ)) +
      (k + 1) * (separation : ℕ)) := by
    grw [← normLength_addVal d, hd, ← h_sel, ← h_loc]
    simp only [map_add, two_mul, add_mul, one_mul, normLength_natCast_mul, normLength_addVal_pow,
      sum_add_distrib]
    grw [map_sum O.normLength lossχ, map_sum O.normLength odd, h_odd_val]
    rw [sum_const, Finset.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  calc
    _ ≤ sel + loc + (2 * t' * ram + ribetError t' levelPlaces (padicValNat p oddBound) groupVal separation budget) := by
      grw [h_val, add_assoc,
        characterCost_add_groupVal_le h_points h_detect h_tame]
    _ = sel + 2 * t' * ram + loc + ribetError t' levelPlaces (padicValNat p oddBound) groupVal separation budget := by ring

/-- Over each sufficiently large coefficient ring `O`, the twisted model
`twistRep (.id O) (ψ' x) (R₀ x)` spans the full matrix algebra for every `x ∈ 𝓧`.
There is a lattice `u' x` in each `u x`. For `x ∈ 𝓧` its matrices are reindexed by `ϵ`
from the block diagonal matrices with the twisted model and the cyclotomic characters as blocks.

The hypothesis `h_model` supplies `R₀ x`, `ψ' x` and `ζ' x` with `IsTwistedLattice` and `Good`.
Twisting multiplies the matrices by units, so `h_span` supplies the spanning assertion for the
twisted models. Conjugate self-duality and the trace identity identify the resulting block
lattices with lattices in the given representations. -/
lemma eventually_exists_twistedLattice_and_block_lattices {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] {t : ℕ}
    {u : Y → GalRep p E n} (hu : ∀ x : Y, IsConjSelfDual t (u x))
    {ψ : Gal(Ω/E) →* PadicAlgCl p} {𝓧 : Set Y}
    {R : 𝓧 → GalRep p E r}
    (h_span : ∀ x : 𝓧, ∀ᶠ O : CoeffRing p in atTop,
      ∀ u : Gal(Ω/E) →* Matrix r r O, IsLatticeIn (R x) u →
        Submodule.span O (Set.range u) = ⊤)
    (h_trace : ∀ (x : 𝓧) (g : Gal(Ω/E)), (u x g).val.trace =
      ψ g * (R x g).val.trace + ∑ e ∈ range t, cyclotomicInv p E (PadicAlgCl p) g ^ e)
    {γ : 𝓧 → Gal(Ω/E)} {ζ : 𝓧 → intQpBar p}
    {Good : 𝓧 → ∀ O : CoeffRing p, (Gal(Ω/E) →* Matrix r r O) → (Gal(Ω/E) →* O) → Prop}
    (h_model : ∀ x : 𝓧, ∀ᶠ O : CoeffRing p in atTop,
      ∃ (R₀ : Gal(Ω/E) →* Matrix r r O) (ψ' : Gal(Ω/E) →* O) (ζ' : ↑O),
        IsTwistedLattice ψ (R x) (γ x) (ζ x) R₀ ψ' ζ' ∧ Good x O R₀ ψ')
    (ϵ : Sigma (SummandCoordIndex r (t := t)) ≃ n) :
    ∀ᶠ O : CoeffRing p in atTop,
      ∃ (R₀ : 𝓧 → Gal(Ω/E) →* Matrix r r O) (ψ' : 𝓧 → Gal(Ω/E) →* O) (ζ' : 𝓧 → ↑O)
        (u' : Y → Gal(Ω/E) →* Matrix n n O),
        (∀ x : 𝓧,
          IsTwistedLattice ψ (R x) (γ x) (ζ x) (R₀ x) (ψ' x) (ζ' x) ∧ Good x O (R₀ x) (ψ' x)) ∧
        (∀ x : 𝓧, Submodule.span O (.range (twistRep (.id O) (ψ' x) (R₀ x))) = ⊤) ∧
        (∀ x : Y, IsLatticeIn (u x) (u' x)) ∧
        ∀ (x : 𝓧) (g : Gal(Ω/E)), u' x g = reindex ϵ ϵ (blockDiagonal' fun i : Option (Fin t) ↦
          summandRep (twistRep (.id O) (ψ' x) (R₀ x)) i g) := by
  filter_upwards [eventually_all.2 fun x ↦ eventually_exists_isLatticeIn (hu x).continuous,
    eventually_all.2 h_span,
      eventually_all.2 h_model]
    with O h_lat h_span h_model
  choose R₀ ψ' ζ' h_tw h_good using h_model
  -- twisting multiplies the matrices by units, which does not change their span
  have h_span_twist (x : 𝓧) : Submodule.span O (.range (twistRep (.id O) (ψ' x) (R₀ x))) = ⊤ :=
    Basis.units_smul_span_eq_top (w := (ψ' x).toHomUnits) (h_span x _ (h_tw x).isLatticeIn)
  choose fallback h_fallback using h_lat
  let u' := blockDiagonalLatticeFamily R₀ ψ' ϵ fallback
  have ⟨hu', hu'_block⟩ := blockDiagonalLatticeFamily_spec (fun x ↦ (hu x).nondeg) fallback h_fallback
    h_trace (fun x ↦ (h_tw x).isLatticeIn) (fun x ↦ (h_tw x).twist_eq) h_span_twist ϵ
  exact ⟨R₀, ψ', ζ', u', fun x ↦ ⟨h_tw x, h_good x⟩, h_span_twist, hu', hu'_block⟩

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer Selmer.IsLatticeIn in
open Selmer.IsLatticeIn in
/-- The determinant `det (1 - R g)` can be computed on a lattice `R₀` in `R`, where `1 - R₀ g` is
the combination of the `R₀ g' - 1` with the single coefficient `-1` at `g`. -/
lemma _root_.Selmer.IsLatticeIn.det_one_sub {E : Type} [Field E] [EmbeddedNumberField E] {O : CoeffRing p} {R : GalRep p E n}
    {R₀ : Gal(Ω/E) →* Matrix n n O} (hR₀ : IsLatticeIn R R₀) (g : Gal(Ω/E)) :
    (1 - (R g).val).det = algebraMap O (PadicAlgCl p)
      ((Finsupp.single g (-1 : ↑O)).linearCombination O fun g' : Gal(Ω/E) ↦ R₀ g' - 1).det := by
  obtain ⟨F, -, hF : ∀ g : Gal(Ω/E), F (R₀ g) = R g, hF_det⟩ := hR₀.exists_algHom
  rw [Finsupp.linearCombination_single, neg_one_smul, neg_sub, ← hF, ← map_one F, ← map_sub]
  exact (hF_det _).1

/-- Sum the defects of the local Tate dual lattices of `T` above `p`. Each defect is the
length of crystalline cocycles modulo the cup-product orthogonal for the specified class.
Formerly `mainLatticeDefect`, since the sum is the local loss for the main summand in the
Ribet construction. -/
noncomputable def sumLocalTateDualDefects {E : Type} [Field E] [CMFieldWithRoot5040 E]
    {O : CoeffRing p} (T : Gal(Ω/E) →* Matrix r r O)
    (F : ∀ v : placesDividing E p, Filter (decompGroup (Gal(Ω/E)) (placeOver v.val)))
    (C : ∀ v : placesDividing E p, decompGroup (Gal(Ω/E)) (placeOver v.val) → O[X] → Prop)
    (U : placesDividing E p → (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ) : ℕ∞ :=
  ∑ v : placesDividing E p,
    Lift.dualDefect (InClass (F v) (C v) (U v)) (localLattice T v).tateDual

/-- The sum of the local defect and the crystalline Selmer length of the lift lattice. -/
noncomputable def mainLatticeSelmerBound {E : Type} [Field E] [CMFieldWithRoot5040 E] {O : CoeffRing p}
    (ramifiedPlaces : Set (FinPlace E)) (T : Gal(Ω/E) →* Matrix r r O)
    (Q : Finset (FinPlace E)) (γ : Gal(Ω/E)) (loss : ℕ∞) : ℕ∞ :=
  loss + crystallineSelmerLength ramifiedPlaces T Q γ

/-- With divisible coefficients, the cocycle length is bounded by the local defect plus the
crystalline Selmer length. This sum is finite. Let the `w j` form a tame generator family:
`w j` is not above `p`, `τ j` is the chosen tame generator at a place over `w j`, and `φ j` fixes
the `p ^ ν`-th roots of unity. Over the coefficient ring `O`, let the classes
`InClass (F v) (C v) (U v)` of local lattices at the places `v` above `p` contain the restrictions
of all `u x` and of the summands `summandRep T i`, which are `T` for `i = none` and `O(-e)` for
`i = some e`. Let the defects `dualDefect` of these summands have normalised sum at most
`card r * localDefect`, an explicit bound (`eventually_exists_inClass_sum_dualDefect_le`).
Let the `u x` be continuous and unramified off `p p₀ p₁`, `Q`, the places `w j` and their
conjugates, and `T` off `p p₀ p₁`, `Q` and `Q̄`. Let `selT = crystallineSelmerLength ramifiedPlaces T Q γ`, the
length of the Selmer group of `T` in `Frac(O) / O` of cocycles zero at `γ`, have normalised value at
most `sel < ∞`. Then the cocycles of `T` in `Frac(O) / O` that obey the relations among the
`u x g - 1` and vanish at the `τ j`, the inverses of their conjugates and `γ` have length at most a
number `b₀ = lossT + selT`, where the loss `lossT` (in the proof, the sum of the defects of `T`
above `p`) and the colengths modulo `p ^ ν` (`crystallineColength`) of the characters `O(-e)`,
`e < t`, have normalised sum at most `card r * localDefect`. -/
lemma mainLatticeSelmerBound_spec {E : Type} [Field E] [CMFieldWithRoot5040 E]
    {ramifiedPlaces : Set (FinPlace E)} {localDefect : NNReal} {ν : ℕ} {w : K → FinPlace E}
    {τ φ : K → Gal(Ω/E)} {O : CoeffRing p} (hw : IsTameGeneratorFamily ν w τ φ)
    {t : ℕ} {Q : Finset (FinPlace E)} {T : Gal(Ω/E) →* Matrix r r O}
    {u : Y → Gal(Ω/E) →* Matrix n n O}
    {F : ∀ v : placesDividing E p, Filter (decompGroup (Gal(Ω/E)) (placeOver v.val))}
    {C : ∀ v : placesDividing E p, decompGroup (Gal(Ω/E)) (placeOver v.val) → O[X] → Prop}
    {U : placesDividing E p → (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ}
    (hu_cl : ∀ (v : placesDividing E p) (x : Y), InClass (F v) (C v) (U v) (localLattice (u x) v))
    (hT_cl : ∀ (v : placesDividing E p) (i : Option (Fin t)),
      InClass (F v) (C v) (U v) (localLattice (summandRep T i) v))
    (h_sum : ∑ i : Option (Fin t), ∑ v : placesDividing E p, O.normLength
      (Lift.dualDefect (InClass (F v) (C v) (U v)) (localLattice (summandRep T i) v).tateDual) ≤
      card r * localDefect)
    (hu_cont : ∀ x : Y, Continuous (u x))
    (hu_unr : ∀ g ∈ inertiaAbove (placesDividing E p ∪ ramifiedPlaces ∪
      (.conjClosure Q ∪ (Set.range w).conjClosure))ᶜ, ∀ x : Y, u x g = 1)
    (hT_unr : ∀ g ∈ inertiaAbove (placesDividing E p ∪ ramifiedPlaces ∪ .conjClosure Q)ᶜ, T g = 1)
    (γ : Gal(Ω/E)) {sel : ℝ≥0∞} (h_selT : O.normLength (crystallineSelmerLength ramifiedPlaces T Q γ) ≤ sel)
    (h_fin : sel ≠ ⊤) :
    length O (ribetCocyclesVanishingOn u T (DivisibleQuot O) (.range (withConjInv τ)) γ) ≤
        mainLatticeSelmerBound ramifiedPlaces T Q γ (sumLocalTateDualDefects T F C U) ∧
      mainLatticeSelmerBound ramifiedPlaces T Q γ (sumLocalTateDualDefects T F C U) ≠ ⊤ ∧
      O.normLength (sumLocalTateDualDefects T F C U) +
          ∑ e : Fin t, O.normLength (crystallineColength (tateTwist p E O e) u ν) ≤
        card r * localDefect := by
  let : Fintype Y := Fintype.ofFinite Y
  let lossT := sumLocalTateDualDefects T F C U
  have h_loc : O.normLength lossT + ∑ e : Fin t,
      O.normLength (crystallineColength (tateTwist p E O e) u ν) ≤
      card r * localDefect := by
    dsimp only [lossT, sumLocalTateDualDefects]
    grw [← h_sum, sum_option, map_sum]
    refine add_le_add le_rfl (sum_le_sum fun e _ ↦ ?_)
    rw [← map_sum]
    exact normLength_mono
      (crystallineColength_le_sum_dualDefect hu_cl (fun v ↦ hT_cl v (some e)) ν)
  -- modulo every `p ^ M` the cocycles are counted by the loss and the Selmer group
  have h_main (M : ℕ) : length O (ribetCocyclesVanishingOn u T (QuotSpan (p ^ M : ↑O))
      (.range (withConjInv τ)) γ) ≤ lossT + crystallineSelmerLength ramifiedPlaces T Q γ :=
    (length_ribetCocyclesVanishingOn_le hw hu_cont hu_unr hT_unr M γ).trans
      (add_le_add (crystallineColength_le_sum_dualDefect hu_cl (fun v ↦ hT_cl v none) M)
        (length_selmerCocycles_le_crystallineSelmerLength ramifiedPlaces _ Q M γ))
  -- both are finite, so the bound holds with divisible coefficients
  have h_ne {a : ℕ∞} {b : ℝ≥0∞} (hb : b ≠ ⊤) (hab : O.normLength a ≤ b) : a ≠ ⊤ :=
    fun ha ↦ hb (by simpa [ha, normLength_top] using hab)
  have h_finite : lossT + crystallineSelmerLength ramifiedPlaces T Q γ ≠ ⊤ :=
    WithTop.add_ne_top.2 ⟨h_ne (by finiteness) (le_self_add.trans h_loc), h_ne h_fin h_selT⟩
  have h_cast := ENat.natCast_toNat h_finite
  have hℓ_ne : (p : ↑O) ≠ 0 := ne_zero_pow one_ne_zero (NeZero.ne _)
  have hℓ_unit : ¬IsUnit (p : ↑O) := fun h ↦ by
    simpa [IsDiscreteValuationRing.addVal_eq_zero_iff.2 h] using normLength_addVal_pow (O := O) 1
  have h_length := length_ribetCocyclesVanishingOn_divisibleQuot_le u T _ γ hℓ_ne hℓ_unit
    (fun M ↦ (h_main M).trans_eq h_cast.symm)
  exact ⟨h_length.trans_eq h_cast, h_finite, h_loc⟩

/-- For a family of representations with an attached triangle of primes and trace
relations, Ribet's construction gives a common element of the trace ideal. Its
leading coefficient at `π` is controlled by the local defects, the Selmer length,
the ramification of the twist, and the residual valuation cost. -/
lemma ribet_columns {E : Type} [Field E] [CMType E] [CMFieldWithRoot5040 E]
    {ν : ℕ} {w : K → FinPlace E} {τ φ : K → Gal(Ω/E)}
    [PadicIso p] {V : DescentPair E r n}
    {level : LiftLevel E} {ranks : LiftRankBounds} {groupOrder : ℕ}
    {ω θ : (w : FinPlace E) → MulChar (ResField w) ℂ} {L : LevelPlaces E}
    {c : ∀ i : V.ChosenIndex, (ResField (V.chosenPlace i))[X]}
    (hc : level.IsLiftSetting ranks ω V c L θ)
    (h_norm : ∀ (v : FinPlace E) i, ↑(level.levelPrime i) ∈ v.asIdeal → v.q = level.levelPrime i)
    (h_choice : ∀ (v : FinPlace E) i, ↑(level.levelPrime i) ∈ v.asIdeal →
      v ∈ level.chosenPlaces ∨ star v ∈ level.chosenPlaces)
    (h_groupOrder : level.IsCommonInertiaOrder ranks.r groupOrder)
    {bad Q : Finset (FinPlace E)} (h_bad : level.placesAboveLevel ⊆ bad)
    {levelPlaceCount : ℕ}
    (h_count : ∀ T : Finset (FinPlace E), (T : Set (FinPlace E)) ⊆ level.placesAboveLevel →
      T.card ≤ levelPlaceCount)
    {ψ : Gal(Ω/E) →* PadicAlgCl p} {ram : ℝ≥0∞} (h_twist : IsAuxTwist bad Q ψ ram)
    [Fintype K] [LinearOrder K] {ty : K →o {e : Fin V.rankDiff // 0 < e.val}} {g₀ : Gal(Ω/E)}
    {separation budget : ℕ} (h_tri : IsPrimeTriangle ν w τ φ g₀ V.rankDiff ty separation budget)
    {oddBound : ℕ} (h_oddBound : oddBound ≠ 0)
    (h_odd_length : ∀ᶠ O : CoeffRing p in atTop, ∀ e < V.rankDiff, ∀ ν : ℕ,
      length O (shaOdd p E O e ν) ≤ addVal O oddBound)
    -- the representations of a type
    {u : Y → GalRep p E n} {J' : (E →+* ℂ) → Multiset ℤ}
    (h_type : ∀ x : Y, IsRepOfType level.placesAboveLevel V V.rankDiff J'
      (fun i : V.ChosenIndex ↦ scaledTypePoly V c i * (X - 1) ^ V.rankDiff)
      (.conjClosure Q ∪ (Set.range w).conjClosure) (u x))
    (h_quad : ∀ x : Y, ∀ g ∈ inertiaAbove (Set.conjClosure Q),
      ((u x g).val - ψ g • 1) * ((u x g).val - 1) = 0)
    -- the lifts and their main summands
    {𝓧 : Set Y} {R : 𝓧 → GalRep p E r}
    (h_span : ∀ x : 𝓧, ∀ᶠ O : CoeffRing p in atTop,
      ∀ v : Gal(Ω/E) →* Matrix r r O, IsLatticeIn (R x) v →
        Submodule.span O (Set.range v) = ⊤)
    (h_trace : ∀ (x : 𝓧) (g : Gal(Ω/E)), (u x g).val.trace =
      ψ g * (R x g).val.trace + ∑ e ∈ range V.rankDiff, cyclotomicInv p E (PadicAlgCl p) g ^ e)
    {γ : 𝓧 → Gal(Ω/E)} {ζ : 𝓧 → intQpBar p}
    (h_lat : ∀ x : 𝓧, HasTwistedLattice ψ (R x) (γ x) (ζ x))
    -- the tied relations
    {S : Subalgebra (intQpBar p) (Y → MvPolynomial K (PadicAlgCl p))}
    {𝒥 : Submodule S (Y → MvPolynomial K (PadicAlgCl p))} {H : K → (intQpBar p)[X]}
    (h𝒥 : IsTraceIdeal 𝒥 (fun (x : Y) (g : Gal(Ω/E)) ↦ (u x g).val) (p ^ ν) τ φ id H)
    (hH : ∀ j : K, (H j).eval 1 = 1)
    -- the lift, and the Selmer group of its twisted main summand with divisible coefficients
    (π : 𝓧)
    (hR_unr : ∀ g ∈ inertiaAbove (placesDividing E p ∪ level.placesAboveLevel)ᶜ, R π g = 1)
    (ϵ : Sigma (SummandCoordIndex r (t := V.rankDiff)) ≃ n)
    {localDefect : NNReal} (h_local : HasLiftLocalDefectBound u (R π) ϵ π localDefect)
    {sel : ℝ≥0∞} (h_sel : HasDivisibleSelmerLengthLe level.placesAboveLevel ψ (R π) Q (γ π) (ζ π) sel)
    (h_fin : sel ≠ ⊤) :
    ∃ d : PadicAlgCl p,
      IsCommonRibetElement 𝒥 (fun (g : Gal(Ω/E)) (x : Y) ↦ (1 - (u x g).val).det) π d ∧
      ellVal d + 2 * padicValNat p groupOrder ≤
        sel + 2 * V.rankDiff * ram + card r * localDefect +
        ribetError V.rankDiff levelPlaceCount (padicValNat p oddBound)
          (padicValNat p groupOrder) separation budget := by
  classical
  let : Fintype Y := Fintype.ofFinite Y
  -- Choose a ring `O` that carries all data, check the hypotheses of Ribet's lemma
  -- `exists_isCommonRibetElement_addVal_le` over `O`, and add up the losses in its bound for `d`.
  obtain ⟨-, hψ : IsFromU1 (placesDividing E p) Q ψ, -⟩ := id h_twist
  have : NeZero V.rankDiff := .of_pos hc.odd.2.pos
  have h_dual (x : Y) : IsConjSelfDual V.rankDiff (u x) := (h_type x).toIsConjSelfDual
  -- the models: at `π` the one of `h_sel`, with its Selmer bound; elsewhere those of `h_lat`
  have h_lat' (x : 𝓧) : ∀ᶠ O : CoeffRing p in atTop,
      ∃ (u : Gal(Ω/E) →* Matrix r r O) (ψ' : Gal(Ω/E) →* O) (ζ' : ↑O),
        IsTwistedLattice ψ (R x) (γ x) (ζ x) u ψ' ζ' ∧
        (x = π → O.normLength (crystallineSelmerLength level.placesAboveLevel (twistRep (.id O) ψ' u) Q (γ x)) ≤ sel) := by
    obtain rfl | hx := eq_or_ne x π
    · exact Eventually.mono h_sel fun _ ⟨u, ψ', ζ', h_tw, h_le⟩ ↦ ⟨u, ψ', ζ', h_tw, fun _ ↦ h_le⟩
    · exact Eventually.mono (h_lat x) fun _ ⟨u, ψ', ζ', h_tw⟩ ↦ ⟨u, ψ', ζ', h_tw, hx.elim⟩
  simp only [HasLiftLocalDefectBound] at h_local
  obtain ⟨O, h_def, h_odd, ⟨H', hH', hH'_one⟩, R₀, ψ', ζ', u', h_model, hT_span, hu', hu'_block⟩ :=
    (h_local.and <| h_odd_length |>.and <|
      eventually_exists_map_eq_and_eval_one hH |>.and <|
      eventually_exists_twistedLattice_and_block_lattices h_dual h_span h_trace h_lat' ϵ).exists
  have h_tw x := (h_model x).1
  have h_selT x := (h_model x).2
  -- the main summands `T x` of the lattices `u' x`, `x ∈ 𝓧`
  let T (x : 𝓧) : Gal(Ω/E) →* Matrix r r O := twistRep (.id O) (ψ' x) (R₀ x)
  have hu'_cont (x : Y) : Continuous (u' x) := (hu' x).continuous (h_type x).continuous
  have hu'_unr (g : Gal(Ω/E)) (hg : g ∈ inertiaAbove (placesDividing E p ∪ level.placesAboveLevel ∪
      (.conjClosure Q ∪ (Set.range w).conjClosure))ᶜ) (x : Y) : u' x g = 1 :=
    (hu' x).eq_one ((h_type x).eq_one_of_mem_inertiaAbove g hg)
  -- the classes of local lattices above `p`, and the losses and the Selmer group at the lift
  have hT_loc : ∀ v ∈ placesDividing E p, ∀ g ∈ decompGroup (Gal(Ω/E)) (placeOver v),
      T π g = R₀ π g := fun v hv g hg ↦ (h_tw π).twistRep_apply_eq_of_eq_one
    (hψ.eq_one_of_mem_decompGroup hv v.isPlaceOver_placeOver hg)
  obtain ⟨F, C, U, hu_cl, hT_cl, h_sum⟩ :=
    h_def (T π) (R₀ π) u' (hu'_block π) hu' (h_tw π).isLatticeIn hT_loc
  replace h_selT : O.normLength (crystallineSelmerLength level.placesAboveLevel (T π) Q (γ π)) ≤ sel := h_selT π rfl
  have hw : IsTameGeneratorFamily ν w τ φ := h_tri.isTameGeneratorFamily
  let lossT := sumLocalTateDualDefects (T π) F C U
  obtain ⟨h_length, h_finite, h_loc⟩ :=
    mainLatticeSelmerBound_spec (localDefect := localDefect) hw hu_cl hT_cl h_sum hu'_cont hu'_unr
      ((h_tw π).twistRep_eq_one_of_mem_inertiaAbove hψ hR_unr) (γ π) h_selT h_fin
  -- The determinant estimate takes a natural length bound. Finiteness justifies the cast.
  let b₀ := (mainLatticeSelmerBound level.placesAboveLevel (T π) Q (γ π) lossT).toNat
  have hb₀_eq : (b₀ : ℕ∞) = mainLatticeSelmerBound level.placesAboveLevel (T π) Q (γ π) lossT :=
    ENat.natCast_toNat h_finite
  have hb₀ := h_length.trans_eq hb₀_eq.symm
  -- the tame places, and the test points `s`, which detect cocycles together with `g₀`
  obtain ⟨W, _, q, δ, o, hq, hq_cover, hδ, ho⟩ :=
    exists_tame_relations hc h_norm h_choice h_groupOrder h_bad h_count
      h_twist h_type h_quad hu' (h_tw π).twist_eq
  obtain ⟨s, -, hs_card : (card K + (#s + 1)) * (separation) ≤ budget, hs, -⟩ :=
    h_tri.exists_test_points
  have h_detect (e : ℕ) : IsDetectedBy (selmerModule (tateTwist p E O e) (placesDividing E p) ∅
      (QuotSpan (p ^ ν : ↑O))) (insert g₀ s) :=
    fun z hz h_zero ↦ hs O e z hz (h_zero g₀ (by simp)) fun g hg ↦ h_zero g (by simp [hg])
  let s' : Finset (Gal(Ω/E)) := insert g₀ s ∪ image (withConjInv τ) univ
  have hs'_card : #s' ≤ 2 * (card K + (#s + 1)) := by
    grw [card_union_le, card_insert_le, card_image_le, card_univ, card_prod, card_bool]
    omega
  -- the characters `χ e`, which `g₀` separates up to `p ^ (halfGap h)`
  let χ (e : Fin V.rankDiff) : Gal(Ω/E) →* O := cyclotomicInv p E O ^ e.1
  have h_sep (e : Fin V.rankDiff) : ∏ e' ∈ {e}ᶜ, (χ e g₀ - χ e' g₀) ∣ p ^ (separation) := by
    simpa [χ, cyclotomicInv] using map_dvd (algebraMap ℤ_[p] O) (h_tri.prod_dvd e)
  let ϵ' : r ⊕ Fin V.rankDiff ≃ n := (summandCoordIndexEquiv r V.rankDiff).trans ϵ
  have h_block (x : 𝓧) (g : Gal(Ω/E)) :
      u' x g = reindex ϵ' ϵ' (fromBlocks (T x g) 0 0 (diagonal fun e ↦ χ e g)) := by
    simp [ϵ', χ, T, hu'_block x, blockDiagonal'_summandRep]
  have hχγ (x : 𝓧) (e : Fin V.rankDiff) : χ e (γ x) = 1 := by
    simp [χ, cyclotomicInv, (h_tw x).cyclotomicChar_eq_one]
  have hχδ (k : W × Bool) (e : Fin V.rankDiff) : χ e (withConjInv δ k) = 1 := by
    simp [χ, (hq.cyclotomicInv_withConjInv_eq_one_and_dvd O k).1]
  -- the trace ideal over `O` for the doubled families, whose factors are `1` modulo `p ^ ν`
  have h𝒥' : IsTraceIdeal (S := restrictToCoeffRing S O) 𝒥 (fun x : Y ↦ u' x) (p ^ ν)
      (withConjInv τ) (withConjInv φ) Prod.fst H' := h𝒥.of_isLatticeIn hw h_dual hu' hH'
  have hH'_dvd (e : Fin V.rankDiff) (k : K × Bool) :
      (p ^ ν : ↑O) ∣ (H' k.1).eval (χ e (withConjInv φ k)) - 1 :=
    hw.dvd_eval_cyclotomicInv_sub_one (hH'_one k.1) e k
  -- the cost of the character `χ e`
  let cost (e : Fin V.rankDiff) : ℕ∞ :=
    crystallineColength (tateTwist p E O e) u' ν + length O (shaOdd p E O e ν)
  have h_cost (e : Fin V.rankDiff) (Z : Submodule O (Gal(Ω/E) → Unit → QuotSpan (p ^ ν : ↑O)))
      (hZ : ∀ z ∈ Z, IsCharacterCocycle u' (χ e) (withConjInv δ) (γ π) g₀ z) :
      HasTriangleCost Z τ (fun j ↦ (conjGal (τ j))⁻¹) φ (fun j ↦ (conjGal (φ j))⁻¹)
        {j : K | (ty j).val = e} (p ^ (separation)) (cost e) ∧ IsDetectedBy Z s' :=
    hasTriangleCost_of_isCharacterCocycle h_tri hu'_cont hq hq_cover hu'_unr e
      (h_tw π).mem_inertiaAbove (h_detect e) hZ
  obtain ⟨d, ⟨h_mem, h_zero, f, hf_mem, hf_low, hf_top⟩, hd_le⟩ :=
    exists_isCommonRibetElement_addVal_le u' 𝒥 (S := restrictToCoeffRing S O) ϵ' π T
      (hξ₀ := by simp [χ]) (hu_block := h_block) (hρ_span := hT_span π)
      (hργ := fun x ↦ (h_tw x).apply_eq_smul) (hy_unit := fun x ↦ (h_tw x).isUnit_sub_one)
      (hξγ := hχγ) (hp := NeZero.ne _) (h𝒥 := h𝒥') (hε := hH'_dvd) (a := g₀) (hC_dvd := h_sep)
      (ty := ⟨fun j ↦ ty j, ty.mono⟩) (hb₀ := hb₀) (hξδ := hχδ) (hδ_poly := hδ) (hb := h_cost)
  rw [hb₀_eq, mainLatticeSelmerBound] at hd_le
  refine ⟨d, ?_, ?_⟩
  · -- Recover the determinant on the given representations from the lattice computation.
    simp only [(hu' _).det_one_sub]
    exact ⟨fun g ↦ h_mem _, fun g x ↦ h_zero _ x, f, fun g ↦ hf_mem _, hf_low, hf_top⟩
  · exact ellVal_add_le_of_addVal_le h_oddBound hs_card hs'_card h_loc h_selT
      (fun e ↦ h_odd e e.isLt ν) ho hd_le

end RibetColumns

end Selmer
end GoodTwists
