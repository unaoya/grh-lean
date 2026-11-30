module

public import Lib.Cohomology.Etale.Basic
public import Lib.General.Algebra.AdicCompletion

/-! # Elementary algebra for p-adic tests and Witt vectors -/

@[expose] public section

noncomputable section

namespace New.Period

open WittVector ZMod PadicInt

variable {p : ℕ} [ThePrime p] {A R S : Type*} [CommRing A] [CommRing R] [CharP R p] [CommRing S]

/-- `W(R)` is a `ℤ_p = W(𝔽_p)`-algebra for every ring `R` of characteristic `p`. -/
instance : Algebra ℤ_[p] (WittVector p R) :=
  ((WittVector.map (castHom dvd_rfl R)).comp (equiv p).symm).toAlgebra

/-- For an `A`-algebra `S`, the Witt vectors `W(S)` are a `W(A)`-algebra through `W` of the
structure map. -/
instance (priority := low) [Algebra A S] : Algebra (WittVector p A) (WittVector p S) :=
  (WittVector.map (algebraMap ..)).toAlgebra

end New.Period

namespace New.Variety

open CategoryTheory CommAlgCat WittVector

variable {p : ℕ} [ThePrime p]

/-- For a ring S with a map to W(k), by default S = W(k), the functor sending a k-algebra b to
its p-typical Witt vectors W(b), as an S-algebra. -/
def wittFunctor {k : Type} [CommRing k] (S : Type := WittVector p k) [CommRing S]
    [Algebra S (WittVector p k)] : CommAlg k ⥤ CommAlg S where
  -- `W(b)` is an `S`-algebra through `S → W(k) → W(b)`.
  obj b := @CommAlgCat.of S _ (WittVector p b) _
    ((WittVector.map (algebraMap k b)).comp (algebraMap S (WittVector p k))).toAlgebra
  map f := by
    use map f.hom
    exact fun s ↦ WittVector.ext fun n ↦ f.hom.commutes' _

end New.Variety

end

namespace New.Variety

open Ideal WittVector Metric Perfection PadicComplex RingHom Valuation Valued ValuationRing

variable {p : ℕ} [Fact p.Prime] {R R' : Type} [CommRing R] [CommRing R'] [Fact ¬IsUnit (p : R)]
  [Fact ¬IsUnit (p : R')] (f : R →+* R')

/-- The tilt `PreTilt R p` is the inverse limit of `R / p` along `x ↦ x ^ p`. A ring homomorphism
`f : R → R'` induces the ring homomorphism `tiltMap f` between the tilts, which applies `f` modulo
`p` to each component. -/
def tiltMap : PreTilt R p →+* PreTilt R' p := map p (quotientMap _ f (by simp))

end New.Variety

namespace New

/-- The ring of integers `valRingCp p` of `ℂ_p` (its elements of norm at most `1`) as a type, for
the prime `p` fixed by the class `ThePrime p`. -/
abbrev OC {p : ℕ} [ThePrime p] : Type := ↥(valRingCp p)

variable {p : ℕ} [ThePrime p]

/-- `p` is not a unit in `O_C`, as `‖p‖ < 1`. -/
instance : Fact ¬IsUnit (p : OC) :=
  ⟨by simp [isUnit_iff_dvd_one, valRingCp.dvd_iff_norm_le, norm_p_lt_one]⟩

end New

namespace New.Variety

/-- The field k has characteristic zero and comes with an embedding in Q̄_p, the algebraic
closure of ℚ_p, for the fixed prime p. -/
class EmbeddedInQpBar (p : outParam ℕ) (k : outParam Type) [Field k] extends ThePrime p,
  Algebra k (PadicAlgCl p), CharZero k

end New.Variety

namespace New.Variety

open PrimeSpectrum CategoryTheory TensorProduct Period Ideal Function Module LinearMap WittVector
  Flat AlgebraTensorModule LocallyConstant Nat ZMod IsSMulRegular AlgebraicGeometry.StructureSheaf

variable (M S : Type _) {S' Λ : Type*} [CommRing M] [CommRing S] [CommRing S'] [Algebra M S]
  [AddCommGroup Λ] {f : S →+* S'} {p : ℕ} [ThePrime p]

/-- For an M-algebra S there is a ring map f from the locally constant functions Spec S → M to S
such that, for every prime q, f(x) and x(q) have the same image in the localisation S_q. -/
lemma exists_ringHom_of_locallyConstant :
    ∃ f : LocallyConstant (PrimeSpectrum S) M →+* S,
      ∀ (x : LocallyConstant (PrimeSpectrum S) M) (q : PrimeSpectrum S),
      algebraMap S (Localization.AtPrime q.asIdeal) (f x) =
        algebraMap M (Localization.AtPrime q.asIdeal) (x q) := by
  -- A locally constant `x` gives the section `q ↦ x q` of the structure sheaf, and global sections
  -- come from `S`.
  have h_sec (x : LocallyConstant (PrimeSpectrum S) M) :
      ∃ s : S, ∀ q : PrimeSpectrum S, toPiLocalization S s q = algebraMap M _ (x q) := by
    obtain ⟨s, hs⟩ := toOpenₗ_top_bijective.surjective
      ⟨fun q ↦ algebraMap M (Localizations S q.val) (x q.val), fun q ↦ by
        -- On the open fibre `U` of `x` through `q` the section is the fraction `x q / 1`.
        let U : TopologicalSpace.Opens (PrimeSpectrum S) :=
          ⟨x ⁻¹' {x q.val}, x.isLocallyConstant {x q.val}⟩
        have hq : q.val ∈ U := rfl
        refine ⟨U, hq, homOfLE le_top, algebraMap M S (x q.val), 1, fun q' ↦
          ⟨(ne_top_iff_one _).mp q'.val.isPrime.ne_top, ?_⟩⟩
        have h_fibre : x q'.val = x q.val := q'.property
        rw [← h_fibre]
        rfl⟩
    exact ⟨s, fun q ↦ congrArg (fun σ ↦ σ.val ⟨q, trivial⟩) hs⟩
  choose toFun hf using h_sec
  -- Each ring map axiom is checked after the injective map `toPiLocalization S`, that is, in
  -- every localisation, where it holds by `hf`.
  refine ⟨{ toFun, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hf⟩
  all_goals simp [← (toPiLocalization_injective S).eq_iff, funext_iff, hf]

/-- Let f : S → S' be a ring map such that any two elements of S' become comparable for divisibility
after the partition given by f(e), for an idempotent e of S (`New.Variety.IsComparableRing`). Then
pull-back of locally constant Λ-valued functions from Spec S to Spec S' is onto. -/
lemma comapAddMonoidHom_surjective_of_isComparableRing (h_comparable : IsComparableRing f) :
    Surjective (comapAddMonoidHom (Z := Λ) ⟨PrimeSpectrum.comap f, continuous_comap f⟩) := by
  -- It suffices to hit the function equal to `a` on the locus of an idempotent `y`.
  refine locallyConstant_mem_of_indicator (S := AddMonoidHom.range _) fun a y hy ↦ ?_
  obtain ⟨e, he, h₁, h₂⟩ : ∃ e : S, IsIdempotentElem e ∧
      y ∣ f e * (1 - y) ∧ 1 - y ∣ (1 - f e) * y := h_comparable y (1 - y)
  -- Multiply `h₁` by `1 - y` and `h₂` by `y`: both `f e (1 - y)` and `(1 - f e) y` vanish.
  have h_fe_mul : f e * (1 - y) = 0 := by grind [dvd_def, IsIdempotentElem]
  have h_mul_y : (1 - f e) * y = 0 := by grind [dvd_def, IsIdempotentElem]
  obtain rfl : f e = y := by linear_combination h_fe_mul - h_mul_y
  exact ⟨indicator (LocallyConstant.const _ a) (isClopen_iff.2 ⟨e, he, rfl⟩), rfl⟩

/-- The functor sending a commutative ring S to the ℤ/p-algebra of locally constant functions Spec
S → ℤ/p. -/
def locConstAlg : CommRingCat ⥤ CommAlg (ZMod p) where
  obj A := CommAlgCat.of (ZMod p) (LocallyConstant (PrimeSpectrum A) (ZMod p))
  map f := CommAlgCat.ofHom (comapₐ (ZMod p) ⟨_, continuous_comap f.hom⟩)

/-- For every commutative ring A, the algebra of locally constant functions Spec A → ℤ/p
(`New.Variety.locConstAlg`) is perfect. -/
instance perfectRing_locConstAlg (A : CommRingCat) : PerfectRing (locConstAlg A) p := by
  -- Frobenius is the identity, by Fermat's little theorem at each point.
  have h_frob : (fun x : locConstAlg A ↦ x ^ p) = _root_.id :=
    funext fun x ↦ ext fun _ ↦ pow_card _
  exact ⟨by simpa only [h_frob] using bijective_id⟩

end New.Variety

namespace New.Variety

open CategoryTheory Functor CommAlgCat TensorProduct Ideal AdicCompletion Period WittVector
  Function Module LinearMap Nat Finset Additive

/-- If S is absolutely integrally closed, then for every unit x of S there is a homomorphism χ from
ℚ to Sˣ with χ(1) = x, that is, a compatible system of roots of x. -/
lemma exists_compatible_roots {S : Type} [CommRing S] [h : IsAbsIntegrallyClosed S]
    (x : Additive Sˣ) : ∃ χ : ℚ →+ Additive Sˣ, χ 1 = x := by
  -- Units of `S` have `k`-th roots, so `Sˣ` is a divisible group, that is, an injective `ℤ`-module.
  have h_root {k : ℕ} (hk : k ≠ 0) (y : Additive Sˣ) : ∃ z : Additive Sˣ, k • z = y := by
    have : NeZero k := ⟨hk⟩
    obtain ⟨z, hz⟩ : ∃ z : S, z ^ k = (y.toMul : S) := IsAbsIntegrallyClosed.exists_pow_eq k _
    exact ⟨.ofMul (.ofPow _ z hk hz), Units.ext hz⟩
  let h_div_nat : DivisibleBy (Additive Sˣ) ℕ := divisibleByOfSMulRightSurj _ ℕ h_root
  let h_div_int : DivisibleBy (Additive Sˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  -- Extend `n ↦ n • x` from `ℤ` to `ℚ`.
  obtain ⟨χ, hχ⟩ : ∃ χ : ℚ →+ Additive Sˣ, χ.comp (Int.castAddHom ℚ) = zmultiplesHom _ x :=
    (Module.Baer.of_divisible _).extension_property_addMonoidHom _ Int.cast_injective _
  exact ⟨χ, by simpa using DFunLike.congr_fun hχ 1⟩

end New.Variety

namespace New.Variety

open Ideal

variable {S : Type} [CommRing S] (p : ℕ)

/-- In a nontrivial ring that is `p`-adically complete, `p` is not a unit. -/
instance not_isUnit_p [Nontrivial S] [IsAdicComplete (span {(p : S)}) S] : Fact ¬IsUnit (p : S) :=
  -- if `p` is a unit, all its powers divide `0 - 1`, so `0 = 1` by separatedness
  ⟨fun h ↦ zero_ne_one (eq_of_forall_pow_dvd_sub (p : S) fun n ↦ (h.pow n).dvd)⟩

end New.Variety
