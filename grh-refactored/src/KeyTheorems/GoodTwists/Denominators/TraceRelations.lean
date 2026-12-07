module

public import KeyTheorems.GoodTwists.PrimeTriangles.TateTwistCocycles
public import KeyTheorems.GoodTwists.LiftRepresentations.RowsAndColumnsFromLabels
public import KeyTheorems.GoodTwists.LiftRepresentations.CrystallineDefect
public import KeyTheorems.GoodTwists.LiftRepresentations.LocalLattices
public import KeyTheorems.GoodTwists.LocalLoss.TateDualBound
public import NumberTheory.NumberFields.General.NumberTheory.CoefficientInclusion
public import KeyTheorems.GoodTwists.Denominators.BlockLattices
public import KeyTheorems.GoodTwists.Denominators.RibetValuationCost

/-!
# Trace relations and local defects for Ribet's method

Trace ideals transfer from the algebraic closure to a coefficient ring and are compatible with
conjugate self-duality. The local classes of the associated block diagonal lattices give
crystalline colengths and a bound on the sum of local defects.
Here `NumberFields.ellVal` is the valuation on `ℚ̄_p` with `ellVal p = 1`, with negative values replaced
by 0, and `ClassField.inertiaAbove S` is the union of the inertia groups above `S`. The primes
`p₀ = D.levelPrime 0` and `p₁ = D.levelPrime 1` give the principal level.

## Main definitions and results

* `GoodTwists.Selmer.crystallineColength_le_sum_dualDefect`: at each place `v` above `p` let the lattices
  of all `u x` and of `ρ` lie in the class `InClass (F v) (C v) (U v)`. Then the crystalline members
  have colength, among Ribet's cocycles modulo `p ^ M`, at most the sum over `v` of the defects
  `dualDefect`.

Notions from other files:
* `NumberFields.CoeffRing`: rings of integers of finite Galois extensions of `ℚ_p` inside `ℚ̄_p`; their
  `normLength` is length over `O`, scaled so that `O/p` has length 1.
* `Selmer.tateTwist`: the rank-one representation `O(-e)`, given by the power `e` of the inverse
  `Selmer.cyclotomicInv` of the cyclotomic character.
* `GoodTwists.Selmer.crystallineColength`: the length of the cocycles of a summand that obey the linear
  relations among the `u x g - 1`, modulo those that obey the crystalline relations above `p`.
* `GoodTwists.Selmer.IsLiftSetting`: a descent pair `V` (`ThetaLift.DescentPair`) has the places of the data and
  of the twist `ϑ`, an odd rank `card r ≤ D.r` and an odd difference of ranks `V.rankDiff ≤ D.t`.
  Its type polynomials `c i` are monic squarefree polynomials of degree `card r` over the residue
  fields at the chosen places above `p₀` and `p₁`, with conditions on their roots.
* `PadicHodge.Lift.InClass F C U`: the local lattices `Y` such that `Bmax ⊗ Y` is spanned by the periods
  fixed both near `1` and along the filter `F`, the Hodge–Tate jumps lie in the sets `U`, and every
  polynomial `Q` with `C s Q` kills the inertial element `s` on the periods.

## Relation to the literature

Source: new. Block diagonal lattices and the bound on the sum of local defects for the cocycles of
Ribet's method, shown for this proof. The references below concern ingredients.

The torsion cocycles that Ribet's method produces in the summands of a lift's Galois representation
need not reduce from crystalline ones. Local duality and a case analysis on p bound their total
distance from the crystalline condition, over all summands and places above p, by an explicit bound.
It is known that torsion crystalline classes can miss reductions of crystalline ones by a bounded
defect that vanishes for small weights. Related work: Sweeting, On the Bloch–Kato conjecture for some
four-dimensional symplectic Galois representations, 2025; Chang–Diamond, Extensions of rank one
(φ,Γ)-modules, 2011; T. Liu, Torsion p-adic Galois representations and a conjecture of Fontaine,
2007.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open Rows

open GoodTwists

open FiniteGL

namespace GoodTwists
namespace Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer

section RibetElement

open Matrix Polynomial Fintype Module Filter ENNReal Finset CoeffRing

open IsDiscreteValuationRing (addVal)

section TraceIdeals

variable {p : ℕ} [ThePrime p]
  {E : Type} [Field E] [CMFieldWithRoot5040 E]
  {K Y n r : Type} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  {t ν : ℕ} {w : K → FinPlace E} {τ φ : K → Gal(Ω/E)} {O : CoeffRing p}

/-- Ribet's cocycles vanish on the kernel of `u`: a cocycle `z` that obeys the linear relations
among the `u x g - 1` vanishes at every `g` with `u x g = 1` for all `x`. -/
lemma ribetCocycles.apply_eq_zero {u : Y → Gal(Ω/E) →* Matrix n n O}
    {ρ : Gal(Ω/E) →* Matrix r r O} {b : ↑O} {z : Gal(Ω/E) → r → QuotSpan b}
    (hz : z ∈ ribetCocycles u ρ b) {g : Gal(Ω/E)} (hg : ∀ x : Y, u x g = 1) : z g = 0 := by
  simpa using (mem_ribetCocycles.1 hz).2 (.single g 1) (by simp [funext_iff, hg])

open Ideal IsLocallyConstant in
/-- Let `z` be a cocycle for `ρ` modulo `b` that obeys the linear relations among the `u x g - 1`
(`ribetCocycles`), where the `u x` are continuous and trivial on the inertia groups outside
`S`. Then `z` is continuous and unramified outside `S`, so it lies in the Selmer module for `S`
and for every set `L` of relations that it obeys. -/
lemma ribetCocycles.mem_selmerModule [Finite Y] {u : Y → Gal(Ω/E) →* Matrix n n O}
    (hu_cont : ∀ x : Y, Continuous (u x)) {S : Set (FinPlace E)}
    (h_unr : ∀ g : Gal(Ω/E), g ∈ inertiaAbove Sᶜ → ∀ x : Y, u x g = 1)
    {ρ : Gal(Ω/E) →* Matrix r r O} {b : ↑O} [NeZero b] {z : Gal(Ω/E) → r → QuotSpan b}
    (hz : z ∈ ribetCocycles u ρ b) {L : Set (Gal(Ω/E) →₀ Matrix r r O)}
    (hzL : z ∈ obeying L (QuotSpan b)) : z ∈ selmerModule ρ S L (QuotSpan b) := by
  let : Fintype Y := Fintype.ofFinite Y
  obtain ⟨e, h_determined⟩ := exists_forall_apply_eq_of_reduction_eq u ρ hz
  have h_coc : ∀ g g' : Gal(Ω/E), z (g * g') = z g + ρ g • z g' :=
    mem_obeying_cocycleRelations.1 hz.1
  refine mem_selmerModule_iff.2 ⟨h_coc, fun g hg ↦ apply_eq_zero hz (h_unr g hg), hzL, ?_⟩
  -- The cocycle factors through the locally constant reduction of the matrices.
  have h_red : IsLocallyConstant fun g x ↦ (u x g).map (span {b ^ e}).mkQ := (iff_continuous _).2
    (continuous_pi fun x ↦ (hu_cont x).matrix_map (span {b ^ e}).continuous_mkQ)
  exact (iff_eventually_eq _).2 fun g ↦ (h_red.eventually_eq g).mono fun _ hg ↦ h_determined hg

-- Keeps definitional checks from unfolding the finite sums.
/-- Let every `u x` be conjugate self-dual with twist `t`. Let `w j` be new places with tame
generators `τ j` and elements `φ j` that fix the `p ^ ν`-th roots of unity. Let `𝒥` be a trace
ideal. Then `𝒥` is also a trace ideal for the doubled families `withConjInv τ`, `withConjInv φ`,
which add the inverses of the conjugates; both copies of `j` use the variable `X j`. -/
lemma isTraceIdeal_withConjInv (hw : IsTameGeneratorFamily ν w τ φ)
    {S : Subalgebra O (Y → MvPolynomial K (PadicAlgCl p))}
    {𝒥 : Submodule S (Y → MvPolynomial K (PadicAlgCl p))} {H : K → O[X]}
    {u : Y → GalRep p E n} (hu : ∀ x : Y, IsConjSelfDual t (u x))
    (h𝒥 : IsTraceIdeal 𝒥 (fun (x : Y) (g : Gal(Ω/E)) ↦ (u x g).val) (p ^ ν : ↑O) τ φ id H) :
    IsTraceIdeal 𝒥 (fun (x : Y) (g : Gal(Ω/E)) ↦ (u x g).val) (p ^ ν : ↑O) (withConjInv τ)
      (withConjInv φ) Prod.fst H := by
  -- On the copy `(j, true)` the relation is the old one. On `(j, false)`, duality turns each trace
  -- into a power of `χ = cyclotomicInv` times a trace at `g' = (g ^ c)⁻¹`. As `χ` is `1` at
  -- `τ_j ^ (-c)` and `1` modulo `p ^ ν` at `φ_j ^ (-c)`, the new relation is `χ g ^ (t - 1)` times
  -- the old one at `g'`, up to a combination of the `p ^ ν • trace`.
  refine ⟨h𝒥.X_mem, h𝒥.charpoly_coeff_mem, h𝒥.smul_trace_mem, fun g ⟨j, copy⟩ ↦ ?_⟩
  cases copy
  case true => exact h𝒥.trace_relation_mem g j
  let k : K × Bool := (j, false)
  let g' : Gal(Ω/E) := (conjGal g)⁻¹
  let χ : Gal(Ω/E) →* O := cyclotomicInv p E O
  have h_dual (f : K → Gal(Ω/E)) (i : ℕ) (x : Y) :
      (u x (withConjInv f k ^ i * g)).1.trace =
        χ (withConjInv f k ^ i * g) ^ (t - 1) • (u x (f j ^ i * g')).1.trace := by
    simpa [k, g', χ, idOrConjInv, cyclotomicInv, trace_mul_comm _⁻¹, O.1.smul_def] using
      (hu x).trace_conj ((f j)⁻¹ ^ i * conjGal g)
  obtain ⟨hχτ : χ (withConjInv τ k) = 1, hχφ⟩ := hw.cyclotomicInv_withConjInv_eq_one_and_dvd O k
  have h_one (x : Y) : (u x g).1.trace = χ g ^ (t - 1) • (u x g').1.trace := by
    simpa using h_dual τ 0 x
  have h_τ (x : Y) : ((u x (withConjInv τ k)).1 * u x g).trace =
      χ g ^ (t - 1) • ((u x (τ j)).1 * u x g').trace := by
    simpa [hχτ] using h_dual τ 1 x
  have h_φ (i : ℕ) (x : Y) : ((u x (withConjInv φ k)).1 ^ i * u x g).trace =
      (χ (withConjInv φ k) ^ ((t - 1) * i) * χ g ^ (t - 1)) •
        ((u x (φ j)).1 ^ i * u x g').trace := by
    simpa [mul_pow, ← pow_mul'] using h_dual φ i x
  have h_smul (c : ↑O) {f : Y → MvPolynomial K (PadicAlgCl p)} (hf : f ∈ 𝒥) :
      c • f ∈ 𝒥 := by
    rw [Algebra.smul_def]
    exact 𝒥.smul_mem ⟨_, S.algebraMap_mem c⟩ hf
  -- Expand the evaluation in powers of Frobenius and collect the differences of the scalars.
  let G : O[X] := (X - 1) * H j
  let errorCoeff (i : ℕ) : ↑O :=
    (χ (withConjInv φ k) ^ ((t - 1) * i) - 1) * G.coeff i
  let err (x : Y) : PadicAlgCl p := ∑ i ∈ range (G.natDegree + 1),
    errorCoeff i • (u x (φ j ^ i * g')).1.trace
  have h_G (x : Y) : (aeval (u x (withConjInv φ k)).1 G * u x g).trace =
      χ g ^ (t - 1) • ((aeval (u x (φ j)).1 G * u x g').trace + err x) := by
    simp only [err, aeval_eq_sum_range, sum_mul, trace_sum, smul_mul_assoc, trace_smul, h_φ,
      smul_add, smul_sum, smul_smul, ← sum_add_distrib, map_mul, map_pow, Units.val_mul,
      Units.val_pow_eq_pow_val]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul]
    congr 1
    dsimp only [errorCoeff]
    ring
  -- Each difference is divisible by `p ^ ν`, so each term is a multiple of a trace in `𝒥`.
  have h_err : (fun x : Y ↦ MvPolynomial.C (err x)) ∈ 𝒥 := by
    have h_expand : (fun x : Y ↦ (.C (err x) : MvPolynomial K (PadicAlgCl p))) =
        ∑ i ∈ range (G.natDegree + 1), errorCoeff i •
          fun x : Y ↦ .C (u x (φ j ^ i * g')).1.trace := by
      funext x
      simp [err, Subalgebra.smul_def, MvPolynomial.smul_eq_C_mul]
    rw [h_expand]
    refine sum_mem fun i _ ↦ ?_
    obtain ⟨d, hd⟩ := hχφ ((t - 1) * i)
    have h_coeff : errorCoeff i = (d * G.coeff i) * (p ^ ν : ↑O) := by
      dsimp only [errorCoeff]
      rw [hd]
      ring
    have h_factor : (errorCoeff i • fun x : Y ↦
        (.C (u x (φ j ^ i * g')).1.trace : MvPolynomial K (PadicAlgCl p))) =
        (d * G.coeff i) • fun x : Y ↦ .C ((p ^ ν : ↑O) • (u x (φ j ^ i * g')).1.trace) := by
      rw [h_coeff, mul_smul]
      congr 1
      funext x
      simp [Subalgebra.smul_def, MvPolynomial.smul_eq_C_mul]
    rw [h_factor]
    exact h_smul _ (h𝒥.smul_trace_mem (φ j ^ i * g'))
  have h_X_err : (fun x : Y ↦ MvPolynomial.X j * MvPolynomial.C (err x)) ∈ 𝒥 :=
    𝒥.smul_mem ⟨_, h𝒥.X_mem j⟩ h_err
  -- `rel a b γ`: the trace of the relation that ties `a` to `b`, multiplied by `γ`
  let rel (a b γ : Gal(Ω/E)) (x : Y) : MvPolynomial K (PadicAlgCl p) :=
    .C (((u x a).1 - 1) * u x γ).trace - .X j * .C (aeval (u x b).1 G * u x γ).trace
  have h_old : rel (τ j) (φ j) g' ∈ 𝒥 := h𝒥.trace_relation_mem g' j
  have h_new : rel (withConjInv τ k) (withConjInv φ k) g =
      χ g ^ (t - 1) • (rel (τ j) (φ j) g' - fun x : Y ↦ .X j * .C (err x)) := by
    funext x
    simp only [rel, sub_mul, one_mul, trace_sub, h_one x, h_τ, h_G, Pi.smul_apply, Pi.sub_apply,
      Subalgebra.smul_def, smul_eq_mul, MvPolynomial.smul_eq_C_mul, map_sub, map_add, map_mul]
    ring
  exact (h_new.symm ▸ h_smul _ (sub_mem h_old h_X_err) :
    rel (withConjInv τ k) (withConjInv φ k) g ∈ 𝒥)

/-- Restrict the scalars of a subalgebra over `ℤ̄_p` along the inclusion `O.toIntQpBar`.
The elements of the subalgebra are the same. The resulting `O`-algebra structure agrees
with the one induced by `O → ℚ̄_p → A`. -/
noncomputable abbrev restrictToCoeffRing {A : Type} [CommRing A] [Algebra (PadicAlgCl p) A]
    (S : Subalgebra (intQpBar p) A) (O : CoeffRing p) : Subalgebra O A :=
  letI : Algebra O.val (intQpBar p) := O.toIntQpBar.toAlgebra
  letI : IsScalarTower O.val (intQpBar p) A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  S.restrictScalars O.val

/-- Let `w j` be new places: `w j` is not above `p`, `τ j` is a tame generator at `w j`, and `φ j`
fixes the `p ^ ν`-th roots of unity. Let `u' x` be lattices over `O` in the conjugate self-dual
`u x`. Let the `S`-module `𝒥` be a trace ideal (`IsTraceIdeal`) for the `u x` over the integers of
`ℚ̄_p`: it contains `p ^ ν` times the traces and the traces of the relations that tie `τ j` to `φ j`
through `X j` and `H j`, and `S` contains the `X j` and the coefficients of the characteristic
polynomials. Let the polynomials `H' j` over `O` be equal to the `H j`. Then `𝒥` is a trace ideal
for the `u' x` over `O` and the doubled families `withConjInv τ`, `withConjInv φ`, which add the
inverses of the conjugates; both copies of `j` use `X j` and `H' j`. -/
lemma IsTraceIdeal.of_isLatticeIn (hw : IsTameGeneratorFamily ν w τ φ)
    {u : Y → GalRep p E n} (hu : ∀ x : Y, IsConjSelfDual t (u x))
    {u' : Y → Gal(Ω/E) →* Matrix n n O} (hu' : ∀ x : Y, IsLatticeIn (u x) (u' x))
    {S : Subalgebra (intQpBar p) (Y → MvPolynomial K (PadicAlgCl p))}
    {𝒥 : Submodule S (Y → MvPolynomial K (PadicAlgCl p))} {H : K → (intQpBar p)[X]}
    (h𝒥 : IsTraceIdeal 𝒥 (fun (x : Y) (g : Gal(Ω/E)) ↦ (u x g).val) (p ^ ν) τ φ id H)
    {H' : K → O[X]}
    (hH' : ∀ j : K, (H' j).map (algebraMap O (PadicAlgCl p)) = (H j).map (intQpBar p).subtype) :
    IsTraceIdeal (S := restrictToCoeffRing S O) 𝒥 (fun x : Y ↦ u' x) (p ^ ν) (withConjInv τ)
      (withConjInv φ) Prod.fst H' := by
  -- first change the ring of coefficients and add the conjugates, then pass to the lattices
  have h_conj : IsTraceIdeal (S := restrictToCoeffRing S O) 𝒥
      (fun (x : Y) (g : Gal(Ω/E)) ↦ (u x g).1) (p ^ ν) (withConjInv τ) (withConjInv φ)
      Prod.fst H' := by
    refine isTraceIdeal_withConjInv hw hu
      ⟨h𝒥.X_mem, h𝒥.charpoly_coeff_mem, fun g ↦ ?_, fun g j ↦ ?_⟩
    · simpa [Algebra.smul_def] using! h𝒥.smul_trace_mem g
    · simpa [hH', ← aeval_map_algebraMap (PadicAlgCl p)] using! h𝒥.trace_relation_mem g j
  -- `F x` carries `u' x` to `u x` and keeps traces
  have h_algHom (x : Y) : ∃ F : Matrix n n O →ₐ[O] Matrix n n (PadicAlgCl p),
      (∀ g : Gal(Ω/E), F (u' x g) = u x g) ∧ ∀ A : Matrix n n O, (F A).trace = A.trace.val := by
    obtain ⟨F, -, hF, hF_det_trace⟩ := (hu' x).exists_algHom
    exact ⟨F, hF, fun A ↦ (hF_det_trace A).2⟩
  choose F hF hF_trace using h_algHom
  refine ⟨h_conj.X_mem, fun g k ↦ ?_, fun g ↦ ?_, fun g k ↦ ?_⟩
  · simpa [↓(hu' _).charpoly_eq_map] using h_conj.charpoly_coeff_mem g k
  · simpa [← (hu' _).trace_eq, O.1.smul_def] using h_conj.smul_trace_mem g
  · simpa [← hF, aeval_algHom_apply (F _), ← map_mul, sub_mul, hF_trace] using
      h_conj.trace_relation_mem g k

end TraceIdeals

section BlockLattices

variable {p : ℕ} [ThePrime p]
  {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {K Y n r : Type} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  {t ν : ℕ} {w : K → FinPlace E} {τ φ : K → Gal(Ω/E)} {O : CoeffRing p}

section Model

variable {ψ : Gal(Ω/E) →* PadicAlgCl p} {R : GalRep p E r} {Q : Finset (FinPlace E)}
  {ramifiedPlaces : Set (FinPlace E)} {γ : Gal(Ω/E)} {ζ : intQpBar p} {R₀ : Gal(Ω/E) →* Matrix r r O} {ψ' : Gal(Ω/E) →* O} {ζ' : ↑O}

omit [NumberField.IsCMField E] in
/-- Let `R₀`, `ψ'`, `ζ'` be a model over `O` (`IsTwistedLattice`): `R₀` is a lattice in `R`, `ψ'`
and `ζ'` are `ψ` and `ζ` with values in `O`, and `γ` acts on the twisted lattice `ψ' R₀` by the
scalar `ζ'`. Then `ψ' R₀` agrees with `R₀` at every `g` with `ψ g = 1`. -/
lemma IsTwistedLattice.twistRep_apply_eq_of_eq_one (h_model : IsTwistedLattice ψ R γ ζ R₀ ψ' ζ')
    {g : Gal(Ω/E)} (hg : ψ g = 1) : twistRep (.id O) ψ' R₀ g = R₀ g := by
  ext
  simp [twistRep, h_model.twist_eq, hg]

/-- Let `R₀`, `ψ'`, `ζ'` be a model over `O` (`IsTwistedLattice`): `R₀` is a lattice in `R`, `ψ'`
and `ζ'` are `ψ` and `ζ` with values in `O`, and the inertial element `γ` acts on the twisted
lattice `ψ' R₀` by the scalar `ζ'`. Let `ψ` come from the norm-one torus with modulus `Q`
(`IsFromU1`). If `R` is unramified outside the places above `p` and `ramifiedPlaces`, then
`ψ' R₀` is unramified outside those places, `Q`, and its conjugate. -/
lemma IsTwistedLattice.twistRep_eq_one_of_mem_inertiaAbove
    (h_model : IsTwistedLattice ψ R γ ζ R₀ ψ' ζ')
    (hψ : IsFromU1 (placesDividing E p) Q ψ)
    (h_unr : ∀ g ∈ inertiaAbove (placesDividing E p ∪ ramifiedPlaces)ᶜ, R g = 1)
    (g : Gal(Ω/E))
    (hg : g ∈ inertiaAbove (placesDividing E p ∪ ramifiedPlaces ∪ .conjClosure Q)ᶜ) :
    twistRep (.id O) ψ' R₀ g = 1 := by
  obtain ⟨v, hv, hg⟩ := hg
  rw [h_model.twistRep_apply_eq_of_eq_one (hψ.eq_one_of_mem_inertiaAbove g ⟨v, mt .inr hv, hg⟩)]
  exact h_model.isLatticeIn.eq_one (h_unr g ⟨v, mt .inl hv, hg⟩)

end Model

end BlockLattices

section CocyclesAtAuxiliaryPlaces

variable {p : ℕ} [ThePrime p]
  {E : Type} [Field E] [CMFieldWithRoot5040 E]
  {K Y n r : Type} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  {t ν : ℕ} {w : K → FinPlace E} {τ φ : K → Gal(Ω/E)} {O : CoeffRing p}

/-- Let the `τ j` be tame generators at places `w j` off `p`. Let `u x`, `x : Y`, be finitely many
continuous representations over `O`, unramified outside the places above `p`, `ramifiedPlaces`,
`Q`, the `w j` and their conjugates. Let `T` satisfy the same condition with the `w j` omitted. Consider the
cocycles in `T` modulo `p ^ m` that obey the linear relations among the `u x g - 1`. Those that
vanish at `γ`, at the `τ j` and at the inverses of their conjugates have length at most
`crystallineColength T u m`, the length of all of them modulo those obeying the crystalline
relations above `p`, plus the length of the Selmer cocycles `selmerCocycles ramifiedPlaces T Q m γ`. -/
lemma length_ribetCocyclesVanishingOn_le [Finite Y] (hw : IsTameGeneratorFamily ν w τ φ)
    {Q : Finset (FinPlace E)} {ramifiedPlaces : Set (FinPlace E)}
    {u : Y → Gal(Ω/E) →* Matrix n n O} (hu_cont : ∀ x : Y, Continuous (u x))
    (hu_unr : ∀ g ∈ inertiaAbove (placesDividing E p ∪ ramifiedPlaces ∪
      (.conjClosure Q ∪ (Set.range w).conjClosure))ᶜ, ∀ x : Y, u x g = 1)
    {T : Gal(Ω/E) →* Matrix r r O}
    (hT_unr : ∀ g ∈ inertiaAbove (placesDividing E p ∪ ramifiedPlaces ∪ .conjClosure Q)ᶜ, T g = 1)
    (m : ℕ) (γ : Gal(Ω/E)) :
    length O (ribetCocyclesVanishingOn u T (QuotSpan (p ^ m : ↑O)) (.range (withConjInv τ)) γ) ≤
      crystallineColength T u m + length O (selmerCocycles ramifiedPlaces T Q m γ) := by
  let : Fintype Y := Fintype.ofFinite Y
  set Z : Submodule O (Gal(Ω/E) → r → QuotSpan (p ^ m : ↑O)) :=
    ribetCocyclesVanishingOn u T (QuotSpan (p ^ m : ↑O)) (.range (withConjInv τ)) γ
  let Zf : Submodule O (Gal(Ω/E) → r → QuotSpan (p ^ m : ↑O)) :=
    obeying (crysRelations T) (QuotSpan (p ^ m : ↑O))
  -- A cocycle that kills the tame generators is unramified at the places `w j`; so the members of
  -- `Z` that lie in `H¹_f` above `p` are Selmer cocycles.
  have h_selmer : Z ⊓ Zf ≤ selmerCocycles ramifiedPlaces T Q m γ := by
    rintro z ⟨hzZ, hz_crys⟩
    obtain ⟨hz, hzτ, hzγ⟩ := (mem_ribetCocyclesVanishingOn u).1 hzZ
    have hz_sel : z ∈ selmerModule T (placesDividing E p ∪ ramifiedPlaces ∪
        (.conjClosure Q ∪ (Set.range w).conjClosure)) (crysRelations T) (QuotSpan (p ^ m : ↑O)) :=
      ribetCocycles.mem_selmerModule hu_cont hu_unr hz hz_crys
    have hz_tame (k : K × Bool) : z (withConjInv τ k) = 0 := hzτ _ ⟨k, rfl⟩
    have hz_unr : z ∈ selmerModule T (placesDividing E p ∪ ramifiedPlaces ∪ .conjClosure Q)
        (crysRelations T) (QuotSpan (p ^ m : ↑O)) := by
      rw [← Set.union_assoc] at hz_sel
      exact hw.mem_selmerModule_of_tame_eq_zero hz_sel hz_tame .rfl fun g hg _ ↦ hT_unr g hg
    exact ⟨hz_unr, hzγ⟩
  rw [← relLength_add_length_inf Z Zf]
  exact add_le_add (relLength_mono (inf_le_left.trans inf_le_left) le_rfl) (length_mono h_selmer)

open scoped Classical in
/-- Let the places `w j` off `p`, with tame generators `τ j`, elements `φ j` and monotone exponents
`0 < ty j < t`, form a triangle of primes for `g₀` up to `p ^ sep`; `c` bounds `sep` times the
number of places and test points. Let the `u x` be continuous and unramified outside the places above `p`,
`ramifiedPlaces`, `Q`, the `w j` and their conjugates, and let `e < t`. Let `Z` consist of character
cocycles: cocycles in `O/p^ν(-e)` that obey the relations among the `u x g - 1`, vanish at tame
generators `δ` of places `q` covering the remaining places prime to `p` and at the inverses of their
conjugates, and, if they vanish at `γ`, have their value at `g₀` killed by every `χ g - 1`,
`χ = cyclotomicInv ^ e`. Here `γ` lies in inertia at a place not above `p`. Then `HasTriangleCost`
holds along the `j` with `ty j = e`: for the members `Z₀` of `Z` that vanish on some set, agreement
at the earlier `τ i`, `φ i` and the inverses of their conjugates gives agreement at `τ j` up to
`p ^ sep`, and the length of `Z / Z₀`, plus the length modulo `p ^ sep`-torsion of any submodule of
`Z₀` that vanishes at the tame generators and agrees at the `φ j`, is at most the colength
`crystallineColength` of the crystalline members among Ribet's cocycles plus the length of `shaOdd`,
the cocycles unramified off `p` that change sign under `conjGal`. Moreover a member of `Z` is zero
if it vanishes at the `τ j`, the inverses of their conjugates and on a set `s` that detects the
cocycles unramified outside `p` (`IsDetectedBy`). -/
lemma hasTriangleCost_of_isCharacterCocycle [Finite Y] [Fintype K] [LinearOrder K]
    {ty : K →o {e : Fin t // 0 < e.val}} {g₀ : Gal(Ω/E)} {sep c : ℕ}
    (h_tri : IsPrimeTriangle ν w τ φ g₀ t ty sep c) {u : Y → Gal(Ω/E) →* Matrix n n O}
    (hu_cont : ∀ x : Y, Continuous (u x)) {W : Type} {q : W → FinPlace E} {δ : W → Gal(Ω/E)}
    (hq : IsTameGeneratorFamily 0 q δ 1) {Q : Finset (FinPlace E)}
    {ramifiedPlaces : Set (FinPlace E)}
    (hq_cover : ramifiedPlaces ∪ .conjClosure Q ⊆ placesDividing E p ∪ (Set.range q).conjClosure)
    (hu_unr : ∀ g ∈ inertiaAbove (placesDividing E p ∪ ramifiedPlaces ∪
      (.conjClosure Q ∪ (Set.range w).conjClosure))ᶜ, ∀ x : Y, u x g = 1)
    (e : Fin t) {γ : Gal(Ω/E)} (hγ : γ ∈ inertiaAbove (placesDividing E p)ᶜ)
    {s : Finset (Gal(Ω/E))} (hs : IsDetectedBy
      (selmerModule (tateTwist p E O e) (placesDividing E p) ∅ (QuotSpan (p ^ ν : ↑O))) s)
    {Z : Submodule O (Gal(Ω/E) → Unit → QuotSpan (p ^ ν : ↑O))}
    (hZ : ∀ z ∈ Z, IsCharacterCocycle u (cyclotomicInv p E O ^ e.val) (withConjInv δ) γ g₀ z) :
    HasTriangleCost Z τ (fun j : K ↦ (conjGal (τ j))⁻¹) φ (fun j : K ↦ (conjGal (φ j))⁻¹)
      {j : K | (ty j).val = e} (p ^ sep)
      (crystallineColength (tateTwist p E O e) u ν + length O (shaOdd p E O e ν)) ∧
    IsDetectedBy Z (s ∪ image (withConjInv τ) univ) := by
  let : Fintype Y := Fintype.ofFinite Y
  have h_cover : placesDividing E p ∪ ramifiedPlaces ∪
      (.conjClosure Q ∪ (Set.range w).conjClosure) ⊆
      placesDividing E p ∪ (Set.range w).conjClosure ∪ (Set.range q).conjClosure := by
    rintro v ((hv | hv) | hv | hv)
    · exact .inl (.inl hv)
    · exact (hq_cover (.inl hv)).imp_left .inl
    · exact (hq_cover (.inr hv)).imp_left .inl
    · exact .inl (.inr hv)
  have h_obey : Z ≤ ribetCocycles u (tateTwist p E O e) (p ^ ν) := fun z hz ↦ (hZ z hz).1
  have h_tame : ∀ z ∈ Z, ∀ k : W × Bool, z (withConjInv δ k) = 0 := fun z hz ↦ by
    obtain ⟨-, h_vanish, -⟩ := hZ z hz
    exact h_vanish
  -- A member of `Z` that is unramified off `p` vanishes at `γ`, so `(χ g₀ - 1) z(g₀) = 0`.
  have h_g₀ : ∀ z ∈ Z,
      z ∈ selmerModule (tateTwist p E O e) (placesDividing E p) ∅ (QuotSpan (p ^ ν : ↑O)) →
      (cyclotomicInv p E O g₀ ^ e.1 - 1) • z g₀ = 0 := by
    intro z hz hz_sel
    obtain ⟨-, h_unram, -⟩ := mem_selmerModule_iff.1 hz_sel
    obtain ⟨-, -, h_kill⟩ := hZ z hz
    exact h_kill (h_unram γ hγ) g₀
  -- The members of `Z` are unramified off `p` and the new places.
  have h_unr : Z ≤ selmerModule (tateTwist p E O e)
      (placesDividing E p ∪ (Set.range w).conjClosure) ∅ (QuotSpan (p ^ ν : ↑O)) :=
    fun z hz ↦ hq.mem_selmerModule_of_tame_eq_zero
      (ribetCocycles.mem_selmerModule hu_cont hu_unr (h_obey hz) (by simp [obeying]))
      (h_tame z hz) h_cover (by simp +contextual [tateTwist, cyclotomicInv])
  refine ⟨hasTriangleCost_tateTwist h_tri h_unr h_g₀ ?_, fun z hz hzs ↦ hs z ?_ ?_⟩
  · exact add_le_add (relLength_mono h_obey le_rfl) le_rfl
  · -- `z` kills the tame generators at the new places, so it is unramified off `p`
    exact h_tri.isTameGeneratorFamily.mem_selmerModule_of_tame_eq_zero (h_unr hz)
      (fun k ↦ hzs _ (by simp)) .rfl (by simp +contextual [tateTwist, cyclotomicInv])
  · exact fun g hg ↦ hzs g (mem_union_left _ hg)

end CocyclesAtAuxiliaryPlaces

variable {p : ℕ} [ThePrime p]
  {K Y n r : Type} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  {t ν : ℕ} {O : CoeffRing p}

variable [PadicIso p]

open Period Lift GaloisRep in
/-- At a place above a level prime, the inertia spectra of the specified type give a
tame polynomial of bounded degree and an annihilating power. The given containment
`hk` identifies the level prime `level.levelPrime k` below the place. -/
lemma isTameType_atLevelPrime {E : Type} [Field E] [CMType E] [CMFieldWithRoot5040 E]
    {level : LiftLevel E} {ranks : LiftRankBounds}
    {ω ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} {L : LevelPlaces E}
    {V : DescentPair E r n} {c : ∀ i : V.ChosenIndex, (ResField (V.chosenPlace i))[X]}
    (hc : level.IsLiftSetting ranks ω V c L ψ)
    (h_norm : ∀ (v : FinPlace E) i, ↑(level.levelPrime i) ∈ v.asIdeal → v.q = level.levelPrime i)
    (h_choice : ∀ (v : FinPlace E) i, ↑(level.levelPrime i) ∈ v.asIdeal →
      v ∈ level.chosenPlaces ∨ star v ∈ level.chosenPlaces)
    (h_prime : ∀ i, (level.levelPrime i).Prime)
    (ht : t ≤ ranks.t)
    {J : (E →+* ℂ) → Multiset ℤ} {S : Set (FinPlace E)}
    (v : placesDividing E p) {k : Fin 2} (hk : ↑(level.levelPrime k) ∈ v.1.asIdeal) :
    p = level.levelPrime k ∧
      ∀ s : decompGroup (Gal(Ω/E)) (placeOver v.1), IsWeilPair (toGp s) 0 →
      IsTameType p ranks.r ((ranks.r + ranks.t) * ranks.r) fun Q : O[X] ↦ v.1 ∈ level.placesAboveLevel ∧
        ∀ R : GalRep p E n,
          IsRepOfType (level.placesAboveLevel) V t J (fun i : V.ChosenIndex ↦ scaledTypePoly V c i * (X - 1) ^ t) S R →
          IsKilledBy (decompRep R (placeOver v.1)) s 0 (Q.map O.1.val) := by
  have hv : v.1 ∈ level.placesAboveLevel := ⟨k, hk⟩
  let _ : Fact (level.levelPrime k).Prime := ⟨h_prime k⟩
  have hℓ : level.levelPrime k = p := (v.1.charP_quotient hk).eq _ (v.1.charP_quotient v.2)
  refine ⟨hℓ.symm, fun s hs ↦ ?_⟩
  have hγ := (levelInertiaGenerator_spec n hc h_norm h_choice hk v.1.isPlaceOver_placeOver t).2
  obtain ⟨μ, hμ, -⟩ := hγ s ((localChart p E v).isWeilPair_zero_iff.1 hs)
  refine isTameType_of_roots (M := μ) (by grw [hμ.card_eq, hc.rank_le.1, ht])
    (by
      intro y hy
      obtain ⟨d, hd, hpow⟩ := hμ.pow_degree_spec y hy
      exact ⟨d, hd, by simpa only [hℓ] using hpow⟩)
    fun Q hQ ↦ ⟨hv, fun R hR ↦ ?_⟩
  -- `∏ (X - y)`, `y ∈ μ`, kills `s` on `R`, and `Q` vanishes on `μ`
  exact (hμ.polyKillsAt hR).isKilledBy_of_roots hs
    (by simpa [eval_multiset_prod, eval_map, sub_eq_zero] using! hQ)

omit [PadicIso p] in
open Period Lift in
/-- Ribet's cocycles above `p`. At each place `v` above `p`, let the restrictions of all `u x` and
of `ρ` lie in the class `InClass (F v) (C v) (U v)` of local lattices. This means three things.
Their periods are admissible along the filter `F v`. Their Hodge–Tate jumps lie in the sets `U v`.
Each inertial `s` is killed by every polynomial `Q` with `C v s Q`. Take the cocycles of `ρ` modulo
`p ^ M` that obey the linear relations among the `u x g - 1`. Those that also obey the crystalline
relations above `p` have colength at most the sum over `v` of the `dualDefect`. This defect is the
length of the crystalline cocycles of the Tate dual of `ρ`, modulo those orthogonal under cup
product to the class. -/
lemma crystallineColength_le_sum_dualDefect {E : Type} [Field E] [CMFieldWithRoot5040 E]
    [Finite Y] {u : Y → Gal(Ω/E) →* Matrix n n O}
    {ρ : Gal(Ω/E) →* Matrix r r O}
    {F : ∀ v : placesDividing E p, Filter (decompGroup (Gal(Ω/E)) (placeOver v.1))}
    {C : ∀ v : placesDividing E p, decompGroup (Gal(Ω/E)) (placeOver v.1) → O[X] → Prop}
    {U : placesDividing E p → (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ}
    (hu : ∀ (v : placesDividing E p) (x : Y), InClass (F v) (C v) (U v) (localLattice (u x) v))
    (hρ : ∀ v : placesDividing E p, InClass (F v) (C v) (U v) (localLattice ρ v)) (M : ℕ) :
    crystallineColength ρ u M ≤ ∑ v : placesDividing E p,
      dualDefect (InClass (F v) (C v) (U v)) (localLattice ρ v).tateDual := by
  let : Fintype Y := Fintype.ofFinite Y
  rw [crystallineColength, obeying_crysRelations]
  exact (relLength_iInf_le _ _).trans (sum_le_sum fun v _ ↦
    relLength_ribetCocycles_le (localChart p E v).inducesPlace.2.1 (hu v) M (hρ v))

open Period in
/-- Let `R` be a main summand (`IsConjSelfDualWithInertiaBounds`), in particular conjugate self-dual with
Hodge–Tate jumps `J`, and let `T` agree on the decomposition group at `v` with a lattice `T₀` in
`R`. An element `g` of the absolute Galois group `Gp p` of `ℚ_p` gives an embedding
`coefficientEmbedding O g` of `O` and, through the chart `localChart` at `v`, a complex embedding
`σ` of `E`. At this embedding of `O` the summand `T` has the jumps `J σ`, and `O(-e)` has the single
jump `e`. -/
lemma hasJumps_localLattice_summandRep {E : Type} [Field E] [CMFieldWithRoot5040 E]
    {ramifiedPlaces : Set (FinPlace E)} {J : (E →+* ℂ) → Multiset ℤ} {R : GalRep p E r}
    (h_summand : IsConjSelfDualOfLevel ramifiedPlaces t J ∅ R) {T T₀ : Gal(Ω/E) →* Matrix r r O}
    (hT₀ : IsLatticeIn R T₀)
    {v : placesDividing E p} (hTT₀ : ∀ g ∈ decompGroup (Gal(Ω/E)) (placeOver v.1), T g = T₀ g)
    (i : Option (Fin t)) (g : Gp p) :
    HasJumps (localLattice (summandRep T i) v).ρ (coefficientEmbedding O g)
      (i.elim (J (complexEmbeddingOf ((localChart p E v).e.comp (algebraMap E Ω)) g))
        fun e : Fin t ↦ {↑e}) := by
  rcases i with _ | e
  · let G := decompGroup (Gal(Ω/E)) (placeOver v.1)
    have h_restrict : T.comp G.subtype = T₀.comp G.subtype := MonoidHom.ext fun s ↦ hTT₀ s s.2
    change HasJumps (matrixLattice (T.comp G.subtype)).ρ _ _
    rw [h_restrict]
    exact h_summand.hasJumps_localLattice hT₀ v g
  · intro a
    rw [hasJumps_of_cyclotomicGp_zpow _ (tateTwist_smul _), finrank_pi]
    simp!

/-- Above `p`, the lattice models of the representations and of the summands
have common local classes whose dual defects add up to the prescribed bound. -/
def HasLiftLocalDefectBound {E : Type} [Field E] [CMFieldWithRoot5040 E]
    {t : ℕ} (ρ : Y → GalRep p E n) (R : GalRep p E r)
    (ϵ : Sigma (SummandCoordIndex r (t := t)) ≃ n) (π : Y) (localDefect : NNReal) : Prop :=
  ∀ᶠ O : CoeffRing p in atTop, ∀ (T T₀ : Gal(Ω/E) →* Matrix r r O)
    (v : Y → Gal(Ω/E) →* Matrix n n O),
    (∀ g, v π g = reindex ϵ ϵ (blockDiagonal' fun i : Option (Fin t) ↦ summandRep T i g)) →
    (∀ x : Y, IsLatticeIn (ρ x) (v x)) → IsLatticeIn R T₀ →
    (∀ w ∈ placesDividing E p, ∀ g ∈ decompGroup (Gal(Ω/E)) (placeOver w), T g = T₀ g) →
    ∃ (F : ∀ w : placesDividing E p, Filter (decompGroup (Gal(Ω/E)) (placeOver w.val)))
      (C : ∀ w : placesDividing E p, decompGroup (Gal(Ω/E)) (placeOver w.val) → O[X] → Prop)
      (U : placesDividing E p → (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ),
      (∀ (w : placesDividing E p) (x : Y), InClass (F w) (C w) (U w) (localLattice (v x) w)) ∧
      (∀ (w : placesDividing E p) (i : Option (Fin t)),
        InClass (F w) (C w) (U w) (localLattice (summandRep T i) w)) ∧
      ∑ i : Option (Fin t), ∑ w : placesDividing E p, O.normLength
        (Lift.dualDefect (InClass (F w) (C w) (U w)) (localLattice (summandRep T i) w).tateDual) ≤
        card r * localDefect

omit [PadicIso p] in
open Period Lift Function in
/-- Restrict the distinguished block model to one decomposition group. Its summands belong
to the same local class, and any nonzero jump of the block model occurs on a summand. -/
private lemma summands_inClass_and_jumps_of_reindex
    {E : Type} [Field E] [CMFieldWithRoot5040 E] {O : CoeffRing p} {t : ℕ}
    (v : placesDividing E p) (ϵ : Sigma (SummandCoordIndex r (t := t)) ≃ n)
    {T : Gal(Ω/E) →* Matrix r r O} {u : Gal(Ω/E) →* Matrix n n O}
    (h_block : ∀ g, u g = reindex ϵ ϵ (blockDiagonal' fun i : Option (Fin t) ↦ summandRep T i g))
    {F : Filter (decompGroup (Gal(Ω/E)) (placeOver v.val))}
    {C : decompGroup (Gal(Ω/E)) (placeOver v.val) → O[X] → Prop}
    {U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ} (h_class : InClass F C U (localLattice u v)) :
    (∀ i : Option (Fin t), InClass F C U (localLattice (summandRep T i) v)) ∧
    ∀ (γ : O →ₐ[ℤ_[p]] ℂ_[p]) (a : ℤ), jump (localLattice u v).ρ γ a ≠ 0 →
      ∃ i : Option (Fin t), jump (localLattice (summandRep T i) v).ρ γ a ≠ 0 := by
  classical
  let L (i : Option (Fin t)) : GalLattice O (decompGroup (Gal(Ω/E)) (placeOver v.val)) :=
    localLattice (summandRep T i) v
  let f : (n → ↑O) ≃ₗ[O] ∀ i : Option (Fin t), SummandCoordIndex r i → ↑O :=
    LinearEquiv.funCongrLeft O O ϵ ≪≫ₗ .piCurry O fun _ _ ↦ O
  have hf (i : Option (Fin t)) (g : decompGroup (Gal(Ω/E)) (placeOver v.val)) (x : n → ↑O) :
      f (u g *ᵥ x) i = (L i).ρ g (f x i) := by
    simp [L, f, funext_iff, h_block, mulVec_apply_eq_sum, ← ϵ.sum_comp, Fintype.sum_sigma,
      blockDiagonal'_apply', Sigma.curry]
  have h_summand (i : Option (Fin t)) : InClass F C U (L i) := by
    refine InClass.of_jointly_injective (fun _ ↦ h_class)
      (fun () ↦ f.symm ∘ₗ .single O (fun i ↦ L i) i) ?_ (by simp)
    simp [f.symm_apply_eq, funext_iff, hf, fun g ↦ Pi.apply_single fun i ↦ (L i).ρ g]
  refine ⟨h_summand, fun γ a h_jump ↦ ?_⟩
  exact exists_jump_of_jointly_injective (fun i ↦ (h_summand i).isPotentiallyCrystalline)
    (fun i ↦ .proj i ∘ₗ f.toLinearMap) hf (by simp [← funext_iff, ← Pi.zero_def]) h_jump

open Period Lift Function GaloisRep in
/-- Let the descent pair `V`, with type polynomials `c i` at its chosen places, be a lift setting
at the indicated places and with the specified tame character. Let `R` be a main summand of rank `r' = card r`, and let the
`ρ x` be representations of rank `card n` on which inertia at the chosen places acts through the
roots of `scaledTypePoly V c i * (X - 1) ^ t` (`IsRepOfType`). Over every sufficiently large
coefficient ring `O`, let the `u x` be lattices in the `ρ x`, and for one index `π` let `u π` be
block diagonal with summands `T` and the characters `O(-e)`, `e < t`, placed by `ϵ`, where `T`
agrees above `p` with a lattice `T₀` in `R`. Then at each place `v` above `p` there is a class
`InClass (F v) (C v) (U v)` of local lattices that contains the restrictions of all `u x` and of the
summands of `u π`. The defect `dualDefect` of a summand at `v` is the length of the crystalline
cocycles of its Tate dual modulo those orthogonal to the class; the defects of the `t + 1` summands
at all places above `p`, scaled so that `O/p` has length 1 (`normLength`), add up to at most
`r' · localDefect`. -/
lemma eventually_exists_inClass_sum_dualDefect_le
    {E : Type} [Field E] [CMType E] [CMFieldWithRoot5040 E]
    {level : LiftLevel E} {ranks : LiftRankBounds}
    {ω ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} {L : LevelPlaces E}
    {V : DescentPair E r n} {c : ∀ i : V.ChosenIndex, (ResField (V.chosenPlace i))[X]}
    (hc : level.IsLiftSetting ranks ω V c L ψ)
    (h_norm : ∀ (v : FinPlace E) i, ↑(level.levelPrime i) ∈ v.asIdeal → v.q = level.levelPrime i)
    (h_choice : ∀ (v : FinPlace E) i, ↑(level.levelPrime i) ∈ v.asIdeal →
      v ∈ level.chosenPlaces ∨ star v ∈ level.chosenPlaces)
    (h_prime : ∀ i, (level.levelPrime i).Prime)
    (h_t : t ≤ ranks.t)
    {J J' : (E →+* ℂ) → Multiset ℤ} {S : Set (FinPlace E)} {R : GalRep p E r}
    {ρ : Y → GalRep p E n} (h_summand : IsConjSelfDualOfLevel level.placesAboveLevel t J ∅ R)
    (h_type : ∀ x : Y, IsRepOfType level.placesAboveLevel V t J'
      (fun i : V.ChosenIndex ↦ scaledTypePoly V c i * (X - 1) ^ t) S (ρ x))
    (ϵ : Sigma (SummandCoordIndex r (t := t)) ≃ n) (π : Y)
    {defect localDefect : NNReal}
    (h_place : ∀ v : placesDividing E p, ∀ᶠ O : CoeffRing p in atTop,
      ∀ {L : Option (Fin t) → GalLattice O (decompGroup (Gal(Ω/E)) (placeOver v.1))}
        {F : Filter (decompGroup (Gal(Ω/E)) (placeOver v.1))}
        {K : decompGroup (Gal(Ω/E)) (placeOver v.1) → O[X] → Prop}
        {U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ},
      IsSummandClass level.levelPrime ranks.r ranks.t (card r) (fun g ↦ J (complexEmbeddingAt v g))
        L F K U → ∀ i, InClass F K U (L i) →
          O.normLength (dualDefect (InClass F K U) (L i).tateDual) ≤
            (localChart p E v).toGp.range.index *
              ↑(finrank O (L i) * (defect / (if i = none then 1 else ranks.t : ℕ))))
    (h_total : ∑ i : Option (Fin t), ∑ v : placesDividing E p,
      ((localChart p E v).toGp.range.index : ℝ≥0∞) *
        (card (SummandCoordIndex r i) * (defect / (if i = none then 1 else ranks.t : ℕ)) :
          NNReal) ≤ card r * localDefect) :
    HasLiftLocalDefectBound ρ R ϵ π localDefect := by
  classical
  unfold HasLiftLocalDefectBound
  -- Fix a place above `p`. The models of the representations and of the summands of
  -- the distinguished representation lie in a common class at this place.
  filter_upwards [eventually_all.2 h_place] with O h_place T T₀ u hπ hu_lat hT₀ hTT₀
  let G (v : placesDividing E p) : Subgroup (Gal(Ω/E)) := decompGroup (Gal(Ω/E)) (placeOver v.1)
  let L (v : placesDividing E p) (i : Option (Fin t)) : GalLattice O (G v) :=
    localLattice (summandRep T i) v
  -- `σ v g`: the complex embeddings of `E` that belong to `v`. In the class at `v` the jumps are
  -- those of the representations of a type. Above `p₀ p₁` the lattices are potentially crystalline,
  -- and `C v s Q` says that `Q` kills `s` on every representation of the given type; elsewhere they
  -- are crystalline (`F v = ⊤`) and `C v` is empty.
  let σ (v : placesDividing E p) := complexEmbeddingAt v
  let F (v : placesDividing E p) := crystallinityFilter level.placesAboveLevel v
  let C (v : placesDividing E p) : G v → O[X] → Prop :=
    KillsAboveM level.placesAboveLevel (fun R₀ : GalRep p E n ↦
      IsRepOfType level.placesAboveLevel V t J'
        (fun i ↦ scaledTypePoly V c i * (X - 1) ^ t) S R₀) v
  let U (v : placesDividing E p) := jumpSetAt (O := O) J' v
  have hu (v : placesDividing E p) (x : Y) :
      (∀ g : Gp p, HasJumps (localLattice (u x) v).ρ (coefficientEmbedding O g) (J' (σ v g))) ∧
      InClass (F v) (C v) (U v) (localLattice (u x) v) :=
    hasJumps_and_inClass_localLattice v (h_type x).toIsConjSelfDualOfLevel (h_type x) (hu_lat x)
  have h_summands (v : placesDividing E p) :=
    summands_inClass_and_jumps_of_reindex v ϵ hπ (hu v π).2
  have hL (v : placesDividing E p) (i : Option (Fin t)) : InClass (F v) (C v) (U v) (L v i) :=
    (h_summands v).1 i
  have h_jump_from (v : placesDividing E p) (γ : O →ₐ[ℤ_[p]] ℂ_[p]) (a : ℤ) (ha : a ∈ U v γ) :
      ∃ i : Option (Fin t), jump (L v i).ρ γ a ≠ 0 := by
    exact (h_summands v).2 γ a
      ((mem_jumpSetAt_iff_jump_ne_zero (hu v π).1).1 ha)
  have h_defect (i : Option (Fin t)) (v : placesDividing E p) :
      O.normLength (dualDefect (InClass (F v) (C v) (U v)) (L v i).tateDual) ≤
      (localChart p E v).toGp.range.index *
        (card (SummandCoordIndex r i) * (defect / (if i = none then 1 else ranks.t : ℕ)) :
          NNReal) := by
    have h_rank (j : Option (Fin t)) : finrank O (L v j) = card (SummandCoordIndex r j) :=
      finrank_pi _
    have h_jumps := hasJumps_localLattice_summandRep h_summand hT₀ (hTT₀ v v.2)
    have h_class : IsSummandClass level.levelPrime ranks.r ranks.t (card r)
        (fun g ↦ J (σ v g)) (L v) (F v) (C v) (U v) := by
      refine ⟨?_, h_jump_from v, h_jumps none, fun c ↦ h_jumps (some c), h_rank none⟩
      -- The class is tame at the principal level and crystalline at the other places.
      by_cases hv : v.1 ∈ level.placesAboveLevel
      · obtain ⟨k, hk⟩ := hv
        exact .inl ⟨k, isTameType_atLevelPrime hc h_norm h_choice h_prime h_t v hk⟩
      · exact .inr (by simp [F, C, crystallinityFilter, KillsAboveM, hv, funext_iff])
    rw [← h_rank]
    exact h_place v h_class i (hL v i)
  refine ⟨F, C, U, fun v x ↦ (hu v x).2, hL, ?_⟩
  exact (sum_le_sum fun i _ ↦ sum_le_sum fun v _ ↦ h_defect i v).trans
    h_total

open GaloisRep in
/-- If each order permitted by the level inertia spectrum divides `groupOrder`, every
inertia element at a level place away from `p` acts with order dividing `groupOrder`. -/
lemma pow_chosenGroupOrder_eq_one_of_mem_inertiaAbove
    {E : Type} [Field E] [CMType E] [EmbeddedNumberField E]
    {level : LiftLevel E} {ranks : LiftRankBounds} {groupOrder : ℕ}
    {ω ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} {L : LevelPlaces E}
    {V : DescentPair E r n} {c : ∀ i : V.ChosenIndex, (ResField (V.chosenPlace i))[X]}
    (hc : level.IsLiftSetting ranks ω V c L ψ)
    (h_norm : ∀ (v : FinPlace E) i, ↑(level.levelPrime i) ∈ v.asIdeal → v.q = level.levelPrime i)
    (h_choice : ∀ (v : FinPlace E) i, ↑(level.levelPrime i) ∈ v.asIdeal →
      v ∈ level.chosenPlaces ∨ star v ∈ level.chosenPlaces)
    (h_groupOrder : ∀ i d, 1 ≤ d → d ≤ ranks.r → level.levelPrime i ^ d - 1 ∣ groupOrder)
    {J : (E →+* ℂ) → Multiset ℤ} {S : Set (FinPlace E)} {R : GalRep p E n}
    (hR : IsRepOfType (level.placesAboveLevel) V t J (fun i : V.ChosenIndex ↦ scaledTypePoly V c i * (X - 1) ^ t) S R)
    {g : Gal(Ω/E)} (hg : g ∈ inertiaAbove (level.placesAboveLevel \ placesDividing E p)) :
    (R g).val ^ groupOrder = 1 := by
  obtain ⟨v, ⟨⟨i, hvi⟩, hvℓ⟩, A, hA : IsPlaceOver A v, hgA⟩ := hg
  -- `R g` is killed by `∏ (X - y)`, `y ∈ μ`, and the order of each `y` divides some
  -- `level.levelPrime i ^ d - 1`, which divides `chosenGroupOrder`
  have hγ := (levelInertiaGenerator_spec n hc h_norm h_choice hvi hA t).2
  obtain ⟨μ, hμ, -⟩ := hγ g hgA
  have h_root (y : PadicAlgCl p) (hy : y ∈ μ) : y ^ groupOrder = 1 := by
    obtain ⟨d, ⟨hd_pos, hd_le⟩, hyd⟩ := hμ.pow_degree_spec y hy
    obtain ⟨m, hm⟩ : level.levelPrime i ^ d - 1 ∣ groupOrder :=
      h_groupOrder i d hd_pos hd_le
    rw [hm, pow_mul, hyd, one_pow]
  -- inertia acts through a finite group, so a polynomial that vanishes on `μ` kills `R g`
  have h_finite : IsFiniteTypeAt R A := (hR.local_conditions v (·.2 (.inr ⟨i, hvi⟩)) hA).1
  have h_aeval : aeval (R g).1 (X ^ groupOrder - 1 : (PadicAlgCl p)[X]) = 0 :=
    h_finite.aeval_eq_zero_of_roots (hA.valuation_natCast_eq_one_iff.2 hvℓ) hgA (hμ.polyKillsAt hR) _
      (by simpa [eval_multiset_prod, sub_eq_zero] using h_root)
  simpa [sub_eq_zero] using h_aeval

/-- The tame relation polynomial is `ψ'(g) - X` on the auxiliary places and the geometric
sum of length `N` on the places above the principal level. -/
noncomputable def tameRelationPolynomial {G : Type*} {O : Type*} [Group G] [CommRing O]
    {Q M : Type*} (ψ' : G →* O) (N : ℕ) (g : G) (j : Q ⊕ M) : O[X] :=
  j.elim (fun _ ↦ C (ψ' g) - X) fun _ ↦ ∑ i ∈ range N, X ^ i

/-- At 1 the tame relation contributes `ψ'(g) - 1` or the length `N` of the geometric sum. -/
lemma tameRelationPolynomial_eval_one {G : Type*} {O : Type*} [Group G] [CommRing O]
    {Q M : Type*} (ψ' : G →* O) (N : ℕ) (g : G) (j : Q ⊕ M) :
    (tameRelationPolynomial ψ' N g j).eval 1 = j.elim (fun _ ↦ ψ' g - 1) (fun _ ↦ (N : O)) := by
  cases j <;> simp [tameRelationPolynomial]

/-- Produce the polynomials for the auxiliary and level places away from `p`.
At the auxiliary places use the quadratic relation for the twist. At the level places use
the common inertia order. Over the coefficient ring the polynomials, multiplied by `X - 1`,
annihilate the associated matrices. Their values at `1` cost at most `2 * ram` at the
auxiliary places and twice the level-place count times the valuation of the common order. -/
lemma exists_tame_relations {E : Type} [Field E] [CMType E] [CMFieldWithRoot5040 E]
    {level : LiftLevel E} {ranks : LiftRankBounds} {groupOrder : ℕ}
    {ω θ : (w : FinPlace E) → MulChar (ResField w) ℂ} {L : LevelPlaces E}
    {V : DescentPair E r n} {c : ∀ i : V.ChosenIndex, (ResField (V.chosenPlace i))[X]}
    (hc : level.IsLiftSetting ranks ω V c L θ)
    (h_norm : ∀ (v : FinPlace E) i, ↑(level.levelPrime i) ∈ v.asIdeal → v.q = level.levelPrime i)
    (h_choice : ∀ (v : FinPlace E) i, ↑(level.levelPrime i) ∈ v.asIdeal →
      v ∈ level.chosenPlaces ∨ star v ∈ level.chosenPlaces)
    (h_order : level.IsCommonInertiaOrder ranks.r groupOrder)
    {bad Q : Finset (FinPlace E)} (h_bad : level.placesAboveLevel ⊆ bad)
    {maxLevelPlaces : ℕ}
    (h_count : ∀ T : Finset (FinPlace E), (T : Set (FinPlace E)) ⊆ level.placesAboveLevel →
      T.card ≤ maxLevelPlaces)
    {ψ : Gal(Ω/E) →* PadicAlgCl p} {ram : ℝ≥0∞} (h_twist : IsAuxTwist bad Q ψ ram)
    {J : (E →+* ℂ) → Multiset ℤ} {S : Set (FinPlace E)} {u : Y → GalRep p E n}
    (h_type : ∀ x : Y,
      IsRepOfType (level.placesAboveLevel) V t J (fun i : V.ChosenIndex ↦ scaledTypePoly V c i * (X - 1) ^ t) S (u x))
    (h_quad : ∀ x : Y, ∀ g ∈ inertiaAbove (Set.conjClosure Q),
      ((u x g).val - ψ g • 1) * ((u x g).val - 1) = 0)
    {u' : Y → Gal(Ω/E) →* Matrix n n O} (hu' : ∀ x : Y, IsLatticeIn (u x) (u' x))
    {ψ' : Gal(Ω/E) →* O} (hψ' : ∀ g : Gal(Ω/E), ψ' g = ψ g) :
    ∃ (W : Type) (_ : Fintype W) (q : W → FinPlace E) (δ : W → Gal(Ω/E)) (o : W × Bool → O[X]),
      IsTameGeneratorFamily 0 q δ 1 ∧
      level.placesAboveLevel ∪ .conjClosure Q ⊆ placesDividing E p ∪ (Set.range q).conjClosure ∧
      (∀ (k : W × Bool) (x : Y), aeval (u' x (withConjInv δ k)) (o k * (X - 1)) = 0) ∧
      O.normLength (∑ k : W × Bool, addVal O ((o k).eval 1)) ≤
        2 * ram + 2 * maxLevelPlaces * padicValNat p groupOrder := by
  let _ : NeZero groupOrder := ⟨h_order.pos.ne'⟩
  -- The places are those of `Q`, with `o = ψ(δ) - X`, and the set `M` of places above `p₀ p₁` prime
  -- to `p`, with `o = (X ^ N - 1) / (X - 1)`.
  obtain ⟨-, hψ : IsFromU1 (placesDividing E p) Q ψ, σ, hσ :
    IsTameGeneratorFamily 0 Subtype.val σ 1,
    h_ram : ∑ k : Q, ellVal (ψ (σ k) - 1) ≤ ram⟩ := h_twist
  have h_fin : (level.placesAboveLevel \ placesDividing E p).Finite :=
    bad.finite_toSet.subset fun _ hv ↦ h_bad hv.1
  let M : Finset (FinPlace E) := h_fin.toFinset
  have hM (v : M) : v.1 ∈ level.placesAboveLevel \ placesDividing E p := h_fin.mem_toFinset.1 v.2
  let q : Q ⊕ M → FinPlace E := Sum.elim (↑) (↑)
  let δ : Q ⊕ M → Gal(Ω/E) := Sum.elim σ fun v ↦ v.1.isPlaceOver_placeOver.tameGenerator
  have hq : IsTameGeneratorFamily 0 q δ 1 := by
    rintro (v | v)
    · exact hσ v
    · exact ⟨(hM v).2, map_one _, placeOver v.1, v.1.isPlaceOver_placeOver, rfl⟩
  have h_inertia (k : (Q ⊕ M) × Bool) {S : Set (FinPlace E)}
      (hS : q k.1 ∈ S ∧ star (q k.1) ∈ S) : withConjInv δ k ∈ inertiaAbove S := by
    obtain ⟨-, -, A, hA : IsPlaceOver A (q k.1), hδA : hA.tameGenerator = δ k.1⟩ := hq k.1
    exact idOrConjInv_mem_inertiaAbove hA (by simp [← hδA]) hS _
  let o (k : (Q ⊕ M) × Bool) : O[X] :=
    tameRelationPolynomial ψ' groupOrder (withConjInv δ k) k.1
  refine ⟨Q ⊕ M, inferInstance, q, δ, o, hq, ?_, fun k x ↦ ?_, ?_⟩
  · have h_range : Set.range q = ↑Q ∪ level.placesAboveLevel \ placesDividing E p :=
      Set.ext (by simp [q, M])
    rw [h_range]
    rintro v (hv | hv | hv)
    · by_cases hvℓ : v ∈ placesDividing E p
      · exact .inl hvℓ
      · exact .inr (.inl (.inr ⟨hv, hvℓ⟩))
    · exact .inr (.inl (.inl hv))
    · exact .inr (.inr (.inl hv))
  · -- it suffices to check the relation on `u x`, which is the image of `u' x` under `F`
    obtain ⟨F, hF_inj : Function.Injective F, hF : ∀ g : Gal(Ω/E), F (u' x g) = u x g, -⟩ :=
      (hu' x).exists_algHom
    apply hF_inj
    obtain ⟨j | j, b⟩ := k
    · -- at `Q` the eigenvalues are `1` and `ψ g`
      set g : Gal(Ω/E) := withConjInv δ (.inl j, b) with hg
      have h_prod : (ψ g • 1 - (u x g).1) * ((u x g).1 - 1) = 0 := by
        rw [← neg_sub, neg_mul, h_quad x g (h_inertia _ (by simp [q])), neg_zero]
      have h_scalar : F (algebraMap O (Matrix n n O) (ψ' g)) = ψ g • 1 := by
        rw [F.commutes, ← hψ', Algebra.algebraMap_eq_smul_one, O.1.smul_def]
      simpa [o, tameRelationPolynomial, ← hg, hF, h_scalar, -AlgHom.commutes] using h_prod
    · -- above `p₀ p₁` the order divides `N`
      have h_pow : (u x (withConjInv δ (.inr j, b))).1 ^ groupOrder = 1 :=
        pow_chosenGroupOrder_eq_one_of_mem_inertiaAbove hc h_norm h_choice h_order.pow_sub_one_dvd (h_type x)
          (h_inertia _ (by simpa [q, LiftLevel.placesAboveLevel] using hM j))
      simpa [o, tameRelationPolynomial, hF, geom_sum_mul, sub_eq_zero] using h_pow
  · have h_card : (#M : ℝ≥0∞) ≤ maxLevelPlaces := by
      exact_mod_cast h_count M (by simp [M])
    calc
      -- `o(1)` is `ψ (σ k) - 1` at both copies of `k ∈ Q`, `N` at both copies of a place of `M`
      _ = 2 * ∑ k : Q, ellVal (ψ (σ k) - 1) + 2 * #M * padicValNat p groupOrder := by
        simp [o, tameRelationPolynomial_eval_one, δ, ellVal_natCast (NeZero.ne groupOrder),
          hψ', hψ.apply_idOrConjInv, sum_prod_type, two_mul, add_mul, sum_add_distrib]
        ring
      _ ≤ 2 * ram + 2 * maxLevelPlaces * padicValNat p groupOrder := by gcongr

end RibetElement

end Selmer
end GoodTwists
