module

public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.IwahoriCompatibility
public import GaloisRepresentations.Selmer.GaloisRep.TaylorWiles
public import AutomorphicTheory.AutomorphicForm.LocalGL.SphericalChainLemma
public import KeyTheorems.GoodTwists.AuxiliaryHecke.OnePrime
public import KeyTheorems.GoodTwists.AuxiliaryHecke.TaylorWilesLocalChoices
public import KeyTheorems.GoodTwists.AuxiliaryHecke.TiedTraceElements

/-!
# The tied trace dictionary at one auxiliary place

The tame generator acts by a diamond operator. Frobenius acts through a polynomial in the
normalised Hecke operator. These identities control the weighted trace sums at that place.
-/

open AutomorphicForm MatrixAlgebra NumberFields PadicHodge SchurModule Selmer UnitaryGroups Weil

namespace GoodTwists.Patching
end GoodTwists.Patching
namespace Selmer.Patching.TaylorWilesPlaces
end Selmer.Patching.TaylorWilesPlaces
namespace Selmer.Patching.TaylorWilesPlaces.LocalChoice
end Selmer.Patching.TaylorWilesPlaces.LocalChoice
namespace Selmer.Patching.BaseLevel
end Selmer.Patching.BaseLevel
namespace Selmer.Patching.BaseLevel.IsGalRepTwist
end Selmer.Patching.BaseLevel.IsGalRepTwist

@[expose] public section


open GoodTwists

open Pi Fintype Polynomial Nat Group Submodule ComplexOrder

attribute [local instance low] Fintype.ofFinite

-- Ring homomorphisms are additive and multiplicative: the direct instances are tried first.
attribute [local instance 1100] RingHomClass.toAddMonoidHomClass MonoidHomClass.toMulHomClass

namespace GoodTwists
namespace Patching
section  -- declarations of `Patching.BaseLevel`
open Selmer.Patching.BaseLevel
open AutomorphicForm.Patching Selmer.Patching
open Selmer.Patching.BaseLevel

section BaseData

variable {p : ℕ} [ThePrime p] [PadicIso p] {E : Type} [Field E] [CMType E]
  [Algebra E Ω] {n : Type} [Fintype n] [DecidableEq n]
  [Nonempty n] {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] [DecidableEq J] {ν c : ℕ}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (p ^ ν))

section Traces

variable {N : Isotypic V κ → GalRep p E n} {L : J → FinPlace E} [V.IsStd] [WeilData E]
  {a : Gal(Ω/E) →* EllAdicIntegers}

/-! ### One place: the dictionary between Galois elements and operators on forms -/

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
omit [Nonempty n] [DecidableEq J] [V.IsStd] [WeilData E] [Fintype J] in
/-- Let a finite group `Γ` act through `ρ` by operators supported at the place `Q.place j`, let
`W = ∑ γ, weight (χ γ) • ρ γ` and `BW = B ∘ W`, and let `r`, `s` lie in the Hecke algebra. Suppose
that the weight is `f (· - shift) - root f`, and that `r x • z = s x • B z` for every form `z` of a
system `x` on which `Γ` acts by `ψ ∘ χ` for a character `ψ` with `ψ shift ≠ root`. Then
`W r = BW s`. -/
lemma _root_.Selmer.Patching.BaseLevel.weightedSum_mul_heckeAction_eq_of_eigen [Finite J]
    {j : J} {r s : D.heckeAlgebra Q.place} {Γ : Type*}
    [Group Γ] [Fintype Γ] {ρ : Γ →* D.integralEnd Q.place} {χ : Γ →* Multiplicative (ZMod (p ^ ν))}
    {weight : ZMod (p ^ ν) → ℤ} {BW : D.integralEnd Q.place}
    (shift : ZMod (p ^ ν)) (root : ℂ) (B : D.FormOfLevel Q.place →ₗ[ℂ] V.AlgebraicForm κ)
    (hρ : ∀ γ : Γ, ρ γ ∈ D.localOperators Q j)
    (h_BW : ∀ y : D.FormOfLevel Q.place,
      (BW.val y : V.AlgebraicForm κ) = B ((weightedSum ρ χ weight).val y))
    (f : ZMod (p ^ ν) → ℂ)
    (h_eigen : ∀ (x : D.Eigensystem Q.place) (ψ : AddChar (ZMod (p ^ ν)) ℂ)
      (z : D.FormOfLevel Q.place), (z : V.AlgebraicForm κ) ∈ (x : Isotypic V κ).val →
      (∀ γ : Γ, (ρ γ).val z = ψ (χ γ).toAdd • z) → ψ shift ≠ root →
      ιℓ.symm (r.val x) • (z : V.AlgebraicForm κ) = ιℓ.symm (s.val x) • B z)
    (h_weight : ∀ x : ZMod (p ^ ν), f (x - shift) - root * f x = weight x) :
    weightedSum ρ χ weight * heckeAction r = BW * heckeAction s := by
  -- Test on a form `y` of one system `x`. For F : Z/p^ν → ℂ let T F be the sum of the terms
  -- (F (χ γ - shift) - root F (χ γ)) • ρ γ y; T f is the weighted sum applied to `y`. The claim is
  -- linear in F, so it may be checked on characters ψ, where T ψ is an eigenvector or zero.
  refine Subtype.ext (formEnd_ext fun x y hy ↦ Subtype.ext ?_)
  let T : (ZMod (p ^ ν) → ℂ) →ₗ[ℂ] D.FormOfLevel Q.place :=
    ∑ γ : Γ, LinearMap.smulRight (.proj ((χ γ).toAdd - shift) - root • .proj (χ γ).toAdd :
      (ZMod (p ^ ν) → ℂ) →ₗ[ℂ] ℂ) ((ρ γ).1 y)
  have hT (F : ZMod (p ^ ν) → ℂ) :
      T F = ∑ γ : Γ, (F ((χ γ).toAdd - shift) - root * F (χ γ).toAdd) • (ρ γ).1 y := by simp [T]
  have hT_mem (F : ZMod (p ^ ν) → ℂ) : (T F : V.AlgebraicForm κ) ∈ (x : Isotypic V κ).val := by
    have hρ_mem (γ : Γ) : ((ρ γ).val y : V.AlgebraicForm κ) ∈ (x : Isotypic V κ).val := by
      obtain ⟨⟨A, hA_local⟩, hA⟩ := hρ γ
      simpa [hA] using Isotypic.map_mem hA_local hy
    simp [hT, sum_mem, smul_mem, hρ_mem]
  -- Shifting the summation index by γ: T ψ is an eigenvector with character ψ⁻¹ ∘ χ.
  have hT_eigen (ψ : AddChar (ZMod (p ^ ν)) ℂ) (γ : Γ) :
      (ρ γ).1 (T ψ) = ψ⁻¹ (χ γ).toAdd • T ψ := by
    rw [hT, map_sum, Finset.smul_sum]
    refine sum_equiv (.mulLeft γ) _ _ fun δ ↦ ?_
    simp [← ψ.map_add_eq_mul, smul_smul, mul_left_comm, mul_sub, add_sub]
  -- The weights of T ψ carry the factor ψ (-shift) - root.
  have hT_zero (ψ : AddChar (ZMod (p ^ ν)) ℂ) (hψ : ψ⁻¹ shift = root) : T ψ = 0 := by
    simp [← hψ, hT, sub_eq_neg_add, ψ.map_add_eq_mul]
  -- The characters are a basis of the functions on Z/p^ν.
  have key : ιℓ.symm (r.1 x) • (FormOfLevel Q.place).subtype ∘ₗ T = ιℓ.symm (s.1 x) • B ∘ₗ T := by
    refine (AddChar.complexBasis _).ext fun ψ ↦ ?_
    by_cases h₀ : T ψ = 0
    · simp [h₀]
    · simpa using h_eigen x ψ⁻¹ _ (hT_mem ψ) (hT_eigen ψ) (mt (hT_zero ψ) h₀)
  have hT_f : T f = (weightedSum ρ χ weight).1 y := by
    simp [hT, weightedSum, h_weight, Int.cast_smul_eq_zsmul]
  -- Both Hecke operators act on `y` by scalars.
  have h_scalar (t : D.heckeAlgebra Q.place) : (heckeAction t).val y = ιℓ.symm (t.val x) • y :=
    Subtype.ext (diagOp_apply t.val x hy)
  simpa [h_BW, hT_f, h_scalar] using LinearMap.congr_fun key f

end Traces

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
variable {Q} in
/-- The tame generator `γ` at `w = Q.place j` acts as a diamond operator. Let the auxiliary places
be off the base level, let `N x` be the twist of `x.galRep` by a character `a` trivial at the tame
generators, and let `P` be a local choice at `w`: a unit `P.tameUnit` of residue `z̄` and a
logarithm `P.ind` modulo `p ^ ν` on `𝔽_wˣ` with `P.ind z̄ = 1`; put `P.indDet = P.ind ∘ det` and
`⟨γ⟩ = P.diamond = diag (z̄, 1, …, 1)`. On a form `y` of the system `x` on which `GL_n(𝔽_w)` acts by
`ψ ∘ P.indDet`, we have `tr[(γ - 1) g poly(φ)] = (⟨γ⟩ - 1) tr[g poly(φ)]`, where `φ` is the Frobenius
element and the traces are those of `N x`. -/
lemma _root_.Selmer.Patching.BaseLevel.traceDiffAtTameGenerator_smul_eq_diamond_sub_one (hQ : ∀ j : J, D.IsOffLevel (ℓ := p) ![] (Q.place j))
    {N : Isotypic V κ → GalRep p E n} [V.IsStd] [WeilData E] {a : Gal(Ω/E) →* EllAdicIntegers}
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    {j : J} (P : Q.LocalChoice j) (poly : EllAdicIntegers[X]) (g : Gal(Ω/E))
    {x : D.Eigensystem Q.place} (ψ : AddChar (ZMod (p ^ ν)) ℂ) {y : D.FormOfLevel Q.place}
    (hx : (y : V.AlgebraicForm κ) ∈ (x : Isotypic V κ).val)
    (hy : ∀ k : GL (Fin (card n)) (ResField (Q.place j)),
      (D.placeRep Q j k).val y = ψ (P.indDet k).toAdd • y) :
    ιℓ.symm ((traceDiffAtTameGenerator Q hN j poly g).val x) • (y : V.AlgebraicForm κ) =
      ιℓ.symm ((traceElement hN poly (Q.frobData j).frob g : D.heckeAlgebra Q.place).val x) •
        ((D.placeRep Q j P.diamond - 1).val y : V.AlgebraicForm κ) := by
  rcases eq_or_ne y 0 with rfl | y_ne
  · simp
  let θ : FrobeniusDatum E := Q.frobData j
  let γ : Gal(Ω/E) := θ.isPlaceOver.tameGenerator
  obtain ⟨-, -, hℓ, -⟩ := hQ j
  -- The matrix of `γ` is semisimple with the only eigenvalue `ιℓ (ψ 1)`, so it is scalar.
  have eigen : y.1 ∈ parahoricEigenspace (localFormRep V κ (Q.apart.star_ne j j)) 0
      fun k : GL (Fin (card n)) (LocField (Q.place j)) ↦
        ψ (P.ind (residueUnit k.1.det)).toAdd :=
    mem_parahoricEigenspace_det hQ P ψ hy
  have compat : IsParahoricCompatible (localFormRep V κ (Q.apart.star_ne j j)) y.1 P.ϖ
      (fun i : Fin (card n) ↦
        ψ (P.ind (residueUnit (diagGL (mulSingle i P.tameUnit)).1.det)).toAdd)
      (x.1.galRep θ.frob).1 (x.1.galRep γ).1 :=
    isParahoricCompatible_galRep θ.isPlaceOver P.v_ϖ P.localArtin_ϖ θ.isFrob_inv P.v_tameUnit
      P.localArtin_tameUnit (by simp) hℓ hx (coe_eq_zero.not.2 y_ne) 0 eigen (by simp)
  have killed : aeval (x.1.galRep γ).1 (X - C (ιℓ (ψ 1))) = 0 :=
    compat.aeval_inertia_eq_zero _ fun i ↦ by simp [← Units.coe_prod, P.ind_tameUnit]
  have scalar : (N x.1 γ).1 = ιℓ (ψ 1) • 1 := by
    simpa [hN.coe_apply, ha, γ, θ, sub_eq_zero, Algebra.algebraMap_eq_smul_one] using killed
  have trace_eq : (traceDiffAtTameGenerator Q hN j poly g).1 x =
      (ιℓ (ψ 1) - 1) * (traceElement hN poly θ.frob g : D.heckeAlgebra Q.place).1 x := by
    simp [traceDiffAtTameGenerator, traceElement_apply, scalar, sub_mul, θ, γ]
  simp [trace_eq, hy, P.indDet_diamond, smul_sub, sub_smul, smul_smul, mul_sub, mul_comm, θ]

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
variable (V κ) {Q} in
/-- The polynomial `poly(Ũ)` in the normalised operator `Ũ = a(φ) U`, where `U` is the Hecke operator
of `diag (ϖ, 1, …, 1)` for `proIwahori` at `Q.place j`, `ϖ = P.ϖ`, and `φ` is the Frobenius
element. -/
noncomputable abbrev _root_.Selmer.Patching.BaseLevel.aevalHecke {j : J} (P : Q.LocalChoice j) (a : Gal(Ω/E) →* EllAdicIntegers)
    (poly : EllAdicIntegers[X]) : Module.End ℂ (V.AlgebraicForm κ) :=
  aeval
    (heckeCoset (localFormRep V κ (Q.apart.star_ne j j)).ρ proIwahori (diagGL (mulSingle 0 P.ϖ)))
    (poly.comp (C (a (Q.frobData j).frob) * X))

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
variable (V κ) {Q} in
omit [Fintype J] [DecidableEq J] in
/-- Evaluate the same polynomial after mapping its coefficients to `ℂ`. -/
lemma _root_.Selmer.Patching.BaseLevel.aevalHecke_eq_aeval_map {j : J} (P : Q.LocalChoice j) (a : Gal(Ω/E) →* EllAdicIntegers)
    (poly : EllAdicIntegers[X]) :
    aevalHecke V κ P a poly =
      aeval
        (heckeCoset (localFormRep V κ (Q.apart.star_ne j j)).ρ proIwahori (diagGL (mulSingle 0 P.ϖ)))
        ((poly.comp (C (a (Q.frobData j).frob) * X)).map (algebraMap EllAdicIntegers ℂ)) :=
  (aeval_map_algebraMap ℂ _ _).symm

end BaseData

variable {p : ℕ} [ThePrime p] [PadicIso p] {E : Type} [Field E] [CMType E]
  [Algebra E Ω] {n : Type} [Fintype n] [DecidableEq n]
  [Nonempty n] {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] [DecidableEq J] {ν c : ℕ}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (p ^ ν)) {N : Isotypic V κ → GalRep p E n}
  [V.IsStd] [WeilData E] {a : Gal(Ω/E) →* EllAdicIntegers}

section OnePlace

variable {Q} {j : J}

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
/-- Dictionary for the Frobenius element `φ`. Let the auxiliary places be off the base level (`hQ`),
let `N x` be the twist of `x.galRep` by `a` (`hN`), let `a` be `1` at the tame generators (`ha`),
and let `P` be a local choice at `w = Q.place j`, with uniformiser `ϖ` and logarithm `P.ind` modulo
`p ^ ν` on `𝔽_wˣ`; put `P.indLine g = P.ind g₁₁`. If the stabiliser of a line in `GL_n(𝔽_w)` acts on
a form `y` of the system `x` through `ψ ∘ P.indLine`, where `ψ ((card n)!) ≠ 1`, then
`tr[(γ - 1) g poly(φ)] = poly(Ũ) tr[(γ - 1) g]` on `y`. Here `γ` is the tame generator at `w`,
`tr[(γ - 1) g poly(φ)]` is `traceDiffAtTameGenerator`, and `poly(Ũ)` is `aevalHecke`, for `Ũ = a(φ) U` with `U` the Hecke
operator of `diag (ϖ, 1, …, 1)` for the pro-unipotent Iwahori subgroup. -/
lemma _root_.Selmer.Patching.BaseLevel.traceDiffAtTameGenerator_smul_eq_aevalHecke (hQ : ∀ j : J, D.IsOffLevel (ℓ := p) ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    (P : Q.LocalChoice j) (poly : EllAdicIntegers[X]) (g : Gal(Ω/E))
    {x : D.Eigensystem Q.place} {ψ : AddChar (ZMod (p ^ ν)) ℂ} (hψ : ψ (card n)! ≠ 1)
    {y : D.FormOfLevel Q.place} (hx : (y : V.AlgebraicForm κ) ∈ (x : Isotypic V κ).val)
    (hy : ∀ k : residueLineStabilizer (ResField (Q.place j)) (card n),
      (D.lineRep Q j k).val y = ψ (P.indLine k).toAdd • y) :
    ιℓ.symm ((traceDiffAtTameGenerator Q hN j poly g).val x) • (y : V.AlgebraicForm κ) =
      ιℓ.symm ((traceDiffAtTameGenerator Q hN j 1 g).val x) • aevalHecke V κ P a poly (y : V.AlgebraicForm κ) := by
  let θ : FrobeniusDatum E := Q.frobData j
  obtain ⟨-, -, hℓ, -⟩ := hQ j
  have large_order : ψ (P.ind (residueUnit P.tameUnit)).toAdd ^ (card n)! ≠ 1 := by
    simp [P.ind_tameUnit, hψ, ← ψ.map_nsmul_eq_pow]
  let pTwist : EllAdicIntegers[X] := poly.comp (C (a θ.frob) * X)
  let T : Matrix n n (PadicAlgCl p) := (x.1.galRep θ.isPlaceOver.tameGenerator).1 - 1
  have iota_comp : ιℓ.toRingHom.comp (algebraMap EllAdicIntegers ℂ) = algebraMap _ _ :=
    RingHom.ext iota_ell_algebraMap
  -- In traces against `T`, polynomials in `U` on `y` act like those in the Frobenius matrix.
  have frob : ιℓ.symm (T * (N x.1 g).1).trace • aevalHecke V κ P a poly y.1 =
      ιℓ.symm (aeval (x.1.galRep θ.frob).1 pTwist * T * (N x.1 g).1).trace • y.1 := by
    simpa only [map_map, iota_comp, aeval_map_algebraMap] using
      hecke_eq_frob_on_parahoricEigenspace θ.isPlaceOver P.v_ϖ P.localArtin_ϖ θ.isFrob_inv
        P.v_tameUnit
        P.localArtin_tameUnit (by simp) hℓ hx (fun s ↦ ψ (P.ind (residueUnit s)).toAdd)
        (ψ.val_isUnit _).ne_zero large_order (pTwist.map (algebraMap _ ℂ))
        (mem_parahoricEigenspace_line hQ P ψ hy)
  have hN_tame : (N x.1 θ.isPlaceOver.tameGenerator).1 = T + 1 := by simp [hN.coe_apply, ha, θ, T]
  simpa [θ, pTwist, traceDiffAtTameGenerator, traceElement_apply, hN_tame, hN.coe_apply x.1 θ.frob, mul_add, add_mul,
    mul_assoc, aeval_comp, ← Algebra.smul_def] using frob.symm

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
/-- The dictionary for the tame generator `γ` at `w = Q.place j` on weighted norms. Let the
auxiliary places be off the base level (`hQ`), let `N x` be the twist of `x.galRep` by `a` (`hN`),
let `a` be `1` at the tame generators (`ha`), and let `P` be a local choice at `w`, whose
logarithm `P.ind` on `𝔽_wˣ` gives `P.indDet = P.ind ∘ det` with values modulo `p ^ ν`. If `L` is
the norm over `GL_n(𝔽_w)` with weight `f ∘ P.indDet`, then
`L tr[(γ - 1) g poly(φ)] = (⟨γ⟩ - 1) L tr[g poly(φ)]`, where `φ` is the Frobenius element at `w`,
`⟨γ⟩ = P.diamond`, and the traces are `traceDiffAtTameGenerator` and `traceElement`. -/
lemma _root_.Selmer.Patching.BaseLevel.weightedSum_indDet_mul_traceDiffAtTameGenerator (hQ : ∀ j : J, D.IsOffLevel (ℓ := p) ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    (P : Q.LocalChoice j) (poly : EllAdicIntegers[X]) (g : Gal(Ω/E)) (f : ZMod (p ^ ν) → ℤ) :
    weightedSum (D.placeRep Q j) P.indDet f * heckeAction (traceDiffAtTameGenerator Q hN j poly g) =
      (D.placeRep Q j P.diamond - 1) * weightedSum (D.placeRep Q j) P.indDet f *
        heckeAction (traceElement hN poly (Q.frobData j).frob g) := by
  have placeRep_mem (k : GL (Fin (card n)) (ResField (Q.place j))) :
      D.placeRep Q j k ∈ D.localOperators Q j :=
    residueRep_mem_localOperators hQ _
  let B : D.FormOfLevel Q.place →ₗ[ℂ] V.AlgebraicForm κ :=
    (FormOfLevel _).subtype ∘ₗ (D.placeRep Q j P.diamond - 1).1
  -- It suffices to compare the traces on eigenvectors, where `γ` acts as the diamond element.
  have dict (x : D.Eigensystem Q.place) (ψ : AddChar (ZMod (p ^ ν)) ℂ)
      (z : D.FormOfLevel Q.place) (hz : (z : V.AlgebraicForm κ) ∈ (x : Isotypic V κ).val)
      (hz_eigen : ∀ k : GL (Fin (card n)) (ResField (Q.place j)),
        (D.placeRep Q j k).val z = ψ (P.indDet k).toAdd • z) :
      ιℓ.symm ((traceDiffAtTameGenerator Q hN j poly g).val x) • (z : V.AlgebraicForm κ) =
        ιℓ.symm ((traceElement hN poly (Q.frobData j).frob g : D.heckeAlgebra Q.place).val x) • B z :=
    traceDiffAtTameGenerator_smul_eq_diamond_sub_one hQ hN ha P poly g ψ hz hz_eigen
  exact weightedSum_mul_heckeAction_eq_of_eigen Q (shift := 0) (root := 0) (B := B) placeRep_mem
    (fun _ ↦ rfl) (f := fun s ↦ (f s : ℂ))
    (fun x ψ z hz hz_eigen _ ↦ dict x ψ z hz hz_eigen) (by simp)

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
set_option synthInstance.maxHeartbeats 200000 in
/-- Let the auxiliary places be off the base level (`hQ`), and let `N x` be the twist of `x.galRep`
by `a`, which is `1` at the tame generators (`hN`, `ha`). The norm over `GL_n(𝔽_w)` at
`w = Q.place i` kills `tr[(γ - 1) g]`, where `γ` is the tame generator at `w` and `traceElement` is
the trace of the `N x` as an element of the Hecke algebra. -/
lemma _root_.Selmer.Patching.BaseLevel.norm_mul_traceElement_tameGenerator_eq_zero (hQ : ∀ j : J, D.IsOffLevel (ℓ := p) ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    (i : J) (g : Gal(Ω/E)) :
    (∑ k : GL (Fin (card n)) (ResField (Q.place i)), D.residueRep Q (mulSingle i k)) *
      heckeAction (traceElement hN (X - 1) (Q.frobData i).isPlaceOver.tameGenerator g) = 0 := by
  obtain ⟨P⟩ := Q.nonempty_localChoice i
  -- The dictionary for `poly = 1` and the weight `1`; the diamond element fixes the norm.
  have dict := weightedSum_indDet_mul_traceDiffAtTameGenerator hQ hN ha P 1 g 1
  rwa [weightedSum_one, sub_one_mul, mul_sum_monoidHom, sub_self, zero_mul, traceDiffAtTameGenerator_one] at dict

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
omit [V.IsStd] [WeilData E] in
/-- Let the auxiliary places be off the base level and `w = Q.place j`. The norm over the stabiliser
of a line in `GL_n(𝔽_w)` (acting by `lineRep`) with weight `f ∘ P.indLine` has values fixed by the
pro-unipotent Iwahori subgroup of `GL_n(E_w)`. -/
lemma _root_.Selmer.Patching.BaseLevel.weightedSum_indLine_mem_levelSpace (hQ : ∀ j : J, D.IsOffLevel (ℓ := p) ![] (Q.place j))
    (P : Q.LocalChoice j) (f : ZMod (p ^ ν) → ℤ) (y : D.FormOfLevel Q.place) :
    ((weightedSum (D.lineRep Q j) P.indLine f).val y : V.AlgebraicForm κ) ∈
      levelSpace (localFormRep V κ (Q.apart.star_ne j j)).ρ proIwahori :=
  mem_levelSpace_proIwahori hQ fun k hk _ ↦ by
    change (D.lineRep Q j k * weightedSum (D.lineRep Q j) P.indLine f).1 y = _
    rw [mul_weightedSum]
    simp [hk]

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
omit [V.IsStd] [WeilData E] in
/-- If `B f = poly(Ũ) ∘ weightedSum f`, then `B (f + f') = B f + B f'`. -/
lemma _root_.Selmer.Patching.BaseLevel.aevalHecke_weightedSum_add (hQ : ∀ j : J, D.IsOffLevel (ℓ := p) ![] (Q.place j))
    (P : Q.LocalChoice j) (poly : EllAdicIntegers[X]) :
    let B (f : ZMod (p ^ ν) → ℤ) :=
      localAevalHecke hQ (weightedSum (D.lineRep Q j) P.indLine f)
        (diagGL (mulSingle 0 P.ϖ)) (poly.comp (C (a (Q.frobData j).frob) * X))
        (weightedSum_indLine_mem_levelSpace hQ P f)
    ∀ f f', B (f + f') = B f + B f' := by
  intro B f f'
  ext
  simp [B, localAevalHecke_apply]

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
/-- From a weight, first form the weighted norm over the line stabilizer and then
apply the indicated polynomial in the twisted Hecke operator. -/
noncomputable def _root_.Selmer.Patching.BaseLevel.aevalHeckeWeightedSum (hQ : ∀ j : J, D.IsOffLevel (ℓ := p) ![] (Q.place j))
    (P : Q.LocalChoice j) (poly : EllAdicIntegers[X]) :
    (ZMod (p ^ ν) → ℤ) →+ D.integralEnd Q.place :=
  .mk' (fun f ↦ localAevalHecke hQ (weightedSum (D.lineRep Q j) P.indLine f)
    (diagGL (mulSingle 0 P.ϖ)) (poly.comp (C (a (Q.frobData j).frob) * X))
    (weightedSum_indLine_mem_levelSpace hQ P f)) (aevalHecke_weightedSum_add (a := a) hQ P poly)

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
omit [V.IsStd] [WeilData E] in
/-- At a form `y`, the operator evaluates to `poly(Ũ) (weightedSum f y)`.
The operator lies in the algebra of operators at the auxiliary place. -/
lemma _root_.Selmer.Patching.BaseLevel.aevalHeckeWeightedSum_spec (hQ : ∀ j : J, D.IsOffLevel (ℓ := p) ![] (Q.place j))
    (P : Q.LocalChoice j) (poly : EllAdicIntegers[X]) :
    (∀ f, aevalHeckeWeightedSum (a := a) hQ P poly f ∈ D.localOperators Q j) ∧
      ∀ (f : ZMod (p ^ ν) → ℤ) (y : D.FormOfLevel Q.place),
        ((aevalHeckeWeightedSum (a := a) hQ P poly f).val y : V.AlgebraicForm κ) =
          aevalHecke V κ P a poly ((weightedSum (D.lineRep Q j) P.indLine f).val y) := by
  refine ⟨fun f ↦ ?_, fun f y ↦ rfl⟩
  have norm_mem : weightedSum (D.lineRep Q j) P.indLine f ∈ D.localOperators Q j :=
    sum_mem fun k _ ↦ zsmul_mem (residueRep_mem_localOperators hQ k.1) _
  exact localAevalHecke_mem hQ norm_mem (diagGL (mulSingle 0 P.ϖ))
    (poly.comp (C (a (Q.frobData j).frob) * X)) (weightedSum_indLine_mem_levelSpace hQ P f)

variable {P : Q.LocalChoice j} {poly : EllAdicIntegers[X]}
  {B : (ZMod (p ^ ν) → ℤ) →+ D.integralEnd Q.place}

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
set_option synthInstance.maxHeartbeats 200000 in
/-- Let the auxiliary places be off the base level (`hQ`), and let `N x` be the twist of `x.galRep`
by `a`, which is `1` at the tame generators (`hN`, `ha`). Fix an index `j` and a local choice `P`
at `Q.place j`, with tame generator `γ` and Frobenius element `φ`. Let `B f` be `poly(Ũ)`
(`aevalHecke V κ P a poly`: forms on `V` of weight `κ`, `Ũ = a(φ) U`, `U` the Hecke operator of
`diag (P.ϖ, 1, …, 1)`) after the norm over the stabiliser of the line with weight `f ∘ P.indLine`
(`hB`). Then `poly(Ũ) L tr[(γ - 1) g]` and `L tr[(γ - 1) g poly(φ)]` have the same image under a ring map
`σ` on `𝒜 = D.integralEnd Q.place` that kills each `T` with `2 (card n)! T ∈ p ^ ν 𝒜` (`hσ`).
The traces are `traceDiffAtTameGenerator`, and `L` is the norm whose weight is the logarithm `P.indLine` lifted to
`ℤ` by `valMinAbs`. -/
lemma _root_.Selmer.Patching.BaseLevel.map_aevalHecke_valMinAbs_mul_traceDiffAtTameGenerator (hQ : ∀ j : J, D.IsOffLevel (ℓ := p) ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    (hB : ∀ (f : ZMod (p ^ ν) → ℤ) (y : D.FormOfLevel Q.place), ((B f).val y : V.AlgebraicForm κ) =
      aevalHecke V κ P a poly ((weightedSum (D.lineRep Q j) P.indLine f).val y))
    {R : Type*} [Ring R] {σ : D.integralEnd Q.place →+* R}
    (hσ : IsReductionMod σ (p ^ ν) (2 * (card n)!)) (g : Gal(Ω/E)) :
    σ (B ZMod.valMinAbs * heckeAction (traceDiffAtTameGenerator Q hN j 1 g)) =
      σ (weightedSum (D.lineRep Q j) P.indLine ZMod.valMinAbs *
        heckeAction (traceDiffAtTameGenerator Q hN j poly g)) := by
  -- `ℰ f` is the difference of the two operators, taken at the weight `f`. The operator
  -- `poly(Ũ) tr[(γ - 1) g] - tr[(γ - 1) g poly(φ)]` vanishes on the eigenforms of the stabiliser for the
  -- characters `ψ ∘ P.indLine` with `ψ (n!) ≠ 1`. Their sum contains the values of the weighted
  -- norms for the weights `f (· - n!) - f`, so `ℰ` vanishes at these weights.
  let ℰ : (ZMod (p ^ ν) → ℤ) →+ D.integralEnd Q.place :=
    (AddMonoidHom.mulRight (heckeAction (traceDiffAtTameGenerator Q hN j 1 g))).comp B -
      (AddMonoidHom.mulRight (heckeAction (traceDiffAtTameGenerator Q hN j poly g))).comp
        (weightedSum (D.lineRep Q j) P.indLine)
  rw [← sub_eq_zero, ← σ.map_sub]
  refine map_valMinAbs_eq_zero_of_shift hσ ℰ fun f ↦ sub_eq_zero.2 (Eq.symm ?_)
  -- The eigenvectors to be tested are those with `ψ (n!) ≠ 1`, where the dictionary applies.
  have lineRep_mem (k : residueLineStabilizer (ResField (Q.place j)) (card n)) :
      D.lineRep Q j k ∈ D.localOperators Q j :=
    residueRep_mem_localOperators hQ _
  let U : D.FormOfLevel Q.place →ₗ[ℂ] V.AlgebraicForm κ :=
    LinearMap.domRestrict (aevalHecke V κ P a poly) _
  have dict (x : D.Eigensystem Q.place) (ψ : AddChar (ZMod (p ^ ν)) ℂ)
      (z : D.FormOfLevel Q.place) (hz : (z : V.AlgebraicForm κ) ∈ (x : Isotypic V κ).val)
      (hz_eigen : ∀ k : residueLineStabilizer (ResField (Q.place j)) (card n),
        (D.lineRep Q j k).val z = ψ (P.indLine k).toAdd • z)
      (hψ : ψ ((card n)! : ZMod (p ^ ν)) ≠ 1) :
      ιℓ.symm ((traceDiffAtTameGenerator Q hN j poly g).val x) • (z : V.AlgebraicForm κ) =
        ιℓ.symm ((traceDiffAtTameGenerator Q hN j 1 g).val x) • U z :=
    traceDiffAtTameGenerator_smul_eq_aevalHecke hQ hN ha P poly g hψ hz hz_eigen
  exact weightedSum_mul_heckeAction_eq_of_eigen Q (shift := ((card n)! : ZMod (p ^ ν))) (root := 1)
    (B := U) lineRep_mem (hB _) (f := fun s ↦ (f s : ℂ)) dict (by simp)

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
omit [V.IsStd] [WeilData E] in
/-- Let the auxiliary places be off the base level (`hQ`), let `P` be a local choice at
`w = Q.place j` for an index `j`, `poly` a polynomial and `a` a character. Let `B f` be
`poly(Ũ) = aevalHecke V κ P a poly` after the norm over the stabiliser of the line in `GL_n(𝔽_w)` with
weight `f ∘ P.indLine` (`hB`). Then the stabiliser fixes the values of `B 1`. -/
lemma _root_.Selmer.Patching.BaseLevel.lineRep_mul_eq_self (hQ : ∀ j : J, D.IsOffLevel (ℓ := p) ![] (Q.place j))
    (hB : ∀ (f : ZMod (p ^ ν) → ℤ) (y : D.FormOfLevel Q.place), ((B f).val y : V.AlgebraicForm κ) =
      aevalHecke V κ P a poly ((weightedSum (D.lineRep Q j) P.indLine f).val y))
    (k : residueLineStabilizer (ResField (Q.place j)) (card n)) : D.lineRep Q j k * B 1 = B 1 := by
  obtain ⟨k₀, hk⟩ := k
  obtain ⟨g₀, rfl⟩ := reduceGL_surjective k₀
  have hg₀ : g₀.1 ∈ blockParahoric (min 1) := reduceGL_mem_residueLineStabilizer_iff.1 hk
  ext y : 3
  have norm_fixed : ((weightedSum (D.lineRep Q j) P.indLine 1).1 y).1 ∈
      parahoricEigenspace (localFormRep V κ (Q.apart.star_ne j j)) (min 1) 1 := by
    refine ⟨weightedSum_indLine_mem_levelSpace hQ P 1 y, fun g hg ↦ ?_⟩
    rw [localFormRep_apply_eq_lineRep hQ hg, ← Module.End.mul_apply, ← Subalgebra.coe_mul,
      mul_weightedSum]
    simp [Pi.one_def]
  -- `U` preserves the forms fixed by the parahoric subgroup, hence so does `poly(Ũ)`.
  obtain ⟨-, B_fixed⟩ : ((B 1).1 y).1 ∈
      parahoricEigenspace (localFormRep V κ (Q.apart.star_ne j j)) (min 1) 1 := by
    rw [hB, aevalHecke_eq_aeval_map]
    exact aeval_apply_smul_mem_of_le_comap norm_fixed _ _
      (parahoricEigenspace_mem_invtSubmodule (localFormRep V κ (Q.apart.star_ne j j)) P.v_ϖ
        (χ := 1))
  -- On forms, an element of the stabiliser acts through any of its lifts to the parahoric subgroup.
  simpa [← localFormRep_apply_eq_lineRep hQ hg₀] using B_fixed g₀ hg₀

open AutomorphicForm.Patching Selmer.Patching Patching Selmer.Patching.BaseLevel in
omit [V.IsStd] [WeilData E] in
set_option synthInstance.maxHeartbeats 200000 in
/-- Let the auxiliary places `w i = Q.place i` be off the base level (`hQ`), and let `P` be a local
choice at `w j` for an index `j`, with uniformiser `ϖ` and Frobenius element `φ`, and let `q` be the
order of the residue field at `w j`. Let `U' = B 1` be `poly(Ũ)` after the norm over the stabiliser of
the line (`hB`), where `poly = (X - q ^ t) H`, `Ũ = a(φ) U` and `U` is the Hecke operator of
`diag (ϖ, 1, …, 1)`, and let `U'` be made of translates at `w j` (`hB_mem`). Let `δ` be in the Hecke
algebra, and suppose that the Hecke polynomial at `w j` of every base system where `δ` does not
vanish is, after scaling by `1 / a(φ)`, a chain of `t + 1` roots `1, q, …, q ^ t` times a divisor of
`H` (`HasRootChain`). Then `δ Nm U' = 0`, where `Nm` is the sum over `∏ GL_n(𝔽_{w i})`. -/
lemma _root_.Selmer.Patching.BaseLevel.heckeAction_mul_norm_mul_eq_zero (hQ : ∀ j : J, D.IsOffLevel (ℓ := p) ![] (Q.place j))
    (hB : ∀ (f : ZMod (p ^ ν) → ℤ) (y : D.FormOfLevel Q.place), ((B f).val y : V.AlgebraicForm κ) =
      aevalHecke V κ P a poly ((weightedSum (D.lineRep Q j) P.indLine f).val y))
    (hB_mem : B 1 ∈ D.localOperators Q j) {H : EllAdicIntegers[X]} {t : ℕ}
    (hp : poly = (X - C ((Q.place j).q ^ t : EllAdicIntegers)) * H) (δ : D.heckeAlgebra Q.place)
    (h_chain : ∀ x : D.Eigensystem Q.place, x.val ∈ D.Eigensystem ![] → δ.val x ≠ 0 →
      HasRootChain (x.val.heckePolyAt (Q.place j)) (H.map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ (t + 1)) :
    heckeAction δ * (∑ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q g) *
      B 1 = 0 := by
  obtain ⟨-, -, -, h_sys⟩ := hQ j
  obtain ⟨F, F_pos, F_inv⟩ := V.exists_isUnitary_formTranslation κ
  have unitary : IsUnitary (localFormRep V κ (Q.apart.star_ne j j)).ρ F :=
    ⟨F_pos, fun _ _ _ ↦ F_inv ..⟩
  -- The values of `S = Nm U'` have base level. We show that `δ S y` is orthogonal to all `δ w` with
  -- `w` of base level, hence to itself.
  let S : D.integralEnd Q.place := (∑ g, D.residueRep Q g) * B 1
  have S_base (y : D.FormOfLevel Q.place) : (S.1 y).1 ∈ D.FormOfLevel ![] := by
    refine mem_formOfLevel_empty_iff_residueRep_fixed.2 fun g ↦ ?_
    rw [← Module.End.mul_apply, ← Subalgebra.coe_mul, ← mul_assoc, mul_sum_monoidHom]
  -- A form `w` of base level in a system where `δ` does not vanish is orthogonal to the values of
  -- `U'` by the chain lemma, and the finite groups fix it.
  have orth (x : D.Eigensystem Q.place) (hx : x.1 ∈ D.Eigensystem ![]) (hδ : δ.1 x ≠ 0)
      (w : V.AlgebraicForm κ) (hw : w ∈ x.1.1 ⊓ D.FormOfLevel ![]) (y : D.FormOfLevel Q.place) :
      F w (S.1 y).1 = 0 := by
    rcases eq_or_ne w 0 with rfl | w_ne
    · simp
    obtain ⟨w_sph, ev, poly_eq, w_eigen⟩ := hasHeckePolyAt_iff_localFormRep.1
      (hasHeckePolyAt_of_mem_eigenformAt (h_sys _ hx hw) (Q.apart.star_ne j j))
    have orth_B : F w ((B 1).1 y).1 = 0 := by
      rw [hB, aevalHecke_eq_aeval_map]
      simpa [hp, H.map_comp] using pairing_aeval_heckeCoset_eq_zero unitary w_sph w_ne poly_eq
        w_eigen P.v_ϖ (((isUnit _).map a).map _).ne_zero (h_chain x hx hδ)
        (weightedSum_indLine_mem_levelSpace hQ P 1 y)
    have term (g : ∀ j, GL (Fin (card n)) (ResField (Q.place j))) :
        F w ((D.residueRep Q g).1 ((B 1).1 y)).1 = 0 := by
      have w_fixed : ((D.residueRep Q g).1 ⟨w, formOfLevel_base_le _ hw.2⟩).1 = w :=
        congrArg Subtype.val (mem_formOfLevel_empty_iff_residueRep_fixed.1 hw.2 g)
      rw [← w_fixed]
      exact (F_inv ..).trans orth_B
    simp [S, term]
  have comm : Commute (heckeAction δ) S :=
    .mul_right (.sum_right _ _ _ fun g _ ↦ commute_heckeAction_residueRep Q hQ δ g)
      (localOperators.commute_heckeAction hB_mem δ)
  rw [mul_assoc]
  ext y : 3
  have orth_base :
      D.FormOfLevel ![] ≤ (F.flip ((heckeAction δ * S).1 y).1 ∘ₛₗ diagOp δ.1).ker := by
    refine formOfLevel_le_of_eigensystem ?_
    rintro ⟨x, f, ⟨hf, hf_base⟩, hf_ne⟩ w hw
    -- The system `x` of base level, read at the auxiliary level.
    let ξ : D.Eigensystem Q.place := ⟨x, f, ⟨hf, formOfLevel_base_le _ hf_base⟩, hf_ne⟩
    by_cases hδ : δ.1 ξ = 0
    · simp [diagOp_apply _ ξ hw.1, hδ]
    · simp [diagOp_apply _ ξ hw.1, comm.eq, orth ξ ⟨f, ⟨hf, hf_base⟩, hf_ne⟩ hδ w hw]
  by_contra δS_ne
  exact (F_pos _ δS_ne).ne' (orth_base (S_base y))

end OnePlace

end
end Patching
end GoodTwists
