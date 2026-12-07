module

public import AutomorphicTheory.AutomorphicForm.Adelic.Hecke.HeckePolynomialCoefficients
public import GaloisRepresentations.Selmer.GaloisRep.TaylorWiles

/-!
# Trace elements of the auxiliary Hecke algebra

For Galois representations attached to the isotypic spaces, the characteristic polynomial
coefficients and the indicators of congruent systems lie in the Hecke algebra. Their traces
generate the ideal of the tied relations.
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
open Selmer.Patching
open Selmer.Patching.BaseLevel

section BaseData

variable {p : ℕ} [ThePrime p] [PadicIso p] {E : Type} [Field E] [CMType E]
  [Algebra E Ω] {n : Type} [Fintype n] [DecidableEq n]
  [Nonempty n] {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] [DecidableEq J] {ν c : ℕ}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (p ^ ν))

/-! ### The Hecke algebra: characteristic polynomials, traces and the tied relations -/
section Traces

variable {N : Isotypic V κ → GalRep p E n} {L : J → FinPlace E} [V.IsStd] [WeilData E]
  {a : Gal(Ω/E) →* EllAdicIntegers}

open Selmer.Patching Patching Selmer.Patching.BaseLevel in
omit [Nonempty n] [DecidableEq J] [V.IsStd] [Fintype J] in
/-- Let `w.place` be a place of prime norm that is off the level `L` of the base data `D`. The
function that sends a system of level `L` to its `j`-th Hecke eigenvalue at `w.place`, a complex
number moved to `PadicAlgCl p` by the fixed isomorphism `ιℓ`, lies in the Hecke algebra, which is
a ring of such `p`-adic functions on systems. -/
lemma _root_.Selmer.Patching.BaseLevel.heckeEigenvalues_mem_heckeAlgebra [Finite J]
    (w : FrobeniusDatum E) (hw : D.IsOffLevel (ℓ := p) L w.place)
    (j : ℕ) :
    (fun x : D.Eigensystem L ↦ ιℓ (x.val.heckeEigenvalues w.place j)) ∈ D.heckeAlgebra L := by
  obtain ⟨-, -, hℓ, h_sys⟩ := hw
  have h_split : w.place.IsSplit := isSplit_of_q_prime w.prime_q
  let T : Module.End ℂ (V.AlgebraicForm κ) := heckeSplit (V.formTranslation κ) h_split j
  let t (x : D.Eigensystem L) : PadicAlgCl p := ιℓ (x.1.heckeEigenvalues w.place j)
  have h_op : D.FormOfLevel L ≤ T.eqLocus (diagOp t) := by
    refine formOfLevel_le_of_eigensystem fun x f hf ↦ ?_
    have hf_eigen : f ∈ EigenformAt V κ w.place (x.1.heckeEigenvalues w.place) := h_sys _ x.2 hf
    simp only [EigenformAt, mem_iInf, mem_inf] at hf_eigen
    have hT : T f = x.1.heckeEigenvalues w.place j • f := (hf_eigen h_split).2 j
    simp [diagOp_apply t x hf.1, hT, t]
  -- `T` is supported at a place that is not above `p`, so it keeps the integral forms.
  intro y hy
  have h_int : T y ∈ EllIntegralForm :=
    localGroupAlgebra_le_endPreserving hℓ (heckeFun_mem_localGroupAlgebra _ (.id _)) _ hy
  rwa [h_op y.2] at h_int

open Selmer.Patching Patching Selmer.Patching.BaseLevel in
/-- For every isotypic space `x`, the representation `N x` is the twist of the Galois representation
`x.galRep` by the character `a` with values in the p-adic integers. -/
def _root_.Selmer.Patching.BaseLevel.IsGalRepTwist (N : Isotypic V κ → GalRep p E n) (a : Gal(Ω/E) →* EllAdicIntegers) : Prop :=
  ∀ (x : Isotypic V κ) (g : Gal(Ω/E)),
    (N x g).val = algebraMap EllAdicIntegers (PadicAlgCl p) (a g) • (x.galRep g).val

open Selmer.Patching Patching Selmer.Patching.BaseLevel Selmer.Patching.BaseLevel.IsGalRepTwist in
open Selmer.Patching.BaseLevel.IsGalRepTwist in
omit [Nonempty n] [V.IsStd] [WeilData E] in
lemma _root_.Selmer.Patching.BaseLevel.IsGalRepTwist.coe_apply (hN : IsGalRepTwist N a) (x : Isotypic V κ) (g : Gal(Ω/E)) :
    (N x g).val = algebraMap EllAdicIntegers (PadicAlgCl p) (a g) • (x.galRep g).val :=
  hN x g

open Selmer.Patching Patching Selmer.Patching.BaseLevel in
omit [DecidableEq J] [Fintype J] in
/-- Let `N x` be the twist of `x.galRep` by a character `a` with values in the p-adic integers. Then
for every `g` and `i` the function sending a system `x` of level `L` to the `i`-th coefficient of
the characteristic polynomial of `N x g` lies in the Hecke algebra. -/
lemma _root_.Selmer.Patching.BaseLevel.charpoly_coeff_mem_heckeAlgebra [Finite J]
    (hN : IsGalRepTwist N a) (g : Gal(Ω/E)) (i : ℕ) :
    (fun x : D.Eigensystem L ↦ (N x g).val.charpoly.coeff i) ∈ D.heckeAlgebra L := by
  -- The twist multiplies the coefficient by a power of `a g`.
  simp_rw [hN.coe_apply, charpoly_smul_coeff]
  refine mul_mem (pow_mem (algebraMap_mem _ (a g)) _) ?_
  -- The untwisted coefficients are limits, along Frobenius elements near `g`, of coefficients of
  -- Hecke polynomials, and these are integers times eigenvalues.
  have h_lim (x : D.Eigensystem L) :
      (mostFrobeniiAt E g).Tendsto (fun w : FrobeniusDatum E ↦
        ιℓ ((x.1.heckePolyAt w.place).coeff i))
        (nhds ((x.1.galRep g).1.charpoly.coeff i)) := by
    obtain ⟨f, ⟨hf_mem, -⟩, hf_ne⟩ := x.2
    exact (Isotypic.attached_galRep hf_mem hf_ne).tendsto_charpoly_coeff g i
  suffices h_good : ∀ w : FrobeniusDatum E, D.IsOffLevel (ℓ := p) L w.place →
      (fun x : D.Eigensystem L ↦ ιℓ ((x.1.heckePolyAt w.place).coeff i)) ∈ D.heckeAlgebra L from
    isClosed_heckeAlgebra.mem_of_tendsto (tendsto_pi_nhds.2 h_lim)
      (Filter.mem_inf_of_left (eventually_mostFrobenii (D.eventually_isOffLevel (L := L)) h_good))
  intro w hw
  let m : ℤ := if i ≤ card n then (-1) ^ (card n - i) * w.place.q ^ (card n - i).choose 2 else 0
  have h_coeff (x : D.Eigensystem L) : ιℓ ((x.1.heckePolyAt w.place).coeff i) =
      m * ιℓ (x.1.heckeEigenvalues w.place (card n - i)) := by
    rw [coeff_heckePoly, map_mul, map_intCast]
  simp only [h_coeff]
  exact mul_mem (intCast_mem _ m) (heckeEigenvalues_mem_heckeAlgebra w hw (card n - i))

open Selmer.Patching Patching Selmer.Patching.BaseLevel in
variable (N) in
/-- Two systems are congruent if the characteristic polynomials of their representations `N` agree
modulo the maximal ideal at every element of the Galois group. -/
def _root_.Selmer.Patching.BaseLevel.IsCongruent (x x' : Isotypic V κ) : Prop :=
  ∀ (g : Gal(Ω/E)) (i : ℕ), ‖(N x g).1.charpoly.coeff i - (N x' g).1.charpoly.coeff i‖ < 1

open Selmer.Patching Patching Selmer.Patching.BaseLevel in
open scoped Classical in
/-- The function taking value one exactly on the systems congruent to the reference system. -/
noncomputable def _root_.Selmer.Patching.BaseLevel.congruenceIndicator (π : Isotypic V κ) (x : D.Eigensystem L) : PadicAlgCl p :=
  if IsCongruent N x π then 1 else 0

open Finset in
omit [PadicIso p] in
/-- A function in `A` that vanishes off `U` and has norm at least one on `U` gives the
indicator of `U` in the same algebra. -/
lemma indicator_mem_subalgebra_of_norm_ge_one {I : Type*} [Finite I]
    (A : Subalgebra EllAdicIntegers (I → PadicAlgCl p)) (U : Set I) (s : A)
    (h_zero : ∀ x ∉ U, s.val x = 0) (h_norm : ∀ x ∈ U, 1 ≤ ‖s.val x‖) :
    Set.indicator U (fun _ ↦ (1 : PadicAlgCl p)) ∈ A := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let inv (y : U) : EllAdicIntegers :=
    ⟨(s.val y.val)⁻¹, (norm_inv _).trans_le (inv_le_one_of_one_le₀ (h_norm y.val y.property))⟩
  let a : A := 1 - ∏ y : U, (1 - inv y • s)
  let evalAt (x : I) : A →ₐ[EllAdicIntegers] PadicAlgCl p := (Pi.evalAlgHom _ _ x).comp A.val
  have evalAt_apply (x : I) (z : A) : evalAt x z = z.val x := rfl
  have inv_value (y : U) : algebraMap EllAdicIntegers (PadicAlgCl p) (inv y) = (s.val y.val)⁻¹ := rfl
  have a_apply (x : I) : a.val x = 1 - ∏ y : U, (1 - (s.val y.val)⁻¹ * s.val x) := by
    calc a.val x = evalAt x a := rfl
      _ = _ := by
        simp only [a, map_sub, map_one, map_prod, map_smul]
        simp only [evalAt_apply, Algebra.smul_def, inv_value]
  suffices h : Set.indicator U (fun _ ↦ (1 : PadicAlgCl p)) = a.val by
    rw [h]
    exact a.property
  funext x
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx, a_apply, prod_eq_zero (mem_univ (⟨x, hx⟩ : U))
      (by simp [norm_pos_iff.1 (one_pos.trans_le (h_norm x hx))]), sub_zero]
  · simp [Set.indicator_of_notMem hx, a_apply, h_zero x hx]

open Selmer.Patching Patching Selmer.Patching.BaseLevel in
open Finset in
omit [DecidableEq J] [Fintype J] in
/-- The function taking value `1` on systems congruent to `π` and `0` elsewhere lies in the
integral Hecke algebra. -/
lemma _root_.Selmer.Patching.BaseLevel.congruenceIndicator_spec [Finite J] (hN : IsGalRepTwist N a)
    (h_int : ∀ (x : D.Eigensystem L) (g : Gal(Ω/E)) (i : ℕ), ‖(N x g).val.charpoly.coeff i‖ ≤ 1)
    (π : Isotypic V κ) :
    congruenceIndicator (N := N) π ∈ D.heckeAlgebra L := by
  -- For each `x'` not congruent to `π` choose a coefficient with incongruent values at `x'` and
  -- `π`, and subtract it from its value at `x'`. The product `sepProd` of these differences
  -- vanishes at all `x'` and has norm at least `1` at each congruent `x`.
  have separate (x' : {x : D.Eigensystem L // ¬IsCongruent N x.1 π}) : ∃ u : D.heckeAlgebra L,
      u.1 x'.1 = 0 ∧ ∀ x : D.Eigensystem L, IsCongruent N x.1 π → 1 ≤ ‖u.1 x‖ := by
    obtain ⟨g, i, h_far⟩ : ∃ (g : Gal(Ω/E)) (i : ℕ),
        1 ≤ ‖(N x'.1.1 g).1.charpoly.coeff i - (N π g).1.charpoly.coeff i‖ := by
      simpa [IsCongruent] using x'.2
    let b : EllAdicIntegers := ⟨(N x'.1.1 g).1.charpoly.coeff i, h_int x'.1 g i⟩
    let val : D.heckeAlgebra L :=
      ⟨fun x ↦ (N x.1 g).1.charpoly.coeff i, charpoly_coeff_mem_heckeAlgebra hN g i⟩
    have h_apart (x : D.Eigensystem L) (hx : IsCongruent N x.1 π) :
        1 ≤ ‖(N x'.1.1 g).1.charpoly.coeff i - (N x.1 g).1.charpoly.coeff i‖ := by
      by_contra! h_near
      refine h_far.not_gt ?_
      rw [← sub_add_sub_cancel _ ((N x.1 g).1.charpoly.coeff i)]
      exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt h_near (hx g i))
    exact ⟨algebraMap EllAdicIntegers (D.heckeAlgebra L) b - val, sub_self _, h_apart⟩
  choose u u_zero u_unit using separate
  let sepProd : D.heckeAlgebra L := ∏ x', u x'
  have h_zero (x : D.Eigensystem L) (hx : ¬IsCongruent N x.1 π) : sepProd.1 x = 0 := by
    simpa [sepProd] using prod_eq_zero (mem_univ ⟨x, hx⟩) (u_zero _)
  have h_unit (x : D.Eigensystem L) (hx : IsCongruent N x.1 π) : 1 ≤ ‖sepProd.1 x‖ := by
    simpa [sepProd] using one_le_prod₀ fun x' _ ↦ u_unit x' x hx
  let U : Set (D.Eigensystem L) := {x | IsCongruent N x.1 π}
  have h_indicator : congruenceIndicator (N := N) π = U.indicator (fun _ ↦ 1) := by
    funext x
    by_cases hx : IsCongruent N x.1 π <;> simp [congruenceIndicator, U, hx]
  rw [h_indicator]
  exact indicator_mem_subalgebra_of_norm_ge_one (D.heckeAlgebra L) U sepProd h_zero h_unit

open Selmer.Patching Patching Selmer.Patching.BaseLevel in
/-- The trace `tr[P(h) g]`, the function `x ↦ tr (P(N x h) N x g)` on systems of level `L`, as a
member of the Hecke algebra. Here `N x` is the twist of `x.galRep` by the character `a`. -/
noncomputable def _root_.Selmer.Patching.BaseLevel.traceElement (hN : IsGalRepTwist N a) (P : EllAdicIntegers[X]) (h g : Gal(Ω/E)) :
    D.heckeAlgebra L :=
  ⟨fun x : D.Eigensystem L ↦ (aeval (N x.1 h).1 P * (N x.1 g).1).trace, by
    -- The trace is, up to sign, a coefficient of the characteristic polynomial.
    have trace_mem (g : Gal(Ω/E)) : (fun x : D.Eigensystem L ↦ (N x.1 g).1.trace) ∈
        D.heckeAlgebra L := by
      simpa [neg_def, ← Matrix.trace_eq_neg_charpoly_coeff] using
        neg_mem (charpoly_coeff_mem_heckeAlgebra hN g (card n - 1))
    -- Expand `P` in monomials: a linear combination of the traces at `h ^ k * g`.
    simpa [aeval_eq_sum_range, Finset.sum_mul, Finset.sum_fn] using
      sum_mem fun k _ ↦ (heckeAlgebra L).smul_mem (trace_mem (h ^ k * g)) (P.coeff k)⟩

open Selmer.Patching Patching Selmer.Patching.BaseLevel in
omit [DecidableEq J] in
/-- The trace at the eigensystem `x` is the trace of `P(N x h) N x g`. -/
lemma _root_.Selmer.Patching.BaseLevel.traceElement_apply (hN : IsGalRepTwist N a) (P : EllAdicIntegers[X])
    (h g : Gal(Ω/E)) (x : D.Eigensystem L) :
    (traceElement hN P h g).val x = (aeval (N x.1 h).1 P * (N x.1 g).1).trace := rfl

open Selmer.Patching Patching Selmer.Patching.BaseLevel in
/-- The map `P ↦ tr[P(h) g]` is linear over the coefficient ring. -/
noncomputable def _root_.Selmer.Patching.BaseLevel.traceElementLinear (hN : IsGalRepTwist N a) (h g : Gal(Ω/E)) :
    EllAdicIntegers[X] →ₗ[EllAdicIntegers] D.heckeAlgebra L where
  toFun P := traceElement hN P h g
  map_add' P Q := by
    ext x
    simp [traceElement_apply, add_mul]
  map_smul' a P := by
    ext x
    simp [traceElement_apply]

open Selmer.Patching Patching Selmer.Patching.BaseLevel in
/-- The trace `tr[(γ - 1) g P(φ)]` for the tame generator `γ` and the Frobenius element `φ` at
`Q.place j`, as a member of the Hecke algebra.
Formerly `tameTrace`, since the trace detects the difference under the action of the tame
generator while retaining the polynomial in Frobenius. -/
noncomputable def _root_.Selmer.Patching.BaseLevel.traceDiffAtTameGenerator (hN : IsGalRepTwist N a) (j : J) (P : EllAdicIntegers[X])
    (g : Gal(Ω/E)) : D.heckeAlgebra Q.place :=
  traceElement hN P (Q.frobData j).frob ((Q.frobData j).isPlaceOver.tameGenerator * g) -
    traceElement hN P (Q.frobData j).frob g

open Selmer.Patching Patching Selmer.Patching.BaseLevel in
omit [DecidableEq J] in
/-- `traceDiffAtTameGenerator Q hN j 1 g` equals `traceElement hN (X - 1) γ g`: both are the trace `tr[(γ - 1) g]`
as a member of the Hecke algebra, where `γ` is the tame generator at `Q.place j`. -/
lemma _root_.Selmer.Patching.BaseLevel.traceDiffAtTameGenerator_one (hN : IsGalRepTwist N a) (j : J) (g : Gal(Ω/E)) :
    traceDiffAtTameGenerator (D := D) Q hN j 1 g =
      traceElement hN (X - 1) (Q.frobData j).isPlaceOver.tameGenerator g := by
  ext
  simp [traceDiffAtTameGenerator, traceElement_apply, sub_mul]

open Selmer.Patching Patching Selmer.Patching.BaseLevel in
/-- The ideal `𝔞` of `𝕋[α]` generated by the `p ^ ν tr[g]` and the traces `tr[r j g]` of the tied
relations `r j = γ j - 1 - α j P j (φ j)`, where `𝕋` is the Hecke algebra, `P j = (X - 1) H j` and
`α j` are polynomial variables. Reading only the coefficients of the square-free monomials
`α_S = ∏_{j ∈ S} α j` has the effect of `α j ^ 2 = 0`. -/
noncomputable def _root_.Selmer.Patching.BaseLevel.tiedIdeal (hN : IsGalRepTwist N a) (H : J → EllAdicIntegers[X]) :
    Ideal (MvPolynomial J (D.heckeAlgebra Q.place)) :=
  Ideal.span {z : MvPolynomial J (D.heckeAlgebra Q.place) |
    ∃ g : Gal(Ω/E), z = p ^ ν • .C (traceElement hN 1 1 g) ∨
    ∃ j : J, z = .C (traceElement hN (X - 1) (Q.frobData j).isPlaceOver.tameGenerator g) -
      .X j * .C (traceElement hN ((X - 1) * H j) (Q.frobData j).frob g)}

end Traces

end BaseData

end
end Patching
end GoodTwists
