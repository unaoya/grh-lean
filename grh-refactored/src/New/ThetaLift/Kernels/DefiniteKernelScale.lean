module

public import AutomorphicTheory.ThetaLift.Chains.VacuumDatumCombinations
public import AutomorphicTheory.ThetaFunction.Bridge.Scale
public import AutomorphicTheory.ThetaFunction.Galois.JetConjugationData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs

/-! # The normalization of definite theta kernels -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries
  MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

namespace New.Rows
end New.Rows

@[expose] public section

noncomputable section

namespace New.Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows UnitaryGroups.Rows Weil.Rows

open Matrix MvPolynomial Real Fintype Finset Space Parameters RingHom NeZero
open NumberField (InfinitePlace)

variable {E L N : Type} [Field E] [CMType E] [WeilData E] [Fintype L] [DecidableEq L] [Fintype N]
  [DecidableEq N]

omit [WeilData E] in
/-- If the finite adelic points `g`, `g'` have integral invertible components at all primes above
`p`, so does their block sum `diag(g, g')`. -/
lemma blockSumOne_mem_integralAbove {p : ℕ} {g : Gf E L} {g' : Gf E N}
    (hg : g ∈ integralAbove L p) (hg' : g' ∈ integralAbove N p) :
    U.blockSumOne (g, g') ∈ integralAbove (L ⊕ N) p := by
  rw [mem_localLevel] at hg hg' ⊢
  simpa [mem_intGL, Gf.atPlace, U.sum, ← map_inv, and_and_and_comm] using
    fun w hw ↦ And.intro (hg w hw) (hg' w hw)

omit [WeilData E] in
/-- The embedding of rational points into finite adelic points commutes with block sums. -/
lemma stdEmbFin_blockSumOne (γ : U (stdSpace E L).J) (γ' : U (stdSpace E N).J) :
    stdEmbFin (U.blockSumOne (γ, γ')) = U.blockSumOne (stdEmbFin γ, stdEmbFin γ') := by
  refine Subtype.ext ((stdSpace_embFin _).trans ?_)
  ext (i | i) (j | j) <;> simp [U.sum]

omit [WeilData E] in
/-- Let `γ`, `γ'` be rational unitary points, embedded in the finite adelic groups by `stdEmbFin`,
and let `g`, `g'` be finite adelic points. If `γ g` and `γ' g'` have integral invertible components
at all primes above `p`, so does the product of the block sums `diag(γ, γ')` and `diag(g, g')`. -/
lemma blockSumOne_mul_mem_integralAbove {p : ℕ} {γ : U (stdSpace E L).J} {γ' : U (stdSpace E N).J}
    {g : Gf E L} {g' : Gf E N} (hg : stdEmbFin γ * g ∈ integralAbove L p)
    (hg' : stdEmbFin γ' * g' ∈ integralAbove N p) :
    stdEmbFin (U.blockSumOne (γ, γ')) * U.blockSumOne (g, g') ∈ integralAbove (L ⊕ N) p := by
  simpa [stdEmbFin_blockSumOne, ← map_mul] using blockSumOne_mem_integralAbove hg hg'

/-- The denominator and vacuum normalization for a kernel from coordinate type `L` to `N`
with a degree-`ell` polynomial at step `s` of the tower. The positive integer `δ` clears the
denominator of the residue datum. -/
noncomputable def modKernelScaleAt (P : Parameters) (s δ ell : ℕ) (L N : Type)
    [Fintype L] [Fintype N] : ℂ :=
  (δ : ℂ) ^ (2 * Core.numInfPlaces (P.E s) * card (N × L)) *
    P.vacuumScale s ^ card (N × L) * ((δ : ℂ) * P.d * P.jetScale s) ^ ell

variable (L N) in
omit [DecidableEq L] [DecidableEq N] in
/-- The kernel scale is nonzero when the denominator is nonzero.
The former name `modKernelScale_ne_zero` referred to the scale at the principal level. -/
lemma modKernelScaleAt_ne_zero (P : Parameters) {s δ d : ℕ} (hδ : δ ≠ 0) :
    modKernelScaleAt P s δ d L N ≠ 0 := by
  simp [modKernelScaleAt, hδ, NeZero.ne]

/-- Let `Q` be homogeneous of degree `d`. Take `s` times the datum (`vacuumDatum`) that is `Ψ` at
the places dividing `𝔪` and elsewhere the vacuum, and translate it (`pairWeil`) by the adelic points
`(1, g)`, `(1, h)` with trivial real parts and finite parts `g`, `h`. The pairing `Q(∂) F (0)`
(`jet`) of `Q` with the Taylor series `F` of its theta function at scale `t` is `s * t ^ d` times
the theta kernel `modKernelStdSpace`. -/
lemma jet_jetSeries_pairWeil_vacuumDatum {d : ℕ} {a b : AutChar E}
    {𝔪 : Modulus E} {Ψ : Matrix N L 𝔪.ResidueRing → ℂ}
    {Q : MvPolynomial (InfinitePlace E × N × L) ℂ} (hQ : Q.IsHomogeneous d) (g : Gf E L)
    (h : Gf E N) (s t : ℂ) :
    jet ℂ Q (((stdSpace E L).hom (stdSpace E N)).jetSeries t
        (pairWeil (stdSpace E L) (stdSpace E N) a b ((1, g), 1, h)
          (s • (vacuumDatum (stdSpace E L) (stdSpace E N) 𝔪 Ψ).val))) =
      s * t ^ d * modKernelStdSpace (stdSpace E L) a b 𝔪 Ψ Q (1, g) h := by
  let V : Space E (N × L) (homSigns 1 1) := (stdSpace E L).hom (stdSpace E N)
  let ω : 𝒮 V →L[ℂ] 𝒮 V := pairWeil (stdSpace E L) (stdSpace E N) a b ((1, g), 1, h)
  -- The kernel is the theta series of the translated datum integrated against `Q`, since finite
  -- points commute with `integrated`.
  have h_kernel : modKernelStdSpace (stdSpace E L) a b 𝔪 Ψ Q (1, g) h =
      V.θ (V.integrated (Fock.polyVector _ Q) (ω (vacuumDatum _ _ 𝔪 Ψ).val)) := by
    rw [← pairWeil_integrated_fin, modKernelStdSpace, modKernel, pairTheta]
    rfl
  simp [ω, V, h_kernel, jet_jetSeries_of_isHomogeneous _ hQ, mul_assoc, mul_left_comm s]

/-- A radius controlling the quadratic jet scale at degree `d`. -/
def IsKernelPolydiscRadius (P : Parameters) (s δ d : ℕ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ((δ : ℝ) * P.d) ^ 2 / P.bigOmega s * (2 * d + 2) ≤ ρ ^ 2

/-- The product of the cleared denominator, the number of residue matrices and the bounds for
the vacuum and the homogeneous jet at the given degree. -/
noncomputable def modKernelConjugateBound (L N : Type) [Fintype L] [DecidableEq L]
    [Fintype N] [DecidableEq N]
    (P : Parameters) (s δ d : ℕ) (𝔪 : Modulus (P.E s)) : ℝ :=
  (δ : ℝ) ^ (2 * Core.numInfPlaces (P.E s) * card (N × L)) *
    card (N × L → 𝔪.ResidueRing) *
    exp (P.vacuumConjugateExponent s (card (N × L)) +
      card (P.Φ s × N × L) * log (2 * d + 2))

variable (L N) in
/-- A scale for the definite theta kernel that clears denominators and gives bounds on its
complex conjugates for a polydisc controlling the quadratic jet scale. -/
structure IsModKernelScale (P : Parameters) (s δ d : ℕ) (c : ℂ) : Prop where
  /-- Let `𝔪` contain `q * δ` and let the values of `Ψ` be integral at the primes coprime
  to `q`. If `p` is such a prime and `g`, `h` and the coefficients of `Q` are integral at `p`, then
  `c` times the kernel has `p`-adic norm at most `1`. -/
  norm_le_one {a b : AutChar (P.E s)} {ea eb : InfinitePlace (P.E s) → ℤ}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ} {𝔪 : Modulus (P.E s)}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (InfinitePlace (P.E s) × N × L) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ') {q : ℕ} (hq : ↑(q * δ) ∈ 𝔪.ideal)
    (hΨ : ∀ x : Matrix N L 𝔪.ResidueRing, Ψ x ∈ Seesaw.integralAway q) (hQ : Q.IsHomogeneous d)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime q) {g : Gf (P.E s) L} {h : Gf (P.E s) N}
    (hg : g ∈ integralAbove L p) (hh : h ∈ integralAbove N p)
    (hQ_int : Q ∈ (MvPolynomial.map embValRing.subtype).range) :
    ‖ιₚ (c * modKernelStdSpace (stdSpace (P.E s) L) a b 𝔪 Ψ Q (1, g) h)‖ ≤ 1
  /-- A bound for the conjugate kernel with the denominator, residue count and jet factors. -/
  norm_map_le_of_polydisc {a b : AutChar (P.E s)} {ea eb : InfinitePlace (P.E s) → ℤ}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ} {𝔪 : Modulus (P.E s)}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (InfinitePlace (P.E s) × N × L) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ') {A : ℕ}
    (hA : ∀ (τ : ℂ ≃+* ℂ) (x : Matrix N L 𝔪.ResidueRing), ‖τ (Ψ x)‖ ≤ A) (hQ : Q.IsHomogeneous d)
    (σ : ℂ ≃+* ℂ) {ρ B : ℝ} (hρ : IsKernelPolydiscRadius P s δ d ρ)
    (hB : ∀ z : InfinitePlace (P.E s) × N × L → ℂ,
      (∀ i, ‖σ (z i)‖ ≤ ρ) → ‖σ (Q.eval z)‖ ≤ B)
    (g : Gf (P.E s) L) (h : Gf (P.E s) N) :
    ‖σ (c * modKernelStdSpace (stdSpace (P.E s) L) a b 𝔪 Ψ Q (1, g) h)‖ ≤
      modKernelConjugateBound L N P s δ d 𝔪 * A * B


end New.Rows

end
