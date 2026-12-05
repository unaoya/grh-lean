module

public import New.LowerBound.CarrierForms.DeterminantKernelEquivariance
public import New.NumberTheory.Twists.TrivialTwist
public import New.AutomorphicForm.Levels.FirstFactorModulus
public import New.ThetaLift.Kernels.DefiniteKernelSize
public import New.AutomorphicForm.FormSpaces.ClassNumberBounds

/-!
# Integrality and size bounds for the first-factor theta kernels

A rational translate tests `p`-integrality of a Weyl vector in integral coordinates. The
archimedean estimates use the squared Weyl norm, duality, and the class numbers of the groups
over which the kernels are summed.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open _root_.Exchange (CarrierIndex FlatIndex FirstFactorIndex AddedIndex)

open _root_.Exchange (firstFactorChar)

noncomputable section

namespace New.Rows

open NumberField (InfinitePlace)
open Matrix MvPolynomial ThetaLift.Rows

/-- A normalized constant kernel is integral when its source point is integral
and its source character has weight zero. Translate the target by a rational
point before applying the estimate for integral points. -/
lemma IsModKernelScale.norm_le_one_constant_of_integral_source
    {L N : Type} [Fintype L] [DecidableEq L] [Fintype N] [DecidableEq N]
    {P : Parameters} {s δ : ℕ} {c : ℂ} (hc : IsModKernelScale L N P s δ 0 c)
    {a b : AutChar (P.E s)} {eb : InfinitePlace (P.E s) → ℤ}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    (ha : a.HasWeight 0 ψ) (hb : b.HasWeight eb ψ') {q : ℕ}
    {𝔪 : Modulus (P.E s)} (h_modulus : ↑(q * δ) ∈ 𝔪.ideal)
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ}
    (h_datum : ∀ x, Ψ x ∈ Seesaw.integralAway q)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime q)
    {g : Gf (P.E s) L} (h_integral : g ∈ integralAbove L p) (h : Gf (P.E s) N) :
    ‖ιₚ (c * modKernelStdSpace (stdSpace (P.E s) L) a b 𝔪 Ψ 1 (1, g) h)‖ ≤ 1 := by
  obtain ⟨γ, hγ, -⟩ := exists_mul_mem_integralAbove p h 1 (stdSpace (P.E s) N)
  have h_inv : modKernelStdSpace (stdSpace (P.E s) L) a b 𝔪 Ψ 1 (1, g)
      ((stdSpace (P.E s) N).embFin γ * h) =
      modKernelStdSpace (stdSpace (P.E s) L) a b 𝔪 Ψ 1 (1, g) h := by
    simpa using modKernelStdSpace_embFin_mul ha hb 𝔪 Ψ 1 1 γ g h
  rw [← h_inv]
  exact hc.norm_le_one ha hb h_modulus h_datum (isHomogeneous_one _ _) hp
    h_integral hγ (one_mem _)

/-- When both characters have weight zero, the source may also be translated
to an integral point. This gives the bound for the twisted weight-zero
character formerly stated as `New.Data.norm_mul_modKernelStdSpace_twistedChiMPow_le_one`. -/
lemma IsModKernelScale.norm_le_one_constant_of_weight_zero
    {L N : Type} [Fintype L] [DecidableEq L] [Fintype N] [DecidableEq N]
    {P : Parameters} {s δ : ℕ} {c : ℂ} (hc : IsModKernelScale L N P s δ 0 c)
    {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    (ha : a.HasWeight 0 ψ) (hb : b.HasWeight 0 ψ') {q : ℕ}
    {𝔪 : Modulus (P.E s)} (h_modulus : ↑(q * δ) ∈ 𝔪.ideal)
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ}
    (h_datum : ∀ x, Ψ x ∈ Seesaw.integralAway q)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime q)
    (g : Gf (P.E s) L) (h : Gf (P.E s) N) :
    ‖ιₚ (c * modKernelStdSpace (stdSpace (P.E s) L) a b 𝔪 Ψ 1 (1, g) h)‖ ≤ 1 := by
  obtain ⟨γ, hγ, -⟩ := exists_mul_mem_integralAbove p g 1 (stdSpace (P.E s) L)
  have h_inv : modKernelStdSpace (stdSpace (P.E s) L) a b 𝔪 Ψ 1
      (1, (stdSpace (P.E s) L).embFin γ * g) h =
      modKernelStdSpace (stdSpace (P.E s) L) a b 𝔪 Ψ 1 (1, g) h := by
    simpa using modKernelStdSpace_embFin_mul ha hb 𝔪 Ψ 1 γ 1 g h
  rw [← h_inv]
  exact hc.norm_le_one_constant_of_integral_source ha hb h_modulus h_datum hp hγ h

/-- Transpose a basis matrix in an adelic lattice and multiply by a rational
point whose translate lies in the integral level. The entries remain integral
at the given place. -/
lemma norm_mul_transpose_le_one_of_isIntMatrix
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (Y : Matrix n n E) (g : Gf E n)
    (h_basis : IsIntMatrix (Ô E) (((g⁻¹ : Gf E n) : Matrix n n (𝔸f E)) *
      Yᵀ.map (algebraMap E (𝔸f E)))) {p : ℕ} [Fact p.Prime]
    (σ : E →+* ℂ_[p]) {γ : U (stdSpace E n).J}
    (h_integral : (stdSpace E n).embFin γ * g ∈ integralAbove n p) (i k : n) :
    ‖σ ((Y * (γ : Matrix n n E)ᵀ) i k)‖ ≤ 1 := by
  -- The matrix γ Yᵀ = (γ g)(g⁻¹ Yᵀ) becomes a product of integral matrices.
  let Z : Matrix n n (𝔸f E) :=
    ((g⁻¹ : Gf E n) : Matrix n n (𝔸f E)) *
      Yᵀ.map (algebraMap E (𝔸f E))
  have hZ_map : IsIntMatrix NormedField.valuation.integer (Z.map (adeleExtension σ)) :=
    fun a b ↦ norm_adeleExtension_le_one σ (h_basis a b)
  have h_prod : IsIntMatrix NormedField.valuation.integer
      (((γ : Matrix n n E) * Yᵀ).map σ) := by
    simpa [Z, ← Matrix.map_mul, mul_assoc, Function.comp_def] using
      (adeleExtension_mem_intGL σ h_integral).isIntMatrix.mul hZ_map
  have h_entry :
      ‖σ (((γ : Matrix n n E) * Yᵀ) k i)‖ ≤ 1 := h_prod k i
  simpa [Matrix.mul_apply, mul_comm] using h_entry

end New.Rows

namespace ThetaLift.Rows

open NumberField (InfinitePlace)
open Matrix MvPolynomial AutomorphicForm.Rows ComplexConjugate

/-- Move the two blocks and the target to integral adelic points using rational
translations. The change of the basis rows and the Weyl action transfer the
integral coordinate bound back to the original gauge. -/
lemma weylGauge_modKernelBilin_stackedDetProdCoords_le_one_of_integral_basis
    {E N : Type} [Field E] [CMType E] [WeilData E] [Fintype N] [DecidableEq N]
    {m j r extra : ℕ} {κ : InfinitePlace E → ℕ → ℕ}
    (e : Fin (2 * m) ⊕ N ≃ Fin r ⊕ Exchange.AddedIndex m j)
    (rows : InfinitePlace E → Fin extra → Fin (2 * m) → Exchange.FlatIndex m)
    (Y : Matrix (Exchange.FlatIndex m) (Exchange.FlatIndex m) E)
    (x : Gf E (Exchange.FlatIndex m)) (w : Gf E (Exchange.CarrierIndex m))
    (h_basis : IsIntMatrix (Ô E)
      (((x⁻¹ : Gf E (Exchange.FlatIndex m)) :
        Matrix (Exchange.FlatIndex m) (Exchange.FlatIndex m) (𝔸f E)) *
        Yᵀ.map (algebraMap E (𝔸f E))))
    {χ : AutChar E} {ψ : (v : FinPlace E) → MulChar (ResField v) ℂ}
    (h_char : χ.HasWeight
      (fun τ ↦ -(Fintype.card (Exchange.DetIndex (fun i : Fin r ↦ κ τ i) extra) : ℤ)) ψ)
    {𝔪 : Modulus E} (Ψ : Matrix N (Exchange.AddedIndex m j) 𝔪.ResidueRing → ℂ)
    (c : ℂ) (H : ℤ) {p : ℕ} [Fact p.Prime] [PadicPlace p] :
    let ζ Y₀ := Exchange.stackedDetProdCoords κ e (Exchange.constantRows m j r κ rows Y₀)
    let vector Y₀ (g : Gf E (Exchange.AddedIndex m j)) (h : Gf E N) :=
      star (c • modKernelBilin (stdSpace E (Exchange.AddedIndex m j)) (stdSpace E N)
        χ χ 𝔪 (1, g) (1, h) Ψ ∘ (H • ζ Y₀))
    (∀ g' ∈ integralAbove (Exchange.AddedIndex m j) p, ∀ h' ∈ integralAbove N p,
      ∀ Y₀ : Matrix (Exchange.FlatIndex m) (Exchange.FlatIndex m) E,
        (∀ τ i k, ‖ιₚ (conj (Φ τ (Y₀ i k)))‖ ≤ 1) →
        ∀ l, ‖ιₚ (vector Y₀ g' h' l)‖ ≤ 1) →
    ∀ h, weylGauge κ 0 h (vector Y (U.blockSumOne (1, U.blockSumOne (x, w))) h) ≤ 1 := by
  let g : Gf E (AddedIndex m j) := U.blockSumOne (1, U.blockSumOne (x, w))
  refine fun h_int h ↦ ?_
  obtain ⟨γ₁, hγ₁, -⟩ := exists_mul_mem_integralAbove p x 1 (stdSpace E (FlatIndex m))
  obtain ⟨γ₂, hγ₂, -⟩ := exists_mul_mem_integralAbove p w 1 (stdSpace E (CarrierIndex m))
  obtain ⟨γ, hγ, -⟩ := exists_mul_mem_integralAbove p h 1 (stdSpace E N)
  let Γ : U (stdSpace E (AddedIndex m j)).J := U.blockSumOne (1, U.blockSumOne (γ₁, γ₂))
  let Y' : Matrix (FlatIndex m) (FlatIndex m) E := Y * (γ₁ : Matrix (FlatIndex m) (FlatIndex m) E)ᵀ
  have hΓ : (stdSpace E (AddedIndex m j)).embFin Γ * g ∈ integralAbove (AddedIndex m j) p :=
    New.Rows.blockSumOne_mul_mem_integralAbove (γ := 1) (by simp)
      (New.Rows.blockSumOne_mul_mem_integralAbove hγ₁ hγ₂)
  have h_rows := Exchange.constantRows_mul_transpose_eq_mul_fromBlocks_at (j := j) (r := r)
    κ rows Y (γ₁ : Matrix (FlatIndex m) (FlatIndex m) E) (γ₂ : Matrix (CarrierIndex m) (CarrierIndex m) E)
  have hY' (τ : InfinitePlace E) (i k : FlatIndex m) : ‖ιₚ (conj (Φ τ (Y' i k)))‖ ≤ 1 :=
    New.Rows.norm_mul_transpose_le_one_of_isIntMatrix Y x h_basis ((ιₚ.comp conj).comp (Φ τ))
      hγ₁ i k
  have h_equiv := modKernelBilin_stackedDetProdCoords_change_basis κ e
    (Exchange.constantRows m j r κ rows Y) (Exchange.constantRows m j r κ rows Y')
    h_char Ψ Γ γ g h c H h_rows
  dsimp only [g] at h_equiv
  dsimp only at h_int ⊢
  rw [← h_equiv, ← weylGauge_embFin, Representation.self_inv_apply, weylGauge_le_one_iff _ hγ]
  exact h_int _ hΓ _ hγ Y' hY'

end ThetaLift.Rows

open Matrix Finset ThetaLift.Rows in
/-- Each summand of the added datum is a value of a finite additive character,
so the datum is integral at the allowed primes. -/
lemma Exchange.addedDatum_mem_integralAway
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (m j : ℕ) (modulus chosen : Modulus E)
    (reduce : modulus.ResidueRing →+* chosen.ResidueRing)
    (u : Matrix (CarrierIndex m) (FirstFactorIndex n m j) chosen.ResidueRing)
    (x : Matrix (FirstFactorIndex n m j) (AddedIndex m j) modulus.ResidueRing) (d : ℕ) :
    Exchange.addedDatum m j modulus chosen reduce u x ∈ Seesaw.integralAway d := by
  have h_char (y : Matrix (FirstFactorIndex n m j) (CarrierIndex m) chosen.ResidueRing) :
      traceChar u y ∈ Seesaw.integralAway d := fun _ _ _ ι ↦
    ((ι.compAddChar _).norm_apply _).le
  unfold Exchange.addedDatum
  split
  · exact sum_mem fun g _ ↦ h_char _
  · exact zero_mem _

open Matrix Finset Fintype ThetaLift.Rows in
/-- Each conjugate of the added datum is bounded by the number of terms in its
sum of values of a finite additive character. -/
lemma Exchange.norm_map_addedDatum_le
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (m j : ℕ) (modulus chosen : Modulus E)
    (reduce : modulus.ResidueRing →+* chosen.ResidueRing)
    (u : Matrix (CarrierIndex m) (FirstFactorIndex n m j) chosen.ResidueRing)
    (σ : ℂ ≃+* ℂ) (x : Matrix (FirstFactorIndex n m j) (AddedIndex m j) modulus.ResidueRing) :
    ‖σ (Exchange.addedDatum m j modulus chosen reduce u x)‖ ≤
      card (GL (CarrierIndex m) chosen.ResidueRing) := by
  unfold Exchange.addedDatum
  split
  · simpa using! norm_sum_le_of_le univ fun _ _ ↦ ((σ.toRingHom.compAddChar _).norm_apply _).le
  · simp

open Real Fintype NeZero in
/-- Bound the squared first-factor size by adding the logarithmic bounds for the
class numbers, the kernel factors, the residue general linear group and the denominator. -/
lemma Exchange.firstFactorSize_sq_le_exp_of_logBound
    {E : Type} [Field E] [CMType E]
    (𝔪 : Modulus E) (φ : ℂ ≃+* ℂ) {m g M n e d : ℕ} {H : ℤ} {a b L : ℝ}
    (hg : 0 < g) (hM : 0 < M) (hH : 0 < H)
    (h_denominator : H ≤ ((M : ℤ) ^ n) ^ 3)
    (h_carrier : Nat.card (StdClasses (stdLevel E (CarrierIndex m))) ≤ exp a)
    (h_source : Nat.card (StdClasses (stdLevel E (Fin m))) ≤ exp a)
    (h_residue : Nat.card 𝔪.ResidueRing ≤ (M ^ 2) ^ e)
    (h_log : 4 * log g + 2 * (a + (a + (b + b +
      (b + 2 * (e * (2 * m + m) ^ 2) * log M +
        (n * 3 * 2 * log M / 2 + 9 * d * log M / 2))))) ≤ L) :
    ‖φ (g ^ 2)‖ ^ 2 *
        (Nat.card (StdClasses (stdLevel E (CarrierIndex m))) *
          (Nat.card (StdClasses (stdLevel E (Fin m))) *
            (exp b * exp b *
              (exp b * Fintype.card (GL (CarrierIndex m) 𝔪.ResidueRing) *
                √((H : ℝ) ^ 2 * (M ^ 9) ^ d))))) ^ 2 ≤ exp L := by
  have : NeZero g := ⟨hg.ne'⟩
  have : NeZero M := ⟨hM.ne'⟩
  have h_group : card (GL (CarrierIndex m) 𝔪.ResidueRing) ≤
      ((M ^ 2) ^ e) ^ Fintype.card (CarrierIndex m) ^ 2 := by
    rw [card_eq_nat_card]
    exact (card_GL_le _).trans (Nat.pow_le_pow_left h_residue _)
  grw [h_carrier, h_source, h_denominator, h_group, ← le_exp_of_log_le]
  all_goals simp [log_mul, ne, log_sqrt, pos, sqrt_eq_zero', ← pow_mul]
  simpa only [mul_assoc] using h_log

/-- Bound the ranks of the source, carrier, and two padded spaces for the three kernels. -/
lemma Exchange.carrierKernelRanks_le_of_bounds {R : Type} [Fintype R]
    {m j gap : ℕ} (hj : j ≤ m)
    (h_first : Fintype.card R + 9 * m + 1 ≤ gap) (h_added : 12 * m + 1 ≤ gap) :
    Fintype.card (Fin m) ≤ gap ∧ Fintype.card (CarrierIndex m) ≤ gap ∧
      Fintype.card (Fin j) ≤ gap ∧ Fintype.card (FirstFactorIndex R m j) ≤ gap ∧
      Fintype.card (AddedIndex m j) ≤ gap := by
  have h_main : Fintype.card (FirstFactorIndex R m j) ≤ gap :=
    (Exchange.card_firstFactorIndex (R := R) hj).trans_le h_first
  refine ⟨?_, ?_, ?_, h_main, ?_⟩ <;>
    simp only [AddedIndex, CarrierIndex, FlatIndex, Fintype.card_fin, Fintype.card_sum] <;> omega

namespace New.Data

open Real Matrix Finset Rows MvPolynomial Ideal ComplexConjugate Sum Fintype NeZero RingHom

variable {P : Parameters} {D : Data P} {ϑ : (ClassField.TameChar D.E (D.M * D.N))}

/-- Let `q` be the bound on the number of determinants, `n ≤ (10 m + 1) q` a degree with `n ≤ D.M`
and `0 < H ≤ (n ^ n) ^ 3` a denominator. Then the constant `chosenGroupOrder ^ 2`, the two class
numbers, three kernel bounds `exp x₁`, the order of GL_{3m} over the residue ring and the bound on
`H` times the coordinates give at most exp(f m b log² b) after squaring. Here f = `D.f` is the
number of infinite places, b = `D.b` and `D.natB` the weight at the b-places, log b = `D.logB`,
`D.offWeight` the weight at the other places, `D.gap` = 2 r⁸ the gap, x₁ = `D.x₁` the second cut-off
and `D.chosenGroupOrder` a common multiple of the orders of the stabilisers. -/
lemma firstFactorSize_sq_le_exp {q n : ℕ} {H : ℤ}
    (hq : q = Fintype.card D.Φ * (D.natB + D.offWeight + D.gap + D.m * D.gap))
    (hn : n ≤ (10 * D.m + 1) * q) (hn_le_M : n ≤ D.M) (H_pos : 0 < H)
    (H_le : H ≤ (n ^ n) ^ 3) (φ : ℂ ≃+* ℂ) :
    ‖φ (D.chosenGroupOrder ^ 2)‖ ^ 2 *
        (Nat.card (StdClasses (stdLevel D.E (CarrierIndex D.m))) *
          (Nat.card (StdClasses (stdLevel D.E (Fin D.m))) *
            (rexp D.x₁ * rexp D.x₁ *
              (rexp D.x₁ * Fintype.card (GL (CarrierIndex D.m) (D.untwistedModulus 2).ResidueRing) *
                √((H : ℝ) ^ 2 * (D.M ^ 9) ^ ((12 * D.m + 1) * q)))))) ^ 2 ≤
      rexp (D.f * D.m * D.b * D.logB ^ 2) := by
  -- The scales bound the logarithm of the product after the class-number, residue-ring,
  -- and denominator estimates are applied.
  have h_scale :
      4 * log D.chosenGroupOrder +
        2 * (D.x ^ 29 + (D.x ^ 29 + (D.x₁ + D.x₁ +
          (D.x₁ + 2 * (2 * Core.numInfPlaces D.E * (2 * D.m + D.m) ^ 2) * log D.M +
            (n * 3 * 2 * log D.M / 2 + 9 * ((12 * D.m + 1) * q) * log D.M / 2))))) ≤
      D.f * D.m * D.b * D.logB ^ 2 := by
    grw [hn, hq]
    exact D.le_of_hasLogBound
  have h_carrier : card (CarrierIndex D.m) ≤ D.n D.m := by simpa using D.nat_le_of_hasLogBound
  have h_fin : card (Fin D.m) ≤ D.n D.m := by simpa using D.nat_le_of_hasLogBound
  have h_classes {l : Type} [Fintype l] [DecidableEq l] (hl : Fintype.card l ≤ D.n D.m) :
      Nat.card (StdClasses (stdLevel D.E l)) ≤ exp (D.x ^ 29) := by
    simpa using D.card_stdClasses_le_exp_mul_log (K := stdLevel D.E l) 1
      (by omega) principalLevel_le_stdLevel
  have h_denominator : H ≤ ((D.M : ℤ) ^ n) ^ 3 := H_le.trans (by
    exact_mod_cast Nat.pow_le_pow_left (Nat.pow_le_pow_left hn_le_M n) 3)
  have h_residue : Nat.card (D.untwistedModulus 2).ResidueRing ≤
      (D.M ^ 2) ^ (2 * Core.numInfPlaces D.E) :=
    Modulus.card_residueRing_le (D.ideal_untwistedModulus_eq_span.ge
      (by simp [← piM_mul_star, Ideal.mem_span_singleton])) (NeZero.pos _)
  exact Exchange.firstFactorSize_sq_le_exp_of_logBound (D.untwistedModulus 2) φ
    (NeZero.pos D.chosenGroupOrder) (NeZero.pos D.M) H_pos h_denominator
    (h_classes h_carrier) (h_classes h_fin) h_residue (by simpa using h_scale)

/-- The ranks of the five spaces in the three kernels are at most the gap `Δ = D.gap`. -/
lemma card_le_gap (j : D.LiftIndex) :
    card (Fin D.m) ≤ D.gap ∧
    card (CarrierIndex D.m) ≤ D.gap ∧
    card (Fin j) ≤ D.gap ∧
    card (FirstFactorIndex D.RowIndex D.m j) ≤ D.gap ∧
    card (AddedIndex D.m j) ≤ D.gap := by
  have h_gap : 40 * D.k ≤ D.gap := mod_cast (D.le_of_hasLogBound : (40 * D.k : ℝ) ≤ D.gap)
  have h_rank := D.r_add_one
  have h_m := D.hundred_mul_m_le_k
  have hk := D.k_pos
  refine Exchange.carrierKernelRanks_le_of_bounds j.property.2 ?_ (by omega)
  rw [D.card_rowIndex]
  omega

/-- Duality for a vector `v` of homogeneous polynomials of degree `n`. Its coordinates are indexed
by the basis `WeylIndex N κ` of the Weyl module of GL_N whose diagram at each `τ : T` has `κ τ h`
columns of height `h`. The norm of a coordinate vector is the square root of `weylNormSq`, its
squared norm for the positive definite Hermitian form of the Gram matrix. Let `σ` be a ring
automorphism of ℂ. Suppose that the `σ`-conjugates of the values of `v` on a set `S` have norm at
most `B`. Suppose also that a linear form `θ` has `‖σ (θ Q)‖ ≤ C` for every homogeneous `Q` of
degree `n` with `‖σ (Q z)‖ ≤ B` on `S`. Then the `σ`-conjugate of `θ ∘ v` has norm at most `C`. -/
lemma sqrt_weylNormSq_comp_le_of_eval_le {T N ι : Type} [Fintype T] [DecidableEq T] [Fintype N]
    [DecidableEq N] {κ : T → ℕ → ℕ} (σ : ℂ ≃+* ℂ) (θ : MvPolynomial ι ℂ →ₗ[ℂ] ℂ)
    {v : WeylIndex N κ → MvPolynomial ι ℂ} {n : ℕ} {S : Set (ι → ℂ)} {B C : ℝ}
    (hv_hom : ∀ l : WeylIndex N κ, (v l).IsHomogeneous n)
    (hv_le : ∀ z ∈ S, √(weylNormSq (σ ∘ eval z ∘ v)) ≤ B)
    (hθ : ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous n → (∀ z ∈ S, ‖σ (Q.eval z)‖ ≤ B) →
      ‖σ (θ Q)‖ ≤ C) :
    √(weylNormSq (σ ∘ θ ∘ v)) ≤ C := by
  -- Test against a functional f of norm at most one, and apply `hθ` to Q = ∑ f l • v l.
  refine sqrt_weylNormSq_le_of_dual σ fun f hf ↦ ?_
  have hQ_hom : (∑ l, f l • v l).IsHomogeneous n :=
    (homogeneousSubmodule ι ℂ n).sum_mem fun l _ ↦ Submodule.smul_mem _ (f l) (hv_hom l)
  have hQ_le (z : ι → ℂ) (hz : z ∈ S) : ‖σ ((∑ l, f l • v l).eval z)‖ ≤ B := by
    simpa [dotProduct] using (hf (eval z ∘ v)).trans (hv_le z hz)
  simpa [dotProduct] using hθ _ hQ_hom hQ_le

/-- Bound the Weyl vector obtained by evaluating polynomial coordinates with a
scaled theta kernel. Test the vector against unit dual vectors and use the
kernel estimate on their homogeneous linear combinations. -/
lemma _root_.New.Rows.IsModKernelScale.sqrt_weylNormSq_comp_modKernelBilin_le
    {L N : Type} [Fintype L] [DecidableEq L] [Fintype N] [DecidableEq N]
    {P : Parameters} {s δ d : ℕ} {c : ℂ} (hc : IsModKernelScale L N P s δ d c)
    {a b : AutChar (P.E s)} {ea eb : NumberField.InfinitePlace (P.E s) → ℤ}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {𝔪 : Modulus (P.E s)} {Ψ : Matrix N L 𝔪.ResidueRing → ℂ}
    {ρ X B C : ℝ} (h_radius : IsKernelPolydiscRadius P s δ d ρ)
    (h_scale : modKernelConjugateBound L N P s δ d 𝔪 ≤ Real.exp X)
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ') {A : ℕ}
    (h_datum : ∀ (σ : ℂ ≃+* ℂ) (x : Matrix N L 𝔪.ResidueRing), ‖σ (Ψ x)‖ ≤ A)
    (σ : ℂ ≃+* ℂ) {κ : NumberField.InfinitePlace (P.E s) → ℕ → ℕ}
    (v : WeylIndex N κ → MvPolynomial (NumberField.InfinitePlace (P.E s) × N × L) ℂ)
    (h_degree : ∀ l, (v l).IsHomogeneous d)
    (h_eval : ∀ z, (∀ i, ‖σ (z i)‖ ≤ ρ) → √(weylNormSq (σ ∘ eval z ∘ v)) ≤ B)
    {u : ℂ} (h_multiplier : ‖σ u‖ ≤ C) (g : Gf (P.E s) L) (h : Gf (P.E s) N) :
    √(weylNormSq (σ ∘ (u • c • modKernelBilin (stdSpace (P.E s) L) (stdSpace (P.E s) N)
      a b 𝔪 (1, g) (1, h) Ψ) ∘ v)) ≤ C * (Real.exp X * A * B) := by
  refine sqrt_weylNormSq_comp_le_of_eval_le σ _ h_degree h_eval ?_
  intro Q hQ hQ_le
  have h_kernel :
      ‖σ (c * modKernelBilin (stdSpace (P.E s) L) (stdSpace (P.E s) N)
        a b 𝔪 (1, g) (1, h) Ψ Q)‖ ≤ Real.exp X * A * B :=
    hc.norm_map_le h_radius h_scale ha hb h_datum hQ σ hQ_le g h
  simpa [smul_eq_mul, mul_assoc] using norm_mul_le_of_le h_multiplier h_kernel

/-- Multiplying by a common multiple of the stabilizer orders for each class
sum preserves the gauge bound through a double class sum. Formerly the
class-sum step in `New.Data.weylGauge_stdClassSum_stdClassSum_le_one`. -/
lemma _root_.AutomorphicForm.Rows.weylGauge_sq_smul_stdClassSum_stdClassSum_le_one
    {E L N V : Type} [Field E] [CMType E]
    [Fintype L] [DecidableEq L] [Fintype N] [DecidableEq N]
    [Fintype V] [DecidableEq V] {κ : NumberField.InfinitePlace E → ℕ → ℕ}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (h : Gf E V) {A : ℕ}
    (h_left : ∀ w : Gf E L, Nat.card (classAut stdRatPoints (stdLevel E L) w) ∣ A)
    (h_right : ∀ v : Gf E N, Nat.card (classAut stdRatPoints (stdLevel E N) v) ∣ A)
    {f : Gf E L → Gf E N → WeylIndex V κ → ℂ}
    (hf : ∀ w v, weylGauge κ 0 h (f w v) ≤ 1) :
    weylGauge κ 0 h ((A ^ 2 : ℂ) • stdClassSum (stdLevel E L)
      fun w ↦ stdClassSum (stdLevel E N) (f w)) ≤ 1 := by
  have h_inner (w : Gf E L) :
      weylGauge κ 0 h ((A : ℂ) • stdClassSum (stdLevel E N) (f w)) ≤ 1 := by
    simpa using weylGauge_classSum_le_one h h_right (c := 1) (f := f w)
      (fun v ↦ by simpa using hf w v)
  simpa [pow_two] using weylGauge_classSum_le_one h h_left h_inner

/-- Each class sum increases the conjugate Weyl norm by at most its class
number. Apply an explicit numerical bound after squaring the estimate. -/
lemma _root_.AutomorphicForm.Rows.weylNormSq_smul_stdClassSum_stdClassSum_le
    {E L N V : Type} [Field E] [CMType E]
    [Fintype L] [DecidableEq L] [Fintype N] [DecidableEq N]
    [Fintype V] [DecidableEq V] {κ : NumberField.InfinitePlace E → ℕ → ℕ}
    (σ : ℂ ≃+* ℂ) (z : ℂ) {B C : ℝ}
    {f : Gf E L → Gf E N → WeylIndex V κ → ℂ}
    (h_size : ‖σ z‖ ^ 2 * (Nat.card (StdClasses (stdLevel E L)) *
      (Nat.card (StdClasses (stdLevel E N)) * B)) ^ 2 ≤ C)
    (hf : ∀ w v, √(weylNormSq (σ ∘ f w v)) ≤ B) :
    weylNormSq (σ ∘ (z • stdClassSum (stdLevel E L)
      fun w ↦ stdClassSum (stdLevel E N) (f w))) ≤ C := by
  have h_sum : √(weylNormSq (σ ∘ stdClassSum (stdLevel E L)
      fun w ↦ stdClassSum (stdLevel E N) (f w))) ≤ Nat.card (StdClasses (stdLevel E L)) *
        (Nat.card (StdClasses (stdLevel E N)) * B) :=
    sqrt_weylNormSq_classSum_le σ fun w ↦ sqrt_weylNormSq_classSum_le σ (hf w)
  rw [weylNormSq_comp_smul]
  exact (mul_le_mul_of_nonneg_left (sqrt_le_iff.1 h_sum).2 (sq_nonneg _)).trans h_size

/-! ## Standard data -/

end New.Data

end
