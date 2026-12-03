module

public import AutomorphicTheory.ThetaFunction.Galois.JetConjugationData

/-! # Galois conjugation on theta jets -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Real Fintype MvPowerSeries UnitaryGroups.Space Weil.stdLattice LinearMap Function Subtype NeZero
  Weil.WeilData

/-- Galois conjugates of jets. Let `V` be a hermitian space over `E P s` that is standard: its signs
`ε` at the infinite places are `+1` and its point, an adelic basis that diagonalizes the form, is
the identity matrix.

Let `σ` be an automorphism of `ℂ` over `K`. Then there are a scale `t`, a finite adele `b` and a
`σ`-semilinear map `L` with the laws of `CyclotomicTower.Parameters.IsJetConjugation`. First, `|t|² = 1/Ω` for
`Ω = P.bigOmega s = exp (γ - Re L'/L(1, χ_K)) * 2π / rd_E`, with `γ` Euler's constant, `χ_K` the
quadratic character of `K` and `rd_E` the root discriminant of `E`. Next, `L` keeps the span
`V.finitePart` of the finite translates of the vacuum; there it takes translation by `x` to
translation by `b x`, and the jets of `L f` at scale `t` are the `σ`-conjugates of those of `f` at
scale `P.jetScale s`. Finally `σ (selfDualAddChar z) = selfDualAddChar (b b̄ z)`. -/
theorem CyclotomicTower.Parameters.exists_isJetConjugation {P : Parameters} {s : ℕ} {n : Type}
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (E P s) n ε) [hV : V.IsStd]
    (σ : Gal(ℂ/K P)) :
    ∃ (t : ℂ) (b : 𝔸f (E P s)) (L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V), IsJetConjugation V σ t b L := by
  obtain rfl : ε = 1 := hV.signs_eq_one
  -- `exists_isJetConjugate_translates` gives `F`, whose translates span `V.finitePart`, an adele
  -- `B σ` and `F'` such that `ϱ x F` and `ϱ (B σ • x) F'` have conjugate jets. The map `L` sends
  -- `f ∈ V.finitePart` to the vector whose jets are the conjugates of those of `f`.
  obtain ⟨B, hB⟩ := P.exists_isJetConjugate_translates s
  obtain ⟨F, -, -, h_span, hσ⟩ := hB V
  obtain ⟨t, F', hF', ht, hJ⟩ : ∃ t : ℂ, ∃ F' ∈ V.finitePart, ‖t‖ ^ 2 = (P.bigOmega s)⁻¹ ∧
      ∀ x : n → 𝔸f (E P s), IsJetConjugate σ (placePerm s σ) (P.jetScale s) t
        (V.ϱ (finVec x) F) (V.ϱ (finVec (B σ • x)) F') := hσ σ
  let renamedJet : V.finitePart →ₗ[ℂ] MvPowerSeries (P.Φ s × n) ℂ :=
    ((rename ((placePerm s σ).symm.prodCongr (.refl n))).toLinearMap ∘ₗ V.jetSeries t).domRestrict
      V.finitePart
  let conjugateJet : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] MvPowerSeries (P.Φ s × n) ℂ :=
    { toFun f := MvPowerSeries.map σ (V.jetSeries (P.jetScale s) f)
      map_add' := by simp
      map_smul' := by simp [smul_eq_C_mul] }
  let L := renamedJet.leftInverse ∘ₛₗ conjugateJet
  -- A vector of `V.finitePart` is determined by its jets, since `t ≠ 0`.
  have ht_ne : t ≠ 0 := fun h_zero ↦ by simpa [h_zero, bigOmega_pos.ne'] using ht.symm
  have h_inj : ker renamedJet = ⊥ := by
    refine ker_eq_bot'.2 fun f hf ↦ Subtype.ext ?_
    have h_series : V.jetSeries t f = 0 := (renameEquiv ..).map_eq_zero_iff.1 hf
    exact eq_zero_of_jetSeries_eq_zero f.2 ht_ne h_series
  have hL (x : n → 𝔸f (E P s)) : L (V.ϱ (finVec x) F) = V.ϱ (finVec (B σ • x)) F' := by
    have h_jet : conjugateJet (V.ϱ (finVec x) F) =
        renamedJet ⟨_, rho_finVec_mem_finitePart (B σ • x) hF'⟩ := by
      simpa [conjugateJet, renamedJet, IsJetConjugate] using hJ x
    simpa [L, leftInverse_apply_of_inj h_inj] using
      congrArg (fun F' ↦ (renamedJet.leftInverse F').val) h_jet
  -- The law for `selfDualAddChar` comes from the generator in rank one.
  have hχ (z : 𝔸f (E P s)) : σ (selfDualAddChar _ z) = selfDualAddChar _
    (B σ * star (B σ) * z) := by
    obtain ⟨F₁, hF₁, hθ, -, hσ₁⟩ := hB (stdSpace _ Unit)
    obtain ⟨t₁, F₁', hF₁', -, hJ₁⟩ := hσ₁ σ
    have hF₁_ne : F₁ ≠ 0 := fun h_zero ↦ by simp [h_zero] at hθ
    exact map_selfDualAddChar_of_isJetConjugate hF₁ hF₁' hF₁_ne jetScale_ne_zero hJ₁ z
  -- The next two laws hold on translates of `F`, hence on their span.
  have hϱ (f : 𝒮 V) (hf : f ∈ V.finitePart) :
      ∀ x, L (V.ϱ (finVec x) f) = V.ϱ (finVec (B σ • x)) (L f) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (h_span hf)
    · rintro _ ⟨w, rfl⟩ x
      simp [hL, hχ, rho_finVec_rho_finVec, mul_left_comm stdLattice.half, mul_assoc]
    · simp
    · simp +contextual
    · simp +contextual
  have hJC (f : 𝒮 V) (hf : f ∈ V.finitePart) :
      IsJetConjugate σ (placePerm s σ) (P.jetScale s) t f (L f) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (h_span hf)
    · rintro _ ⟨w, rfl⟩
      simpa [hL] using hJ w
    · simp [IsJetConjugate]
    · simp +contextual [IsJetConjugate]
    · simp +contextual [IsJetConjugate, smul_eq_C_mul]
  have h_scale : V.ScalesTranslations σ (B σ) (V.finitePart.subtype ∘ₛₗ L) :=
    { map_selfDualAddChar := hχ, map_mem {f} _ := (L f).property, map_rho {f} hf := hϱ f hf }
  exact ⟨t, B σ, V.finitePart.subtype ∘ₛₗ L, ht, h_scale, hJC⟩

namespace ThetaFunction
end ThetaFunction
namespace CyclotomicTower.Parameters
open ThetaFunction
namespace IsJetConjugation

/-- The conjugate of a translated integral vacuum, with the rank and packing contributions in the exponent. -/
theorem norm_map_intVacuum_le_packing {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} {σ : Gal(ℂ/K P)} {t : ℂ}
    {b : 𝔸f (E P s)} {L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V}
    (hL : IsJetConjugation V σ t b L) [hV : V.IsStd]
    (x : n → 𝔸f (E P s)) (g : Gf (E P s) n) (y : n → 𝔸 (E P s)) :
    ‖L (V.ϱ (finVec x) (V.ω (1, g) (intVacuum V))) y‖ ≤
      exp ((P.vacuumBoundConst : ℝ) * P.q₁ s ^ 2 * card n + P.omegaVacuumPackingExponent s (card n)) := by
  -- `L (intVacuum V)` is `a` times a unit vacuum. So `‖a‖²` is its squared norm, which its values
  -- at finite points bound, and the values of unit vacua are bounded using the real dimension of the space.
  have hR : (∅ : Set (FinPlace (E P s))).IsConjDisjoint := disjoint_bot_left
  obtain ⟨c, -, u, h_vac, -⟩ := hL.exists_map_schrodingerOp hR
  obtain rfl : ε = 1 := hV.signs_eq_one
  let a : ℂ := σ (P.vacuumScale s ^ card n) * c
  let C : ℕ := P.vacuumBoundConst
  have h_mem : intVacuum V ∈ V.finitePart := V.finitePart.smul_mem _ V.vacElem_mem_finitePart
  have h_image : L (intVacuum V) = a • V.ω (1, scalarFin n u) V.vacElem := by
    simp [a, intVacuum, h_vac, smul_smul]
  have h_value (w : n → 𝔸f (E P s)) :
      ‖L (intVacuum V) (finVec w)‖ ≤ exp (C * P.q₁ s ^ 2) ^ card n := by
    obtain ⟨w', rfl⟩ := hL.scalesTranslations.isUnit.smul_bijective.surjective w
    simpa only [← hL.map_apply_finVec h_mem] using norm_gal_intVacuum_le σ
  have ha : ‖a‖ ≤ exp (C * P.q₁ s ^ 2) ^ card n := by
    have h_norm : ‖V.dataInner (L (intVacuum V)) (L (intVacuum V))‖ ≤
        (exp (C * P.q₁ s ^ 2) ^ card n) ^ 2 := norm_dataInner_self_le h_value
    exact (sq_le_sq₀ (norm_nonneg a) (by positivity)).1 (by simpa [h_image, sq] using h_norm)
  have h_pow : exp (C * P.q₁ s ^ 2 * card n) = exp (C * P.q₁ s ^ 2) ^ card n := by
    rw [mul_comm _ (card n : ℝ), exp_nat_mul]
  calc _ = ‖a‖ * ‖V.ω (1, g * scalarFin n u) V.vacElem (y + finVec (b • x))‖ := by
        rw [hL.scalesTranslations.map_rho (omega_mem_finitePart g h_mem),
          hL.scalesTranslations.map_omega g h_mem, h_image]
        simp [norm_multiplierRatio, rep_apply_apply, Heisenberg.norm_eq_one]
    _ ≤ exp (C * P.q₁ s ^ 2) ^ card n * exp (P.omegaVacuumPackingExponent s (card n)) := by
        grw [ha, norm_omega_vac_le_packing]
    _ = exp ((P.vacuumBoundConst : ℝ) * P.q₁ s ^ 2 * card n + P.omegaVacuumPackingExponent s (card n)) := by
        rw [exp_add, ← h_pow]

/-- Let `V` be a standard space of rank `n` (all signs `+1`, the point the identity matrix), and
let the `σ`-semilinear map `L` conjugate jets by `σ` at the scale `t`, scaling finite translations
by `b`. Then every value of `L ϱ(x) ω(g) (intVacuum V)`, for finite `x` and `g`, has norm at most
`exp (c (q₁ n + 1)²)`. Here `intVacuum V` is the integral multiple of the vacuum and `q₁ = P.q₁ s`
is the order of the root of unity that generates `E P s` over `K = ℚ(√-d)`. The real number
`c = P.constantBound` depends only on `P`: it is the sum of `P.vacuumBoundConst` (the constant in
the bound for the conjugates of the values of the integral vacuum), `2 d + 6` and a nonnegative
term. -/
theorem norm_map_intVacuum_le {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} {σ : Gal(ℂ/K P)} {t : ℂ}
    {b : 𝔸f (E P s)} {L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V}
    (hL : IsJetConjugation V σ t b L) [hV : V.IsStd]
    (x : n → 𝔸f (E P s)) (g : Gf (E P s) n) (y : n → 𝔸 (E P s)) :
    ‖L (V.ϱ (finVec x) (V.ω (1, g) (intVacuum V))) y‖ ≤
      exp (P.vacuumConjugateExponent s (card n)) := by
  let C : ℕ := P.vacuumBoundConst
  have h_rank : (card n * P.q₁ s ^ 2 : ℝ) ≤ (P.q₁ s * card n + 1) ^ 2 := by
    have h_sq : (card n : ℝ) ≤ card n ^ 2 := mod_cast Nat.le_self_pow two_ne_zero _
    calc (card n * P.q₁ s ^ 2 : ℝ) ≤ (P.q₁ s * card n) ^ 2 := by grw [mul_pow, ← h_sq, mul_comm]
      _ ≤ (P.q₁ s * card n + 1) ^ 2 := by grw [← le_add_of_nonneg_right zero_le_one]
  refine (hL.norm_map_intVacuum_le_packing x g y).trans (exp_le_exp.2 ?_)
  calc
    C * (P.q₁ s : ℝ) ^ 2 * card n + P.omegaVacuumPackingExponent s (card n)
      ≤ C * (P.q₁ s : ℝ) ^ 2 * card n + (2 * P.d + 6) * (P.q₁ s * card n + 1) ^ 2 := by
        gcongr
        exact P.omegaVacuumPackingExponent_le s _
    _ = C * (card n * (P.q₁ s : ℝ) ^ 2) + (2 * P.d + 6) * (P.q₁ s * card n + 1) ^ 2 := by ring
    _ ≤ C * (P.q₁ s * card n + 1) ^ 2 + (2 * P.d + 6) * (P.q₁ s * card n + 1) ^ 2 := by
        gcongr
    _ = (C + (2 * P.d + 6)) * (P.q₁ s * card n + 1) ^ 2 := by ring
    _ ≤ P.vacuumConjugateExponent s (card n) := by
        unfold vacuumConjugateExponent
        gcongr
        exact le_add_of_nonneg_right (by positivity)

end IsJetConjugation
end CyclotomicTower.Parameters
namespace ThetaFunction
end ThetaFunction
