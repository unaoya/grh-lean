module

public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import Lib.Weil.CompactLift.ThetaKernelDefs
public import Lib.Weil.DualPair.GaloisLaw
public import New.ThetaFunction.Vacuum.IntegralVacuum
public import New.ThetaFunction.Vacuum.ShortVectors
public import New.NumberTheory.Fields.SplitLevel.SquarefreeIdeles
public import New.Lattice.GradedLattices

/-!
# Galois conjugation of jets as a semilinear map

`New.Space.IsJetConjugate σ π t t' f f'` says that `σ` applied to the Taylor series of `f` at scale
`t` is that of `f'` at scale `t'`, with places renamed by `π⁻¹`. `New.Space.finitePart` is spanned
by the finite Heisenberg translates of the vacuum `vacElem`. `V.ϱ` and `V.ω` are the Heisenberg and
Weil representations, and `finVec x` is the adelic vector with finite part `α x` and zero
archimedean part, for the idele `α` of the Weil data.
-/

@[expose] public section

section ConjugatesOfJets

open Real Fintype MvPowerSeries New.Space New.stdLattice LinearMap Function Subtype NeZero
  New.WeilData

/-- `L` conjugates jets by `σ`, an automorphism of `ℂ` over `K`, at a scale `t` with `|t|² = 1/Ω`:
it is a `σ`-semilinear map on `𝒮 V` that on the finite part scales finite translations by the
finite adele `b`, `σ` acts on the character `selfDualAddChar` as multiplication by `b b̄` does, and
for `f` in the finite part the jets of `L f` at the scale `t` are the conjugates of the jets of `f`.
Here `V` is a space over `E P s = K(ζ)`, with `ζ` a root of unity of order `P.q₁ s`; `𝒮 V` is the
Banach space of functions on adelic vectors on which the Heisenberg and Weil representations act;
and `placePerm s σ` is the permutation of the infinite places of `E P s` induced by `σ`.
The law for the Weil operators is `New.Space.ScalesTranslations.map_omega`. -/
structure New.Parameters.IsJetConjugation {P : Parameters} {s : ℕ} {n : Type} [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} (V : Space (E P s) n ε) (σ : Gal(ℂ/K P))
    (t : ℂ) (b : 𝔸f (E P s)) (L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V) : Prop where
  /-- The scale `t` has `|t|² = 1/Ω`. -/
  norm_scale_sq : ‖t‖ ^ 2 = (P.bigOmega s)⁻¹
  /-- `L` keeps `V.finitePart` and turns the translation by a finite `x` into that by `b x` there,
  and `σ (selfDualAddChar z) = selfDualAddChar (b b̄ z)`. -/
  scalesTranslations : V.ScalesTranslations σ b L
  /-- For `f ∈ V.finitePart`, the jets of `L f` at scale `t` are the conjugates by `σ` of the
  jets of `f` at scale `P.jetScale s`. -/
  isJetConjugate : ∀ f ∈ V.finitePart, IsJetConjugate σ (placePerm s σ) (P.jetScale s) t f (L f)

/-- The Galois law of the additive character `selfDualAddChar` of the finite adeles, from the
standard space `V = stdSpace E Unit` of rank one. The translate of `F` by a finite adele `x` is
`V.ϱ (finVec x) F`.

Let `F` and `F'` lie in `V.finitePart`, with `F ≠ 0` and `t ≠ 0`. Suppose that for all `x` the ring
homomorphism `σ` takes the jets at scale `t` of the translate of `F` by `x` to the jets at scale
`t'` of the translate of `F'` by `b • x`, up to the permutation `e` of the infinite places. Then `σ`
takes `selfDualAddChar z` to `selfDualAddChar (b * star b * z)`. -/
lemma New.Space.map_selfDualAddChar_of_isJetConjugate {E : Type} [Field E] [CMType E] [WeilData E]
    {σ : ℂ →+* ℂ} {e : Equiv.Perm (NumberField.InfinitePlace E)} {t t' : ℂ} {b : 𝔸f E}
    {F F' : 𝒮 (stdSpace E Unit)} (hF : F ∈ (stdSpace E Unit).finitePart)
    (hF' : F' ∈ (stdSpace E Unit).finitePart) (hF_ne : F ≠ 0) (ht : t ≠ 0)
    (h_conj : ∀ x : Unit → 𝔸f E, IsJetConjugate σ e t t'
      ((stdSpace E Unit).ϱ (finVec x) F) ((stdSpace E Unit).ϱ (finVec (b • x)) F'))
    (z : 𝔸f E) : σ (selfDualAddChar E z) = selfDualAddChar E (b * star b * z) := by
  -- Take `N ≠ 0` such that translation by `N` fixes `F` and translation by `N • b` fixes `F'`,
  -- write `z = N * x`, and compare the jets at `2x` and at `2x + N` by the Heisenberg relation.
  let V : Space E Unit 1 := stdSpace E Unit
  have h_lc : IsLocallyConstant fun x : Unit → 𝔸f E ↦ (V.ϱ (finVec x) F, V.ϱ (finVec x) F') :=
    (isLocallyConstant_rho_finVec hF).prodMk (isLocallyConstant_rho_finVec hF')
  have h_compact : IsCompact ({1, b • 1} : Set (Unit → 𝔸f E)) :=
    (Set.toFinite _).isCompact
  let N := minimumCompactMultiplier E h_compact (h_lc.eventually_eq 0)
  obtain ⟨hN, h_fix⟩ := minimumCompactMultiplier_spec E h_compact (h_lc.eventually_eq 0)
  change N ≠ 0 at hN
  change ∀ z ∈ ({1, b • 1} : Set (Unit → 𝔸f E)), (N : 𝔸f E) • z ∈ _ at h_fix
  have h_fixF : V.ϱ (finVec ((N : 𝔸f E) • 1)) F = F := by
    simpa using congrArg Prod.fst (h_fix 1 (.inl rfl))
  have h_fixF' : V.ϱ (finVec ((N : 𝔸f E) • b • 1)) F' = F' := by
    simpa using congrArg Prod.snd (h_fix (b • 1) (.inr rfl))
  obtain ⟨x, rfl⟩ : (N : 𝔸f E) ∣ z := (isUnit_natCast_finAdele hN).dvd
  have h_jet : IsJetConjugate σ e t t' (V.ϱ (finVec (x • 2)) (V.ϱ (finVec ((N : 𝔸f E) • 1)) F))
      (V.ϱ (finVec (b • x • 2)) (V.ϱ (finVec ((N : 𝔸f E) • b • 1)) F')) := by
    simpa only [h_fixF, h_fixF'] using h_conj (x • 2)
  -- The jets of a translate of `F` do not vanish, so they cancel in the comparison.
  have h_jet_ne : V.jetSeries t (V.ϱ (finVec (x • 2 + (N : 𝔸f E) • 1)) F) ≠ 0 :=
    fun h_zero ↦ hF_ne <| by
      rw [← norm_eq_zero, ← V.heisenbergRep.norm_map,
        eq_zero_of_jetSeries_eq_zero (rho_finVec_mem_finitePart _ hF) ht h_zero, norm_zero]
  have h_cmp : σ (selfDualAddChar E (half * (x * ((N : 𝔸f E) * 2)))) =
      selfDualAddChar E (half * (b * (x * (star b * ((N : 𝔸f E) * 2))))) := by
    -- By the Heisenberg relation both sides are scalars times jets at `x • 2 + N`, which cancel.
    have h_sum := h_conj (x • 2 + (N : 𝔸f E) • 1)
    rw [rho_finVec_rho_finVec, rho_finVec_rho_finVec, smul_comm _ b, ← smul_add] at h_jet
    simpa [V, IsJetConjugate, smul_eq_C_mul, -smul_add, ← h_sum, h_jet_ne] using h_jet
  have h_left : half * (x * ((N : 𝔸f E) * 2)) = (N : 𝔸f E) * x := by
    linear_combination (N : 𝔸f E) * x * two_mul_half (E := E)
  have h_right : half * (b * (x * (star b * ((N : 𝔸f E) * 2)))) =
      b * star b * ((N : 𝔸f E) * x) := by
    linear_combination b * star b * ((N : 𝔸f E) * x) * two_mul_half (E := E)
  rwa [h_left, h_right] at h_cmp

/-- Galois conjugates of jets. Let `V` be a hermitian space over `E P s` that is standard: its signs
`ε` at the infinite places are `+1` and its point, an adelic basis that diagonalizes the form, is
the identity matrix.

Let `σ` be an automorphism of `ℂ` over `K`. Then there are a scale `t`, a finite adele `b` and a
`σ`-semilinear map `L` with the laws of `New.Parameters.IsJetConjugation`. First, `|t|² = 1/Ω` for
`Ω = P.bigOmega s = exp (γ - Re L'/L(1, χ_K)) * 2π / rd_E`, with `γ` Euler's constant, `χ_K` the
quadratic character of `K` and `rd_E` the root discriminant of `E`. Next, `L` keeps the span
`V.finitePart` of the finite translates of the vacuum; there it takes translation by `x` to
translation by `b x`, and the jets of `L f` at scale `t` are the `σ`-conjugates of those of `f` at
scale `P.jetScale s`. Finally `σ (selfDualAddChar z) = selfDualAddChar (b b̄ z)`. -/
theorem New.Parameters.exists_isJetConjugation {P : Parameters} {s : ℕ} {n : Type}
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

/-- For an automorphism `σ` of `ℂ` over `K` and a finite unitary matrix `g`, the number
`multiplierRatio σ g = σ (Δ g) / Δ g` has modulus `1`. Here `Δ = New.finMultiplier` is the finite
part of the multiplier of the Weil representation. -/
lemma New.Parameters.norm_multiplierRatio {P : Parameters} {s : ℕ} {n : Type} [Fintype n]
    [DecidableEq n] (σ : Gal(ℂ/K P)) (g : Gf (E P s) n) : ‖multiplierRatio σ g‖ = 1 := by
  -- Its square is a quotient of two numbers of modulus `1`.
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← norm_pow, multiplierRatio_sq]
  simp [upsilonU1_hasWeight.norm_map_eq_one, funext_iff, Circle.norm_coe]

namespace New.Parameters.IsJetConjugation

/-- On a standard space `V` (all signs `+1`, the point the identity matrix), a map `L` that
conjugates jets is injective on `V.finitePart`, the span of the finite translates of the vacuum. -/
lemma eq_zero_of_map_eq_zero {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} {σ : Gal(ℂ/K P)} {t : ℂ} {b : 𝔸f (E P s)}
    {L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V} (hL : IsJetConjugation V σ t b L) [hV : V.IsStd] {f : 𝒮 V}
    (hf : f ∈ V.finitePart) (h_zero : L f = 0) : f = 0 := by
  -- The conjugates of the jets of `f` vanish, and the jets determine `f`.
  obtain rfl : ε = 1 := hV.signs_eq_one
  have h_series : V.jetSeries (P.jetScale s) f = 0 := MvPowerSeries.ext fun m ↦ by
    simpa [h_zero] using congrArg (coeff m) (hL.isJetConjugate f hf)
  exact eq_zero_of_jetSeries_eq_zero hf jetScale_ne_zero h_series

/-- Let `V` be a hermitian space over `E P s`, a cyclotomic extension of `K P = ℚ(√-d)`, and let
`𝒮 V` be the Banach space of functions on adelic vectors on which the Heisenberg group acts. Let the
`σ`-semilinear map `L` on `𝒮 V` conjugate jets by the automorphism `σ` of `ℂ` over `K P` at the
scale `t`, scaling finite translations by the finite adele `b`. Let `f` lie in `V.finitePart`, the
span of the finite Heisenberg translates of the vacuum. Then `σ` takes the value of the theta
function of `f` at `finVec x` to that of `L f` at `finVec (b • x)`. Here `finVec x` is the adelic
vector with archimedean part zero and finite part `α x`, for the idele `α` of the Weil data. -/
lemma map_apply_finVec {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} {σ : Gal(ℂ/K P)} {t : ℂ} {b : 𝔸f (E P s)}
    {L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V} (hL : IsJetConjugation V σ t b L) {f : 𝒮 V}
    (hf : f ∈ V.finitePart) (x : n → 𝔸f (E P s)) :
    σ (f (finVec x)) = L f (finVec (b • x)) := by
  -- These values are the constant terms of the jets of `ϱ(x) f` and of `L (ϱ(x) f) = ϱ(b x) (L f)`.
  have h_jet : IsJetConjugate σ (placePerm s σ) (P.jetScale s) t (V.ϱ (finVec x) f)
      (V.ϱ (finVec (b • x)) (L f)) := by
    rw [← hL.scalesTranslations.map_rho hf]
    exact hL.isJetConjugate _ (rho_finVec_mem_finitePart x hf)
  simpa [constantCoeff_jetSeries, rho_finVec_mem_finitePart, hf,
    hL.scalesTranslations.map_mem hf] using congrArg constantCoeff h_jet

/-- Let `V` be a standard hermitian space over `E P s`, a cyclotomic extension of `K P = ℚ(√-d)`.
Let the `σ`-semilinear map `L` conjugate jets on the space `𝒮 V` of the Weil representation `V.ω`,
and let `R` be a set of finite places (`FinPlace`) of `E P s` disjoint from its complex conjugate.
There are a number `c ≠ 0` and a finite adele `u` with `u ū = 1` such that
`L vacElem = c ω(u) vacElem` and `L (Ψ ⊗ vacElem) = c ω(u) ((σ ∘ Ψ) ⊗ vacElem)` for all `Ψ`
Schwartz–Bruhat above `R`. Here `ω(u)` is `V.ω` at the point with archimedean part `1` and finite
part the scalar matrix `scalarFin n u`, `vacElem` is the vacuum, and `Ψ ⊗` is `V.schrodingerOp R Ψ`,
the combination of finite translations attached to `Ψ`. -/
theorem exists_map_schrodingerOp {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} {σ : Gal(ℂ/K P)} {t : ℂ} {b : 𝔸f (E P s)}
    {L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V} (hL : IsJetConjugation V σ t b L) [V.IsStd]
    {R : Set (FinPlace (E P s))} (hR : R.IsConjDisjoint) :
    ∃ c ≠ (0 : ℂ), ∃ u : unitary (𝔸f (E P s)),
      L V.vacElem = c • V.ω (1, scalarFin n u) V.vacElem ∧
      ∀ Ψ : (n → 𝔸f (E P s)) → ℂ, IsSchwartzBruhat R Ψ →
        L (V.schrodingerOp R Ψ V.vacElem) = c • V.ω (1, scalarFin n u)
          (V.schrodingerOp R (σ ∘ Ψ) V.vacElem) := by
  obtain ⟨u, a, rfl, ha⟩ := hL.scalesTranslations.exists_eq_unitary_mul_unit hR
  let c := New.Space.ScalesTranslations.schrodingerVacuumCoeff L u
  obtain ⟨h_vac, h_schrodinger⟩ := hL.scalesTranslations.map_schrodingerOp_of_factors hR ha
  change L V.vacElem = c • V.ω (1, scalarFin n u) V.vacElem at h_vac
  refine ⟨c, fun hc ↦ ?_, u, h_vac, h_schrodinger⟩
  -- `L` is injective on the finite part, and the vacuum is a unit vector.
  have h_zero : V.vacElem = 0 :=
    hL.eq_zero_of_map_eq_zero vacElem_mem_finitePart (by rw [h_vac, hc, zero_smul])
  simpa [h_zero] using V.dataInner_vacElem_vacElem

end New.Parameters.IsJetConjugation

/-!
### Bounds for the values of the vacuum and of its conjugates

These bounds are uniform in the lattice. They enter Cauchy's estimate for the jets below.
-/

/-- At `W.vecAtPoint γ`, the coordinates of a rational vector `γ` at the point of a definite space,
the vacuum function `vacuumFn` (a Gaussian times a phase supported on a lattice) is bounded by
`exp (-π ‖γ‖² / √d)`. Here `‖γ‖ = ‖W.archCoords γ‖` is the length of the archimedean
coordinates. -/
lemma New.Parameters.norm_vacuumFn_vecAtPoint_le {P : Parameters} {s : ℕ} {n : Type} [Fintype n]
    [DecidableEq n] (W : Space (E P s) n 1) (γ : n → P.E s) :
    ‖vacuumFn (W.vecAtPoint γ)‖ ≤ exp (-(π / √P.d * ‖W.archCoords γ‖ ^ 2)) := by
  have h_exponent : ∑ i : n, ∑ w : P.Φ s, π * (Φ w j).im * ‖(W.vecAtPoint γ i).1 w‖ ^ 2 =
      π / √P.d * ‖W.archCoords γ‖ ^ 2 := by
    have h_im (w : P.Φ s) : (Φ w j).im = 1 / √P.d := by simp [j, sqrt_div_self]
    rw [EuclideanSpace.norm_sq_eq, sum_prod_type_right, Finset.mul_sum]
    simp [h_im, Finset.mul_sum, archCoords, div_eq_mul_inv π]
  rw [vacuumFn, h_exponent, norm_mul, Complex.norm_real, norm_of_nonneg (exp_nonneg _)]
  exact mul_le_of_le_one_right (exp_nonneg _) (by split_ifs <;> simp [Circle.norm_coe])

/-- Let `W` be a definite hermitian space over `E` (all signs `+1`), given by a matrix `J` over `E`
and a point `x ∈ GL_n(𝔸)` with `xᴴ J x = 1`. For `γ ∈ E^n`, `W.vecAtPoint γ = x⁻¹ γ`, and
`W.archCoords γ` is the vector of its components at all infinite places, in a Euclidean space.
Suppose that the finite parts of the coordinates of `x⁻¹ γ`, divided by the idele `α`, lie in the
ring `Ô` of finite adeles integral at every finite place. Then the squared length of
`W.archCoords γ` is an integer. Here `α = P.α s` is the inverse of a generator of the different of
`E / K` at the places dividing `(1 + √-d) / 2`, and `1` at the other finite places. -/
lemma New.Parameters.archSquaredLength_spec {P : Parameters} {s : ℕ} {n : Type}
    [Fintype n] [DecidableEq n] (W : Space (E P s) n 1) {γ : n → P.E s}
    (hγ : ∀ i : n, finCoord (W.vecAtPoint γ) i ∈ Ô (P.E s)) :
    ∃ m : ℤ, (m : ℝ) = ‖W.archCoords γ‖ ^ 2 := by
  -- The squared length is the trace to `K` of the value `h` of the hermitian form. This value lies
  -- in the ideal of `α ᾱ`, which is the inverse different of `E / K` (`relDifferentGen` generates
  -- the different). So the trace is an integer of `K`, and it is real.
  let h : P.E s := star γ ⬝ᵥ W.J.mulVec γ
  have h_fin : (toAdele h).2 = ∑ i : n, star (W.vecAtPoint γ i).2 * (W.vecAtPoint γ i).2 := by
    rw [← W.stdForm_vecAtPoint]
    simp [dotProduct, stdForm, Matrix.mulVec_diagonal, Prod.snd_sum]
  have h_gen : (P.α s).val * star (P.α s).val * (P.relDifferentGen s).val ∈ Ô (P.E s) :=
    mem_Ô.2 fun w ↦ (v_alpha_mul_star_mul_relDifferentGen w).le
  have h_factor (x : 𝔸f (P.E s)) : star x * x * (P.relDifferentGen s).val =
      (P.α s).val * star (P.α s).val * (P.relDifferentGen s).val *
        (star ((P.α s)⁻¹.val * x) * ((P.α s)⁻¹.val * x)) := by
    have h_star : star (P.α s).val * star (P.α s)⁻¹.val = 1 := by simp [← star_mul']
    grind [star_mul', Units.mul_inv]
  have h_int : IsIntegral ℤ (h * (P.relDifferentGen s).val) := by
    rw [← algebraMap_mem_Ô, map_mul, ← toAdele_apply_snd h, h_fin, Finset.sum_mul]
    refine sum_mem fun i _ ↦ ?_
    rw [h_factor]
    exact mul_mem h_gen (mul_mem (star_mem_Ô (hγ i)) (hγ i))
  let c := integralRelativeTrace h_int
  have hc : (c : P.K) = Algebra.trace P.K (P.E s) h := rfl
  have h_trace : ((c : P.K) : ℂ) = (‖W.archCoords γ‖ ^ 2 : ℝ) := by
    have h_place (w : P.Φ s) : Φ w h = ∑ i : n, (‖(W.vecAtPoint γ i).1 w‖ ^ 2 : ℝ) := by
      rw [← toAdele_apply_fst, ← W.stdForm_vecAtPoint]
      simp [dotProduct, stdForm, Matrix.mulVec_diagonal, Prod.fst_sum, Complex.conj_mul']
    rw [hc, coe_trace_eq_sum, EuclideanSpace.norm_sq_eq, sum_prod_type]
    simp [h_place, archCoords]
  have hm := realIntegerCoord_spec ⟨c, h_trace⟩ (Complex.conj_ofReal _)
  exact ⟨_, by simpa only [Complex.ofReal_re, Complex.intCast_re] using congrArg Complex.re hm.symm⟩

/-- Let `W` be a definite hermitian space (all signs `+1`) over `E = P.E s`, a cyclotomic extension
of `ℚ(√-d)`, given by a matrix `J` over `E` and a point `x ∈ GL_n(𝔸)` with `xᴴ J x = 1`. Let
`γ ≠ δ`, and let the finite parts of the coordinates of `x⁻¹ γ` and `x⁻¹ δ` become integral (lie in
`Ô`) after division by the idele `α` of the Weil data. Then `W.archCoords γ` and `W.archCoords δ`
have distance at least `1`. -/
lemma New.Parameters.one_le_norm_archCoords_sub {P : Parameters} {s : ℕ} {n : Type}
    [Fintype n] [DecidableEq n] (W : Space (E P s) n 1) {γ δ : n → P.E s}
    (hγ : ∀ i : n, finCoord (W.vecAtPoint γ) i ∈ Ô (P.E s))
    (hδ : ∀ i : n, finCoord (W.vecAtPoint δ) i ∈ Ô (P.E s)) (h_ne : γ ≠ δ) :
    1 ≤ ‖W.archCoords γ - W.archCoords δ‖ := by
  -- The squared distance is a positive integer.
  obtain ⟨m, hm⟩ := archSquaredLength_spec W (γ := γ - δ) fun i ↦ by
      simpa [finCoord, mul_sub] using sub_mem (hγ i) (hδ i)
  have h_pos : 0 < ‖W.archCoords (γ - δ)‖ := by
    obtain ⟨w⟩ : Nonempty (P.Φ s) := inferInstance
    exact norm_pos_iff.2 fun h_zero ↦ sub_ne_zero.2 h_ne <|
      W.eq_zero_of_vecAtPoint_fst_eq_zero (w := w)
      (funext fun i ↦ congrArg (fun z : EuclideanSpace ℂ _ ↦ z (w, i)) h_zero)
  rw [← map_sub, ← one_le_sq_iff₀ h_pos.le, ← hm]
  exact_mod_cast (pow_pos h_pos 2).trans_eq hm.symm

/-- Completing the square: `t D ≤ π t² / a + a D²` for `a > 0`, in exponential form. -/
lemma New.exp_neg_pi_div_mul_sq_le {a : ℝ} (ha : 0 < a) (t D : ℝ) :
    exp (-(π / a * t ^ 2)) ≤ exp (a * D ^ 2) * exp t ^ (-D) := by
  rw [← exp_mul, ← exp_add, exp_le_exp, ← sub_nonneg]
  have h_pi : 0 ≤ π - 1 / 4 := by linarith [two_le_pi]
  calc 0 ≤ ((π - 1 / 4) * t ^ 2 + (t / 2 - a * D) ^ 2) / a := by positivity
    _ = a * D ^ 2 + t * -D - -(π / a * t ^ 2) := by field

/-- If `δ ≤ 2 M`, then `√d (δ + 1)² + 3 δ ≤ 2 (2 d + 6) (M + 1)²`: the comparison of exponents in
`New.Parameters.norm_omega_vac_le`. -/
lemma New.sqrt_mul_sq_add_le_of_le {d M δ : ℕ} (hδ : δ ≤ 2 * M) :
    √d * (δ + 1) ^ 2 + (δ * 2 + δ) ≤ (2 : ℕ) * ((2 * d + 6) * (M + 1) ^ 2) := by
  have h_sqrt : √d ≤ (d : ℝ) :=
    sqrt_le_iff.2 ⟨d.cast_nonneg, mod_cast Nat.le_self_pow two_ne_zero d⟩
  -- The difference expands to nonnegative terms.
  grw [hδ, h_sqrt, ← sub_nonneg]
  push_cast
  ring_nf
  positivity

/-- In a definite space, given by a hermitian matrix and a point, the values of the vacuum moved
by the Weil operator `ω g` are bounded by `exp ((2 d + 6) (q₁ n + 1)²)`, uniformly in `g` and
in the argument. Here `n` is the rank, `g` is a point of the adelic unitary group for the signs
`+1`, `K = ℚ(√-d)`, and `q₁ = P.q₁ s` is the order of the root of unity that generates `P.E s`
over `K`. -/
lemma New.Parameters.norm_omega_vac_le {P : Parameters} {s : ℕ} {n : Type} [Fintype n]
    [DecidableEq n] (V : Space (E P s) n 1) (g : G (P.E s) (1 : n → ℤˣ)) (y : n → 𝔸 (P.E s)) :
    ‖V.ω g V.vacElem y‖ ≤ exp ((2 * P.d + 6) * (P.q₁ s * card n + 1) ^ 2) := by
  -- The squared modulus of the value is a theta series of matrix coefficients of the vacuum. These
  -- are Gaussians supported on a lattice of rational vectors whose squared lengths are integers,
  -- so a packing bound estimates the series.
  let W : Space (E P s) n 1 := V.move g
  let supp : Set (n → P.E s) := {γ | ∀ i : n, finCoord (W.vecAtPoint γ) i ∈ Ô (P.E s)}
  let dim : ℕ := Module.finrank ℝ (EuclideanSpace ℂ (P.Φ s × n))
  let D : ℝ := dim + 1
  have h_sep : Pairwise fun γ δ : supp ↦ 1 ≤ ‖W.archCoords γ - W.archCoords δ‖ :=
    fun γ δ h_ne ↦ one_le_norm_archCoords_sub W γ.2 δ.2 (coe_injective.ne h_ne)
  -- The packing bound in real dimension `dim`, with exponent `dim + 1`.
  obtain ⟨h_summable, h_pack⟩ : Summable (fun γ : supp ↦ exp ‖W.archCoords γ‖ ^ (-D)) ∧
      ∑' γ : supp, exp ‖W.archCoords γ‖ ^ (-D) ≤ (1 + 2 * 1 / 1) ^ dim * exp dim :=
    tsum_le_of_separated one_pos zero_le_one h_sep (fun _ ↦ one_le_exp (norm_nonneg _))
      (fun γ ↦ by linarith [add_one_le_exp ‖W.archCoords γ‖]) (lt_add_one _)
      (by simpa [D, dim] using add_one_le_exp _)
  -- The value at `y` is `θ f`. The matrix coefficients of `f` have the moduli of values of the
  -- vacuum.
  let f : 𝒮 V := V.ϱ y (V.ω g V.vacElem)
  have h_coeff (γ : n → P.E s) : ‖V.dataInner f (V.ϱ (V.vecAtPoint γ) f)‖ ≤
      extend val (fun γ : supp ↦ exp (√P.d * D ^ 2) * exp ‖W.archCoords γ‖ ^ (-D)) 0 γ := by
    have h_move : ‖V.dataInner f (V.ϱ (V.vecAtPoint γ) f)‖ = ‖vacuumFn (W.vecAtPoint γ)‖ := by
      -- The right side is a coefficient of `ω g vacElem`; translation by `y` only gives a phase.
      rw [vecAtPoint_move, ← V.dataInner_omega_vacElem_rho]
      simp [f, rho_swap _ _ y, Heisenberg.norm_eq_one]
    by_cases hγ : γ ∈ supp
    · grw [h_move, extend_val_apply hγ, norm_vacuumFn_vecAtPoint_le,
        exp_neg_pi_div_mul_sq_le (sqrt_pos.2 (Nat.cast_pos.2 (pos P.d))) _ D]
    · rw [h_move, extend_val_apply' hγ, Pi.zero_apply, norm_le_zero_iff, vacuumFn]
      exact mul_eq_zero_of_right _ (ite_eq_right hγ)
  have h_series : HasSum (fun γ : n → P.E s ↦ V.dataInner f (V.ϱ (V.vecAtPoint γ) f))
      (V.θ f * starRingEnd ℂ (V.θ f)) := hasSum_dataInner ..
  have h_theta : ‖V.θ f‖ ^ 2 ≤ exp (√P.d * D ^ 2) * (exp 2 ^ dim * exp dim) :=
    calc ‖V.θ f‖ ^ 2 = ‖V.θ f * starRingEnd ℂ (V.θ f)‖ := by simp [sq]
      _ ≤ exp (√P.d * D ^ 2) * ∑' γ : supp, exp ‖W.archCoords γ‖ ^ (-D) :=
        h_series.norm_le_of_bounded
          ((hasSum_extend_zero val_injective).2 (h_summable.hasSum.mul_left _)) h_coeff
      _ ≤ _ := by grw [h_pack, div_one, mul_one, add_comm 1, add_one_le_exp]
  -- Compare exponents: `dim` is `2 n` times the number of infinite places, which is at most
  -- `P.q₁ s`.
  have h_dim : dim ≤ 2 * (P.q₁ s * card n) := by
    simp only [dim, finrank_real_of_complex, finrank_euclideanSpace, card_prod]
    grw [← Core.numInfPlaces, numInfPlaces_E, Nat.totient_le, mul_comm (towerDeg s)]
  rw [show V.ω g V.vacElem y = V.θ f from (theta_rho ..).symm]
  refine le_of_sq_le_sq (h_theta.trans ?_) (exp_nonneg _)
  rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_nat_mul, exp_le_exp]
  simpa [D] using sqrt_mul_sq_add_le_of_le (d := P.d) h_dim

/-- The exponent in the uniform archimedean bound for conjugates of the integral vacuum. -/
noncomputable def New.Parameters.vacuumConjugateExponent (P : Parameters) (s rank : ℕ) : ℝ :=
  P.constantBound * (P.q₁ s * rank + 1) ^ 2

namespace New.Parameters.IsJetConjugation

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
  -- `L (intVacuum V)` is `a` times a unit vacuum. So `‖a‖²` is its squared norm, which its values
  -- at finite points bound, and the values of unit vacua are bounded by `norm_omega_vac_le`.
  have hR : (∅ : Set (FinPlace (E P s))).IsConjDisjoint := disjoint_bot_left
  obtain ⟨c, -, u, h_vac, -⟩ := hL.exists_map_schrodingerOp hR
  obtain rfl : ε = 1 := hV.signs_eq_one
  let a : ℂ := σ (P.vacuumScale s ^ card n) * c
  -- `C` is a summand of `P.constantBound`.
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
  have h_rank : (card n * P.q₁ s ^ 2 : ℝ) ≤ (P.q₁ s * card n + 1) ^ 2 := by
    have h_sq : (card n : ℝ) ≤ card n ^ 2 := mod_cast Nat.le_self_pow two_ne_zero _
    calc (card n * P.q₁ s ^ 2 : ℝ) ≤ (P.q₁ s * card n) ^ 2 := by grw [mul_pow, ← h_sq, mul_comm]
      _ ≤ (P.q₁ s * card n + 1) ^ 2 := by grw [← le_add_of_nonneg_right zero_le_one]
  calc _ = ‖a‖ * ‖V.ω (1, g * scalarFin n u) V.vacElem (y + finVec (b • x))‖ := by
        rw [hL.scalesTranslations.map_rho (omega_mem_finitePart g h_mem),
          hL.scalesTranslations.map_omega g h_mem, h_image]
        simp [norm_multiplierRatio, rep_apply_apply, Heisenberg.norm_eq_one]
    _ ≤ exp (C * P.q₁ s ^ 2) ^ card n * exp ((2 * P.d + 6) * (P.q₁ s * card n + 1) ^ 2) := by
        grw [ha, norm_omega_vac_le]
    _ ≤ exp ((C + (2 * P.d + 6)) * (P.q₁ s * card n + 1) ^ 2) := by
        grw [← exp_nat_mul, ← exp_add, add_mul (C : ℝ), mul_left_comm, h_rank]
    _ ≤ exp (P.vacuumConjugateExponent s (card n)) := by
        unfold vacuumConjugateExponent
        gcongr
        -- the remaining summand of `P.constantBound` is nonnegative
        exact le_add_of_nonneg_right (by positivity)

end New.Parameters.IsJetConjugation

end ConjugatesOfJets
