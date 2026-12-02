module

public import New.ThetaFunction.SpaceTheta.VacuumCombinations
public import New.ThetaFunction.SpaceTheta.StandardDataStability
public import New.ThetaLift.AdmissibleTranslateCombinations
public import New.NumberTheory.Fields.ModulusCardinality
public import Lib.Weil.DualPair.KernelLaws

/-! # Expansion of vacuum data in Heisenberg translates -/

@[expose] public section

namespace New

open Finset Space Seesaw

variable (P : Parameters) {s : ℕ}

/-- An admissible combination `f = ∑ r x • V.finHeisenbergOp x (intVacuum V)` of size `B` is a
vacuum combination of size `B`. Admissible means that `r` has support in `A`, that each `d * r x` is
integral at the primes not dividing `q`, and, since the argument `True` turns this condition on,
that `∑ ‖σ (r x)‖ ≤ B` for every automorphism `σ` of `ℂ`. Only the last condition is kept. -/
lemma Parameters.isVacuumCombination_of_isAdmissibleCombination {n : Type*} [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} {V : Space (P.E s) n ε} {A : Set (n → 𝔸f (P.E s))} {q d : ℕ}
    {B : ℝ} {f : 𝒮 V}
    (hf : IsAdmissibleCombination (fun x : n → 𝔸f (P.E s) ↦ V.finHeisenbergOp x (intVacuum V)) A q d
      True B f) :
    P.IsVacuumCombination V B f :=
  let ⟨r, hr, h_expand⟩ := hf
  ⟨r, hr.sum_norm_le trivial, h_expand⟩

end New

namespace New.Parameters

open NumberField Fintype Ideal Seesaw Function

variable {P : Parameters} {s : ℕ}
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {𝔪 : Modulus (E P s)} {Ψ : Matrix n' n 𝔪.ResidueRing → ℂ}

/-- Let `V` be a hermitian space over the CM field `E = P.E s` with basis indexed by `n` and signs
`ε`, let `𝔪` be a modulus, that is, an ideal of `𝓞_E` prime to its conjugate, and let `N q ∈ 𝔪`.
Let `Ψ` be a function on `(𝓞_E/𝔪)ⁿ` with values in `integralAway q`, that is, integral in every
embedding into `ℂ_[p]` for `p` prime to `q`. Its lift `𝔪.liftFn Ψ` to finite adelic vectors reduces
the components at the places dividing `𝔪` modulo `𝔪` and is `0` where they are not integral. The
operator `V.schrodingerOp 𝔪.places` is the combination of Heisenberg operators at those places
which puts this function there; it is applied to the integral vacuum
`intVacuum V = vacuumScale ^ card n • V.vacElem`. Then, for a prime `p` not dividing `q`,
`N^(2f|n|)` times this datum is a standard datum for `N` at the chosen place above `p`: a
combination, with coefficients integral at that place, of translates of the integral vacuum by
vectors `y` with `N y` integral above `p`. Here `f` is the number of infinite places of `E`. -/
lemma smul_schrodingerOp_mem_standardData {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space (E P s) n ε) {Ψ : (n → 𝔪.ResidueRing) → ℂ} {N q p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hNq : ((N * q : ℕ) : 𝓞 (P.E s)) ∈ 𝔪.ideal) (hΨ : ∀ x : n → 𝔪.ResidueRing, Ψ x ∈ integralAway q)
    (hpq : ¬p ∣ q) :
    ((N ^ (2 * Core.numInfPlaces (P.E s) * card n) : ℕ) : ℂ) •
        V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) (intVacuum V) ∈ standardData (p := p) V N := by
  have hp : p.Coprime q := (Fact.out : p.Prime).coprime_iff_not_dvd.2 hpq
  -- The vectors `y` for which `N y` is integral at the places that do not divide `q`.
  let A : Set (n → 𝔸f (P.E s)) := translations n q (star (algebraMap (𝓞 (E P s)) (𝔸f (E P s)) N))
  -- Fourier inversion modulo `𝔪`: the datum combines translates of `intVacuum V` by vectors of `A`,
  -- with denominator the norm of `N` to the power `|n|`. No bound on the size is stated.
  have h_comb : IsAdmissibleCombination (fun y : n → 𝔸f (P.E s) ↦ V.finHeisenbergOp y (intVacuum V))
    A q
      (absNorm (span {(N : 𝓞 (P.E s))}) ^ card n) False 0
      (V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) (intVacuum V)) :=
    isAdmissibleCombination_schrodingerOp V 𝔪 (by simpa using hNq) hΨ nofun (by simp [intVacuum])
  -- A place above `p` does not divide `q`, so these translates are standard data for `N`.
  have h_translate : ∀ y ∈ A, V.finHeisenbergOp y (intVacuum V) ∈ standardData (p := p) V N := by
    refine fun y hy ↦ Submodule.subset_span ⟨y, ?_, rfl⟩
    simpa [integralAfter] using
      fun (i : n) (w : FinPlace (P.E s)) (hw : (p : 𝓞 (P.E s)) ∈ w.asIdeal) ↦
        hy i w (IsPrime.notMem_of_isCoprime_of_mem hp.cast hw)
  rw [pow_mul, ← absNorm_span_natCast_eq_pow_numInfPlaces]
  exact h_comb.smul_mem hp h_translate

/-- The vacuum datum of `Ψ`, scaled by `P.vacuumScale s ^ |n' × n|`, is the operator `schrodingerOp`
of the space of `n' × n` matrices, for the lift of `Ψ` at the places of `𝔪`, applied to
`intVacuum`. -/
lemma vacuumScale_pow_smul_vacuumDatum (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) :
    P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val =
      ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).schrodingerOp 𝔪.places
        (𝔪.liftFn fun x : n' × n → 𝔪.ResidueRing ↦ Ψ (vecToMatrix x))
        (intVacuum ((stdSpace (E P s) n).hom (stdSpace (E P s) n'))) := by
  simp [intVacuum, comp_def, vacuumDatum]

/-- Let `q N ∈ 𝔪`, let the values of `Ψ` on matrices modulo `𝔪` be integral away from `q`
(`integralAway`), and let `p` be a prime not dividing `q`. The vacuum datum of `Ψ`, scaled to be
integral and multiplied by `N^(2f|n'||n|)`, is then a standard datum for `N` at the chosen place
above `p`: an integral combination there of translates of the integral vacuum by vectors `y` with
`N y` integral above `p`. Here `f` is the number of infinite places of `P.E s`. -/
lemma smul_vacuumDatum_mem_standardData {N q p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hqN : ((q * N : ℕ) : 𝓞 (P.E s)) ∈ 𝔪.ideal)
    (hΨ : ∀ x : Matrix n' n 𝔪.ResidueRing, Ψ x ∈ integralAway q) (hp : p.Coprime q) :
    ((N ^ (2 * Core.numInfPlaces (P.E s) * card (n' × n)) : ℕ) : ℂ) •
        P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val ∈
      standardData (p := p) ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) N := by
  rw [vacuumScale_pow_smul_vacuumDatum]
  exact smul_schrodingerOp_mem_standardData _ (by rwa [mul_comm]) (fun x ↦ hΨ (vecToMatrix x))
    ((Fact.out : p.Prime).coprime_iff_not_dvd.1 hp)

/-- Let `𝔪` be a modulus of the CM field `E = P.E s` and `Ψ` a complex function on the `n' × n`
matrices modulo `𝔪`, with `∑ x, ‖σ (Ψ x)‖ ≤ B` for all automorphisms `σ` of `ℂ`. The vacuum datum of
`Ψ` (`vacuumDatum`) is the datum on the maps between the standard spaces that is `Ψ` at the places
dividing `𝔪` and the vacuum elsewhere. Multiply it by `P.vacuumScale s ^ card (n' × n)`, the factor
that turns the vacuum into the integral vacuum `intVacuum`. The result is a finite combination
`∑ y, r y • (translate of intVacuum by y)` over finite adelic vectors `y` with `∑ y, ‖σ (r y)‖ ≤ B`
for all `σ`. -/
lemma isAdmissibleCombination_vacuumDatum_of_sum_le {B : ℝ}
    (hB : ∀ σ : ℂ ≃+* ℂ, ∑ x : n' × n → 𝔪.ResidueRing, ‖σ (Ψ (vecToMatrix x))‖ ≤ B) :
    IsAdmissibleCombination
      (fun y : n' × n → 𝔸f (P.E s) ↦
        ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).finHeisenbergOp y
          (intVacuum ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))))
      (A := Set.univ) (n := 0) (d := 0) (p := True) B
      (P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val) := by
  -- Fourier inversion modulo `𝔪` (`isAdmissibleCombination_schrodingerOp`) with `q = 0`: no prime
  -- is coprime to `0`, so integrality asks for nothing.
  let V : Space (P.E s) (n' × n) (homSigns 1 1) := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
  have h_int (x : n' × n → 𝔪.ResidueRing) : Ψ (vecToMatrix x) ∈ integralAway 0 :=
    fun p ⟨hp_prime⟩ hp_coprime ↦
      absurd (p.coprime_zero_right.1 hp_coprime) hp_prime.ne_one
  -- The integral vacuum is the vacuum at the places of `𝔪`.
  have h_proj : V.projOn 𝔪.places (intVacuum V) = intVacuum V := by simp [intVacuum]
  rw [vacuumScale_pow_smul_vacuumDatum]
  have h_comb : IsAdmissibleCombination (V.finHeisenbergOp · (intVacuum V))
      (translations (n' × n) 0 (star (algebraMap (𝓞 (E P s)) (𝔸f (E P s)) 0))) 0
      (absNorm (span {(0 : 𝓞 (P.E s))}) ^ card (n' × n)) True B
      (V.schrodingerOp 𝔪.places (𝔪.liftFn fun x : n' × n → 𝔪.ResidueRing ↦ Ψ (vecToMatrix x))
        (intVacuum V)) :=
    isAdmissibleCombination_schrodingerOp V 𝔪 (by simp) h_int (fun _ ↦ hB) h_proj
  -- Enlarge the translations to `univ`: each translate is a combination of itself of size `1`.
  exact h_comb.bind (d' := 1) (B' := 1) (fun y _ ↦ .single y (Set.mem_univ y)) (dvd_zero _)
    fun _ ↦ by simp

/-- Let `𝔪` be a modulus of the CM field `P.E s` and `Ψ` a complex function on the `n' × n` matrices
modulo `𝔪` with `‖σ (Ψ x)‖ ≤ M` for all automorphisms `σ` of `ℂ` and all `x`. Its vacuum datum,
scaled by `P.vacuumScale s ^ card (n' × n)`, is a combination of translates of the integral vacuum
`intVacuum` by finite adelic vectors (`finHeisenbergOp`). For each `σ` the conjugates of the
coefficients have total absolute value at most `M` times the number of matrices modulo `𝔪`. -/
lemma isAdmissibleCombination_vacuumDatum (M : ℝ)
    (hM : ∀ (σ : ℂ ≃+* ℂ) (x : Matrix n' n 𝔪.ResidueRing), ‖σ (Ψ x)‖ ≤ M) :
    IsAdmissibleCombination
      (fun y : n' × n → 𝔸f (P.E s) ↦
        ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).finHeisenbergOp y
          (intVacuum ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))))
      (A := Set.univ) (n := 0) (d := 0) (p := True) (card (n' × n → 𝔪.ResidueRing) * M)
      (P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val) := by
  refine isAdmissibleCombination_vacuumDatum_of_sum_le fun σ ↦ ?_
  grw [hM]
  simp

/-- Let `Ψ` be a complex function on the `n' × n` matrices modulo the modulus `𝔪` of the CM field
`P.E s`, with `‖σ (Ψ x)‖ ≤ M` for all automorphisms `σ` of `ℂ` and all `x`. Then its vacuum datum,
scaled to be integral, is a finite combination of translates of the integral vacuum, and for every
`σ` the absolute values of the conjugates of its coefficients have sum at most `M` times the number
of matrices modulo `𝔪`. -/
lemma isVacuumCombination_vacuumDatum (M : ℝ)
    (hM : ∀ (σ : ℂ ≃+* ℂ) (x : Matrix n' n 𝔪.ResidueRing), ‖σ (Ψ x)‖ ≤ M) :
    P.IsVacuumCombination ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))
      (card (n' × n → 𝔪.ResidueRing) * M)
      (P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val) :=
  P.isVacuumCombination_of_isAdmissibleCombination (isAdmissibleCombination_vacuumDatum M hM)

/-- For a modulus `𝔪` of the CM field `P.E s`, let the datum be the indicator of one matrix `y₀`
modulo `𝔪` at the places dividing `𝔪` and the vacuum elsewhere (`vacuumDatum`), scaled by
`P.vacuumScale s ^ card (n' × n)`. It is a finite combination of translates of the integral vacuum
`intVacuum` by finite adelic vectors (`finHeisenbergOp`) whose coefficients `r` have `∑ ‖σ r‖ ≤ 1`
for every automorphism `σ` of `ℂ`. -/
lemma isAdmissibleCombination_vacuumDatum_indicator (y₀ : Matrix n' n 𝔪.ResidueRing) :
    IsAdmissibleCombination
      (fun y : n' × n → 𝔸f (P.E s) ↦
        ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).finHeisenbergOp y
          (intVacuum ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))))
      (A := Set.univ) (n := 0) (d := 0) (p := True) 1
      (P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 (Pi.single y₀ 1)).val) := by
  refine isAdmissibleCombination_vacuumDatum_of_sum_le fun σ ↦ le_of_eq ?_
  -- Only the vector of the entries of `y₀` contributes to the sum.
  have h_other (x : n' × n → 𝔪.ResidueRing) (hx : x ≠ matrixToVec y₀) : vecToMatrix x ≠ y₀ := by
    rintro rfl
    exact hx (matrixToVec_vecToMatrix x).symm
  rw [sum_eq_single (matrixToVec y₀) fun x hx ↦ by simp [h_other x hx]]
  simp [vecToMatrix_matrixToVec]

end New.Parameters
