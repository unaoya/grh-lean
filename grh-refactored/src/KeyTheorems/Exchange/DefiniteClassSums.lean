module

public import KeyTheorems.Exchange.DefiniteSpace.DeterminantKernels
public import KeyTheorems.Exchange.DefiniteSpace.DeterminantCircleMeans
public import KeyTheorems.Exchange.DefiniteSpace.DeterminantClassSumMatching
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.LevelForms
public import Representations.SchurModule.YoungDiagram.General.DeterminantProducts.TwoSidedSubstitution
public import KeyTheorems.Exchange.MatchedFunctions.MatchingPartners

/-!
# Class sums of theta kernels on definite spaces

The class-sum exchange and its equal-rank specialization.

## Relation to the literature

Source: new. The class-sum exchange on definite spaces, shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Weil

open ThetaLift

open Exchange

open Exchange Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

noncomputable section

section ExplicitMatching

open MeasureTheory WeilData Fock Fintype Space NumberField Rows

namespace Exchange
open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

variable {E : Type} [Field E] [CMType E] [WeilData E] {n m a b p l : Type}
  [Fintype n] [DecidableEq n] [Fintype m] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype p] [DecidableEq p] [Fintype l] [DecidableEq l]

/-- Exchange a multiple of the class sum for `I_a` with the integral over `[U(V')]`.
The ranks are `n = m + l = b + a`, `m = p + a`, `b = p + l`, `a = b + 2*gap`, and
`2*l + 2 ≤ n`. The spaces `W` and `V'` each have `l` negative signs, and `I_a` is positive
definite. The orderings `σW`, `f`, `σ`, and `e` have the same roles as in
`exists_twistedClassSum_comparison`. The finite sets `ι τ` index the determinants at the infinite
places, and `η` gives a `p × m` matrix for each of them.

There is a positive real scale `K` and a determinant comparison coefficient `κ`. Each character
`α` of weight `l - card (ι τ)` tame for `(𝔪, χ)` has a nonzero coefficient `ζ` with
`‖ζ‖² = K * lValueProd 𝔪.places ν gap`, where `ν = α⁻¹ υ ^ (b + gap)` and `υ = upsilonU1`.
The L-value product is `(∏_{w ∣ 𝔪} Nw) ^ (gap ^ 2) * ∏_{1 ≤ z ≤ gap} |L^S(z, ν)| ^ 2`, where
`L^S` omits the places of `𝔪` and their conjugates. For functions `Φ` and `Ψ` matched for
`χ⁻¹`, the coefficient `κ / ζ` times the class sum over `U(I_a)` of the kernel of `(W, I_a)`
equals the integral over `U(V')` of the kernel of `(V', W)`. The character `β`
changes the determinant factor at the point of the common space. The former norm constant is
`‖κ‖ ^ 2 / K`. -/
lemma exists_classSum_eq_thetaIntegral_up_to_scale {s : n → ℤˣ} (W : Space E n s) (f : p ⊕ l ≃ b)
    (V' : Space E b (blockSigns f)) (σ : b ⊕ a ≃ n) (e : p ⊕ a ≃ m) (σW : m ⊕ l ≃ n)
    (hj : s = blockSigns σW) {gap : ℕ} (hd : card a = card b + 2 * gap) (hn : 2 * card l + 2 ≤ card n)
    (ι : InfinitePlace E → Type) [∀ τ : InfinitePlace E, Fintype (ι τ)] :
    ∃ K > (0 : ℝ), ∃ κ : ℂ,
      ∀ {𝔪 : Modulus E} {α : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ},
      IsTameFor 𝔪 α (fun τ : InfinitePlace E ↦ card l - card (ι τ)) χ →
      ∃ ζ : ℂ, ζ ≠ 0 ∧
        ‖ζ‖ ^ 2 = K * lValueProd 𝔪.places (α⁻¹ * upsilonU1 ^ (card b + gap)) gap ∧
        ∀ (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ)
          {Φ : Matrix a n 𝔪.ResidueRing → ℂ} {Ψ : Matrix n b 𝔪.ResidueRing → ℂ},
            AreMatched ⊤ σ χ⁻¹ Φ Ψ →
          ∀ (β : AutChar E) (g : G E s),
          (κ / ζ) * stdClassSum (stdLevel E a) (fun h : Gf E a ↦
              modKernelStdSpace W α β 𝔪 Φ (renameRowsCols id (σW ∘ Sum.inl) (stackedDetProd e η)) g
                h) =
            ∫ x : G E (blockSigns f),
              modKernel V' W (α / β) α 𝔪 Ψ (signedBlockDeterminantPoly f σW η) x g ∂V'.quotMeasure := by
  -- Apply `exists_twistedClassSum_comparison` to `α₀ = α / υ ^ l`. The character `β`
  -- multiplies both kernels by the same factor at `g`. Divide by the nonzero `c₀`.
  classical
  subst hj
  have h_card : card n = card b + card a := by rw [← card_congr σ, card_sum]
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, card b + gap = s₀ + card l := ⟨card b + gap - card l, by omega⟩
  obtain ⟨K, hK, v, -, -, h_data⟩ :=
    exists_twistedClassSum_comparison σW W f V' σ e hd (s₀ := s₀) (by omega) (by omega) ι
  let κ := determinantCircleCoefficient σW e ι (fun τ ↦ card l - card (ι τ)) v
  refine ⟨K, hK, κ, fun {𝔪 α χ} hα ↦ ?_⟩
  obtain ⟨α₀, rfl⟩ : ∃ α₀, α = upsilonU1 ^ card l * α₀ := ⟨_, (mul_inv_cancel_left _ α).symm⟩
  have h_tame : IsTameFor 𝔪 α₀ (fun τ : InfinitePlace E ↦ -card (ι τ)) χ := by
    -- Multiplying `α` by `υ ^ (-l)` lowers its weight by `l` and leaves the tame part.
    simpa [Pi.add_def, sub_add_eq_add_sub, zpow_neg, mul_comm (upsilonU1 ^ card l) α₀] using
      hα.mul (hasWeight_upsilonU1_zpow (-card l))
  obtain ⟨c₀, hc₀_ne, hc₀_norm, hc₀⟩ := h_data h_tame
  have h_char : (upsilonU1 ^ card l * α₀)⁻¹ * upsilonU1 ^ (card b + gap) =
      (α₀ / upsilonU1 ^ s₀)⁻¹ := by
    rw [hs₀, pow_add, inv_div, mul_inv, mul_comm (upsilonU1 ^ s₀), mul_mul_mul_comm,
      inv_mul_cancel, one_mul, div_eq_inv_mul]
  refine ⟨c₀, hc₀_ne, by rw [h_char, hc₀_norm], fun η Φ Ψ h_matched β g ↦ ?_⟩
  have h_left (Q : MvPolynomial (InfinitePlace E × a × n) ℂ) (h : Gf E a) :
      modKernelStdSpace W (upsilonU1 ^ card l * α₀) β 𝔪 Φ Q g h =
        (β.val g.det : ℂ)⁻¹ *
          modKernelStdSpace W (upsilonU1 ^ card l * α₀) 1 𝔪 Φ Q g h := by
    simpa [div_eq_mul_inv] using
      modKernel_twist W (stdSpace E a) (upsilonU1 ^ card l * α₀) 1 𝔪 1 β Φ Q g (1, h)
  have h_right (Q : MvPolynomial (InfinitePlace E × n × b) ℂ) (x : G E (blockSigns f)) :
      modKernel V' W (upsilonU1 ^ card l * α₀ / β) (upsilonU1 ^ card l * α₀) 𝔪 Ψ Q x g =
        (β.val g.det : ℂ)⁻¹ *
          modKernel V' W (upsilonU1 ^ card l * α₀) (upsilonU1 ^ card l * α₀) 𝔪 Ψ Q x g := by
    simpa [div_eq_mul_inv] using
      modKernel_twist V' W (upsilonU1 ^ card l * α₀) (upsilonU1 ^ card l * α₀) 𝔪 β⁻¹ 1 Ψ Q x g
  simp only [h_left, h_right, ← mul_classSum, integral_const_mul]
  calc
    _ = (β.val g.det : ℂ)⁻¹ / c₀ * (κ * stdClassSum (stdLevel E a) fun h : Gf E a ↦
          modKernelStdSpace W (upsilonU1 ^ card l * α₀) 1 𝔪 Φ
            (renameRowsCols id (σW ∘ Sum.inl) (stackedDetProd e η)) g h) := by ring
    _ = (β.val g.det : ℂ)⁻¹ / c₀ * (c₀ * ∫ x : G E (blockSigns f),
          modKernel V' W (upsilonU1 ^ card l * α₀) (upsilonU1 ^ card l * α₀) 𝔪 Ψ
            (signedBlockDeterminantPoly f σW η) x g ∂V'.quotMeasure) := by
      rw [hc₀ η g Φ Ψ h_matched]
    _ = _ := by field_simp

end Exchange

end ExplicitMatching

namespace Exchange
open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange UnitaryGroups.Exchange Weil.Exchange

section Carrier

open Matrix MeasureTheory WeilData Rows Space Pi
open NumberField (InfinitePlace)

variable (E : Type) [Field E] [CMType E] [WeilData E]

/-- The reciprocal of the determinant-kernel class sum evaluated at the identity. This is the
normalizing coefficient in `exists_pos_stdDetClassSumReciprocal_spec`. -/
noncomputable def stdDetClassSumReciprocal {m : ℕ} (k : InfinitePlace E → ℕ)
    {𝔪 : Modulus E} (α : AutChar E) (χ : MulChar 𝔪.ResidueRing ℂ) : ℂ :=
  (stdClassSum (stdLevel E (Fin m))
    (modKernelStdSpace (stdSpace E (Fin m)) α α 𝔪
      (fun x : Matrix (Fin m) (Fin m) 𝔪.ResidueRing ↦ χ x.det)
      (∏ τ : InfinitePlace E, variableMinor τ id id ^ k τ) 1))⁻¹

/-- Normalization of the standard class sum in positive even rank. Let `E` be a CM field,
let `m = 2e > 0`, and fix exponents `k τ` at the infinite
places `τ`. Formerly `exists_mul_stdClassSum_modKernelStdSpace_eq_one`.
For fixed `m` and `k`, the positive constant `C` serves for every modulus and tame datum.
For a character `α` of weight `-k` tame for `(𝔪, χ)`, the coefficient `γ` equals the reciprocal of
the class sum at the identity (`stdDetClassSumReciprocal`). It satisfies (a)
`‖γ‖ ^ 2 = C / lValueProd 𝔪.places (α⁻¹ υ ^ e) e`, and (b) `γ
Σ_h θ_{α,α}[χ ∘ det, ∏_τ det (y_τ) ^ k τ](g, h) = 1` for all `g` in `G E 1`, the adelic unitary
group of the standard definite space `I_m = stdSpace E (Fin m)`. The kernel `θ = modKernelStdSpace`
is the theta kernel of `I_m` with itself, `y_τ` is the `m × m` matrix of variables at `τ`, and
`Σ_h = stdClassSum` is the sum, with weights `1 / #Aut`, over the double cosets of the rational
points and `stdLevel`, the stabilizer of the standard lattice. -/
lemma exists_pos_stdDetClassSumReciprocal_spec {m : ℕ} [NeZero m] (hm_even : Even m)
    (k : InfinitePlace E → ℕ) :
    ∃ C > (0 : ℝ), ∀ {𝔪 : Modulus E} {α : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ},
      IsTameFor 𝔪 α (fun τ : InfinitePlace E ↦ -k τ) χ →
        let γ := stdDetClassSumReciprocal E (m := m) k α χ
        -- (a)
        ‖γ‖ ^ 2 = C / lValueProd 𝔪.places (α⁻¹ * upsilonU1 ^ (m / 2)) (m / 2) ∧
        -- (b)
        ∀ g : G E 1, γ * stdClassSum (stdLevel E (Fin m))
          (modKernelStdSpace (stdSpace E (Fin m)) α α 𝔪
            (fun x : Matrix (Fin m) (Fin m) 𝔪.ResidueRing ↦ χ x.det)
            (∏ τ : InfinitePlace E, variableMinor τ id id ^ k τ) g) = 1 := by
  -- `exists_classSum_eq_thetaIntegral_up_to_scale` equates a multiple of the class sum of the
  -- kernel of `(W, I_m)` with an integral of the kernel of `(V', W)`. For `W = I_m` and `V' = 0`
  -- the data `χ ∘ det` and `1` are matched functions, and the integral is `1`.
  obtain ⟨K, hK, κ, h_match⟩ :=
    exists_classSum_eq_thetaIntegral_up_to_scale (stdSpace E (Fin m)) (.sumEmpty Empty Empty)
      (stdSpace E Empty)
      (.emptySum Empty (Fin m)) (.emptySum Empty (Fin m)) (.sumEmpty (Fin m) Empty) rfl (gap := m / 2)
      (by grind [Fintype.card_fin, Fintype.card_empty])
      (by grind [Fintype.card_fin, Fintype.card_empty, NeZero]) fun τ : InfinitePlace E ↦ Fin (k τ)
  have h_eval {𝔪 : Modulus E} {α : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ}
      (h_tame : IsTameFor 𝔪 α (fun τ : InfinitePlace E ↦ -k τ) χ) :
      ∃ ζ : ℂ, ‖ζ‖ ^ 2 = K * lValueProd 𝔪.places (α⁻¹ * upsilonU1 ^ (m / 2)) (m / 2) ∧
        ∀ g : G E 1, (κ / ζ) * stdClassSum (stdLevel E (Fin m))
          (modKernelStdSpace (stdSpace E (Fin m)) α α 𝔪
            (fun x : Matrix (Fin m) (Fin m) 𝔪.ResidueRing ↦ χ x.det)
            (∏ τ : InfinitePlace E, variableMinor τ id id ^ k τ) g) = 1 := by
    obtain ⟨ζ, -, h_norm, h_sum⟩ := h_match (α := α) (χ := χ) (by simpa using h_tame)
    refine ⟨ζ, by simpa using h_norm, fun g ↦ ?_⟩
    have h_sum' := h_sum 0 (areMatched_det_one _ χ) α g
    have h_integral := integral_modKernel_signedBlockDeterminantPoly_eq_char_of_isEmpty
      (stdSpace E (Fin m)) (.sumEmpty Empty Empty) (stdSpace E Empty) (.sumEmpty (Fin m) Empty)
      (𝔪 := 𝔪) (α / α) α (ι := fun τ ↦ Fin (k τ)) 0 g
    rw [renameRowsCols_stackedDetProd_emptyRows (a := Fin m) k, h_integral] at h_sum'
    have h_col : (⇑(Equiv.emptySum Empty (Fin m)) ∘ Sum.inr) = id := rfl
    simpa [h_col] using h_sum'
  by_cases h_exists : ∃ (𝔪 : Modulus E) (α : AutChar E) (χ : MulChar 𝔪.ResidueRing ℂ),
      IsTameFor 𝔪 α (fun τ : InfinitePlace E ↦ -k τ) χ
  · obtain ⟨𝔪, α, χ, h_tame⟩ := h_exists
    obtain ⟨ζ, -, h_sum⟩ := h_eval h_tame
    have hκ : κ ≠ 0 := by
      intro hκ
      simpa [hκ] using h_sum 1
    refine ⟨‖κ‖ ^ 2 / K, div_pos (pow_pos (norm_pos_iff.2 hκ) _) hK, fun {𝔪 α χ} h_tame ↦ ?_⟩
    obtain ⟨ζ, h_norm, h_sum⟩ := h_eval h_tame
    have hγ : κ / ζ = stdDetClassSumReciprocal E (m := m) k α χ :=
      eq_inv_of_mul_eq_one_left (h_sum 1)
    refine ⟨?_, fun g ↦ ?_⟩
    · rw [← hγ, norm_div, div_pow, h_norm, div_div]
    · rw [← hγ]
      exact h_sum g
  · exact ⟨K, hK, fun {𝔪 α χ} h_tame ↦ (h_exists ⟨𝔪, α, χ, h_tame⟩).elim⟩

end Carrier

end Exchange

end
