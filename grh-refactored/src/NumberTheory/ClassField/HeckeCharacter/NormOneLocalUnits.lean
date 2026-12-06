module

public import NumberTheory.ClassField.HeckeCharacter.Basic
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.LocalIdeleComponents

/-! # Base change of norm-one characters on local units -/

open ClassField NumberFields NumberField Finset Valued Complex OneMemClass

@[expose] public section


variable {E : Type*} [Field E] [CMType E]
  {w : FinPlace E} {μ : AutChar E} {e : InfinitePlace E → ℤ}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}

open ClassField.AutChar ClassField.AutChar.HasWeight in
/-- Let `μ` be an automorphic character of `U(1)(𝔸)` for the CM field `E`, of weight `e` with tame
part `ψ` (residue characters `ψ_w` with `μ u = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w)` for `u` with
integral finite part), and suppose `ψ` is trivial at the conjugate place `w̄` (`star w`). Let
`x ∈ E_w^×` be viewed as an idele at `w`, with `x` a local unit if `w` is split (`w̄ ≠ w`). Then
`x/x̄` has integral finite part, and the finite part of the base change `y ↦ μ(y/ȳ)` evaluated at
the finite idele `x` equals `ψ_w` of the finite part of `x/x̄` reduced mod `w`. -/
lemma _root_.ClassField.AutChar.HasWeight.exists_baseChange_finPart_locIdele (hμ : μ.HasWeight e ψ)
    (hψ : ψ (star w) = 1) (x : (LocField w)ˣ) (hx : w.IsSplit → v x.val = 1) :
    ∃ h_int : (divStar (locFullIdele w x) : 𝔸 E).snd ∈ Ô E,
      μ.baseChange.finPart (locIdele w x) =
        ψ w (reduceAt w ⟨(divStar (locFullIdele w x) : 𝔸 E).snd, h_int⟩) := by
  classical
  -- `x / x̄` has component `1` at infinity and at all finite places other than `w` and `w̄`.
  have h_val (y : (LocField w)ˣ) (u : FinPlace E) :
      v ((locFullIdele w y : 𝔸 E).snd u) = if u = w then v (y : LocField w) else 1 := by
    aesop (add simp locFullIdele)
  -- It is integral: the valuations cancel if `w̄ = w`, and `x` is a unit otherwise.
  have h_int : (divStar (locFullIdele w x) : 𝔸 E).snd ∈ Ô E := by
    suffices h_le : ∀ u : FinPlace E,
        (if star u = w then if u = w then 1 else (v (x : LocField w))⁻¹
          else if u = w then v (x : LocField w) else 1) ≤ 1 by
      simpa [mem_Ô, h_val, ← map_inv, coe_divStar] using h_le
    -- If `w` is split, `v x = 1` and every value is `1`. Otherwise `w̄ = w`, so `star u = w`
    -- exactly when `u = w`, and the two valuations cancel at `w`.
    intro u
    by_cases h_split : w.IsSplit
    · simp [hx h_split]
    · have h_star_w : star w = w := not_not.mp h_split
      have h_star_iff : star u = w ↔ u = w := by rw [← h_star_w, star_inj, h_star_w]
      by_cases hu_eq : u = w <;> simp [hu_eq, h_star_iff, h_star_w]
  -- In the product that gives `μ (x / x̄)`, only the factor at `w` is left.
  have h_inf : ∏ u : InfinitePlace E, (divStar (locFullIdele w x) : 𝔸 E).fst u ^ e u = 1 := by
    simp [locFullIdele, ← map_inv, coe_divStar]
  have h_fin (u : FinPlace E) (hu : u ≠ w) :
      ψ u (reduceAt u ⟨(divStar (locFullIdele w x) : 𝔸 E).snd, h_int⟩) = 1 := by
    obtain rfl | hu_ne_star := eq_or_ne u (star w)
    · -- `ψ` is trivial at `w̄`, and the reduction is a unit (`isUnit_reduceAt_unitary`)
      simp [hψ, MulChar.one_apply]
    · simp [reduceAt, locFullIdele, ← map_inv, ← one_def, hu, hu_ne_star, RingHom.codRestrict,
        coe_divStar, star_singleAdele]
  refine ⟨h_int, (hμ.apply_eq _ h_int).trans ?_⟩
  rw [h_inf, one_mul, finprod_eq_single _ w h_fin]

end
