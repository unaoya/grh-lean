module

public import AutomorphicTheory.AutomorphicForm.General.IntegralAsCosetSum
public import Representations.UnitaryGroups.Weil.Periods.LatticeBounds

/-!
# Integral cuts for bounded Bessel orbits

A finite set of level classes is used to turn a Bessel integral into a weighted
sum. The lattice stabiliser in the finite Bessel group permutes the cut.
The cover multiplicities control the denominator of each weight.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm NumberFields UnitaryGroups Weil

@[expose] public section


open Exchange

namespace UnitaryGroups.Grading

open AutomorphicForm.Seesaw Gf IsTopologicalGroup MulAction

variable {E ι X : Type} [Field E] [CMType E] [WeilData E]
    [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {ε : ι → ℤˣ} {V : Space E ι ε} {N : E} {s : ℕ}

/-- An integral cut modulo `J` for the bounded finite Bessel orbits of `Y`.
The modulus is the set of places `Q`, and `a` is the finite idele in the lattice
bounds. The former name `IsStageCut` referred to restricting the integral in a
single stage to a finite set of classes. -/
structure IsIntegralBoundedOrbitCover (Y : Grading V N X s) (J : Subgroup (Gf E ι))
    (Q : Finset (FinPlace E)) (a : (𝔸f E)ˣ) (k : ℕ) (T : Finset (Gf E ι ⧸ J)) : Prop where
  /-- The lattice stabiliser in the Bessel group permutes the cut. -/
  mem_iff_smul_mem : ∀ p : Y.besselFin, ↑p ∈ stdLevel E ι →
    ∀ c : Gf E ι ⧸ J, c ∈ T ↔ p • c ∈ T
  /-- The representatives are integral away from places dividing the modulus norm. -/
  integral : ∀ x : Gf E ι, ↑x ∈ T →
    x ∈ localLevel ι {w : FinPlace E | ↑(∏ v ∈ Q, v.q) ∉ w.asIdeal}
  /-- On the cut the multiplicity divides a specified power of the modulus norm. -/
  multiplicity_dvd_explicit_pow : ∀ x : Gf E ι, ↑x ∈ T →
    coverMultiplicity Y.besselFin (stdLevel E ι) T x ∣
      (∏ v ∈ Q, v.q) ^ divisorPowerExponent (coverMultiplicity Y.besselFin (stdLevel E ι) T x)
  /-- Every bounded Bessel orbit has positive cover multiplicity. -/
  ne_zero_of_hasBoundedOrbit : ∀ x : Gf E ι, Y.HasBoundedOrbit a.val k x →
    coverMultiplicity Y.besselFin (stdLevel E ι) T x ≠ 0

open scoped Pointwise in
omit [Fintype X] in
/-- A finite cut exists for bounded Bessel orbits when the level is integral
and for each point integral off the modulus some power of the modulus norm
sends the conjugated level into the lattice stabiliser. -/
theorem exists_integralBoundedOrbitCover (Y : Grading V N X s)
    (J : Subgroup (Gf E ι)) [IsLevel J] (hJ : J ≤ stdLevel E ι)
    (Q : Finset (FinPlace E)) (a : (𝔸f E)ˣ) (k : ℕ)
    (hUnit : ∀ w : FinPlace E, w ∉ Q → Valued.v (a.val w) = 1)
    (hNorm : ∀ w : FinPlace E, w ∈ Q ∨ star w ∈ Q → ↑(∏ v ∈ Q, v.q) ∈ w.asIdeal)
    (hPower : ∀ x : Gf E ι, (∀ w : FinPlace E, ¬(w ∈ Q ∨ star w ∈ Q) →
      x.atPlace w ∈ localIntGL ι w) →
      ∃ e : ℕ, ∀ u ∈ J, (x * u * x⁻¹) ^ (∏ v ∈ Q, v.q) ^ e ∈ stdLevel E ι) :
    ∃ T, Y.IsIntegralBoundedOrbitCover J Q a k T := by
  obtain ⟨C, hC_finite, hC_supp, hC_meets⟩ :=
    Y.exists_finite_representatives (Q := (Q : Set (FinPlace E))) a k hUnit
  let A := stdLevel E ι
  let S := Y.besselFin
  let classes := QuotientGroup.mk (s := J) '' (C * (A : Set (Gf E ι)))
  obtain ⟨R, hR, h_reps⟩ := Set.exists_subset_bijOn classes (orbit S)
  have h_off : ∀ x ∈ C * (A : Set (Gf E ι)), ∀ w : FinPlace E,
      ¬(w ∈ Q ∨ star w ∈ Q) → x.atPlace w ∈ localIntGL ι w := by
    rintro _ ⟨c, hc, z, hz, rfl⟩ w hw
    obtain ⟨hw, hw_star⟩ := not_or.1 hw
    simp [mem_supportedOn.1 (hC_supp hc) w hw hw_star, mem_stdLevel_iff.1 hz]
  have h_compact := hC_finite.isCompact.mul (isCompact_stdLevel (E := E) (n := ι))
  obtain ⟨h_stable, h_integral, h_dvd⟩ :=
    coverCut_spec (S := S) (q := ∏ v ∈ Q, v.q)
      (B := localLevel ι {w : FinPlace E | ↑(∏ v ∈ Q, v.q) ∉ w.asIdeal})
      hJ h_compact hR h_reps (fun _ hx ↦ mem_localLevel.2 fun w _ ↦ mem_stdLevel_iff.1 hx w)
      (fun x hx ↦ ⟨fun w hw ↦ h_off x hx w (fun hwQ ↦ hw (hNorm w hwQ)),
        hPower x (h_off x hx)⟩) hC_meets
  refine ⟨_, h_stable, h_integral, fun x hx ↦ h_dvd x (.inl hx), fun x hx ↦ ?_⟩
  exact ne_zero_of_dvd_ne_zero (pow_ne_zero _ (by simp [Finset.prod_eq_zero_iff])) (h_dvd x (.inr hx))

end UnitaryGroups.Grading

namespace ThetaLift.Seesaw

/-- The finite class cuts at the positive stages of an adelic lift, taken
modulo the actual level subgroup of each stage. -/
abbrev PositiveStageCuts {E : Type} [Field E] [CMType E]
    {I : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (J : ∀ j, Subgroup (Gf E (I j))) (m : ℕ) :=
  ∀ (j : ℕ), j + 1 ≤ m → Finset (Gf E (I (j + 1)) ⧸ J (j + 1))

end ThetaLift.Seesaw

end
