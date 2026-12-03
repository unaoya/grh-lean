module

public import AutomorphicTheory.Weil.Construction.VacuumProjections
public import New.ThetaLift.UpperRow.ColumnLiftData

/-!
# Admissible translations and their support

An admissible translation stays integral after scaling at the specified places.
Keeping its components at the primes dividing `D.M * q` leaves its lift data unchanged.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open Finset Parameters Space

variable {P : Parameters} (D : Data P)

/-- Let x be an admissible tuple of translations for q (the `x_j` become integral at the places
prime to q after multiplication by the image of `New.Data.piMBar`), and S a set of places such that
at each w in S, q is not in w, and δ is `New.Data.piMBar` or the conjugate of w is not chosen. Then
x_j lies in `integralAfter δ S`. -/
lemma mem_integralAfter_of_mem_admissibleTranslations {q : ℕ} {x : D.Translations} {j : ℕ}
    {δ : NumberField.RingOfIntegers P.K}
    {S : FinPlace (P.E D.towerExp) → Prop} (hx : x ∈ D.admissibleTranslations q)
    (hS : ∀ w : FinPlace D.E, S w → ↑q ∉ w.asIdeal ∧ (δ = D.piMBar ∨ ¬D.IsChosen (star w))) :
    x j ∈ integralAfter δ S := by
  intro i w hw
  obtain ⟨hq, hδ⟩ := hS w hw
  -- `star piM * x j i` is integral at `w`, and `star piM` is the image of `piMBar`, so it is
  -- enough that `δ * x j i` is at most as large at `w`
  refine (hx j i w hq).trans' ?_
  have h_coe (y : NumberField.RingOfIntegers P.K) : algebraMap P.K D.E y = (algebraMap
      (NumberField.RingOfIntegers P.K) (NumberField.RingOfIntegers D.E) y : D.E) := rfl
  rcases hδ with rfl | not_chosen
  · simp [h_coe]
  -- if `star w` is not chosen, `piMBar` is a unit at `w`, while `δ` is integral
  have h_unit : w.valuation D.E
      (algebraMap (NumberField.RingOfIntegers P.K) (NumberField.RingOfIntegers D.E) D.piMBar : D.E)
        =
        1 := w.valuation_eq_one_iff_notMem.2 (by simpa [IsChosen] using not_chosen)
  simpa [h_unit, h_coe] using mul_le_of_le_one_left' (w.valuation_le_one
    (algebraMap (NumberField.RingOfIntegers P.K) (NumberField.RingOfIntegers D.E) δ))

/-- Keep the components of a translation at the primes dividing `M q`. -/
def restrictTranslation (q : ℕ) (x : D.Translations) : D.Translations :=
  fun j ↦ idem {w : FinPlace D.E | ↑(D.M * q) ∈ w.asIdeal} • x j

/-- If `x` lies in `D.admissibleTranslations q`, then some `x'` in `D.admissibleTranslations q` that
vanishes at all places prime to `D.M * q` (where `D.M = p₀ p₁`) has the same data:
`D.translateDatum x = D.translateDatum x'`. -/
lemma restrictTranslation_spec {q : ℕ} {x : D.Translations}
    (hx : x ∈ D.admissibleTranslations q) :
    D.restrictTranslation q x ∈ D.admissibleTranslations q ∩ D.supportedTranslations (D.M * q) ∧
      D.translateDatum x = D.translateDatum (D.restrictTranslation q x) := by
  -- The part of `x` at the places prime to `M * q` is integral and fixes the vacuum, so it can
  -- be dropped.
  let S : Set (FinPlace D.E) := {w | ↑(D.M * q) ∈ w.asIdeal}
  rw [show D.restrictTranslation q x = fun j ↦ idem S • x j from rfl]
  refine ⟨⟨fun j i w hw ↦ ?_,
    fun j i w (hw : w ∉ S) ↦ by simp [hw]⟩, funext fun j ↦ ?_⟩
  · by_cases h_mem : w ∈ S
    · simpa [h_mem] using hx j i w hw
    · simp [h_mem]
  -- the hypothesis of `mem_integralAfter_of_mem_admissibleTranslations` for `δ = 1`; outside `S`,
  -- both `q` and `M = piM * star piM` are units
  have h_unit_outside (w : FinPlace D.E) (hw : w ∈ Sᶜ) :
      ↑q ∉ w.asIdeal ∧ (1 = D.piMBar ∨ ¬D.IsChosen (star w)) := by
    simp_all [S, ← piM_mul_star, IsChosen, w.2.mul_mem_iff_mem_or_mem]
  have h_int : idem Sᶜ • x j ∈ stdLattice D.E (D.X (j + 1) × D.X j) := fun i ↦
    idem_mul_mem_Ô.2 fun w hw ↦ by simpa using D.mem_integralAfter_of_mem_admissibleTranslations hx
                                     h_unit_outside i w hw
  -- The set `S` is stable under conjugation, so the two parts compose with no phase.
  have h_orth : star (idem Sᶜ : 𝔸f D.E) * idem S = 0 := by
    ext w
    by_cases h_mem : w ∈ S <;> simp_all [S, star_idem]
  -- The two parts of `x j` add up to `x j`, and the integral part fixes the vacuum.
  have h_comp := (D.homX j).finHeisenbergOp_finHeisenbergOp (x := idem S • x j) (y := idem Sᶜ • x j)
    (f := (D.homX j).vacElem)
  rw [finHeisenbergOp_vacElem h_int, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, h_orth,
    ← add_smul, idem_compl, add_sub_cancel, one_smul] at h_comp
  have h_datum : (D.homX j).finHeisenbergOp (x j) (D.homX j).vacElem =
      (D.homX j).finHeisenbergOp (idem S • x j) (D.homX j).vacElem := by simpa using h_comp.symm
  ext1
  simp [translateDatum, Parameters.intVacuum, h_datum]

/-- Let S be a set of finite places, and let x_j be integral at the places of `Set.conjClosure S`,
those in S and their conjugates. Then the datum of x at j, the integral vacuum of the space
Hom(X_j, X_{j+1}) (`homX j`) translated by x_j, is fixed by `projOn (homX j) S`. This operator is
the mean, over integral vectors y, of the Heisenberg translations by the part of y at S and the
conjugate places. -/
lemma projOn_translateDatum {x : D.Translations} {j : ℕ} {S : Set (FinPlace (P.E D.towerExp))}
    (h_int : x j ∈ integralAfter 1 (· ∈ Set.conjClosure S)) :
    projOn (homX j) S (D.translateDatum x j).val = (D.translateDatum x j).val := by
  simp_all [translateDatum, projOn_finHeisenbergOp, intVacuum, mem_integralBox, idem_mul_mem_Ô,
    integralAfter]

end New.Data

end
