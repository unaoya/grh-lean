module

public import New.UpperBound.Objects.SplitLevel
public import New.UpperBound.Objects.SplitLevelFacts

/-!
# Ideles for the chosen places

Chosen local uniformisers define the ideles attached to the chosen places and the split squarefree idele at `D.piN`.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Ideal Seesaw

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}

/-- A finite idele that generates the ideal `(π̄₀ π̄₁)` and is `1` away from the chosen places;
see `valued_chosenIdele` and `chosenIdele_apply_of_not_isChosen`. The ideal is a modulus because
the conjugate of a chosen place is not chosen. -/
def chosenIdele : (𝔸f D.E)ˣ :=
  Modulus.generator
    { ideal := span {D.piM}
      ne_bot := by simp
      not_le_star := by simpa [IsChosen] using fun _ ↦ IsChosen.not_star }

/-- The order of `chosenIdele` at `w` is the multiplicity of `w` in the ideal `(π̄₀ π̄₁)`, where
`π̄₀ π̄₁` is `D.piM`. -/
lemma valued_chosenIdele (w : FinPlace D.E) :
    Valued.v (D.chosenIdele.val w) = .exp (-multiplicity w.asIdeal (span {D.piM})) :=
  Modulus.valued_generator _ w

lemma chosenIdele_apply_of_not_isChosen (hw : ¬D.IsChosen w) : D.chosenIdele.val w = 1 := by
  have h_not_le : ¬span {D.piM} ≤ w.asIdeal := by rwa [span_singleton_le_iff_mem]
  exact (Modulus.generator_spec _).right.left w h_not_le

/-- The finite idele α/β, with α the idele of the Weil data (`New.WeilData`) and β the
conjugate of `chosenIdele`, which generates the ideal (π₀π₁); it generates the fractional ideal
𝔞 = 𝔞₀/π₀π₁, where 𝔞₀ is the ideal of α. -/
def ideleA : (𝔸f D.E)ˣ := WeilData.α / star D.chosenIdele

/-- The principal finite idele of E given by the nonzero element π. -/
def piNIdele : (𝔸f D.E)ˣ := principalIdele (Units.mk0 D.piN (by simp) : D.Eˣ)

/-- The principal idele of `π` satisfies `N = π π̄`, is a uniformiser at the places `D.piNPlaces`
that divide `π` and a unit elsewhere, and no place of `D.piNPlaces` has its conjugate there. -/
lemma isSplitSquarefree_piNIdele : IsSplitSquarefree D.piNPlaces D.N D.piNIdele := by
  refine ⟨?_, fun w ↦ ?_, D.isSplitLevel_piNPlaces.star_notMem⟩
  · simp [piNIdele, ← map_mul, ← coe_star_ringOfIntegers, piN_mul_star]
  · have h_val : Valued.v (D.piNIdele.val w) = w.intValuation D.piN :=
      v_algebraMap_eq_intValuation _
    rw [h_val]
    split_ifs with hw
    · exact D.intValuation_piN (by simpa [piNPlaces] using hw)
    · simpa [piNPlaces] using hw

end New.Data

end
