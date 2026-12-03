module

public import NumberTheory.NumberFields.ClassField.Places.DecompositionCompletion

/-! # The filter of most Frobenius elements -/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields

@[expose] public section

open Filter Topology

namespace NumberFields

variable (E : Type) [Field E] [EmbeddedNumberField E]

/-- The filter 'most Frobenii' on `NumberFields.FrobeniusDatum E`. A set `X` of data `(w, A, s)` belongs to
it if each nonempty open `V ⊆ Gal(Ω/E)` has a nonempty open part `O` such that, for almost all `w`,
`X` contains every datum `(w, A, s)` with `s ∈ O`. -/
def mostFrobenii : Filter (FrobeniusDatum E) where
  sets :=
    {X : Set (FrobeniusDatum E) |
      ∀ V : Set Gal(Ω/E), IsOpen V → V.Nonempty → ∃ O ⊆ V,
        IsOpen O ∧ O.Nonempty ∧
        ∀ᶠ w : FinPlace E in cofinite,
          ∀ (A : ClosurePlace) (s : Gal(Ω/E)) (hp : w.q.Prime) (hA : IsPlaceOver A w)
            (hs : IsFrob A w.q s⁻¹),
          s ∈ O →
          ⟨w, A, s, hp, hA, hs⟩ ∈ X}
  univ_sets V hV hV_ne := ⟨V, subset_rfl, hV, hV_ne, by simp⟩
  sets_of_superset hX hXY V hV hV_ne := by
    obtain ⟨O, hOV, hO, hO_ne, h_ev⟩ := hX V hV hV_ne
    exact ⟨O, hOV, hO, hO_ne, h_ev.mono fun w hw A s hp hA hs hsO ↦ hXY (hw A s hp hA hs hsO)⟩
  inter_sets hX hY V hV hV_ne := by
    -- shrink `V` twice: to `O` for the first set, then to `O'` inside `O` for the second
    obtain ⟨O, hOV, hO, hO_ne, hX_ev⟩ := hX V hV hV_ne
    obtain ⟨O', hO'O, hO', hO'_ne, hY_ev⟩ := hY O hO hO_ne
    refine ⟨O', hO'O.trans hOV, hO', hO'_ne, ?_⟩
    filter_upwards [hX_ev, hY_ev] with w hwX hwY A s hp hA hs hsO'
    exact ⟨hwX A s hp hA hs (hO'O hsO'), hwY A s hp hA hs hsO'⟩

variable {E}

/-- Along most Frobenius data the place leaves every finite set: a property of all but finitely
many places holds at the place of most Frobenius data. -/
lemma tendsto_place_mostFrobenii :
    Tendsto (fun x : FrobeniusDatum E ↦ x.place) (mostFrobenii E) cofinite := by
  -- any nonempty open set serves as its own small open set
  intro S hS V hV hV_ne
  refine ⟨V, subset_rfl, hV, hV_ne, ?_⟩
  filter_upwards [hS] with w hw A s hp hA hs _ using hw

/-- If `p` holds at all but finitely many places, and `p` at the place of a Frobenius datum
implies `q` of the datum, then `q` holds for most Frobenius data. When `q x` is `p x.place`, pass
`fun _ ↦ id` as `h_imp`. -/
lemma eventually_mostFrobenii {p : FinPlace E → Prop} {q : FrobeniusDatum E → Prop}
    (hp : ∀ᶠ w : FinPlace E in cofinite, p w) (h_imp : ∀ x : FrobeniusDatum E, p x.place → q x) :
    ∀ᶠ x : FrobeniusDatum E in mostFrobenii E, q x :=
  (tendsto_place_mostFrobenii.eventually hp).mono h_imp

end NumberFields
