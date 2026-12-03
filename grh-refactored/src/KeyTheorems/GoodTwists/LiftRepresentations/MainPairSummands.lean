module

public import KeyTheorems.GoodTwists.LiftRepresentations.RowsFromEigensystems

/-!
# The trivial representation in rank one

## Relation to the literature

Source: new. The trivial representation in rank one as a main summand for the descent pairs of this
proof.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open New Selmer Submodule Data GaloisRep Polynomial Multiset Finset Real

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer in
/-- A descent pair `O` consists of the data of a theta lift from a hermitian space `W` to one of
rank `#n`: a finite set of level places, a character of `U(1)` with its weight and tame part, and
the weight of the forms. Here `W` has rank one (index type `Unit`), and `O.ChosenIndex` indexes the
chosen places of `O`. The label of each chosen place, a polynomial over its residue field, is taken
to be `X - 1`. Then the trivial `p`-adic representation of rank one satisfies `IsRepOfType`: it is
conjugate self-dual with the parameter `1`, meets the local conditions of `IsConjSelfDualOfLevel` at
all finite places (the level is `∅`) with the single jump `0` at each embedding of `E` in `ℂ`, and
inertia at each chosen place acts through the root of the label. -/
lemma GoodTwists.Selmer.isRepOfType_one {E : Type} [Field E] [CMType E] [WeilData E]
    [EmbeddedNumberField E] {p : ℕ} [ThePrime p] [PadicIso p]
    {n : Type} [Fintype n] [DecidableEq n] (ramifiedPlaces : Set (FinPlace E))
    (O : DescentPair E Unit n) :
    IsRepOfType ramifiedPlaces O (Fintype.card Unit) (fun _ : E →+* ℂ ↦ {0})
      (fun _ : O.ChosenIndex ↦ Polynomial.X - 1) ∅ (1 : GalRep p E Unit) := by
  -- the local clauses are those of the trivial character
  have h_loc (A : ClosurePlace) : IsFiniteTypeAt (1 : GalRep p E Unit) A ∧
      HasJumpsAt (1 : GalRep p E Unit) A (fun _ : E →+* ℂ ↦ {0}) ∧
      ∀ s : Gal(Ω/E), PolyKillsAt (1 : GalRep p E Unit) A s (Polynomial.X - 1) := by
    simpa using
      localConditions_char_of_finite_image_inertia (E := E) (A := A) (μ := 1) (m := Unit)
        continuous_one (by simp)
  have h_kills A := (h_loc A).2.2
  refine
    { continuous := continuous_one
      nondeg := by simp +contextual [IsTraceNondeg, Matrix.trace, ← Matrix.ext_iff]
      trace_conj := by simp
      local_conditions v _ A _ :=
        ⟨(h_loc A).1, (h_loc A).2.1, fun _ ↦ isGoodAt_iff.2 ⟨(h_loc A).1, fun s _ ↦ h_kills A s⟩⟩
      labelled i A s a _ := ?_ }
  -- the only root of the label `X - 1` is `1`
  rw [← C_1, aroots_X_sub_C]
  simpa using h_kills A s
