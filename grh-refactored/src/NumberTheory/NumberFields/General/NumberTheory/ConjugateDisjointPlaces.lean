module

public import NumberTheory.NumberFields.General.NumberTheory.FinitePlaces

/-! # Sets of finite places disjoint from their conjugates -/

open NumberField NumberFields

@[expose] public section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (S : Set (FinPlace E))

/-- The set S of finite places is disjoint from its complex conjugate: its places are not
self-conjugate, and it holds at most one place of each conjugate pair. -/
abbrev Set.IsConjDisjoint : Prop := Disjoint S (star ⁻¹' S)
