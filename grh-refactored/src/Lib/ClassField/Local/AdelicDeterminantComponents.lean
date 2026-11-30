module

public import Lib.ClassField.Local.AdelesAtPlaces

/-! # Components of the adelic determinant -/

@[expose] public section

namespace New

open Matrix NumberField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-- For g in the finite adelic unitary group, the determinant of the element (1, g) of G, as an
adele of norm one. -/
@[simp]
noncomputable abbrev detFin (s : n → ℤˣ) (g : Gf E n) : unitary (𝔸 E) := G.det (s := s) (1, g)

variable (g : G E s)

@[simp↓]
lemma G.det_snd : (g.det : 𝔸 E).2 = (g.2 : Matrix n n (𝔸f E)).det :=
  RingHom.map_det (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)) g.adeleMatrix

/-- The infinite component of `det g` is, at each infinite place `w`, the determinant of the
component of `g` at `w`. -/
@[simp↓]
lemma det_fst : (g.det : 𝔸 E).1 =
    fun w : NumberField.InfinitePlace E ↦ ((g.1 w : GL n ℂ) : Matrix n n ℂ).det :=
  funext fun w ↦ (evalInf w).map_det g.adeleMatrix

end New

end
