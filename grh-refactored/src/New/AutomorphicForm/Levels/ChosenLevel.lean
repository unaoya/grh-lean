module

public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import New.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders

/-!
# The level at the chosen places and its stabilisers

The chosen level consists of elements reducing to the identity at the chosen places.
In bounded rank its stabilisers are trivial, and the stabiliser orders at integral levels
divide the chosen group order.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace AutomorphicForm

open Subgroup Function

/-- If the kernel level at the chosen places has trivial stabiliser at
`g`, reduction embeds the stabiliser at an integral level in the group
of residue matrices. -/
theorem card_classAut_dvd_card_reduceFamily_of_free
    {E n I : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {K : Subgroup (Gf E n)} (w : I → FinPlace E)
    (hK : K ≤ stdLevel E n) (g : Gf E n)
    (h_free : classAut stdRatPoints (levelOf (n := n) w ⊥) g = ⊥) :
    Nat.card (classAut stdRatPoints K g) ∣ Nat.card (∀ i : I, GL n (ResField (w i))) := by
  let conj : Gf E n →* Gf E n := (MulAut.conj g⁻¹).toMonoidHom
  have h_le : classAut stdRatPoints K g ≤ (stdLevel E n).comap conj :=
    inf_le_right.trans (comap_mono hK)
  let red : classAut stdRatPoints K g →* ∀ i : I, GL n (ResField (w i)) :=
    (stdLevel.reduceFamily w).comp ((conj.subgroupComap (stdLevel E n)).comp (inclusion h_le))
  have h_inj : Injective red := (injective_iff_map_eq_one red).2 fun ⟨γ, hγ_rat, hγ_K⟩ h_red ↦ by
    have h_mem : γ ∈ classAut stdRatPoints (levelOf (n := n) w ⊥) g :=
      ⟨hγ_rat, mem_levelOf.2 ⟨hK hγ_K, h_red⟩⟩
    exact Subtype.ext (by simpa [h_free] using h_mem)
  exact card_dvd_of_injective red h_inj

end AutomorphicForm

/-! ## Standard data -/

namespace New.Data

open Parameters Real Finset Subgroup Fintype Function Embedding

variable {P : Parameters} {D : Data P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n]
  [DecidableEq n]

/-- The elements of the finite adelic unitary group on the index set `n` that are integral and
reduce to `1` at every chosen place, that is, at every prime divisor of `D.piM`. -/
abbrev chosenLevel : Subgroup (Gf D.E n) := levelOf (n := n) (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ⊥

variable {K : Subgroup (Gf D.E n)}

/-- Let K be a subgroup of the integral points of the finite adelic unitary group on `n` whose
elements reduce to `1` at the chosen places above the prime `D.levelPrime i`. If `n` has at most
`4 * D.n D.m` elements, four times the rank of the last stage, the stabiliser of each coset gK in
the rational unitary group is trivial. -/
theorem classAut_eq_bot_of_le_levelOf_chosenPlace (i : Fin 2)
    (hK : K ≤ levelOf (n := n) (fun w : D.ChosenPlace i ↦ w.1) ⊥)
    (hn : Fintype.card n ≤ 4 * D.n D.m) (g : Gf D.E n) : classAut stdRatPoints K g = ⊥ := by
  refine classAut_eq_bot_of_sq_lt_common_residueCard Subtype.val_injective
    (D.card_chosenPlace i) (fun w ↦ D.q_eq_levelPrime w.property.right) ?_ hK g
  exact (by gcongr : (2 * Fintype.card n) ^ 2 ≤ (2 * (4 * D.n D.m)) ^ 2).trans_lt
    D.nat_lt_of_hasLogBound

/-- If n has at most `2 * D.n D.m` elements, every subgroup K of `New.Data.chosenLevel` is
sufficiently small: the stabiliser of each point gK in the rational unitary group is trivial. -/
lemma classAut_eq_bot_of_le_chosenLevel (hK : K ≤ D.chosenLevel)
    (hn : Fintype.card n ≤ 2 * D.n D.m) : ∀ g : Gf D.E n, classAut stdRatPoints K g = ⊥ := by
  have h_le : D.chosenLevel ≤ levelOf (n := n) (fun w : D.ChosenPlace 0 ↦ w.1) ⊥ := by
    intro k hk
    obtain ⟨hk_int, hk_red⟩ := mem_levelOf.1 hk
    exact mem_levelOf.2 ⟨hk_int, mem_bot.2 (funext fun w ↦ congrFun (mem_bot.1 hk_red) ⟨0, w⟩)⟩
  exact D.classAut_eq_bot_of_le_levelOf_chosenPlace 0 (hK.trans h_le) (by lia)

/-- For the standard definite hermitian space on an index set `n` with at most `2 * D.n D.m`
elements, a subgroup K of the stabiliser of the standard lattice and any finite adelic g, the
stabiliser of gK in the rational unitary group has order dividing `New.Data.chosenGroupOrder`.

A consequence of a unitary variant of Minkowski's lemma on integral matrices of finite order. -/
lemma card_classAut_dvd_chosenGroupOrder (hn : Fintype.card n ≤ 2 * D.n D.m)
    (hK : K ≤ stdLevel D.E n) (g : Gf D.E n) :
    Nat.card (classAut stdRatPoints K g) ∣ D.chosenGroupOrder := by
  have h_dvd := AutomorphicForm.card_classAut_dvd_card_reduceFamily_of_free
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) hK g
    (D.classAut_eq_bot_of_le_chosenLevel le_rfl hn g)
  have h_rank : 2 * D.n D.m ≤ D.r * D.t := D.nat_le_of_hasLogBound
  exact h_dvd.trans (D.card_GL_dvd_chosenGroupOrder (hn.trans h_rank))

end New.Data

end
