module

public import AutomorphicTheory.ThetaLift.Kernels.KernelGauge
public import AutomorphicTheory.AutomorphicForm.Weil.Unramified.SplitHecke

/-!
# Split Hecke operators on theta kernel data

## Relation to the literature

Source: variant of known.
-/

open AutomorphicForm MatrixAlgebra NumberFields SchurModule UnitaryGroups Weil

@[expose] public section


open Exchange

namespace ThetaLift.Kernel

open Finset NumberField

section Equivariance

variable {E n n' S : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    [AddCommGroup S] [Module ℂ S]
    {κ : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ}
    {K : Subgroup (Gf E n)} (k : Kernel n n' κ e e' K S)
    {w : FinPlace E} (hw : w.IsSplit) (i : ℕ)

/-- At a spherical datum, the action of the source group and the maximal compact target
group commutes with the split Hecke operator on the target action. -/
lemma omega_heckeSplit_eq {ψ : S}
    (h_spherical : ψ ∈ levelSpace (k.ω.comp (MonoidHom.inr (Gf E n) (Gf E n')))
      (maxCompactAt n' w))
    (a : Gf E n) {b : Gf E n'} (hb : b ∈ stdLevel E n') :
    k.ω (a, b) (heckeSplit (k.ω.comp (MonoidHom.inr (Gf E n) (Gf E n'))) hw i ψ) =
      heckeSplit (k.ω.comp (MonoidHom.inr (Gf E n) (Gf E n'))) hw i (k.ω (a, b) ψ) := by
  let ρ : Representation ℂ (Gf E n') S := k.ω.comp (MonoidHom.inr (Gf E n) (Gf E n'))
  calc
    _ = k.ω (a, 1) (ρ b (heckeSplit ρ hw i ψ)) := by simp [ρ, Kernel.omega_omega]
    _ = k.ω (a, 1) (heckeSplit ρ hw i (ρ b ψ)) := by
      rw [heckeSplit_comm_of_atPlace_mem hw i h_spherical (mem_stdLevel_iff.1 hb w)]
    _ = heckeSplit ρ hw i (k.ω (a, 1) (ρ b ψ)) :=
      map_heckeSplit hw i _ (by simp [ρ, Kernel.omega_omega])
    _ = _ := by simp [ρ, Kernel.omega_omega]

/-- Lifting with a fixed source form intertwines the split Hecke operators on the data and
on the lifted forms. -/
lemma lift_heckeSplit_eq [WeilData E] [IsLevel K] (ψ : S) (φ : AlgForm (E := E) n κ e) :
    k.lift (heckeSplit (k.ω.comp (MonoidHom.inr (Gf E n) (Gf E n'))) hw i ψ) φ =
      heckeSplit (algFormRep κ e') hw i (k.lift ψ φ) :=
  map_heckeSplit hw i (k.lift.flip φ) (by simp [← lift_equivariant _ 1])


/-- Every representative in the Hecke double coset contributes a translated datum.
If each contribution satisfies the same gauge bound, their sum does as well. -/
lemma omega_heckeSplit_mem_raises
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (g : Gf E n')
    {ψ : S} {d : Gf E n} {d' : Gf E n'} {c : ℝ}
    (h_raises : ∀ u ∈ basicDoubleCoset n' w i,
      k.ω (1, g * ofSplitPlace hw u) ψ ∈ k.raises d d' c) :
    k.ω (1, g) (heckeSplit (k.ω.comp (MonoidHom.inr (Gf E n) (Gf E n'))) hw i ψ) ∈
      k.raises d d' c := by
  classical
  let ρ : Representation ℂ (Gf E n') S := k.ω.comp (MonoidHom.inr (Gf E n) (Gf E n'))
  change k.ω (1, g) (heckeSplit ρ hw i ψ) ∈ k.raises d d' c
  rw [heckeSplit, heckeGL, heckeFun_eq_sum_toFinset (by simp), map_sum]
  refine sum_mem fun u hu ↦ ?_
  have hu_mem : u.out ∈ basicDoubleCoset n' w i := by simpa using hu
  simpa [ρ, Kernel.omega_omega, hu_mem] using h_raises u.out hu_mem

/-- A weighted sum of split Hecke operators on the target action of the kernel. -/
noncomputable def weightedHeckeSplit (orders : Finset ℕ) (coeff : ℕ → ℂ) : Module.End ℂ S :=
  ∑ i ∈ orders, coeff i • heckeSplit (k.ω.comp (MonoidHom.inr (Gf E n) (Gf E n'))) hw i

/-- Multiply the weighted target Hecke operators in the order specified by the list. -/
noncomputable def weightedHeckeSplitListProduct {J : Type*}
    (places : J → FinPlace E) (split : ∀ j, (places j).IsSplit)
    (orders : Finset ℕ) (coeff : J → ℕ → ℂ) (L : List J) : Module.End ℂ S :=
  (L.map fun j ↦ k.weightedHeckeSplit (split j) orders (coeff j)).prod

@[simp]
lemma weightedHeckeSplitListProduct_nil {J : Type*}
    (places : J → FinPlace E) (split : ∀ j, (places j).IsSplit)
    (orders : Finset ℕ) (coeff : J → ℕ → ℂ) :
    k.weightedHeckeSplitListProduct places split orders coeff [] = 1 := rfl

lemma weightedHeckeSplitListProduct_cons {J : Type*}
    (places : J → FinPlace E) (split : ∀ j, (places j).IsSplit)
    (orders : Finset ℕ) (coeff : J → ℕ → ℂ) (j : J) (L : List J) :
    k.weightedHeckeSplitListProduct places split orders coeff (j :: L) =
      k.weightedHeckeSplit (split j) orders (coeff j) *
        k.weightedHeckeSplitListProduct places split orders coeff L := rfl

end Equivariance

end ThetaLift.Kernel

end
