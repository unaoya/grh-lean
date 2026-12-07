module

public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IwasawaDecomposition
public import NumberTheory.NumberFields.Adelic.Adeles.AdelicPairSplitCore
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteAlgorithm
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.Landherr
public import Foundations.LinearAlgebra.General.LinearAlgebra.PolarDecomposition
public import Foundations.LinearAlgebra.General.LinearAlgebra.Eigenvalues
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting

section IwasawaDecomposition

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

section MaximalCompact

variable (E : Type*) {n : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Fintype n]
  [DecidableEq n] (s : n → ℤˣ)

variable {E s}

end MaximalCompact

section SplittingExists

open Matrix ComplexOrder Exchange Fintype

namespace UnitaryGroups

section OrderedHyperbolicSigns

variable {n p : Type*} [Fintype n] [Fintype p]

end OrderedHyperbolicSigns

end UnitaryGroups

end SplittingExists

namespace UnitaryGroups.Space.Splitting

open Matrix WeilData ComplexOrder G

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n n₀ p : Type _} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {W : Space E n s} {W₀ : Space E n₀ s₀}
  (H : W.Splitting W₀ p)

/-- The Iwasawa decomposition place by place. Every `g` has a right translate `g * κ`, with `κ` in
the maximal compact subgroup, that acts on the isotropic frame k by a matrix `b` (`H.ActsOnFrame`:
g κ k = k b) that is block triangular for the weights `wt`, where `κ` is trivial at every infinite
and every finite place at which `g` is trivial (`atPlace w` is the component at `w`). -/
lemma exists_mem_maxCompact_actsOnFrame_and_eq_one (g : G E s) (wt : p → ℕ) :
    ∃ κ ∈ maxCompact E s, ∃ b : GL p (𝔸 E),
      b.val.BlockTriangular wt ∧
      H.ActsOnFrame (g * κ) b.val ∧
      (∀ w : NumberField.InfinitePlace E, g.fst w = 1 → κ.fst w = 1) ∧
      ∀ w : FinPlace E, g.snd.atPlace w = 1 → κ.snd.atPlace w = 1 := by
  -- Replace the components of `κ` and `b` by `1` at the places where `g` is trivial; the adele `e`
  -- is `0` at these places and `1` at the others.
  classical
  obtain ⟨κ, ⟨hκ_inf, hκ_fin⟩, b, hb, h_frame⟩ := H.exists_mem_maxCompact_actsOnFrame g wt
  let S : Set (FinPlace E) := {w : FinPlace E | g.snd.atPlace w ≠ 1}
  have hS (w : FinPlace E) : w ∈ S.conjClosure ↔ g.snd.atPlace w ≠ 1 := by
    simp [S, Gf.atPlace_star_eq_one_iff]
  let e : 𝔸 E := (fun w ↦ if g.fst w = 1 then 0 else 1, idem S.conjClosure)
  have he : IsIdempotentElem e :=
    Prod.ext (funext fun w ↦ by simp [e]) (idem_mul_self S.conjClosure)
  let κ' : G E s := (fun w ↦ if g.fst w = 1 then 1 else κ.fst w, Gf.componentOn n S κ.snd)
  have hκ' : κ' ∈ maxCompact E s :=
    ⟨fun w hw ↦ by simpa [κ', ite_mem] using fun _ ↦ hκ_inf w hw,
                     Gf.componentOn_mem_stdLevel hκ_fin⟩
  have h_mat : (g * κ').adeleMatrix = e • (g * κ).adeleMatrix + (1 - e) • 1 := by
    ext i j : 1
    refine Prod.ext (funext fun w ↦ ?_) ?_
    · by_cases hw : g.fst w = 1 <;>
        simp [e, κ', hw, Matrix.one_apply, apply_ite Prod.fst, ite_apply, -G.adeleMatrix_mul]
    · have h_fin : (g * κ').snd = Gf.componentOn n S (g * κ).snd := by
        refine Gf.ext fun w ↦ ?_
        by_cases hw : g.snd.atPlace w = 1 <;> simp [κ', hS, hw]
      have h_component : (Gf.componentOn n S (g * κ).snd).val.val =
          idem S.conjClosure • (g * κ).snd.val.val + (1 - idem S.conjClosure) • 1 := rfl
      rw [G.adeleMatrix_snd, h_fin, h_component]
      simp [e, Matrix.one_apply, apply_ite Prod.snd, -G.adeleMatrix_mul]
  have h_cut : (cutGL he b).val = e • b.val + (1 - e) • 1 := rfl
  refine ⟨κ', hκ', cutGL he b, fun i j hij ↦ ?_, ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · simp [h_cut, hb hij, ne_of_apply_ne wt hij.ne']
  · rw [ActsOnFrame, h_mat, h_cut, Matrix.add_mul, Matrix.smul_mul, h_frame]
    simp [Matrix.mul_add]
  · simp [κ', hw]
  · simp [κ', hS, hw]

end UnitaryGroups.Space.Splitting

end
end

end IwasawaDecomposition
