/-
# 定理 B の側：`IsNearIsometry` と `IsSpread` を量で

何の案か：
  定理 B（`exists_few_translates_finrank_map_ge`）の仮定 `IsNearIsometry A ε`
  （∀ U, dim U − ε dim S ≤ ‖A pr_U‖²_HS）は、存在を含まない（∀ だけ）。量にすると
      defect(A) = tr((1 − A*A)₊) = （1 − A*A の正の固有値の和）
  で、`IsNearIsometry A ε ↔ defect(A) ≤ ε · dim S`。上限は `U` = 正の固有空間で実現される（Ky Fan）。
  `IsSpread B η`（∀ F, ∃ s, dim (B s)⁻¹F ≤ ((1+α)/2 + η) dim V）は ∀∃ で、
  量は `F` ごとの `min_s dim (B s)⁻¹ F`（Θ が有限なら実現される）。

依存する既存の宣言：
  * `New.IsNearIsometry`、`hilbertSchmidtNorm`、`orthoProj`（New/LinearAlgebra/HilbertSchmidt.lean:139）
  * `New.IsSpread`（New/LinearAlgebra/FewTranslates.lean:35）
  * Mathlib：`LinearMap.IsSymmetric.eigenvalues`

コンパイルしていない。`sorry` は「書いていない」。
-/
import New.LinearAlgebra.TheoremB

namespace New

open Module

variable {S T : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]

/-- `U` についての上限として定義した量（固有値を使わない形）：
`isometryDefect A = ⨆ U, (dim U − ‖A pr_U‖²)`。`U = ⊥` で `0` なので `≥ 0`、`≤ dim S` で有界。 -/
noncomputable def isometryDefect (A : S →ₗ[ℂ] T) : ℝ :=
  ⨆ U : Submodule ℂ S, ((finrank ℂ U : ℝ) - hilbertSchmidtNorm (A ∘ₗ orthoProj U) ^ 2)

/-- 述語は、量の不等式そのもの。 -/
lemma isNearIsometry_iff (A : S →ₗ[ℂ] T) (ε : ℝ) :
    IsNearIsometry A ε ↔ isometryDefect A ≤ ε * finrank ℂ S := by
  sorry -- `ciSup_le_iff`（有界性：各項 ≤ dim S）と移項

/-- 固有値での形：`isometryDefect A = Σ_i max(0, 1 − λ_i)`、`λ_i` は `A* A` の固有値。
（`dim U − ‖A pr_U‖² = tr((1 − A*A) pr_U)`、エルミート作用素 `H` の `sup_U tr(H pr_U)` は
正の固有値の和。）定理 B の証明には要らない。量の意味を言うだけ。 -/
lemma isometryDefect_eq_sum_eigenvalues (A : S →ₗ[ℂ] T) : True := by
  trivial -- 主張を書くには固有値の添字づけが要る。省いた

end New
