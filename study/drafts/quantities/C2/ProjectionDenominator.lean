/-
調査 2（定理 C の側）の案 4：射影の分母 `ClearsProjection`（と `Selmer.DenominatorLe`）を量にする。

何の案か
* いまの `D.ClearsProjection ι ϑ j β` は「作用素 `Λ ∈ End Z` があって、`|ι det Λ| ≥ exp(-(dim Z) r β)`、
  `Λ (pr y)` は、`ι` で整で偽の持ち上げに直交するすべての `y` について、`ι` で整」。存在を含む。
* 量：`Z`（持ち上げの空間）の中の二つの `𝒪_ι` 加群
    `M = pr (Λ_ι ∩ U)`（`Λ_ι` は `ι` で整な形式、`U` は偽の持ち上げの直交。`pr` は `Z` への直交射影）
    `N = Λ_ι ∩ Z`
  の相対的な位置 `relIndexNorm ι M N = sup {‖ι det Λ‖ : Λ ∈ End Z, Λ M ⊆ N}`。
* 使う側（`IsComparisonOperator.norm_padic_det_liftCompression_le`）は、易しい向きだけで足りる：
  `T N ⊆ M` なら `‖ι det T‖ · relIndexNorm ι M N ≤ 1`。上限が実現されるかは、要らない。
* 作る側（`Selmer.DenominatorLe.clearsProjection`）も、易しい向き：`Λ` があれば `‖ι det Λ‖ ≤ relIndexNorm`。

依存する既存の宣言
* `New.Data.ClearsProjection`、`New.Selmer.DenominatorLe`（`New/GoodTwists/Statement.lean`、
  `New/ThetaLift/Descent/FalseLifts.lean`）
* `New.Data.IsComparisonOperator.norm_padic_det_liftCompression_le`、`New.Data.norm_map_det_le_pow`、
  `New.DescentPair.exists_smul_mem_integralForm_maximal`（`New/LowerBound/ComparisonOperators/OperatorHeight.lean`）

コンパイルしていない。

`sorry` の所と理由
* `norm_det_mul_relIndexNorm_le_one`：`N` を保つ作用素の行列式が `ι` で整なこと。いまの証明は、固有値と
  `exists_smul_mem_integralForm_maximal` で示している（`N` が自由であることは使わない）。それを一般の形に写す。
* `relIndexNorm_eq`：`M`、`N` が同じ階数の自由な格子の時の等式。主張 A・B（前の調査）が要る。Lean に無い。

well-defined であること
* 値は `ℝ≥0∞`。`Λ = 0` があるので、上限を取る集合は空でない。`M` が `Z` を張り `N` が格子なら有限。
* 自分の議論（Lean に無い）：`U ⊇ Z` なので `M ⊇ N`。`Λ_ι ∩ U` は有限生成（主張 B）、`M` はその像で、
  有限生成でねじれが無く、自由、階数は `dim Z`。`N` も自由、階数は `dim Z`。だから `M = g N` と書けて、
  `relIndexNorm = ‖ι det g‖⁻¹`、上限は `Λ = g⁻¹` で実現される。`-log_p` は `M / N` の「長さ」
  `v(Fitt₀)` で、合同加群（congruence module）の大きさに当たる。
-/
import New.LowerBound.ComparisonOperators.OperatorHeight

open scoped ENNReal

namespace New

variable {Z : Type} [AddCommGroup Z] [Module ℂ Z] [Module.Finite ℂ Z]

/-- `Z` の中の二つの `𝒪_ι` 加群（ここでは集合で持つ）の相対的な位置。 -/
noncomputable def relIndexNorm (ι : PrimePadicIso) (M N : Set Z) : ℝ≥0∞ :=
  ⨆ (Λ : Module.End ℂ Z) (_ : ∀ x ∈ M, Λ x ∈ N), ‖ι.iso (LinearMap.det Λ)‖ₑ

/-- 作る側：`Λ` があれば、その行列式の大きさは量以下。 -/
lemma enorm_det_le_relIndexNorm (ι : PrimePadicIso) {M N : Set Z} {Λ : Module.End ℂ Z}
    (hΛ : ∀ x ∈ M, Λ x ∈ N) : ‖ι.iso (LinearMap.det Λ)‖ₑ ≤ relIndexNorm ι M N :=
  le_iSup₂ (f := fun (Λ : Module.End ℂ Z) (_ : ∀ x ∈ M, Λ x ∈ N) ↦ ‖ι.iso (LinearMap.det Λ)‖ₑ) Λ hΛ

/-- 使う側：`T` が `N` を `M` に写し、`N` を保つ作用素の行列式が `ι` で整なら、
`‖ι det T‖ · relIndexNorm ≤ 1`。 -/
lemma enorm_det_mul_relIndexNorm_le_one (ι : PrimePadicIso) {M N : Set Z} {T : Module.End ℂ Z}
    (hT : ∀ x ∈ N, T x ∈ M)
    (hN : ∀ A : Module.End ℂ Z, (∀ x ∈ N, A x ∈ N) → ‖ι.iso (LinearMap.det A)‖ ≤ 1) :
    ‖ι.iso (LinearMap.det T)‖ₑ * relIndexNorm ι M N ≤ 1 := by
  -- 各 `Λ` について `Λ ∘ T` は `N` を保つ。`det (Λ T) = det Λ · det T`。上限を取る。
  sorry

/-- 同じ階数の自由な格子の時の等式。`M = g N`（`b` は `N` の基底、`g b` は `M` の基底）。 -/
lemma relIndexNorm_eq (ι : PrimePadicIso) {M N : Set Z} {n : ℕ} (b : Module.Basis (Fin n) ℂ Z)
    (g : Module.End ℂ Z) (hg : IsUnit g)
    (hN : N = {x | ∀ i, ‖ι.iso (b.repr x i)‖ ≤ 1}) (hM : M = g '' N) :
    relIndexNorm ι M N = ‖ι.iso (LinearMap.det g)‖ₑ⁻¹ := by
  sorry

end New

/-
主張の書き換え（案）

  D.ClearsProjection ι ϑ j β
    ↦  ENNReal.ofReal (exp (-(finrank ℂ Z * (D.r * β)))) ≤ relIndexNorm ι (pr '' (Λ_ι ∩ U)) (Λ_ι ∩ Z)

`⟸` の向き（量から `Λ` を取り出す）は、上限が実現されること（`relIndexNorm_eq`）が要る。
流れの中では使わない：作る所は `enorm_det_le_relIndexNorm`、使う所は `enorm_det_mul_relIndexNorm_le_one`。
-/
