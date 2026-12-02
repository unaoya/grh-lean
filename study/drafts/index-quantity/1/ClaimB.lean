/-
# 主張 B：付値環の上で、O^N と部分空間の共通部分は、自由な直和因子（案）

何の案か
  付値整域 O（離散でなくてよい）、分数体 K の上で、O^N ∩ V（V は K^N の n 次元の部分空間）が
  階数 n の自由加群で直和因子であること。行列の形と、加群の形の二つ。

コンパイルしていない。名前・引数の順・型クラスの細部は、確かめていない。参考の材料。

依存する既存の宣言（読んで確かめた主張）
  * `New.IsValuationPair.exists_isPrimitiveMatrix_mul`
      Lib/General/LinearAlgebra/HermiteForm.lean:178
      （X : n × k、左逆あり → ∃ b : GL k A、X * b は R に成分を持ち、R に成分を持つ左逆を持つ）
  * `New.isValuationPair_valuationSubring`（体 F の `ValuationSubring` は valuation pair）
      Lib/General/LinearAlgebra/ValuationPairBasics.lean:22
  * `New.IsPrimitiveMatrix`  Lib/General/LinearAlgebra/IntegralLattices.lean:511
  * `New.IsValuationPair.hermite`  Lib/General/LinearAlgebra/HermiteForm.lean:134
  * Mathlib：`Module.Flat.flat_iff_torsion_eq_bot_of_isBezout`（RingTheory/Flat/TorsionFree.lean:93）、
    `ValuationRing → IsBezout` の instance（RingTheory/Valuation/ValuationRing.lean:381）、
    `Module.free_of_flat_of_isLocalRing`（RingTheory/LocalRing/Module.lean:299）

`sorry` の所と理由
  * `claimB_matrix`：Lib の補題の言い換えだけ。転置と `HasLeftInv` の形を合わせる作業が残る。
  * `free_of_finite_of_torsionFree`：Mathlib の三つをつなぐだけ（数行のはず）。
  * `claimB_module`：数学は下の注釈のとおり。Lean では書いていない。
-/
import Lib.General.LinearAlgebra.HermiteForm
import Lib.General.LinearAlgebra.ValuationPairBasics

namespace New.IndexDraft

open Matrix

/-- 主張 B（行列の形）。体 F の付値部分環 O。一次独立な n 個のベクトル（N × n の行列 X の列、
左逆を持つ）について、b ∈ GL_n(F) があって、X * b の列は O^N の直和因子 O^N ∩ col(X) の基底。
「直和因子」は、O に成分を持つ左逆 L（L * (X * b) = 1）があること。 -/
theorem claimB_matrix {F N n : Type*} [Field F] (O : ValuationSubring F)
    [Fintype N] [DecidableEq N] [Fintype n] [DecidableEq n]
    (X : Matrix N n F) (hX : ∃ L : Matrix n N F, L * X = 1) :
    ∃ b : GL n F, IsPrimitiveMatrix O.toSubring (X * b.val) := by
  -- `(isValuationPair_valuationSubring O).exists_isPrimitiveMatrix_mul hX` の第二成分
  sorry

/-- 有限生成でねじれのない加群は、付値整域の上で自由。 -/
theorem free_of_finite_of_torsionFree {O M : Type*} [CommRing O] [IsDomain O] [ValuationRing O]
    [AddCommGroup M] [Module O M] [Module.Finite O M] [Module.IsTorsionFree O M] :
    Module.Free O M := by
  -- ValuationRing → IsBezout、IsBezout + ねじれなし → Flat、局所環で有限生成 + Flat → Free
  sorry

/-- 主張 B（加群の形）。O^N ∩ V は有限生成で自由、O^N の中に補空間を持つ。
証明：O^N / (O^N ∩ V) は F^N / V に入るのでねじれが無く、有限生成。だから自由で、完全列が分裂する。
O^N ∩ V は O^N の商なので有限生成、ねじれが無いので自由。階数は dim V（F を掛けると V）。 -/
theorem claimB_module {F N : Type*} [Field F] (O : ValuationSubring F) [Fintype N]
    (V : Submodule F (N → F)) :
    let Λ : Submodule O (N → F) := Submodule.span O (Set.range fun i : N ↦ Pi.single i (1 : F))
    Module.Free O ↥(Λ ⊓ V.restrictScalars O) ∧
      ∃ C : Submodule O (N → F), (Λ ⊓ V.restrictScalars O) ⊔ C = Λ ∧
        (Λ ⊓ V.restrictScalars O) ⊓ C = ⊥ := by
  sorry

end New.IndexDraft
