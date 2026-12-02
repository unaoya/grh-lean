/-
案（調査 2）：主張 B。付値環 𝒪（離散でなくてよい）の上で、𝒪^N と n 次元の部分空間 V の共通部分は、
階数 n の自由加群で、直和因子。

* コンパイルしていない。名前・引数の順・暗黙の引数は、確かめていない。別の担当が書く時の材料。
* 依存する既存の宣言（grh-snapshot）：
  - `New.IsValuationPair`、`New.isValuationPair_valuationSubring`
      （Lib/General/LinearAlgebra/ValuationPairBasics.lean:17、:22）
  - `New.IsValuationPair.hermite`（Lib/General/LinearAlgebra/HermiteForm.lean:134）
      n × k の行列 y（成分は体 A）は y = U_ι * D、U ∈ GL_n(R)、D は k × k、D = (U⁻¹ y) の ι の行。
  - `New.IsValuationPair.exists_isPrimitiveMatrix_mul`（同 :178）
      X が左逆を持てば、b ∈ GL_k(A) があって X * b は R 上で原始的（成分が整、整な左逆を持つ）。
  - `New.intGL`、`New.IsPrimitiveMatrix`、`New.HasLeftInv`（Lib。定義の場所は確かめていない）
  - Mathlib の別の道：`Module.Flat.flat_iff_torsion_eq_bot_of_isBezout`
      （Mathlib/RingTheory/Flat/TorsionFree.lean:93）と `Module.free_of_flat_of_isLocalRing`
      （Mathlib/RingTheory/LocalRing/Module.lean:299）。有限生成でねじれのない加群は自由。
* `sorry` の所：下の二つの補題の証明。理由：既存の補題の組み合わせで出るはずだが、書いて確かめていない。

数学の証明（行列の形）：V の基底を列に並べた N × n の行列 X（階数 n、左逆を持つ）に
`exists_isPrimitiveMatrix_mul` を当てると、b ∈ GL_n(K) があって Q := X b は成分が 𝒪 に入り、
整な左逆 R（R Q = 1）を持つ。すると
  V ∩ 𝒪^N = Q 𝒪^n
（⊇ は明らか。⊆：x = Q c ∈ 𝒪^N なら c = R x ∈ 𝒪^n）。Q の列が基底（R Q = 1 から一次独立）。
直和因子：𝒪^N = Q 𝒪^n ⊕ ker R（x = Q R x + (x − Q R x)）。
-/
import Lib.General.LinearAlgebra.HermiteForm
import Lib.General.LinearAlgebra.ValuationPairBasics

namespace New

open Matrix

variable {K : Type*} [Field K] (O : ValuationSubring K)
  {N n : Type*} [Fintype N] [DecidableEq N] [Fintype n] [DecidableEq n]

/-- 主張 B（行列の形）。X は N × n、左逆を持つ（列が一次独立）。このとき、成分が 𝒪 に入る Q と
整な R があって、R Q = 1、Q = X b（b は可逆）、そして「X の列の張る空間の、成分が整なベクトル」は、
ちょうど Q の列の 𝒪 係数の一次結合。 -/
lemma exists_primitive_basis_of_colSpace_inf_integers
    {X : Matrix N n K} (hX : ∃ L : Matrix n N K, L * X = 1) :
    ∃ (Q : Matrix N n K) (R : Matrix n N K) (b : GL n K),
      (∀ i j, Q i j ∈ O) ∧ (∀ i j, R i j ∈ O) ∧ R * Q = 1 ∧ Q = X * b.val ∧
      ∀ c : n → K, (∀ i, (X *ᵥ c) i ∈ O) ↔ ∀ j, (b⁻¹.val *ᵥ c) j ∈ O := by
  -- `(isValuationPair_valuationSubring O).exists_isPrimitiveMatrix_mul hX` から b、Q := X b、R。
  -- 最後の同値：X c = Q (b⁻¹ c)。⇐ は Q が整。⇒ は b⁻¹ c = R (X c)。
  sorry

/-- 主張 B（加群の形）。有限階数の自由な 𝒪 加群 Λ（体 K 上の空間 W の中の格子）と、
K 部分空間 V について、Λ ∩ V は自由で、Λ の直和因子。 -/
lemma free_inf_and_isCompl
    {W : Type*} [AddCommGroup W] [Module K W] [Module O W] [IsScalarTower O K W]
    (Λ : Submodule O W) [Module.Free O Λ] [Module.Finite O Λ] (V : Submodule K W) :
    Module.Free O (Λ ⊓ V.restrictScalars O : Submodule O W) ∧
      ∃ C : Submodule O W, C ≤ Λ ∧ (Λ ⊓ V.restrictScalars O) ⊔ C = Λ ∧
        Disjoint (Λ ⊓ V.restrictScalars O) C := by
  -- 道 1：Λ の基底で座標を取り、上の行列の形に帰着。C は ker R に当たる。
  -- 道 2：Λ/(Λ ∩ V) は W/V に埋め込まれるので、ねじれが無く、有限生成。
  --   付値環はベズー：`flat_iff_torsion_eq_bot_of_isBezout` で平坦、局所環：
  --   `free_of_flat_of_isLocalRing` で自由。完全列が分裂して、Λ ∩ V は直和因子、有限生成、自由。
  sorry

end New
