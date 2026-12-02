/-
# 案 α：座標つきの格子と、小行列式の最大。途中の段の規則 R1〜R7

何の案か：
  格子を「単射な座標 c : W → (J → ℂ) で、Λ = c⁻¹(O_ι^J)」として持ち（前の調査 2 の `LatticeCoord`）、
  族 w の量 N_Λ(w) = max_I ‖ι det (c(w_i)_j)_{i, j∈I}‖ を定義する。存在を含まない。
  この量だけで、定理 A(b) の途中の段（定数倍、ブロック、整な写像、部分格子、グラム行列式）の規則を
  不等式として述べる。前の調査の案（study/drafts/index-quantity/2/IndexQuantity.lean）が R1・R2 と
  定義を書いているので、ここは R3〜R7 と、余長を同じ量で書くこと（`colengthNorm`）が新しい所。

依存する既存の宣言：
  * `New.PrimePadicIso`、`PrimePadicIso.integers`（New/Lattice/TwistedLatticeIndex.lean、Heights.lean）
  * `New.det_mul_eq_sum_minors`（コーシー・ビネ。Lib/General/MatrixMinors/MinorProducts.lean:345）
  * `New.norm_det_mul_det_gram_mul_det_le_one`（Lib/General/MatrixMinors/GramDeterminant.lean:81）
  * Mathlib：`Matrix.det_fromBlocks_zero₂₁`、`Matrix.det_mul`、`IsUltrametricDist`

コンパイルしていない。`sorry` の所は、紙の証明の筋を注釈に書いた。
-/
import New.Lattice.TwistedLatticeIndex
import Lib.General.MatrixMinors.MinorProducts

namespace New

open Matrix Finset
open scoped NNReal

variable (ι : PrimePadicIso)

/-- `n × J` 行列の、`n` 次の小行列式の ι でのノルムの最大。`n > #J` なら `0`。 -/
noncomputable def minorNorm {n : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (G : Matrix (Fin n) J ℂ) : ℝ≥0 :=
  (univ : Finset (Fin n ↪ J)).sup fun e ↦ ‖ι.iso (G.submatrix id e).det‖₊

/-- 座標つきの格子。`coord` は単射な ℂ 線形写像で、`Λ` は座標が全部 ι で整なベクトルの全体。
`Λ` の自由性も、`coord` の全射性も仮定しない。 -/
structure LatticeCoord {W : Type} [AddCommGroup W] [Module ℂ W]
    (Λ : Submodule ι.integers W) where
  Index : Type
  [fintype : Fintype Index]
  [decEq : DecidableEq Index]
  coord : W →ₗ[ℂ] Index → ℂ
  injective : Function.Injective coord
  mem_iff (φ : W) : φ ∈ Λ ↔ ∀ j, ‖ι.iso (coord φ j)‖ ≤ 1

attribute [instance] LatticeCoord.fintype LatticeCoord.decEq

namespace LatticeCoord

variable {ι} {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {Λ : Submodule ι.integers W} {Λ' : Submodule ι.integers W'}

/-- 量 `N_Λ(w)`：座標の行列の、`n` 次の小行列式の最大。一次独立でない族では `0`。
well-defined（座標の取り方によらない）は `indexNorm_eq`（R1 と R2 から）。 -/
noncomputable def indexNorm (c : LatticeCoord ι Λ) {n : ℕ} (w : Fin n → W) : ℝ≥0 :=
  minorNorm ι (of fun i j ↦ c.coord (w i) j)

/-- **R1（易しい向き）。** `u • w ⊆ Λ` なら `‖ι det u‖ · N_Λ(w) ≤ 1`。一次独立は要らない。
証明：`(u C)_I = u · C_I`、`det` の乗法性、整な行列の行列式は整。 -/
lemma norm_det_mul_indexNorm_le_one (c : LatticeCoord ι Λ) {n : ℕ} {w : Fin n → W}
    {u : Matrix (Fin n) (Fin n) ℂ} (hu : ∀ i, ∑ k, u i k • w k ∈ Λ) :
    ‖ι.iso u.det‖₊ * c.indexNorm w ≤ 1 := by
  sorry

/-- **R2（実現）。** 一次独立な族では、最大の小行列 `C_I` の逆行列 `u` が `u • w ⊆ Λ` を満たし、
`‖ι det u‖ · N_Λ(w) = 1`（クラメルの公式：`u C` の成分は、小行列式の比）。 -/
lemma exists_matrix (c : LatticeCoord ι Λ) {n : ℕ} {w : Fin n → W} (hw : LinearIndependent ℂ w) :
    ∃ u : Matrix (Fin n) (Fin n) ℂ,
      (∀ i, ∑ k, u i k • w k ∈ Λ) ∧ ‖ι.iso u.det‖₊ * c.indexNorm w = 1 := by
  sorry

/-- 座標の取り方によらない（R1 と R2）。 -/
lemma indexNorm_eq (c c' : LatticeCoord ι Λ) {n : ℕ} (w : Fin n → W) :
    c.indexNorm w = c'.indexNorm w := by
  sorry -- 一次独立でなければ両辺 0。一次独立なら R2 を c に、R1 を c' に（と、その逆）

/-- **R3（定数倍）。** `N_Λ(a • w) = ‖ι a‖^n · N_Λ(w)`。等式。
いまの `IndexAtLe.signedIndexAtLe_of_zpow_smul` に当たる。 -/
lemma indexNorm_smul (c : LatticeCoord ι Λ) {n : ℕ} (a : ℂ) (w : Fin n → W) :
    c.indexNorm (fun i ↦ a • w i) = ‖ι.iso a‖₊ ^ n * c.indexNorm w := by
  sorry -- 小行列式は行について斉次

/-- **R3'（行列を掛ける）。** `N_Λ(u • w) = ‖ι det u‖ · N_Λ(w)`。等式。 -/
lemma indexNorm_matrix_smul (c : LatticeCoord ι Λ) {n : ℕ} (u : Matrix (Fin n) (Fin n) ℂ)
    (w : Fin n → W) :
    c.indexNorm (fun i ↦ ∑ k, u i k • w k) = ‖ι.iso u.det‖₊ * c.indexNorm w := by
  sorry

/-- **R3''（整な族）。** `w ⊆ Λ` なら `N_Λ(w) ≤ 1`。 -/
lemma indexNorm_le_one (c : LatticeCoord ι Λ) {n : ℕ} {w : Fin n → W} (hw : ∀ i, w i ∈ Λ) :
    c.indexNorm w ≤ 1 := by
  sorry -- 整な成分の行列式は整（超距離）

/-- **R4（ブロック）。** `N_Λ(w ⊔ w') ≤ N_Λ(w) · N_Λ(w')`。不等式（等号は一般に成り立たない）。
証明の道は二つ：(a) ラプラス展開（上の n 行について）と超距離。(b) R2 で u、u' を取り、
`fromBlocks u 0 0 u'` に R1（一次独立でない時は左辺が 0）。(b) は今の `IndexAtLe.sumElim` と同じ中身。
いまの `indexAtLe_card_mul` は、これを `#t` 回使う帰納法。 -/
lemma indexNorm_sumElim_le (c : LatticeCoord ι Λ) {n n' : ℕ} (w : Fin n → W) (w' : Fin n' → W) :
    c.indexNorm (Sum.elim w w' ∘ finSumFinEquiv.symm) ≤ c.indexNorm w * c.indexNorm w' := by
  sorry

/-- **R5（整な写像）。** `f(Λ) ⊆ Λ'` なら `N_{Λ'}(f ∘ w) ≤ N_Λ(w)`。
証明：`f ∘ w` が一次独立でなければ左辺 0。一次独立なら `w` も一次独立で、R2 の `u` を `f ∘ w` に R1。
小行列式だけで証明するには、`c' ∘ f = F ∘ c` の行列 `F` を整に取る必要があり、
`c` が全射でないと「主張 B」（直和因子）が要る。R1・R2 を経由する方が短い。 -/
lemma indexNorm_map_le (c : LatticeCoord ι Λ) (c' : LatticeCoord ι Λ') (f : W →ₗ[ℂ] W')
    (hf : ∀ φ ∈ Λ, f φ ∈ Λ') {n : ℕ} (w : Fin n → W) :
    c'.indexNorm (f ∘ w) ≤ c.indexNorm w := by
  sorry

/-- 二つの座標を並べると、共通部分の座標になる（`Sum` で添字を並べる）。
逆像 `Λ'.comap f` の座標は `c' ∘ f`（`f` が単射の時）か、`c` と並べたもの。 -/
def inf (c : LatticeCoord ι Λ) {Λ₂ : Submodule ι.integers W} (c₂ : LatticeCoord ι Λ₂) :
    LatticeCoord ι (Λ ⊓ Λ₂) where
  Index := c.Index ⊕ c₂.Index
  coord := sorry -- `LinearMap.pi (Sum.elim …)`：φ ↦ Sum.elim (c.coord φ) (c₂.coord φ)
  injective := sorry
  mem_iff := sorry

/-- 余長を、同じ量で書く：`M` が基底 `b` を持つ時、
`colengthNorm = N_{M ⊓ N}(b) = p^{colen(M, N)} ≥ 1`。
`M ⊓ N` の座標 `cMN` を与える（`N` の座標があれば `inf` で作れる）。存在を含まない。
`M ⊓ N` が自由で `M ⊓ N = g M` なら `‖ι det g‖⁻¹` に等しい（R2）。 -/
noncomputable def colengthNorm {M N : Submodule ι.integers W} (cMN : LatticeCoord ι (M ⊓ N))
    {d : ℕ} (b : Fin d → W) : ℝ≥0 :=
  cMN.indexNorm b

/-- **R6（部分格子）。** `M` が座標 `cM`（全単射：`b` が双対の基底）を持ち、`cMN` が `M ⊓ N` の座標で
`cM` を含む（`inf` で作ったもの）なら、どの族 `w` についても
`N_{M ⊓ N}(w) ≤ N_M(w) · colengthNorm`。
とくに `w ⊆ M` なら `N_{M⊓N}(w) ≤ p^{colen(M,N)}`。いまの
`indexAtLe_of_colengthDvd`＋`ColengthDvd.of_det_dvd` に当たる。
証明（紙）：`c_{MN}(w) = C_w · H`、`H = [1 | G₀]`（`C_w = c_M(w)` は n×d、`G₀ = c_N(b)` は d×J_N）。
コーシー・ビネで、`C_w H` の `n` 次の小行列式は `Σ_T det (C_w)_T · det H_{T,I}`。
`H_{T,I}` は、`I` が `T` の外の単位列を含めば 0。含まなければ、`T` の外の単位列を足した d 次の小行列式に
（符号を除いて）等しい。だから `‖det H_{T,I}‖ ≤ max ‖H の d 次の小行列式‖ = N_{M⊓N}(b)`。
スミス標準形もヤコビの恒等式も要らない。 -/
lemma indexNorm_inf_le {M N : Submodule ι.integers W} (cM : LatticeCoord ι M)
    (cN : LatticeCoord ι N) {d : ℕ} (b : Fin d → W) (e : Fin d ≃ cM.Index)
    -- `b` は `cM` の双対の基底：`cM.coord (b k) = Pi.single (e k) 1`、かつ `cM.coord` は全射
    (hb : ∀ k, cM.coord (b k) = Pi.single (e k) 1) (h_surj : Function.Surjective cM.coord)
    {n : ℕ} (w : Fin n → W) :
    (cM.inf cN).indexNorm w ≤ cM.indexNorm w * (cM.inf cN).indexNorm b := by
  sorry

/-- **R6'（生成元で与えた部分格子）。** `N ⊇ B • b`（`B` は成分が整な d×d 行列、`det B ≠ 0`）なら
`colengthNorm ≤ ‖ι det B‖⁻¹`。R1 に `u = B` を当てるだけ。
`N = Y M + p^j M` の時は、`[A | p^j]` の d 次の小行列 `B` を選ぶ（`TruncatedColength.lean`）。 -/
lemma colengthNorm_le_of_matrix {M N : Submodule ι.integers W} (cMN : LatticeCoord ι (M ⊓ N))
    {d : ℕ} {b : Fin d → W} {B : Matrix (Fin d) (Fin d) ℂ}
    (hB : ∀ i, ∑ k, B i k • b k ∈ M ⊓ N) (h_det : B.det ≠ 0) :
    colengthNorm cMN b ≤ ‖ι.iso B.det‖₊⁻¹ := by
  sorry

end LatticeCoord

/-! ### R7：グラム行列式（積公式の補題が使う形） -/

namespace TwistedLattice

open InnerProductSpace

variable {V T : Type} [AddCommGroup V] [Module ℂ V] [One T] (L : TwistedLattice V T)

/-- **R7。** ひねり `ξ` が `p` で許される時、`ι` と `ῑ` の格子の座標 `c`、`c'` について
`‖ι det Gram(Θ_ξ w)‖ ≤ N_{Λ_{ξ,ῑ}}(Θ_ξ w) · N_{Λ_{ξ,ι}}(Θ_ξ w)`。
量だけの不等式。一次独立でなければ両辺 0。一次独立なら R2 の `u`、`u'` を、いまの
`norm_det_mul_det_gram_le_one` に入れる。
（両方の座標が全単射なら、`Gram = conj(C') P Cᵀ`、`P` は整、とコーシー・ビネ二回でも出る。） -/
lemma norm_det_gram_le_indexNorm_mul {ι : PrimePadicIso} {ξ : T} (hξ : L.IsAllowed ι.prime ξ)
    (c : LatticeCoord ι (L.lattice ξ ι)) (c' : LatticeCoord ι.conj (L.lattice ξ ι.conj))
    {n : ℕ} (w : Fin n → V) :
    ‖ι.iso (gram ℂ (L.lift ξ ∘ w)).det‖₊ ≤
      c'.indexNorm (L.lift ξ ∘ w) * c.indexNorm (L.lift ξ ∘ w) := by
  sorry

/-- 積公式の補題の段 3 を、量だけで書いたもの：
`‖ι(|γ|^{2n'} Gram(Θ_ξ(y ⊔ z)))‖ ≤ N_{ῑ}(Θ_ξ y) · N_ι(Θ_ξ y)`（`γ Θ_ξ z` が `ι`、`ῑ` で整の時）。
R7、R4、R3''、R3 の合成。行列 `u` は主張にも証明の表にも出ない。
いまの `norm_pow_mul_det_gram_le_of_complex_matrix` を置き換える。 -/
lemma norm_pow_mul_det_gram_le_indexNorm_mul {ι : PrimePadicIso} {ξ : T}
    (hξ : L.IsAllowed ι.prime ξ)
    (c : LatticeCoord ι (L.lattice ξ ι)) (c' : LatticeCoord ι.conj (L.lattice ξ ι.conj))
    {n n' : ℕ} (y : Fin n → V) (z : Fin n' → V) {γ : ℂ}
    (hz : ∀ i, γ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz' : ∀ i, γ • L.lift ξ (z i) ∈ L.lattice ξ ι.conj) :
    ‖ι.iso (((‖γ‖ : ℂ) ^ 2) ^ n' * (gram ℂ (L.lift ξ ∘ Sum.elim y z)).det)‖₊ ≤
      c'.indexNorm (L.lift ξ ∘ y) * c.indexNorm (L.lift ξ ∘ y) := by
  sorry

end TwistedLattice

end New
