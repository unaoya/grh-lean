# 二つの版の、同じ名前の宣言の主張の比べ

生成：`study/tools/type_fingerprints.lean`（両版で実行）と `study/tools/compare_fingerprints.py`。機械の集計。

名前は先頭の `New.` を外して突き合わせた（自動生成の宣言は親に寄せた後の名前）。**同じ**：定数名の `New.` と宇宙変数の名前を除いて、型の式が同じ（ハッシュで比べた）。**整形は同じ**：式は違うが、整形した文字列（`New.` を外す）は同じ。**修飾とインスタンスを除けば同じ**：整形から名前空間の修飾とインスタンス引数の束縛（`[inst : …]`）を消し、宇宙変数の名前をそろえると同じ（`DecidableEq` を引数に取るかどうかなど。粗い文字列の比較）。**違う**：それでも違う。

同じ名前の宣言 5978：同じ 2171、違う 1920、修飾とインスタンスを除けば同じ 1420、整形は同じ 467

## フォルダ（grh の 2 段目）ごと

| フォルダ | 同じ名前 | 同じ | 整形は同じ | 修飾とインスタンスを除けば同じ | 違う | 違うの割合 |
|---|---:|---:|---:|---:|---:|---:|
| Lib.Adelic | 964 | 357 | 59 | 249 | 299 | 31% |
| Lib.Analytic | 37 | 28 | 1 | 0 | 8 | 22% |
| Lib.Base | 1 | 0 | 0 | 1 | 0 | 0% |
| Lib.CM | 115 | 87 | 8 | 2 | 18 | 16% |
| Lib.ClassField | 523 | 288 | 53 | 68 | 114 | 22% |
| Lib.Cohomology | 3 | 1 | 0 | 2 | 0 | 0% |
| Lib.Cyclotomic | 3 | 1 | 0 | 1 | 1 | 33% |
| Lib.DiscreteSeries | 421 | 73 | 25 | 129 | 194 | 46% |
| Lib.GLn | 137 | 53 | 0 | 27 | 57 | 42% |
| Lib.GaloisRep | 178 | 50 | 11 | 36 | 81 | 46% |
| Lib.General | 879 | 417 | 66 | 190 | 206 | 23% |
| Lib.LocalGL | 231 | 91 | 25 | 51 | 64 | 28% |
| Lib.PadicComparison | 1 | 0 | 0 | 1 | 0 | 0% |
| Lib.PadicHodge | 312 | 20 | 49 | 211 | 32 | 10% |
| Lib.Shimura | 333 | 186 | 20 | 69 | 58 | 17% |
| Lib.SiegelWeil | 32 | 10 | 0 | 10 | 12 | 38% |
| Lib.Speed | 2 | 2 | 0 | 0 | 0 | 0% |
| Lib.Weil | 795 | 162 | 27 | 239 | 367 | 46% |
| Main | 5 | 5 | 0 | 0 | 0 | 0% |
| New.Appendix | 2 | 0 | 0 | 0 | 2 | 100% |
| New.Congruences | 92 | 3 | 0 | 51 | 38 | 41% |
| New.Derivatives | 69 | 30 | 3 | 8 | 28 | 41% |
| New.Determinant | 48 | 5 | 10 | 6 | 27 | 56% |
| New.Main | 2 | 2 | 0 | 0 | 0 | 0% |
| New.OneLift | 53 | 18 | 3 | 1 | 31 | 58% |
| New.Reduction | 173 | 127 | 11 | 0 | 35 | 20% |
| New.Spanning | 315 | 68 | 57 | 38 | 152 | 48% |
| New.UpperBound | 248 | 83 | 39 | 30 | 96 | 39% |
| Statements | 4 | 4 | 0 | 0 | 0 | 0% |

## 種類ごと（grh の種類）

| 種類 | 同じ名前 | 同じ | 整形は同じ | 修飾とインスタンスを除けば同じ | 違う |
|---|---:|---:|---:|---:|---:|
| thm | 4081 | 1231 | 337 | 1237 | 1276 |
| def | 1766 | 856 | 127 | 171 | 612 |
| inductive | 131 | 84 | 3 | 12 | 32 |

## 違うものの例（Lib の定理、型の短い順に 15）

- `QuadField.chiK_two`（Lib.General）
  - grh：`∀ {d : ℕ} [inst : New.PrimeSevenModEight d], (New.chiK d) 2 = 1`
  - compact：`∀ {d p : ℕ} [inst : PrimeSevenModEight d], p = 2 → (chiK d) ↑p = 1`
- `ellVal_natCast`（Lib.General）
  - grh：`∀ {ℓ : ℕ} [inst : New.ThePrime ℓ] {n : ℕ}, n ≠ 0 → New.ellVal ↑n = ↑(padicValNat ℓ n)`
  - compact：`∀ {f ℓ : ℕ} [inst : ThePrime ℓ], f ≠ 0 → ellVal ↑f = ↑(padicValNat ℓ f)`
- `PEL.level_ne_zero`（Lib.Shimura）
  - grh：`∀ {E : Type} [inst : Field E] [inst_1 : New.CMBase E] (self : New.PEL E), self.level ≠ 0`
  - compact：`∀ {E : Type} [inst : Field E] [inst_1 : CMBase E] (self : PEL E), self.𝔑 ≠ 0`
- `Lift.KummerChart.JumpLattice.finrank_wittFq`（Lib.PadicHodge）
  - grh：`∀ {p : ℕ} [inst : New.ThePrime p] {f : ℕ+}, Module.finrank ℤ_[p] (New.Lift.WittFq f) = ↑f`
  - compact：`∀ {b : ℕ} [inst : ThePrime b] {f : ℕ+}, Module.finrank ℤ_[b] (Lift.WittFq f) = ↑f`
- `U.continuous_mat`（Lib.DiscreteSeries）
  - grh：`∀ {n : Type} [inst : Fintype n] [inst_1 : DecidableEq n] {J : Matrix n n ℂ}, Continuous fun g => ↑↑g`
  - compact：`∀ {n : Type} [inst : Fintype n] {J : Matrix n n ℂ}, Continuous fun x => ↑↑x`
- `norm_mul_moebius_le_one`（Lib.Analytic）
  - grh：`∀ {c : ℕ → ℂ}, (∀ (n : ℕ), ‖c n‖ ≤ 1) → ∀ (n : ℕ), ‖c n * ↑(ArithmeticFunction.moebius n)‖ ≤ 1`
  - compact：`∀ {N : ℕ} (ξ : DirichletCharacter ℂ N) (n : ℕ), ‖ξ ↑n * ↑(ArithmeticFunction.moebius n)‖ ≤ 1`
- `U_one_mem_unitaryGroup`（Lib.General）
  - grh：`∀ {n : Type u_2} [inst : DecidableEq n] [inst_1 : Fintype n] (g : ↥(New.U 1)), ↑↑g ∈ Matrix.unitaryGroup n ℂ`
  - compact：`∀ {n : Type u_2} [inst : Fintype n] (h : ↥(U 1)), ↑↑h ∈ Matrix.unitaryGroup n ℂ`
- `PEL.odd_card`（Lib.Shimura）
  - grh：`∀ {E : Type} [inst : Field E] [inst_1 : New.CMBase E] (self : New.PEL E), Odd (Nat.card ↥self.dualTorsion)`
  - compact：`∀ {E : Type} [inst : Field E] [inst_1 : CMBase E] (self : PEL E), Odd (Nat.card ↥self.T)`
- `HCParam.HasGap.neg`（Lib.DiscreteSeries）
  - grh：`∀ {n : Type} [inst : Fintype n] {ε : n → ℤˣ} {l : New.HCParam ε} {h : ℕ}, l.HasGap h → (-l).HasGap h`
  - compact：`∀ {n : Type} [inst : Fintype n] {ε : n → ℤˣ} {l : HCParam ε} {h : ℝ}, l.HasGap h → (-l).HasGap h`
- `LineBundle.exists_isFrame_of_picClass_eq_zero`（Lib.General）
  - grh：`∀ {X : AlgebraicGeometry.Scheme} {ι : Type} {L : New.LineBundle X ι}, L.picClass = 0 → ∃ s, L.IsFrame s`
  - compact：`∀ {X : AlgebraicGeometry.Scheme} {ι : Type} {L : LineBundle X ι}, L.picClass = 0 → Exists L.IsFrame`
- `Matrix.IsAccretive.setOf_mem_nhds`（Lib.General）
  - grh：`∀ {n : Type u_1} [Fintype n] [DecidableEq n] {z : Matrix n n ℂ}, z.IsAccretive → {y | y.IsAccretive} ∈ nhds z`
  - compact：`∀ {n : Type u_1} [Fintype n] {z : Matrix n n ℂ}, z.IsAccretive → {y | y.IsAccretive} ∈ nhds z`
- `rootDiscr_pos`（Lib.General）
  - grh：`∀ (K : Type u_1) [inst : Field K] [inst_1 : NumberField K] [NumberField.IsTotallyComplex K], 0 < NumberField.rootDiscr K`
  - compact：`∀ (K : Type u_1) [inst : Field K] [inst_1 : NumberField K], 0 < NumberField.rootDiscr K`
- `HCParam.HasGap.signs_one`（Lib.DiscreteSeries）
  - grh：`∀ {n : Type} [inst : Fintype n] {ε : n → ℤˣ} {l : New.HCParam ε} {h : ℕ}, l.HasGap h → l.compactForm.HasGap h`
  - compact：`∀ {n : Type} [inst : Fintype n] {ε : n → ℤˣ} {l : HCParam ε} {h : ℝ}, l.HasGap h → l.compactForm.HasGap h`
- `HCParam.HasGap.mono`（Lib.DiscreteSeries）
  - grh：`∀ {n : Type} [inst : Fintype n] {ε : n → ℤˣ} {l : New.HCParam ε} {h h' : ℕ}, l.HasGap h → h' ≤ h → l.HasGap h'`
  - compact：`∀ {n : Type} [inst : Fintype n] {ε : n → ℤˣ} {l : HCParam ε} {h h' : ℝ}, l.HasGap h → h' ≤ h → l.HasGap h'`
- `continuous_expU`（Lib.DiscreteSeries）
  - grh：`∀ {n : Type} [inst : Fintype n] [inst_1 : DecidableEq n] {J : Matrix n n ℂ} [New.IsHermitianInvolution J],   Continuous New.expU`
  - compact：`∀ {n : Type} [inst : Fintype n] {J : Matrix n n ℂ} [IsHermInvolution J], Continuous expU`

