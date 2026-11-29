# Congruences/FirstOrder のリファクタリング候補（第 2 回・全ファイル）

対象：`grh-snapshot/src/New/Congruences/FirstOrder/` の 15 ファイル（11,152 行）。
読み方：全ファイルについて、証明本体を機械的に落とした骨組み（定義は本体ごと、定理は docstring と主張の全文）を作り、それを全部読んだ。証明本体は、下で「証明を見た」と書いた箇所だけ読んだ。場所は `Congruences/` からの相対パス:行（スナップショットの行番号）。

---

## 0. 筋のまとめ

### 0.1 ファイルのつながり（import と主張から）

```
OnePrime ─→ TiedTraces ─┐
FittingBlock ───────────┴→ AuxiliaryPrimeTie ──────────────┐
RibetMethod ─┐                                              │
FittingBlock ─→ RibetMatrices ─→ RibetLemma ─┐              │
EvenClasses ─→ TateTwistCocycles ─→ TraceRelations ─→ RibetElement ─┤
EvenClasses ─→ KummerMaps ─→ TrianglePrimes ───────────────┤
HeckeStrings ──────────────────────────────────────────────┴→ DenominatorBound
```

三本の柱がある。
1. **保型形式の側**（OnePrime, TiedTraces, AuxiliaryPrimeTie）：補助素点での水準を上げた形式の空間で、ノルム写像を変形した族 `∏ (Nm j + α j ∂ j)` を作り、「Ribet の元の最高次係数が、持ち上げへの射影の分母を払う」ことを示す。
2. **ガロア表現の側**（RibetMethod, FittingBlock, RibetMatrices, RibetLemma, TateTwistCocycles, TraceRelations, RibetElement）：Ribet の方法。跡の関係のイデアルに行列式 `det (1 - u x g)` を全部掛けて入れる元 `f` を作り、その `∏ X j` の係数の付値を評価する。
3. **素点の選び方**（EvenClasses, KummerMaps, TrianglePrimes, HeckeStrings）：Taylor–Wiles 型の補助素点を「三角形」に選ぶ。偶類を一つずつ殺す。弱い持ち上げのヘッケ多項式が根の鎖を持つことを示す。

DenominatorBound がこの三つを合わせる。

### 0.2 (a) 出口 `denominatorLe_clearingBound`（FirstOrder/DenominatorBound.lean:1363）

**仮定**
- `ι : PadicIso ℓ`（同型 ℂ ≅ ℚ̄_ℓ）、`ϑ : D.Twist`。
- `hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar (twistError ℓ D)`：`ϑ.Q` が補助的な素点の集合で、`ϑ.invAvatar` は U(1) から来る指標、馴分岐生成元での `v(ψ(σ) - 1)` の和が `twistError ℓ D` 以下。
- `h_span : Z ≤ span ℂ (liftGenerators ϑ O E Z (twistError ℓ D))`：`Z` が「持ち上げ生成元」で張られる。持ち上げ生成元（`IsLiftGenerator`, :764）とは、`Z` の元で、ある型 `d.labels` の射影の像にあり（その型が `ϑ` と lift setting をなし、像が `E` の像に入る）、主成分 `d.rep` の固有値の持ち上げのヘッケ多項式を持ち、`ϑ.invAvatar` でひねった主成分の（可除係数の）Selmer 群の長さが `twistError ℓ D` 以下のもの。

**結論**：`DenominatorLe ι.ιℓ O E Z (clearingBound D ℓ * log ℓ)`（定義は `New/OneLift/TestedForms.lean:440`）。つまり `Z` 上の作用素 `Λ` があって、
- `exp (-(dim Z · #r · β log ℓ)) ≤ ‖ι (det Λ)‖`（`β = clearingBound D ℓ`）、
- `ι` で整で「偽の持ち上げに直交」する `y` について `Λ (pr_Z y)` が `ι` で整、
- さらに ℓ の上の全ての埋め込みで整な `y'` との内積が `ι` でノルム 1 以下。

**Λ は何から作られるか**（証明 :1075–1151, :1207–1257, :1300–1348, :574–649 を読んで確かめた）
1. `Z` の基底 `ω k` を持ち上げ生成元から選ぶ（:1215）。
2. 各 `k` について、`ω k` の属する系 `x₀` を基点に、
   - 円分指標の生成元 `g₁` と `h`（`u^a - 1 ∣ ℓ^h`、`h ≤ v_ℓ(N)`、ℓ が大きければ `h = 0`）を取る（:128）。
   - 素点の三角形 `Q`（水準 `ℓ^(ν+1)`、`ν` は後で使う定数 `bound = 2·n!·((∏ value k)·N²)^(#J+1)` を割るように取る。:598–606）。
   - 各素点で弱い持ち上げのヘッケ多項式が鎖 `∏ (X - q^i)` × (`e j` の約数) の形（`exists_taylorWilesPlaces_hasRootChain`, :302）。
   - Ribet の元（`exists_isCommonRibetElement_ellVal_le`, :486 ＝ `ribet_columns`）：全ての `det (1 - N x g)` を跡のイデアルに入れる `f` と、その `∏ X j` の係数 `d`。
   - `exists_diagOp_mem_ellIntegralForms`（AuxiliaryPrimeTie.lean:651）で、系の上の ℓ 進の関数 `s`（`f` の最高次係数をヘッケ環の元として読み、合同な系の指示関数を掛けたもの）を得る。
   - `G_k = N² · B.diagOp s ∘ toSmoothForm ∘ typeProjection O c`（:1110, :1118）。`N = D.chosenGroupOrder`。
3. `G_k` は基底 `ω` で対角。`exists_diagonal_mem_norm_ge`（HeckeStrings.lean:84）で、ℓ 進整数係数の一次結合 `Λ₀ = ∑ ιℓ⁻¹(d_p) • G_p` を一つ取り、各基底ベクトルでの固有値のノルムが `G_k` の `ω k` での固有値以上になるようにする。これが `exists_operator_ellVal_le_liftValuationBound`（:1196）の `Λ`。
4. 最後に `Λ = N • Λ₀`（:1325）。`N` を掛けるのは、内積の整性（自己同型群の位数が `N` を割る、:1341）のため。

固有値の付値の予算：`sel + 2 t′ ram + r′ loc + err`（`liftValuationBound`, :183）に `v_ℓ(N)` を足したものが `r′ · β` 以下（`add_denominatorError_le_mul_clearingBound`, TraceRelations.lean:120）。

### 0.3 (b) Ribet の方法

| ファイル | 入力 | 出力 |
|---|---|---|
| RibetMethod | `R`-代数 `Λ` の行列表現 `ρ`（特性多項式の係数が `R` の像）、両側イデアル `𝔞 ⊇ ker ρ`、ベクトル `y`、元 `ρ₀`、行列 `B` で `B y ∈ 𝔞 + I ρ₀`（`I` は `y` の張る左イデアル） | 多項式 `P`：`P(0) = det B`（`ρ` で読む）、`I·P(ρ₀) ⊆ 𝔞`（`exists_ribet_polynomial`, :220）。Cayley–Hamilton と Amitsur の公式（:55）から。族版が `exists_ribet_element_of_tied_rows`（:498）：`f ∈ S` が全ての `det (u x w)`（`w ∈ I`）を `𝒥` に入れ、`𝓧` 上の値は `μ₀ · det(ψ x B) · ∏ det(η e B)`。 |
| FittingBlock | `R^s/N`（`R = O[X j]`）と関数の加群 `formsMod`、三角形の条件 `HasTriangleCost`（:50） | Fitting イデアルの元 `F · ∏_{j∈I} X j`、`F` の定数項の付値 `≤ b + (#I + #s)·v(C)`（`exists_mul_prod_X_mem_fittingIdeal`, :141）。ほかに述語 `IsTraceIdeal`（:236）、`IsCommonRibetElement`（:303）、`IsCharacterCocycle`（:283）と、指標ごとの線形代数。 |
| RibetMatrices | 表現の族 `u x`、座標 `z`（`AreCoordinates`）、`tieIdeal`（:182：全ての `u x` が殺す元、`p·I`、紐 `τ k - 1 - X j (ε j)(φ k)(φ k - 1)`、`I·ρ₀`）と `tiedRows`（:220） | 主成分の塊の上で行列式の付値 `≤ b₀`（コサイクルの加群の長さ）の「紐付きの行」の行列（`exists_tiedRows_addVal_det_le`, :545）。全ての指標に同時に効く行列の系 `CharacterRows`（:817, `nonempty_characterRows` :937）。 |
| RibetLemma | 上の二つを貼り合わせる。離散付値環 `O` 上、群もガロア群でなくてよい。条件 (1)–(7)（:561–595） | 一つの `c : O`：全ての `ω` について `det (∑ ω g (u x g - 1))` に共通の Ribet の元の `∏ X j` の係数。`v(c) ≤ b₀ + ∑ b e + t(∑ v(o v(1)) + 2 #s v(C)) + (#J+1) v(C)`（`exists_isCommonRibetElement_addVal_le`, :561）。法 `p^M` の係数から `K/O` の係数へ（:480）。 |
| RibetElement | ガロア表現の族 `u x`（共役自己双対、型つき）、`𝓧` 上で「ひねった主成分 + `t′` 個の円分指標のべき」の跡、素点の三角形、補助ひねり、跡のイデアル | 係数環 `O`（`CoeffRing`）を十分大きく取ってモデルを作り（:159）、RibetLemma を適用。`v(d) + 2 v(N) ≤ sel + 2 t′ ram + r′ loc + e_ℓ`（`ribet_columns`, :312）。塊のコサイクルの数は「損失 + Selmer 群」（`mainLatticeSelmerBound_spec`, :236）。 |

### 0.4 (c) それぞれの役割

- **Tate ひねりの余輪体**（TateTwistCocycles）：`(O/ℓ^ν)(-e)` 値のコサイクル。偶部分 `c + c∘conj` は偶類（:66）。結晶的な関係に従うコサイクルは `shaLocalSet` で消える（:126）。**三角形 ⇒ 三角形の費用**（`hasTriangleCost_tateTwist`, :236）：`IsPrimeTriangle` から `HasTriangleCost` が出て、費用 `b` は「結晶的でない分の長さ + 奇類 `shaOdd` の長さ」。偶類の位数は入らない。
- **偶類と三角形**（EvenClasses）：`evenClasses`（:60）、`IsTameGeneratorFamily`（:69）、`IsPrimeTriangle`（:97）、`IsAuxTwist`（:134）の定義。
- **Kummer 写像**（KummerMaps）：CM 体 `E` から最大実部分体 `F` へ降りる（`toGalPlus`, `ofGalPlus`, `cyclotomicPlus`）。`IsKummerMap`（:444）は `F` 上の関係（双対コサイクルの代わり）の `G` への制限。性質は `HasKummerType`（:454：`G_ν` 上の奇準同型、共役で `cyc(g)^(e+1)` 倍）。**相互法則** `IsKummerMap.sum_eq_zero`（:628）：`∑ ψ(φ_j)·2 z(γ_j) = 0`。一項だけ残る形（:727）が三角形の一段。Kummer 写像は法 ℓ でたくさんある（:873、`4 ≤ #無限素点` を使う）。
- **三角形の素点**（TrianglePrimes）：添字 `J = {0<e<t} ×ₗ 試験点`（辞書式）。一つずつ、新しい Kummer 写像 → Chebotarev で素点 → 相互法則、の順に選ぶ（`TriangleEntry`, `MayFollow`, :377–426）。出口 `exists_isPrimeTriangle`（:677）。
- **ヘッケの紐**（HeckeStrings）：弱い持ち上げ（全ての `g` で `det(1 - u(g)) = 0`）のヘッケ多項式は根の鎖 `X₀, X₀q, …, X₀q^(t-1)` を持つ（`isRoot_hecke_chain`, :327）。大多数のフロベニウスで、鎖 × (`e(1)=1` の整多項式の約数)（`eventually_exists_hasRootChain`, :396）。ほかに対角作用素の一次結合（:84）、Hecke 安定な部分空間（:476, :499）。
- **跡の関係**（TraceRelations）：定数（`oddClassBound`, `denominatorError`, `clearingBound` の不等式）、跡のイデアルを共役の逆元で二重にする（:230）、格子へ移す（:317）、塊対角の格子（:379–492）、ℓ の上の局所欠陥（:695, :792）、古い素点の馴関係（`exists_tame_relations`, :923）、指標コサイクル ⇒ 三角形の費用（:581）。
- **紐付きの跡**（TiedTraces）：`LocalChoice`（:73：一意化元、馴単数、剰余体の対数）、特性多項式の係数と合同類の指示関数がヘッケ環に入る（:309, :347）、`traceElement`（:392）、`tameTrace`（:406）、`tiedIdeal`（:424）、一つの素点での辞書：馴生成元 = ダイヤモンド作用素（:499）、フロベニウス = `p(Ũ)`（:565）。
- **補助素点の紐**（AuxiliaryPrimeTie）：一階の項 `∂`（:134）、族（`exists_deformed_norm_family`, :253）、最高次係数が分母を払う（:459, :651）。跡のイデアル（Ribet 側の `IsTraceIdeal`）とヘッケ環のイデアル（`tiedIdeal`）を結ぶのは `exists_heckeAlgebra_ribetElement`（:576）。
- **OnePrime**：上の純代数部分（ノルム、族の係数、直線の安定化群の第一成分の移送 = 行列式、対数）。

二つの側をつなぐ鍵は、**同じ「紐」`τ_j - 1 ≡ X_j (φ_j - 1) H_j(φ_j)` が両側に出る**こと：ガロア側では `tieIdeal`／`IsTraceIdeal`、保型側では `tiedIdeal` と `∂ tr[(γ-1)g] ≡ Nm_j tr[(φ-1)H(φ)g]`。

### 0.5 (d) `ιℓ.symm` の出てくる所（全 33 行。grep で全部拾った）

**主張に出るもの**

| 場所 | 宣言 | 形 | 判断 |
|---|---|---|---|
| HeckeStrings.lean:88 | `exists_diagonal_mem_norm_ge` の仮定 `h_comb` | `∑ p, ιℓ.symm (d p) • G p ∈ Good`（`d p : ℚ̄_ℓ`, `‖d p‖ ≤ 1`） | **要らなさそう**。`d : ℂ` で `‖ιℓ (d p)‖ ≤ 1` と書けば足りる。同じ主張の結論は `‖ιℓ (l k k)‖ ≤ ‖ιℓ (μ k)‖` と逆向きで書いてあり、一つの主張に両向きが混じる。 |
| HeckeStrings.lean:374 | `prod_X_sub_C_dvd_comp_of_hasHeckePolyAt` | `H.comp (C (ιℓ.symm (normalizingAvatar O y.frob).val)⁻¹ * X)` | **要らなさそう**。この数は `O.charW.frobValue r w`（複素数）に等しい：`normalizingAvatar_eq_of_isFrob`（:309）が `(normalizingAvatar O s).val = ιℓ (frobValue)⁻¹` を言っている。すぐ上の `isRoot_hecke_chain`（:333）は `O.charW.frobValue r w * w.q ^ i` と複素数の側で書いている。 |
| HeckeStrings.lean:410 | `eventually_exists_hasRootChain` | `HasRootChain … (ιℓ.symm (normalizingAvatar O y.frob).val)⁻¹ O.rankDiff` | 同上（**要らなさそう**）。ただし同じ主張の `e.map (algebraMap EllAdicIntegers ℂ)` は別（下の注）。 |
| DenominatorBound.lean:244 | `exists_eventually_hasRootChain_mostFrobeniiAt` | 同じ式 | 同上。 |
| DenominatorBound.lean:333 | `exists_taylorWilesPlaces_hasRootChain` | 同じ式（`(Q.frobData j).frob`） | 同上。 |
| DenominatorBound.lean:1016 | `diagOp_toSmoothForm_typeProjection` | `B.diagOp s' (…) = ιℓ.symm (s' x) • v.toSmoothForm` | **本当に要る**。`s'` は Ribet の元の係数から来る ℓ 進の関数で、それを複素の形式に掛ける所。`diagOp` の定義（Lib/GaloisRep/TaylorWiles.lean:355）がそうなっている。 |
| TiedTraces.lean:450 | `weightedSum_mul_heckeAction_eq_of_eigen` の仮定 | `ιℓ.symm (r.val x) • z = ιℓ.symm (s.val x) • B z` | **本当に要る**（ヘッケ環の元は ℓ 進の関数）。ただし `(heckeAction r).val z` と書けば式からは消える（証明 :485 に `heckeAction t y = ιℓ.symm (t.val x) • y` がある）。 |
| TiedTraces.lean:507–508 | `tameTrace_smul_eq_diamond_sub_one` | `ιℓ.symm ((tameTrace …).val x) • y = ιℓ.symm ((traceElement …).val x) • (⟨γ⟩ - 1) y` | **本当に要る**（ℓ 進ガロア表現の跡を形式に掛ける）。同じく `heckeAction` で書ける。 |
| TiedTraces.lean:572–573 | `tameTrace_smul_eq_aevalHecke` | 同じ形 | 同上。 |

**docstring だけ**：DenominatorBound.lean:1007, :1022、TiedTraces.lean:45、AuxiliaryPrimeTie.lean:38。

**証明の中だけ**：HeckeStrings.lean:95, :99, :422, :449, :451、DenominatorBound.lean:347, :1122, :1125, :1240, :1245、TiedTraces.lean:477, :485, :583, :584, :618, :619, :718, :719。
このうち DenominatorBound.lean:1122–1127 は「固有値 `μ = N² · ιℓ.symm (s x₀)` を作り、直後に `ιℓ μ` の付値を測る」往復で、`s` が ℓ 進で作られるので本当に要る。HeckeStrings.lean:449–451 は整多項式 `e`（ℓ 進の合同から作る）を ℂ に戻す所で、本当に要る。

**注（`ιℓ.symm` と書いていないが同じこと）**：`e.map (algebraMap EllAdicIntegers ℂ)`（HeckeStrings.lean:409、DenominatorBound.lean:243, :332、TiedTraces.lean:766、AuxiliaryPrimeTie.lean:138, :257, :465, :661）と `(algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹`（TiedTraces.lean:767 ほか）。前者は本当に要る（`e` は ℓ 進の整多項式）。後者は、一般の指標 `a` に対する主張なので TiedTraces/AuxiliaryPrimeTie の中では要るが、応用では `a = normalizingAvatar O` で、値は `frobValue`（複素数）。結果として**同じ複素数が三通りに書かれている**：`O.charW.frobValue r w`、`(ιℓ.symm (normalizingAvatar O φ).val)⁻¹`、`(algebraMap EllAdicIntegers ℂ (a φ))⁻¹`（候補 6）。

---

## 1. 候補（重要な順）

確かさの印：【読】＝定義・主張（必要なら証明）を読んで確かめた。【推】＝名前・docstring からの推測。

### 1. 付値の予算が五段に分かれ、段ごとに具体的な式が書き直されている（F1）【読】

- RibetLemma.lean:603（`exists_isCommonRibetElement_addVal_le`）
  `addVal O c ≤ b₀ + (∑ e, b e + t * (∑ v, addVal O (eval 1 (o v)) + 2 * #s * addVal O C) + (card J + 1) * addVal O C)`
- RibetElement.lean:120–132（`ellVal_add_le_of_addVal_le`）：仮定 `hd` に上の式の具体化、結論 `ellVal d.1 + 2 * padicValNat ℓ N ≤ sel + 2 * t' * ram + loc + denominatorError D ℓ`。仮定が 8 個（`ht'`, `h_le`, `h_points`, `h_detect`, `h_loc`, `h_sel`, `h_odd`, `h_tame`）。
- TraceRelations.lean:143–150（`mul_padicValNat_add_le_add_denominatorError`）：同じ仮定のうち数だけの部分。
- RibetElement.lean:346（`ribet_columns`）：`ellVal d + 2 * padicValNat ℓ N ≤ sel + 2 * V.rankDiff * ram + card r * localDefectBound D ℓ + denominatorError D ℓ`
- DenominatorBound.lean:186（`liftValuationBound`）と :513：`ellVal (N ^ 2 * d) ≤ liftValuationBound ℓ O ram sel`
- TraceRelations.lean:120–124（`add_denominatorError_le_mul_clearingBound`）：`… + padicValNat ℓ N ≤ r' * clearingBound D ℓ`
- ClearingBound.lean:36, :44（`denominatorError`, `clearingBound` の定義）

**数の出どころ**（読み取れたもの）
- `b₀`：主成分の塊のコサイクル（`lossT + selT`）。`∑ b e`：指標ごとの費用（結晶的でない分 `lossχ e` + 奇類 `odd e`）。
- `t · ∑ v(o v(1))`：古い素点（`ϑ.Q` と `p₀ p₁` の上）の馴関係の費用。`2 ram + 8 f v_ℓ(N)` 以下（候補 3）。
- `2 #s v(C)`、`(#J+1) v(C)`：指標を分ける費用 `C = ℓ^sep`、`sep = halfGap · h`。`#s` は検出点（試験点 + `g₀` + 新しい素点の馴生成元 2 個ずつ）の数。
- `denominatorError` の四項：`t · v(oddClassBound)`（奇類）、`8 f t v(N)`（馴の費用の `t` 倍）、`2 v(N)`（`N²` の分。候補 5）、`((4t+1)·halfGap²² + halfGap) v(N)`（`t'·2·nDetect·sep + (k+1)·sep` を `nDetect ≤ 2(k+nTest)`、`(k+nTest)·sep ≤ halfGap²² h`、`h ≤ v(N)` で押さえたもの：`4t·halfGap²²·h + halfGap²²·h + halfGap·h`）。
- `clearingBound` の `(1 + 2t) · twistError`：`sel` の分が 1、`2 t′ ram` の分が `2t`。最後の `v_ℓ(N)`：`Λ = N • Λ₀` の分。

**直し方**：費用を項目つきの構造体（たとえば「塊」「指標」「馴」「分離」「群の位数」）にして、各段を「入力の費用がこれなら出力の費用はこれ」という一本の補題にする。`denominatorError` と `clearingBound` はその合計として定義し、四項の式を補題の主張に直に書かない。`liftValuationBound` を `ribet_columns` の結論にも使う（今は :346 で式を開いて書き、:513 で定義を使っている）。

### 2. `halfGap * h` と `halfGap ^ 22 * h` が名無しで 6 か所以上にくり返される（F1, F2）【読】

- DenominatorBound.lean:321–322, :494、RibetElement.lean:321：`IsPrimeTriangle … (D.halfGap * h) (D.halfGap ^ 22 * h)`
- TrianglePrimes.lean:688：`IsPrimeTriangle … γ⁻¹ t ty (y * h) (y ^ 22 * h)`
- RibetElement.lean:122、TraceRelations.lean:145：`(k + nTest) * (D.halfGap * h) ≤ D.halfGap ^ 22 * h`
- ClearingBound.lean:38：`((4 * D.t + 1) * D.halfGap ^ 22 + D.halfGap)`

**22 の出どころ**（TrianglePrimes.lean:722–728 の証明を読んだ）：試験点の数 `+1 ≤ 2 y^20`（Lib の `exists_detecting_points_mem_ker` から）、素点と点の総数 `≤ (t+2)·y^20 ≤ y^21`、一つあたりの費用 `y·h`、で `y^22·h`。`y = D.halfGap` は `cyclotomicConductor + rankDiff < halfGap` から（DenominatorBound.lean:357）。

**`h` の出どころ**：`exists_cyclotomicChar_pow_sub_one_dvd`（DenominatorBound.lean:128）が `∃ h ≤ padicValNat ℓ N, (ℓ ≤ D.halfGap ^ 2 ∨ h = 0) ∧ ∃ γ, …` と名無しで出し、その後 `h_le : h ≤ padicValNat ℓ D.chosenGroupOrder` と `hℓ : ℓ ≤ D.halfGap ^ 2 ∨ h = 0` が `ribet_columns`、`exists_isCommonRibetElement_ellVal_le`、`exists_taylorWilesPlaces_hasRootChain`、`ellVal_add_le_of_addVal_le`、`mul_padicValNat_add_le_add_denominatorError` を仮定として渡り歩く。

**直し方**：`h` を定義にする（証明 :133–147 は見ていないが、主張からは「ℓ が大きければ 0、小さければ `v_ℓ(N)`」で足りそう【推】）。`sep := D.halfGap * h`、三角形の予算に名前を付ける。`(ℓ ≤ halfGap² ∨ h = 0)` という選言は「大きい ℓ では損失なし」という場合分けで、名前の付いた形にする（F3）。

### 3. 馴の費用 `2 * ram + 8 * D.f * padicValNat ℓ N` が三か所（F1）【読】

TraceRelations.lean:939（`exists_tame_relations` の結論）、:147、RibetElement.lean:127。
**出どころ**（TraceRelations.lean:989–998 を読んだ）：`p₀ p₁` の上の素点の数 `≤ 4f`、馴生成元とその共役の逆元で 2 倍 → `8f`。`2 ram` は `Q` と `Q̄`。
**直し方**：`tameCost D ℓ ram` のような名前を付ける。

### 4. 法 `ℓ^ν / (2 · n!)` の `2 * (card n)!` が名無しで 6 か所（F1）【読】

`IsReductionMod σ (ℓ ^ ν) (2 * (card n)!)`：TiedTraces.lean:693、AuxiliaryPrimeTie.lean:141, :260。`(2 * (card n)! : ℕ) * (n₀ * c ^ 2) ^ (card J + 1) ∣ ℓ ^ ν`：AuxiliaryPrimeTie.lean:467, :663、DenominatorBound.lean:598（証明内の `bound`）。
**出どころ**：`n!` は `tameTrace_smul_eq_aevalHecke` の仮定 `hψ : ψ (card n)! ≠ 1`（TiedTraces.lean:568）。`2` は `map_valMinAbs_eq_zero_of_shift`（OnePrime.lean:880）の `IsReductionMod σ m (2 * k)`（`valMinAbs` の差分から）。`(n₀ c²)^(#J+1)`：素点ごとに `δ = c² A δ₀` を一つずつ、最後にもう一つ。
**直し方**：定数に名前。`h_dvd` は「`ν` が十分大きい」という一つの条件として述べる。

### 5. `c ^ 2`（＝`D.chosenGroupOrder ^ 2`）と、`N • N •` の二重の掛け算（F1, F5）【読】

AuxiliaryPrimeTie.lean:266, :339, :355, :382, :417, :467（`c ^ 2 • heckeAction δ'`, `(n₀ * c ^ 2) ^ i`）、OnePrime.lean:349–351（`normFamilyFactor` の `n ^ 2 • δ'`）、DenominatorBound.lean:513, :564（`ellVal (N ^ 2 * d)`）、:573（`D.chosenGroupOrder • D.chosenGroupOrder • B.diagOp s y`）、:1118（`N² • G s`）、:1325（さらに `N • Λ`）。
**出どころ**：`c` は `BaseLevel V κ c` の添字で「安定化群の位数の公倍数」（AuxiliaryPrimeTie.lean:128, :316 の docstring）、応用では `D.chosenGroupOrder`。二乗は、`∑ g⁻¹ Ψ g = n`（ノルムの逆。`exists_norm_apply_eq_smul` :318）で一つ、`n ∂ (g - 1) ≡ Nm Z`（`cosetDerivativeFactor_spec`）で一つ（`map_pow_mul_family_eq_mul_norm`, OnePrime.lean:361 の docstring `δ = n² δ'`）。
同じ整数が `c`（保型側）、`n`（OnePrime）、`N`（docstring）、`D.chosenGroupOrder` と四通り。結果として全体で `N³` が掛かる（`N²` が `G`、`N` が最後）が、主張からは `2 v(N)`（`denominatorError` の中）と `v(N)`（`clearingBound` の中）に分かれて見える。
**直し方**：`exists_ellVal_le_and_diagOp_mem_ellIntegralForms` の (b) は元の「`d • l` が整なら `d • c • diagOp s y` が整」（AuxiliaryPrimeTie.lean:674–682）の形のまま出し、`d = c` の特殊化は使う所でする。`N` の何乗がどこで払われるかを一か所にまとめる。

### 6. 同じ複素数が三通り、同じ環が二通りに書かれる（F5, F6, (d)）【読】

- フロベニウスの値：`O.charW.frobValue r w`（HeckeStrings.lean:333）、`(ιℓ.symm (normalizingAvatar O y.frob).val)⁻¹`（:374, :410、DenominatorBound.lean:244, :333）、`(algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹`（TiedTraces.lean:767、AuxiliaryPrimeTie.lean:139, :258, :466, :662）。`liftHeckeRoot w = (frobValue * q^(rankDiff-1))⁻¹`（UpperBound/Objects/AuxiliaryPair.lean:413）も同じ数から。
- `EllAdicIntegers`（`def EllAdicIntegers := intQpBar ℓ`、Lib/GaloisRep/Main/AllRanks.lean:556）と `intQpBar ℓ`：RibetElement.lean:337–338 は `Subalgebra (intQpBar ℓ) …`, `H : K → (intQpBar ℓ)[X]`、DenominatorBound.lean:505–506 は `Subalgebra EllAdicIntegers …`, `e : J → EllAdicIntegers[X]`。`integralDetOneSub : EllAdicIntegers`（:417）の所属証明は `∈ intQpBar ℓ`（:408）。
**直し方**：(d) の表のとおり、鎖の起点は複素数の側の名前（`frobValue`）で書く。環の名前は一つに。

### 7. 「紐のイデアル」が四つの似た名前で四つの別物（F6）【読】

| 名前 | 場所 | 中身 |
|---|---|---|
| `traceIdeal ρ 𝒥` | RibetMethod.lean:379 | `Λ` の両側イデアル：`tr ρ(w s) ∈ 𝒥` が全ての `s` で成り立つ `w` |
| `traceLeftIdeal u 𝒥` | RibetMatrices.lean:161 | `O[X j][G]` の左イデアル：族 `x ↦ tr(u x (r g))` が `𝒥` に入る `r` で張る |
| `tieIdeal u p τ φ ε ρ₀` | RibetMatrices.lean:182 | `O[X j][G]` の左イデアル：核、`p·I`、紐、`I·ρ₀` |
| `tiedIdeal Q hN H` | TiedTraces.lean:424 | ヘッケ環上の多項式環 `𝕋[α]` のイデアル：`ℓ^ν tr[g]` と紐の跡 |
| `IsTraceIdeal 𝒥 u p τ φ k ε` | FittingBlock.lean:236 | 述語：`S` が変数と特性多項式の係数を含み、`𝒥` が `p·tr` と紐の跡を含む |

`tieIdeal` と `tiedIdeal` は一字違いで、環が違う（群環の左イデアル／ヘッケ環上の多項式のイデアル）。`IsTraceIdeal` は「跡のイデアルである」ではなく「`(S, 𝒥)` が紐の跡を含む」という条件で、`S`（暗黙引数）にも条件が付く。`tiedIdeal` の像が `IsTraceIdeal` を満たす一番小さい例（AuxiliaryPrimeTie.lean:594–612 の証明）。
**直し方**：群環の側を「紐のイデアル」、跡を取った側を「紐の跡のイデアル」と呼び分ける。`IsTraceIdeal` は `ContainsTiedTraces` のような名前に【名前は案】。

### 8. 高階の仮定「全ての跡のイデアルに Ribet の元がある」（F7）【読】

AuxiliaryPrimeTie.lean:580–587（`exists_heckeAlgebra_ribetElement`）、:665–672（`exists_diagOp_mem_ellIntegralForms`）の `h_ribet : ∀ S 𝒥, IsTraceIdeal 𝒥 … → ∃ r, IsCommonRibetElement 𝒥 δ π r ∧ ellVal (m * r) ≤ bound`。
証明（:594–614）では `S = ψ.range`、`𝒥 = tiedIdeal の像` の**一組にしか使わない**。
`IsCommonRibetElement`（FittingBlock.lean:303）が `∃ f : S` を中に隠しているので、:613–634 で `f` を取り出し直し、「`β i` が `S` に入る」から `𝕋` の元を復元している。
**直し方**：`tiedIdeal` から決まる標準の `(S, 𝒥)` を定義し、仮定はそれについてだけ述べる。または Ribet の補題の結論を「元 `f` とその性質」の構造体にして、`∃` をほどき直さなくて済むようにする。

### 9. 同じ結論の定理が名前を変えて重なる（F5）【読】

- Ribet の元の存在：`exists_isCommonRibetElement_addVal_le`（RibetLemma.lean:561、抽象）、`ribet_columns`（RibetElement.lean:312、ガロア）、`exists_isCommonRibetElement_ellVal_le`（DenominatorBound.lean:486）。三つ目は二つ目を `sys` で引き戻し、`ellVal d + 2 v(N) ≤ …` を `ellVal (N² d) ≤ liftValuationBound` に言い換えただけ（証明 :514–525 は 12 行。冒頭 :517 が `ribet_columns` の適用）。`ribet_columns` だけ名前の型が違う。
- 出口：`exists_operator_det_clearingBound`（DenominatorBound.lean:1287）と `denominatorLe_clearingBound`（:1363）。前者の結論は `DenominatorLe` の定義を、量化の順を変えて開いたもの（`DenominatorLe` は `∀ y, … → (整 ∧ ∀ y', 内積)`、前者は `(∀ y', 整) ∧ (∀ y y', 内積)` で、変数名 `y`/`y'` も入れ替わっている）。
- 固有値の評価 ⇒ 行列式の評価：`pow_finrank_le_nnnorm_det`（HeckeStrings.lean:109、`‖·‖₊` と `ε : NNReal`）と `exp_le_norm_det_smul_of_ellVal_le`（DenominatorBound.lean:1260、`ellVal` と `exp`、`N` 倍つき）。
- `IsNonzeroIn v x`（DenominatorBound.lean:156）と、ほどいた形 `v.toSmoothForm ∈ x.val ∧ v.toSmoothForm ≠ 0`（HeckeStrings.lean:504）、`v.toSmoothForm ∈ x.val ⊓ B.formsOfLevel ![] → v.toSmoothForm ≠ 0 →`（DenominatorBound.lean:662–663）、`hf : f ∈ x.val`, `hf_ne : f ≠ 0`（HeckeStrings.lean:329, :369, :398）。
- 弱い持ち上げ：`IsWeakLift`（DenominatorBound.lean:150）と、ほどいた形 `h_one : ∀ g, (normalisedRep O x.galRep g).val.charpoly.IsRoot 1`（HeckeStrings.lean:330, :370, :399）。定義が使う側のファイルより後ろにある。
- 系の合同：`IsCongruent N x x'`（TiedTraces.lean:337）と、ほどいた形（DenominatorBound.lean:329–330 の `‖… - …‖ < 1`、証明 :339 の `Near`）。
- 持ち上げの跡：`HasLiftTrace ϑ.invAvatar R t (normalisedRep …)`（DenominatorBound.lean:174, :312）と、ほどいた形 `h_trace : ∀ x g, (u x g).val.trace = ψ g * (R x g).val.trace + ∑ e ∈ range t, cyclotomicInv … g ^ e`（RibetElement.lean:164, :332、TraceRelations.lean:399, :472）。

**直し方**：述語を定義した所より前のファイルでも使えるよう、定義を上流に移し、ほどいた形を置き換える。

### 10. `IsPrimeTriangle`：9 引数・5 フィールドに、性質の違うものが混じる（F4, F6, F7）【読】

EvenClasses.lean:97–127。引数 `(ν w τ φ a t ty h c)`。
- 選ぶもの：`w, τ, φ`（素点と元）、`a`（分離する元）、`ty`（指数）。
- 条件：`isTameGeneratorFamily`、`pow_smul_eq_zero`（これだけが「三角形」）。
- `a` だけの性質：`prod_dvd`（`∏_{k≠e} (u^e - u^k) ∣ ℓ^h`、`u = cyclotomicChar a⁻¹`）、`four_mul_sq_dvd`（`4 (cyclotomicInv a ^ e - 1)² ∣ ℓ^h`）。素点に関係しない。しかも同じ数 `cyc(a)⁻¹` を前者は `cyclotomicChar Ω ℓ a⁻¹`、後者は `cyclotomicInv ℓ E O a` と書き分けている。
- 隠れたデータ：`exists_test_points : ∃ s, … ∧ … ∧ … ∧ …`。試験点 `s` は実際には `J = {e} ×ₗ testPoints` の第二成分（TrianglePrimes.lean:707–711）で、添字集合の構造そのものなのに `∃` に入っている。
- 結論の不等式：`(card J + (s.card + 1)) * h ≤ c`。`c` はここにしか出ない。
- `h`, `c` は一文字で、応用側では `sep`, `c`（TraceRelations.lean:582）、`b`, `c`（TrianglePrimes の docstring :666）、`h`（TateTwistCocycles）と呼び方が変わる。
- 応用ではいつも `a = g₁⁻¹`（DenominatorBound.lean:321、`γ⁻¹` TrianglePrimes.lean:688）。構造体の中で `a⁻¹` を取り、外で逆元を渡す二重の反転。

**直し方**：(i) 分離の条件を `a` の述語に分ける。(ii) 試験点をデータにして、`J` を「指数 × 試験点」として見えるようにする。(iii) 予算の不等式は外の補題に。(iv) `a` の向きを一つに決める。

### 11. `LiftGeneratorData` / `IsLiftGenerator` / `IsLiftWithTwistedLattice`：同じデータの二重の包み方と `_spec` の連言（F4, F5, F7, F3）【読】

- `LiftGeneratorData`（DenominatorBound.lean:750）：6 フィールド（`labels`, `eigenvalues`, `rep`, `pair`, `inertiaElement`, `scalar`）、フィールドの docstring なし。全部「選ぶもの」。`pair : DescentPair D.E r n` は、外の `O` とは別の降下対（`O.u1Char = d.pair.u1Char * ϑ.toAutChar`）で、名前から役割が読めない。
- `IsLiftGenerator`（:764）：3 フィールド。`type_spec` は 3 連言、`hecke_spec` は 4 連言（`HasLiftHeckePolynomial ∧ IsMainSummand ∧ u1Char の等式 ∧ HasDivisibleSelmerLengthLe`）。docstring は「Rewritten from `…exists_type`」で、もとの `∃` を `_spec` に束ねた形。
- `IsLiftWithTwistedLattice`（:168）：同じ中身を `∃ wt R, … ∧ ∃ γ y, …` と `∃` で持つ `abbrev`。引数に基点 `x₀` があり、`(x = x₀ → HasDivisibleSelmerLengthLe …)` と「基点でだけ Selmer の評価」。
- つなぎの補題 `IsLiftGenerator.exists_weights_hasTwistedLattice`（:981）は主張が `let d' := if x = x₀ then d₀ else d` で始まり、`[Decidable (x = x₀)]` を取る。
- 同じ対象の呼び名：`inertiaElement`/`scalar`（:757–758）、`γ`/`y`（:175）、`γ x`/`ζ x`（RibetElement.lean:334）、`γ`/`ζ`/`ζ'`（TraceRelations.lean:496）、`γ x`/`y x`（RibetLemma.lean:572）。

**直し方**：「主成分の行とそのひねった格子」を一つの構造体にして両方から使う。基点だけ Selmer の評価が要ることは、述語の引数に `x₀` を入れずに、「全ての系で格子」＋「基点で Selmer」の二つの仮定に分ける（`ribet_columns` は実際そうなっている：`h_lat` と `h_sel`）。

### 12. `CharacterRows`：16 引数・13 フィールド、存在の証人の束（F4, F7）【読】

RibetMatrices.lean:817–852。
- データ 7：`count`, `coeff`, `charMatrix`, `tiedMatrix`, `multiplier`, `detSum`, `correction`。
- 条件 6：`tied`, `det_map`, `sum_det`, `addVal_constantCoeff_le`（結論の不等式）, `correction_mem_colon`, `add_eq_mul_prod`。
- ほかから決まる量：`detSum e = ∑ coeff e i * det (charMatrix e i)`（`sum_det` がその等式）、`correction e = multiplier e * ∏ X j - detSum e`（`add_eq_mul_prod`）。
定理は `Nonempty (CharacterRows …)`（:937）で、中身は「…が存在して…」。
**直し方**：`detSum`, `correction` を定義に落とす。数学的には「指標 `ξ e` ごとに、Fitting イデアルの元 `Γ e · ∏_{ty j = e} X j`（コロンイデアルを法として）と、それを同時に実現する紐付きの行の行列」なので、その二段に分ける。

### 13. `HasTriangleCost`：名前は「費用」だが三角形の条件も入り、docstring が 5 か所に全文コピーされている（F4, F6）【読】

FittingBlock.lean:50–60。`∃ L : Set G, (a) 三角形 ∧ (b) 費用 ≤ b`。`b : ℕ∞` は結論の不等式。
定義の全文の言い換えが、FittingBlock.lean:133–138、RibetMatrices.lean:723–729, :931–936、RibetLemma.lean:555–560、TateTwistCocycles.lean:231–235 の docstring にくり返され、そこでは集合を `A`、定義では `L` と呼ぶ（`L` はこのファイルで係数の代数の名前でもある）。
**直し方**：(a) と (b) を別の述語に。docstring は定義を指すだけにする。

### 14. `J × Bool`・`Option (Fin t)`・`Fin t` の 0 番で場合を選ぶ（F3）【読】

- **`J × Bool`**：`(j, true)` が `τ j`、`(j, false)` が `(conjGal (τ j))⁻¹`。`withConjInv`（EvenClasses.lean:77、中身は `idOrConjInv k.2 (τ k.1)` = `cond b g (conjGal g)⁻¹`）。`τ φ : J × Bool → G`（RibetLemma.lean:67, :576、RibetMatrices.lean:182）、`o : W × Bool → O[X]`（TraceRelations.lean:934）。一方 FittingBlock.lean:51 は `τ τ' φ φ' : J → G` の四つ組で、RibetLemma.lean:593–594 で `fun j ↦ τ (j, true)`, `fun j ↦ τ (j, false)` と変換。
- **`Option (Fin t)`**：`none` が主成分、`some e` が指標（`summandRep`、TraceRelations.lean:349, :365, :721 の `i.elim`, :742 の `if i = none then 1 else D.t`）。一方 RibetLemma は `r ⊕ Fin t`（`blockEquiv`）で、`summandCoordIndexEquiv`（TraceRelations.lean:355）が橋渡し。
- **`Fin t` の 0 番**：自明指標は `ξ 0`（`hξ₀ : ξ 0 = 1`、`[NeZero t]`、`if e = 0 then μ₀ else 0`、RibetLemma.lean:231, :240）。素点の指数は `{e : Fin t // 0 < e}`（EvenClasses.lean:98）だが RibetLemma では `ty : J →o Fin t`（:581）。
- `levelPrimeIndex D ℓ : Fin 2 := if D.levelPrime 0 = ℓ then 0 else 1`（TraceRelations.lean:635）：ℓ がどちらでもない時も 1。
- `shaLocalSet ℓ E 1`（EvenClasses.lean:64、KummerMaps.lean:552）：引数の自然数は「0 かそうでないか」の旗（Lib/GaloisRep/Main/SelmerModules.lean:176 の `if e = 0 then … else …`）。`evenClasses` は `e` によらず `1` を渡している。
- `blockDiagonalLatticeFamily`（TraceRelations.lean:455）：`if hx : x ∈ 𝓧 then … else fallback x`。
- `normFamilyFactor`（OnePrime.lean:349）：`if S = ∅ then (n²•δ')^i else (n • (δ' * (n²•δ')^(i-1) * N S)) * Ψ`（自然数の引き算 `i - 1` つき）。
- `galPlusRepresentative`（KummerMaps.lean:119）：`if σ ∈ range then σ else σ * conjPlus E`。

**直し方**：`Bool` は「自分／共役の逆」の二値の型に。主成分と指標の添字は一つの帰納型（「主成分 | 自明指標 | e 番の指標」）にして、`r ⊕ Fin t` と `Option (Fin t)` と「0 番」をそろえる。`shaLocalSet` は旗を型にする。

### 15. 記号がファイルごとに違う（F6）【読】

| 対象 | 呼び名 |
|---|---|
| 紐の多項式 | `ε`（FittingBlock, RibetMatrices, RibetLemma）、`H`（RibetElement, TraceRelations, TiedTraces, AuxiliaryPrimeTie）、`e`（DenominatorBound.lean:327, :506、HeckeStrings.lean:408） |
| 紐の変数 | `X j`（Ribet 側）、`α j`（保型側） |
| 新しい素点の馴生成元 | `τ`（EvenClasses, Ribet 側）、`γ`（TiedTraces, AuxiliaryPrimeTie, KummerMaps）、`tame`（DenominatorBound.lean:491） |
| 指標を分ける元 | `a`（EvenClasses, Ribet 側）、`g₀`（RibetElement, TraceRelations, TateTwistCocycles）、`g₁`（DenominatorBound、`g₁⁻¹` で渡す）、`γ`（TrianglePrimes） |
| 塊にスカラーで働く元 | `γ`（Ribet 側）、`inertiaElement`（DenominatorBound） |
| 指数 | `ty`（ほぼ全部）、`exponent`（DenominatorBound.lean:317, :492） |
| 基点 | `π`（RibetLemma, RibetElement, AuxiliaryPrimeTie）、`x₀`（DenominatorBound）、`x₁`（同 :617） |
| ひねりの指標 | `ψ`（RibetElement, TraceRelations）、`ϑ.invAvatar`（DenominatorBound） |
| 降下対 | `O`（DenominatorBound, HeckeStrings）、`V`（RibetElement, TraceRelations） |
| 係数環 | `O`（Ribet 側全部。上と衝突） |
| 基底水準のデータ | `D`（TiedTraces, AuxiliaryPrimeTie。`Data` の `D` と衝突）、`B`（DenominatorBound） |
| Ribet の元の係数 | `c`（RibetLemma）、`d`（RibetElement, DenominatorBound）、`r`（AuxiliaryPrimeTie.lean:587）、`s π`（同 :673） |
| 指標の数 | `t`、`t'`、`O.rankDiff`、`V.rankDiff`（上界が `D.t`） |

一文字の使い回し：
- `δ`：古い素点の馴生成元（RibetLemma.lean:587）／ヘッケ環の元 `δ, δ', δ₀`（AuxiliaryPrimeTie）／関数 `δ i x = det(1 - N x g)`（同 :577）／円分指標が自明なガロア元（TrianglePrimes.lean:282、DenominatorBound.lean:231）／`R` の元（RibetMethod.lean:229）。
- `c`：型の多項式／コサイクル／`BaseLevel` の定数／三角形の予算／`IsAuxTwist` の上界／Ribet の係数。
- `N`：正規化した表現の族 `N x`／`chosenGroupOrder`（docstring）／導手／行の加群／ノルムの族 `N S`／添字型（RibetMethod）。
- `P`：`Parameters`／`LocalChoice`（TiedTraces.lean:116）／多項式（同 :392）／性質（OnePrime.lean:611）。
- `S`：部分代数／`Finset J`／素点の集合／多項式（HeckeStrings.lean:402）／部分加群（FittingBlock.lean:58）。
- `E`：体／群環の元 `E : MonoidAlgebra ℂ (O.ChosenGL r)`（DenominatorBound.lean:766。同じものを `DenominatorLe` の定義では `e₀`）／添字型（FittingBlock.lean:330）／線形写像（同 :721）。
- `ψ`：ひねりの指標／`AddChar`（TiedTraces）／Kummer 写像／表現 `ψ₀`（FittingBlock）。

**直し方**：フォルダの冒頭に記号表を置き、少なくとも「紐の多項式」「紐の変数」「馴生成元」「分離元」「基点」は全ファイルでそろえる。

### 16. 存在の主張の中に、明示できる構成が隠れている（F2, F7）【読】

- `exists_isPrimeTriangle`（TrianglePrimes.lean:685）、`exists_taylorWilesPlaces_hasRootChain`（DenominatorBound.lean:316）：`∃ (J : Type) (_ : Fintype J) (_ : LinearOrder J) (ty/exponent : J →o …), ∀ ν > 0, ∃ Q, …`。`J` は `{e // 0 < e} ×ₗ testPoints`、`ty` は第一成分（証明 :707–709）。後者はさらに `∃ e : J → EllAdicIntegers[X]` を内側に持ち、(a)(b)(c) の印はコメントだけ。
- `exists_ellVal_le_and_diagOp_mem_ellIntegralForms`（DenominatorBound.lean:561）：`∃ J, ∃ (_ : Finite J) (L : J → FinPlace D.E) (s : …)`。
- `exists_prod_sub_det_one_sub_eq_zero`（:439）：`∃ (K : Type) (_ : Fintype K) (elt : K → G) (value : K → EllAdicIntegers)`。意味は「弱い持ち上げでない系ごとに、`det(1 - u x g) ≠ 0` となる `g` と、その値」。
- `exists_tame_relations`（TraceRelations.lean:934）：`∃ (W : Type) (_ : Fintype W) (q δ o)`。`W` は `p₀p₁` と `Q` の上の素点（ℓ と素なもの）で、明示できる【証明は一部（:989–998）だけ見た】。
- `exists_areCoordinates_ribetGenerators`（RibetLemma.lean:333）：`∃ s₀ z`。
- `eventually_exists_inClass_sum_dualDefect_le`（TraceRelations.lean:806）：`∃ F C U`（局所格子の類の三つ組）がその後 `mainLatticeSelmerBound_spec` の暗黙引数として渡る。
- 円分指標の元：`exists_isUnit_cyclotomicChar_pow_sub_one`（DenominatorBound.lean:66）、`exists_cyclotomicChar_pow_sub_one_dvd_pow_padicValNat`（:101）、`exists_cyclotomicChar_pow_sub_one_dvd`（:128）と三段で `∃ γ`／`∃ φ`／`∃ h … ∃ γ`。

**直し方**：`J` と `ty` は定義にする。素点の三角形は「`Q` とその性質」の構造体にして、(a)(b)(c) をフィールド名にする。

### 17. `_spec` の束と、定義に残った「定理の docstring」（F7、docstring の不一致）【読】

`def` と `_spec` の対になっているもの（もとは `∃` の補題）：
`integralDetOneSub`/`_spec`（DenominatorBound.lean:415, :422。定義が証明 `h_int` を引数に取る）、`primePowDivisibilityBound_spec`（:457）、`normalizedIntegralMultiple`/`_spec`/`_coeffs`（HeckeStrings.lean:161–189。同じく証明を引数に取る）、`rootAvoidingIndex`/`_spec`/`eventually_…_spec`（:216–270）、`polynomialActionFamily`/`_spec`（RibetMethod.lean:286–300）、`polynomialCoefficientHom`/`_spec`（RibetLemma.lean:149–155）、`characterIsolator`/`_spec`（FittingBlock.lean:470–479）、`clearPivotRow`/`_spec`（:749–768）、`blockDiagonalLattice`/`_spec`、`blockDiagonalLatticeFamily`/`_spec`（TraceRelations.lean:379–481）、`mainLatticeDefect`・`mainLatticeSelmerBound`/`_spec`（RibetElement.lean:207–261）、`scalarReductionIdeal`/`scalarReduction_spec`（OnePrime.lean:70–91）、`familyCofactor`/`_spec`、`normFamilyCoefficients`・`normFamilyCofactor`/`_spec`（:229–286）、`residueLogarithm`/`_order`/`_spec`（:653–667）、`cosetShiftMultiplier`/`_spec`、`cosetDerivativeFactor`/`_spec`（:838–916）、`familyPlaceIndex`/`_spec`（KummerMaps.lean:322–336）、`relationKummerMap`/`_spec`（:778–790）、`separatingConjugationStep`・`separatingConjugation`/`_spec`（TrianglePrimes.lean:181–204）、`galPlusRepresentative`・`ofGalPlus`（KummerMaps.lean:119–141）。

特に読みにくいもの：
- **定義の docstring が定理のまま**：`cosetShiftMultiplier`（OnePrime.lean:830–839）の docstring は「Let `ρ` … Then `B valMinAbs * (∑ ρ h⁻¹) * (ρ g - 1)` has the same image … as `B 1 * Q`」で、定義される量が何かは書いていない。`cosetDerivativeFactor`（:896–906）、`normFamilyCoefficients`（:251–261）も同じ。
- **消えた補題の名前だけが説明**：「Specification of the expression from `exists_empty_eq_sum_and_insert_eq_mul`.」（OnePrime.lean:275）、「The multiplier identity of `exists_map_valMinAbs_mul_sub_one` for the coset sum.」（:842）、「The generator identity from `exists_residue_log`…」（:664）、「Order divisibility used to define the logarithm from `exists_residue_log`.」（:652）、「The factorisation from `exists_ringHom_comp_eq_algebraMap`…」（RibetLemma.lean:153）、「Specification of the expression from `exists_family_algHom_charpoly_mem`.」（RibetMethod.lean:291）、「The congruence and annihilation from `exists_map_nsmul_mul_sub_one_eq_sum_mul`.」（OnePrime.lean:908）。ここに挙げた七つの名前と `exists_familyPlace_eq`（KummerMaps.lean:321, :333 の docstring）は、`src/` のどこにも宣言が無いことを grep で確かめた。
- **最小の添字（無ければ 0）**：`rootAvoidingIndex := (rootAvoidingIndices p y).min.untopD 0`（HeckeStrings.lean:222）。
- **choose**：`familyPlaceIndex := hu.choose`（KummerMaps.lean:324）。
- **逆写像を和で書く**：`relationKummerMap := ∑ b, if ofZMod (ℓ^ν) b = y.val (toGalPlus E g) 1 then b else 0`（KummerMaps.lean:783）。
- **主張が `let` で始まる**：`mainLatticeSelmerBound_spec`（RibetElement.lean:255–256）、`normaliserRow_polyActionAtZero`（RibetMatrices.lean:515）、`clearPivotRow_spec`（FittingBlock.lean:763）、`blockDiagonalLatticeFamily_spec`（TraceRelations.lean:478）、`polynomialActionFamily_spec`（RibetMethod.lean:296）、`scalarReduction_spec`（OnePrime.lean:90）、`familyCofactor_spec`（:242）、`normFamilyCoefficients_spec`（:280, :284 入れ子）、`cosetDerivativeFactor_spec`（:915）、`IsLiftGenerator.exists_weights_hasTwistedLattice`（DenominatorBound.lean:989）。
- `oddClassBound := Nat.find …`（ClearingBound.lean:21。このフォルダでは TraceRelations.lean:76–98 の三つの補題が `open scoped Classical` つきでその性質を取り出す）。

**直し方**：定義の docstring は「何であるか」を一文で書く。`_spec` の連言は、意味のある補題に分けて名前を付ける。

### 18. 同じ種類の量が型を行き来する（F8）【読】

- 付値：`ellVal : ENNReal`（Lib）、`addVal O : ℕ∞`、`padicValNat : ℕ`、`normLength : ℕ∞ → ℝ≥0∞`（RibetElement.lean:106 `normLength_addVal_pow`）。
- 上界：`liftValuationBound : ENNReal`（DenominatorBound.lean:185）、`denominatorError : ENNReal`（「実は自然数」という補題 `denominatorError_eq_natCast` TraceRelations.lean:101 と `…_ne_top` :109 つき）、`twistError : NNReal`、`localDefectBound : NNReal`、`clearingBound : NNReal`（定義の中で `(denominatorError D ℓ).toNNReal`）、出口では `clearingBound D ℓ * log ℓ : ℝ` と `exp`。
- `sel ram : ENNReal` に `h_sel_ne_top : sel ≠ ⊤` が付いて回る（DenominatorBound.lean:505, :549, :1061, :1198、RibetElement.lean:254, :343）。出口では `twistError`（NNReal）を入れて `ENNReal.coe_ne_top`。
- 長さ：`b₀ : ℕ`（RibetLemma.lean:584）、`b : Fin t → ℕ∞`（:590）、`lossT selT tame : ℕ∞`、`loc sel ram : ℝ≥0∞`（RibetElement.lean:124）。`mainLatticeSelmerBound : ℕ := (loss + crystallineSelmerLength T Q γ).toNat`（:216–218）で `ℕ∞ → ℕ` に落とし、`_spec` の連言の一つ `(b₀ : ℕ∞) = lossT + crystallineSelmerLength T Q γ`（:258）が「落としても失われない」ことを言い直す。
- 分離の量：指数 `h, sep : ℕ`、元 `C : O`（`= ℓ^sep`）、`addVal O (ℓ ^ (D.halfGap * h))`（RibetElement.lean:129–130）。
- `primePowDivisibilityBound x := ⌈(ellVal x).toReal⌉₊`（AttachedRepresentations.lean:212）。
- ノルム：`‖·‖`（実数）と `‖·‖₊`（HeckeStrings.lean:111–112, :217, :228）。

**直し方**：付値の予算は一つの型（有限性が要るなら `NNReal` か `ℕ`）にそろえ、`sel ≠ ⊤` の仮定を消す。`b₀` を `ℕ∞` のままにして `toNat` をやめる【RibetLemma の `b₀ : ℕ` が要る理由（:480 の `p ^ (b + 1)`）は主張から読める。証明は見ていない】。

### 19. 証明の都合が主張に出ている（F7）【読】

- **支えを試験関数で言う**：「`y` は `𝓧` に支えを持つ」を `∀ s₁, (∀ x, x.val ∈ 𝓧 → s₁ x = 0) → B.diagOp s₁ y = 0` と書く（DenominatorBound.lean:568–569、AuxiliaryPrimeTie.lean:676）。「`l` と `y` は弱い持ち上げで一致」も同じ形（:570–572, :678–681）。
- **像を逆像で言う**：`exists_linearMap_eq_smul_mem_integralForms`（DenominatorBound.lean:1067–1074）は `G : O.FormV →ₗ (forms)`（値が大きい空間）で、結論が `∀ w : O.FormV, w.toSmoothForm = G (Z.starProjection y) → w ∈ integralForms …`。固有値も `∀ μ, G v₀ = μ • v₀.toSmoothForm → ellVal (ιℓ μ) ≤ …`。
- **抽象的な性質 `Good`**：`eventually_exists_twistedLattice_and_block_lattices`（RibetElement.lean:167）は `{Good : 𝓧 → ∀ O : CoeffRing ℓ, … → Prop}` を引数に取り、モデルに付いて回る性質（基点での Selmer の評価）を運ぶ。`exists_diagonal_mem_norm_ge`（HeckeStrings.lean:85）の `Good : Set (Module.End ℂ Z)` も同じ。
- **`IsCharacterCocycle` の (c)**：「`c γ = 0` なら全ての `χ g - 1` が `c a` を殺す」（FittingBlock.lean:290）。`tieIdeal` の `I·ρ₀`、`ρ₀ = n + (1-n)(a-1)`、`n = c₁(γ-1)` から出る条件で、数学的な意味（`γ` で正規化したコサイクルは `a` での値が不変部分に入る）は書かれていない【意味づけは推測】。
- **ダミーの引数**：`IsTameGeneratorFamily 0 q δ 1`（EvenClasses.lean:139、TraceRelations.lean:585, :935）。`ν = 0`、`φ = 1` を入れて「`φ` の条件なし」にしている。
- **`ofGalPlus`**：`G_F → G` は準同型でなく、`ofGalPlus_mul_eq_or`（KummerMaps.lean:180）が `∨` で述べる。`cyclotomicPlus`（:237）はこれを通して定義。`G_F = G ⋊ ⟨c⟩` として述べれば場合分けが消える【推】。
- **`TriangleEntry.kummerCandidate`**（TrianglePrimes.lean:386）：「先の成分に続く時に限り Kummer 写像」。`Nonempty` の証人は零写像（:516）。
- **`HasRootChain` の `t + 1`**：`heckeAction_mul_norm_mul_eq_zero`（TiedTraces.lean:764–767）だけ `p = (X - q^t) H`、鎖の長さ `t + 1`。ほかは長さ `t` と `ht : t ≠ 0`（AuxiliaryPrimeTie.lean:136, :255, :461, :655）。

### 20. 述語に、対象の性質でないものや結論の不等式が入る（F4）【読】

- `IsCommonRibetElement 𝒥 β π c`（FittingBlock.lean:303）：`(∀ i, C (β i) ∈ S) ∧ (∀ i x∈𝓧, β i x = 0) ∧ ∃ f, …`。前の二つは `β` の性質で、元 `f` の性質ではない。`c` は `f` から決まる量。`S` は暗黙引数。
- `IsAuxTwist S Q ψ c`（EvenClasses.lean:134）：`IsAuxiliary ∧ IsFromU1 ∧ ∃ σ, … ∧ ∑ ellVal (ψ (σ k) - 1) ≤ c`。馴生成元 `σ` が `∃`、上界 `c` が引数。
- `IsTraceIdeal`（FittingBlock.lean:236）：4 フィールド（全部条件）。引数 `k : K → J` は `id`（RibetElement.lean:339）、`fun j ↦ j`（DenominatorBound.lean:508、AuxiliaryPrimeTie.lean:586）、`Prod.fst`（RibetLemma.lean:577 ほか）の三通りでしか使わない。
- `LocalChoice`（TiedTraces.lean:73）：データ 3（`ϖ`, `tameUnit`, `ind`）＋条件 5。`ind` は `tameUnit` から決まる（`residueLogarithm`）。
- `TriangleEntry`（TrianglePrimes.lean:377）：データ 3 ＋証明 1。`MayFollow`（:393）：条件 10（引数 `n` は損失 `ℓ^(y·h)`）。
- `HasKummerType`（KummerMaps.lean:454）：条件 4。問題なし。
- `kummerSetting`（:403）：`RelationSetting` の 10 フィールドを埋める（定義は Lib）。

### 21. 具体的な数（そのほか）（F1）

- `D.t = 5 * D.r`、`D.halfGap = D.r ^ 8`、`D.halfGap ^ 2 < ℓ`：DenominatorBound.lean:63–68 の docstring と主張。【読】
- `4 * card n + 2`：`eventually_rootAvoidingIndex_spec`（HeckeStrings.lean:269）の仮定 `∀ j ∈ Set.Icc 1 (4 * card n + 2), ‖y ^ j - 1‖ = 1`。すぐ上の `rootAvoidingIndex_spec`（:227）は `Icc 1 p.natDegree`。`4n + 2` の出どころは主張からは読めない（証明は見ていない）。
- `(D.r + D.t) * D.r` と「`ℓ^i - 1`（`1 ≤ i ≤ D.r`）の最小公倍数」：`isTameType_atLevelPrime`（TraceRelations.lean:658）。【読】
- `2 ^ (4 * (N + t + 3) ^ 27) * classNumber`：`oddClassBound_le`（TraceRelations.lean:83–84）。Lib 由来。【読】
- `4 ≤ 無限素点の数`：`4 ≤ card (InfinitePlace E)`（KummerMaps.lean:874）、`4 ≤ Core.numInfPlaces E`（TrianglePrimes.lean:161, :453, :533, :682）、`4 ≤ D.f`（DenominatorBound.lean:360）。同じ量が三つの名前（F5）。【読】
- `5040`（`CMFieldWithRoot5040`）と `(2 ^ 2 : ℤ_[ℓ]) ∣ cyc a - 1`（EvenClasses.lean:146）、`4 * (… - 1) ^ 2 ∣ ℓ ^ h`（:127）、`ℓ ^ (3 * h)`、`t + 2 ≤ y`（TrianglePrimes.lean:80–82, :453–455）、`2 •`（`z (φ j) = 2 • z g` EvenClasses.lean:115、`2 * ψ frob ∣ n` TrianglePrimes.lean:412、`2 • (z ∘ ofGalPlus)` KummerMaps.lean:553、`∑ (ψ …).val • 2 • z (γ j)` :639）。出どころ：`2` は偶部分 `z + z∘conj`、`4(…)²` はその二乗分、`3h = h + 2h`、`t + 2 = (t - 1) + 3`（`mul_prod_pow_sub_pow_dvd`：`t-1` 個の因子が各 `ℓ^h`、`n ∣ ℓ^(3h)`）。【読（証明 TrianglePrimes.lean:696–704）】
- `defectBound D ℓ / D.t`：`sum_index_mul_defectBound_le`（TraceRelations.lean:742）で指標 1 個の費用が `defectBound / D.t`。`localDefectBound = 4 f · defectBound` の `4f` は局所次数の和【推】。
- `twistError ℓ D = (4 f + 3) r v_ℓ(N) + (1/2)^ℓ` が `sel` の上界と `ram` の上界の両方に使われる（DenominatorBound.lean:1288, :1291）。役割の違う二つの量に同じ数。【読】

### 22. 主張が長く、番号や印がコメントだけ（そのほか）【読】

- `exists_isCommonRibetElement_addVal_le`（RibetLemma.lean:561–605）：仮定 (1)–(7) がコメント、docstring 29 行。
- `ribet_columns`（RibetElement.lean:312–347）：仮定 13 個、コメントで 5 群。
- `exists_ellVal_le_and_diagOp_mem_ellIntegralForms`（DenominatorBound.lean:540–573）、`exists_taylorWilesPlaces_hasRootChain`（:302–333）、`exists_eventually_hasRootChain_mostFrobeniiAt`（:221–246）：結論の (a)(b)(c) がコメント。
- `h_isRepOfType`, `h_quad`（DenominatorBound.lean:551–559）：`∀ (K : Type) [Finite K] (u : K → FinPlace D.E), (∀ k, u k ∉ badPlaces D ℓ) → ∀ x ∈ B.Eigensystem u, …` という「全ての水準で」の仮定が二つ並ぶ。同じ二条件（型つき表現、`(g - ψ g)(g - 1) = 0`）は :497–502、RibetElement.lean:324–328、TraceRelations.lean:928–931 にも対で出る。
**直し方**：(1)–(7) を構造体（「Ribet の設定」）のフィールドにする。型つき表現と二次関係の対は一つの述語に。

### 23. ファイル名・名前空間・docstring の不一致（そのほか）【読】

- `OnePrime.lean`：表題は「Norms, logarithms and first-order deformations of the norm」。中身は純代数（有限群のノルム、族の係数、移送、対数）で、素点は `Residue` 節（:591–670）にしか出ない。名前空間は `New.Patching`。
- 名前空間：`New.Selmer`（大半）、`New.Patching`／`New.Patching.BaseLevel`／`New.Patching.TaylorWilesPlaces`（OnePrime, TiedTraces, AuxiliaryPrimeTie）、`New`（RibetMethod：`blockFlattenAlgEquiv`, `amitsur_…`, `polynomialActionFamily` は `New.`、ほかは `New.Selmer.` を手で付ける）、ルート（TrianglePrimes と HeckeStrings の前半は `New.Selmer.` を各宣言に手書き）。
- RibetLemma.lean:17 の表題コメント：「In that application the data of `New.Selmer.exists_isCommonRibetElement_addVal_le` are as follows」。これは同じファイルの主定理で、応用先（`ribet_columns`）ではない。直前の行は正しく `New.Selmer.ribet_columns` を挙げている。
- TraceRelations.lean の節名 `RibetElement`（:64）は別ファイル RibetElement.lean と同名。RibetMatrices/RibetLemma/FittingBlock の節名は三つとも `RibetFirstOrder`。
- DenominatorBound.lean:29–30：「Its operator is `D.chosenGroupOrder` times that of `exists_operator_ellVal_le_liftValuationBound` (`New.Selmer.exists_operator_det_clearingBound`)」は証明と合っている（確かめた）。
- `denominatorError` の docstring（ClearingBound.lean:30–35）の四項の説明「class group and the odd classes／places above p₀p₁／the idempotent and the automorphisms／congruences between the characters」は、式の四項と順に対応する（候補 1 の読み取りと合う）。ただし三つ目 `2 v(N)` は、このフォルダの主張では `c²`（ノルムの逆と `∂` の分母）として現れ、「べき等元と自己同型」という説明と直接は結びつかない【対応の確認はしていない】。

### 24. `IsConjSelfDual t` の `t` と、鎖の長さ `t`、指標の数 `t`（F6）【読】

RibetElement.lean:160（`IsConjSelfDual t (u x)`）、TraceRelations.lean:233, :318。定義（SelmerHypotheses.lean:302–305）は `tr R(g^c) = cyclotomicInv g ^ (t - 1) * tr R(g⁻¹)` で「`t = 0` は `t = 1` と読む」（自然数の引き算）。同じ `t` が、指標の数（`Fin t`）、鎖の長さ（`HasRootChain … t`）、`IsMainSummandLike D t J R` の引数、`D.t`（上界）として出る。

### 25. `Λ`・`L`・`X` など、作用素・多項式変数の名前（F6）【読】

- `Λ`：出口の作用素（DenominatorBound.lean:1156, :1202）／`R`-代数 `Λ`（RibetMethod.lean:38）／係数環 `Λ`（FittingBlock.lean:330、EvenClasses.lean:162）。
- `X`：多項式の変数／`heckePolyOnForms` の値 `X : ℂ`（HeckeStrings.lean:479、DenominatorBound では `ξ`）。
- ヘッケ作用素：`Ũ = a(φ) U`（`aevalHecke`, TiedTraces.lean:539）。docstring の `L f`（重み付きノルム、:653）は定義名 `weightedSum`。

---

## 2. ファイルごとの読んだ範囲

| ファイル | 行数 | 主張（定義・構造体の全文、定理の docstring と型） | 証明本体 |
|---|---|---|---|
| AuxiliaryPrimeTie.lean | 724 | 全部読んだ | :594–634 だけ |
| DenominatorBound.lean | 1375 | 全部読んだ | :334–360, :574–649, :1075–1151, :1207–1257, :1300–1348 |
| EvenClasses.lean | 268 | 全部読んだ | 見ていない |
| FittingBlock.lean | 778 | 全部読んだ | 見ていない |
| HeckeStrings.lean | 539 | 全部読んだ | grep で `ιℓ.symm` の行だけ |
| KummerMaps.lean | 914 | 全部読んだ（`kummerSetting` のフィールドの証明項も） | 見ていない |
| OnePrime.lean | 941 | 全部読んだ | 見ていない |
| RibetElement.lean | 446 | 全部読んだ | 見ていない |
| RibetLemma.lean | 699 | 全部読んだ | 見ていない |
| RibetMatrices.lean | 1021 | 全部読んだ | 見ていない |
| RibetMethod.lean | 582 | 全部読んだ | 見ていない（`traceIdeal` の定義内の証明項は読んだ） |
| TateTwistCocycles.lean | 303 | 全部読んだ | 見ていない |
| TiedTraces.lean | 820 | 全部読んだ | grep で `ιℓ.symm` の行だけ |
| TraceRelations.lean | 1002 | 全部読んだ | :989–998 だけ（grep で `8 * D.f` の行） |
| TrianglePrimes.lean | 740 | 全部読んだ | :690–741 |

フォルダの外で定義を確かめたもの：`Congruences/ClearingBound.lean`（全文）、`Congruences/GaloisRepresentations/SelmerHypotheses.lean`:300–385（`twistError`, `IsTwistedLattice`, `HasTwistedLattice`, `crystallineSelmerLength`, `HasDivisibleSelmerLengthLe`）、`OneLift/TestedForms.lean`:400–448（`IsOrthogonalToFalseLifts`, `DenominatorLe`）、`Lib/LocalGL/SphericalChainLemma.lean`:47–50（`HasRootChain`）、`Lib/GaloisRep/TaylorWiles.lean`:352–357, :457–468（`diagOp`, `heckeAlgebra`, `heckeAction`）、`Lib/GaloisRep/Main/SelmerModules.lean`:173–179（`shaLocalSet`）、`Congruences/LocalLoss/Basic.lean`:151–155（`defectBound`）、`AttachedRepresentations.lean`:212（`primePowDivisibilityBound`）。それ以外の外の定義（`IsLiftSetting`, `IsRepOfType`, `IsMainSummandLike` の中身、`InClass`, `dualDefect`, `RelationSetting`, `TaylorWilesPlaces`, `BaseLevel`, `mostFrobeniiAt` など）は、このフォルダの docstring の説明に頼っており、定義は読んでいない。

骨組みを作る際、定理の主張の終わり（`:= by` など）は機械的に判定した。15 ファイルとも、出力を読んで主張が途中で切れていないことを目で確かめたが、`rfl` 一行の補題など数件は証明項も一緒に表示されている（内容に影響なし）。
