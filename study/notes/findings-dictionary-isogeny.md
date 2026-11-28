# 標準データのテータ級数の「辞書」は、同種を通す方が簡単に証明できるか

書いたのは Claude（AI）。2026-11-28。対象は grh（上流コミット 72fead1）の `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`（`grh/src/New/Derivatives/Vacuum/StandardDataProducts.lean:478`。以下「辞書」）。compact は比べるために見た。区別の書き方は次のとおり。

- **引用**：Lean の文面。
- **確認**：ソースか依存データで確かめた事実。
- **推測**：「解釈（推測を含む）」と書く。

## 結論

**大きく簡単になる見込みは低い。** 理由は三つある。

1. **今の証明は、すでに「複素トーラスの準同型による引き戻し」になっている**（確認）。辞書の中核 `exists_isResolutionProduct_of_isTightFrame`（`TightFrames.lean:860`）は、次の手順で進む。
   - タイトなフレーム $w$ から一次写像 $A : \mathbb{C}^{\Phi\times n} \to \mathbb{C}^{I\times n}$ を作る。成分は $A_i z = (b/\mathrm{areaScale})\sum_\tau \overline{\tau(w_j)}\,z_{(\tau,k)}$。
   - $A$ が格子 $\bar\delta\mathfrak{a}_0^n$ を曲線の周期 $\Lambda^{I\times n}$ に写すことを示す（`h_period`）。
   - $A$ による $C^{I\times n}$ のエルミート形式の引き戻しの和が、標準の形式になることを示す（`sum_pullForm_resolutionLinearForm_apply`。フレームがタイトであることを使う）。
   - こうして $S = \prod_i \theta\circ A_i$ がその格子のテータ関数になり（Lib の `thetaShift_prod`）、ヴェイユのモデルのベクトル $F$ に戻される。

   これは同種 $\mathbb{C}^{\Phi\times n}/\bar\delta\mathfrak{a}_0^n \to C^{I\times n}$ に沿ったテータ関数の引き戻しそのもので、「同種」という名前の対象を立てていないだけである。
2. **閉包の大部分は主張を書くだけで要る**（確認）。辞書の閉包は New 218・Lib 2547 だが、主張（型）の閉包だけで New 148・Lib 2205 になる。主な Lib は Weil.Construction 429、Adelic.Adeles 261、ClassField.Places 236、CM.Sigma 152。どんな別の証明に変えても、外せるのは証明だけで要る部分の New 70・Lib 342 だけ。そのうち 157 は `Lib.Weil.MixedModel`、47 は `Lib.CM.Integrality`。
3. **Lib のアーベル多様体の同種は、形が合わない**（確認と推測）。`Lib/Shimura/AbelianScheme` の `IsIsogeny` は、有限・平坦・全射な準同型の定義で、テータ関数と結びついていない。`Uniformisation/TorusModel` の `IsIsogenyOfMatrix` は、同じ PEL データの族の対象どうしを、正方行列 $z \in GL_n(E)$ で結ぶものだけを扱う。$\mathbb{C}^{\Phi\times n} \to C^{I\times n}$（$I\times n \ne \Phi\times n$、行き先は楕円曲線の積）には当てはまらない。同種の経路に切り替えるには、下の 3. に挙げる主張を新しく作る必要があり、かえって重くなりそう（推測）。

**難しいのは恒等式か整数性か。** 部品を一つずつ外して閉包がどれだけ減るかを数えた（確認。`study/data/grh/dictionary-parts.md`）。

- 恒等式の側（フレームの引き戻し A とフーリエ反転 B）を外すと、Lib が 282 減る。そのほとんどは真空の展開（B）の `Lib.Weil.MixedModel` 157 と `Lib.Weil.Construction` 40。
- 整数性の側（一つの曲線の整数性 C）を外すと、Lib が 62 減る（`Lib.CM.Integrality` 43、`Lib.CM.FormalGroup` 14）。
- 分解の整数性（E）は、外しても New 2 しか減らない。

重いのは、関数としての恒等式そのものではない。整な真空を一つのベクトルの平行移動に展開するフーリエ反転（ヴェイユの混合モデル）の方である。同種の経路でも、この段は置き換わらない（推測。下の 3.）。

**小さく整理できそうな所**（推測）：一つの曲線の段を、一般の切断版 `CMLattice.exists_rescale_eq_theta_pow_mul`（`Lib/CM/Integrality/IsogenyIntegrality.lean:45`。閉包 468、Lib のみ）に揃えると、`mem_thetaMultiples_of_jetSeries_eq_prod` まわりの特殊化を少し減らせるかもしれない。閉包はほとんど変わらない。

## 1. 今の証明が何をしているか（grh）

辞書の証明（`StandardDataProducts.lean:478`）の流れ：

1. **真空の展開**（`exists_isVacuumExpansion`、同 :367）
   - 長さ $b^2$（$b$ は $p$ と素）のタイトなフレーム $w$ を取る（`exists_coprime_isTightFrame_sq`）。$p \nmid q_1$ なら $\zeta$ の冪の $b$ 回の繰り返し、そうでなければ `exists_isTightFrame_coprime`（ShortVectors.lean）。
   - そのフレームに沿った θ の積を引き戻したベクトル $F$ を作る（`exists_isResolutionProduct_of_isTightFrame`）。
   - 整な真空を、$F$ の平行移動 $\varrho(y_j)F$（$b y_j$ は整）の $\iota_p$-整な係数 $a_j$ の一次結合に書く（`exists_intVacuum_eq_sum_of_isThetaFunction`）。
2. **生成元ごとに**：標準データの生成元（整な真空を、$\delta x$ が $p$ の上で整な点 $x$ で平行移動したもの）は、$F$ の平行移動 $\varrho(x + y_j)F$ の整な一次結合になる。ハイゼンベルクの作用素の係数は 1 の冪根（`exists_finHeisenbergOp_rho_eq_smul`）。
3. **有理点への置き換え**：$\varrho(x)F = \varrho(\gamma)F$ となる有理点 $\gamma \in E^n$ と、$p$ と素な $m$ で $m\delta\gamma$ が格子に入るものを取る（`exists_rho_finiteImage_eq_and_coprime_mul_mem`）。
4. **一つの曲線へ**：$\varrho(\gamma)F$ のテータ級数は、θ の平行移動 $T_{t_i}\theta$ を一次形式で読んだものの積（`IsVacuumExpansion.jetSeries_eq_prod`）。平行移動の量 $t_i$ は、$k\delta$ 倍で周期になる（`mul_neg_sum_mul_conj_mem_cmCurve_lattice`）。一つの曲線の補題 `exists_prod_twistedTranslate_eq_thetaProd_mul` で、各因子は $\theta^N \times$ 整な級数になる（`mem_thetaMultiples_of_jetSeries_eq_prod`）。
5. **まとめ**：「主張が成り立つベクトル」の集合 `thetaMultiples` は $\iota_p$-整な一次結合で閉じているので、標準データ全体に広がる。分解は $w/(bm)$（$m$ は $p$ と素）、重複度は $m^2$。

### (a)(b)(c) はどこで示されているか

**(a) 関数の恒等式**
- 中核は `exists_isResolutionProduct_of_isTightFrame`（TightFrames.lean:860）。
  - 一次写像 $A_i$ が格子を周期に写す：`h_period`。$\mathfrak{a}_0$ が $\mathcal{O}_K$ 上で自己双対であることを使う（`sum_mul_conj_mem_quadInt`）。
  - 形式が合う：`sum_pullForm_resolutionLinearForm_apply`。タイトであることと、曲線の面積で尺度を合わせる。
  - $S$ が平行移動で不変：`normalizedShift_prod_comp_of_mem_lattice`。Lib の `thetaShift_prod` と `multiplier_eq_canonicalMultiplier` を使う。
  - テータ関数からヴェイユのベクトルへ：Lib の `Space.exists_entireTheta_eq_of_isThetaFunction`（`Lib/Weil/Construction/FourierInversion.lean:401`。格子は $\bar\delta\mathfrak{a}_0^n$ に固定）。
- 真空を $F$ の平行移動で書く：`exists_intVacuum_eq_sum_of_isThetaFunction`。Lib の `Space.exists_fourier_coefficients`（同 :421）。
- 平行移動したもののテータ級数が積になる：`IsResolutionProduct.jetSeries_translate`。

**(b) H が整であること**
- 係数 $a_j$ が整：整な真空の値が整であること（`norm_intVacuum_le_one`、IntegralVacuum.lean）と、$M = (b^2)^{\#(\Phi\times n)}$ が $p$ と素であること。
- ハイゼンベルクの係数は 1 の冪根。
- **中心は一つの曲線の段**：Lib の `CMLattice.exists_rescale_twistedTranslate_eq_theta_pow_mul`（`IsogenyIntegrality.lean:137`）。引用：「`(T_v θ)(δ̄ z)` の級数は `θ` の級数の `N` 乗と `C.integralSeriesRing` の元の積」。中身は、$\bar\delta$ 倍が次数 $N$ の同種であること（`PeriodPair.IsIsogeny`）と、ねじれ点での値の整数性（`Lib/CM/Integrality/TorsionValues`、IntegralSections の整数性の原理）。
- 多変数への代入：`subst_mem_multiSeriesRing`。

**(c) u_j が p の上で整**
- `finiteImage_resolutionVectors_mem`：$w \in \mathfrak{a}_0$ で、$bm$ が $p$ と素だから、$w/(bm)$ は $p$ の上で整。算術だけ。
- 前提として、長さが $p$ と素なタイトなフレームの存在（`exists_coprime_isTightFrame_sq`）。$p \mid q_1$ の場合は ShortVectors.lean の構成を使い、New 36 宣言がこれ固有。

### 部品ごとの大きさ（確認。`study/data/grh/dictionary-parts.md`）

| 部品 | 中身 | 外したときに減る量 |
|---|---|---|
| A フレームの引き戻し | (a) | New 7・Lib 7 |
| B 真空の展開 | (a)＋(b) の係数 | New 10・Lib 274（MixedModel 157、Weil.Construction 40、Adelic.Unitary 28） |
| C 一つの曲線の整数性 | (b) | New 1・Lib 62（CM.Integrality 43、CM.FormalGroup 14） |
| D フレームの存在 | (c) の前提 | New 36・Lib 2 |
| E 分解の整数性 | (c) | New 2・Lib 0 |

A の閉包は B の閉包にほぼ含まれる。どちらもヴェイユの構成を使うので、A だけ外してもほとんど減らない。

**解釈（推測を含む）**：難しさは三か所に分かれている。
- 「テータ関数をヴェイユのモデルのベクトルに戻すこと」と「真空の展開」（フーリエ反転、ヴェイユの混合モデル）。
- 一つの曲線の整数性（ねじれ点の値）。
- $p \mid q_1$ のときのフレームの構成。

恒等式の幾何（引き戻し）の部分は、すでに短い。

## 2. Lib にある材料（grh）

調べたのは grh だけ（エージェントの調査と、私の確かめ）。

### 閉包に入っていて、今の証明が使っているもの（確認）

**多変数の引き戻し**
- `pullForm`（`Lib/Shimura/ComplexTheta/AppellHumbertData.lean:92`）。
- `thetaShift_prod`（`DimensionFormula.lean:722`）。引用：
  ```
  thetaShift (∑ i, pullForm (A i) (B i)) u (∏ i, f i ∘ A i) = ∏ i, thetaShift (B i) (A i u) (f i) ∘ A i
  ```
  多変数の同種公式にあたる Lib の文は、これ一本。
- `ThetaTori.normalizedShift`、`canonicalMultiplier`。

**一変数の同種**
- `PeriodPair.IsIsogeny`（`CM/Sigma/Basic.lean:86`）。
- `CM/Sigma/ThetaSections.lean` の補題群：`hermitianForm_mul_of_isIsogeny`、`twistedTranslate_comp_isogeny`、`multiplier_mul_of_isIsogeny`、`comp_mul_mem_sections`。
- `torsionValue_comp_isogeny`、`HasIntegralValues.comp_isogeny`（TorsionValues.lean）。

**整数性**：`exists_rescale_twistedTranslate_eq_theta_pow_mul`、`multiSeriesRing`、`subst_mem_multiSeriesRing`。

**ヴェイユの側**：`exists_entireTheta_eq_of_isThetaFunction`、`exists_fourier_coefficients`。ヴェイユのモデルが格子の取り替え（同種）とどう両立するか（関手性）は、述べていない。

### 閉包に入っていないもの

| 宣言 | 中身 | 肩代わりできそうか |
|---|---|---|
| `CMLattice.exists_rescale_eq_theta_pow_mul`（IsogenyIntegrality.lean:45） | 一般の切断 $G$（次数 $n$、ねじれ点の値が整）と次数 $N$ の同種 $a$ について、$G(az)$ の級数は $(\theta^N)^n \times$ 整な級数 | (b) の一般化。少し整理できるかも（推測） |
| `CMLattice.norm_le_one_of_mapsTo_lattice`（同 :127） | $a\Lambda \subset \Lambda'$ なら $\lvert\iota_p a\rvert \le 1$ | (c) には合わない。スカラー一つと埋め込み一つの話で、$p$ の上のすべての有限素点での整数性は扱えない（推測） |
| `IsIsogeny`（`Shimura/AbelianScheme/Basic.lean:95`） | 有限・平坦・全射な準同型。IsogenyFlatness などはスキーム論の性質だけ | (a)(b)(c) のどれにも直接は効かない |
| `TorusModel.IsIsogenyOfMatrix`（`Uniformisation/TorusModel.lean:666`）、`exists_isogeny`（:784） | $z \in GL_n(E)$ で、同じ PEL 族の対象どうしの $\mathcal{O}_E$-線形な同種を作る。$k = g'^{-1}zg$ の整数性は仮定 | 向きが逆（線形データからスキームの準同型を作る）。正方でない写像には当てはまらない（推測） |
| `Variety.exists_hom_of_hasThetaCoords`（`Shimura/ArcExtension.lean:555`） | テータ座標から準同型 $\psi$ で $\psi^*[M] = \mu\cdot[N]$ となるものを作る | スキームの側への持ち上げで、(a) には要らない（推測） |
| `ThetaTori.isAppellHumbert_canonicalMultiplier` など | アペル・ハンベールの条件 | (a) を「アペル・ハンベールのデータの引き戻し」として整えるのに使えるかもしれない。今の証明は平行移動での不変性しか要らないので、短くはならない（推測） |

## 3. 同種を通す経路の見積もり（推測）

**筋書き**
1. $\mathcal{A} = \mathbb{C}^{\Phi\times n}/\bar\delta\mathfrak{a}_0^n$ と $C^{I\times n}$ の同種 $A$ を対象として立てる。
2. $C^{I\times n}$ の偏極 $\boxtimes \mathcal{L}_C$ を $A$ で引き戻すと、$\mathcal{A}$ の標準の偏極になる（タイトなフレームの条件）。
3. 同種公式から $A^*(\boxtimes\theta) \in H^0(\mathcal{A}, A^*\mathcal{L})$ となる。
4. ヴェイユのモデルの関手性で、これを標準データと結ぶ。
5. 整数性は「同種は整なテータ級数を整な級数に引き戻す」から出す。

**今の証明と比べると**
- 1〜3 は、今の `h_period`、`sum_pullForm_…`、`thetaShift_prod` と同じ内容を、名前を付けて言い直すだけ。行数はほとんど変わらない。
- 4 は今と同じくフーリエ反転が要る（関手性の文が Lib に無いので、新しく作るとかえって重い）。
- 5 は、多変数の同種による整数性が Lib に無い。今は一変数の段（C）に帰着していて、それが一番短い。
- (c) は算術だけで済んでいて、同種は役に立たない。

**新しく要る Lib の主張**（エージェントの grep による。網羅しているかは推測）
1. 一般の引き戻しの補題：$\varphi(L') \subset L$ なら、$f \in B.\mathrm{thetaSpace}\,\chi$ から $f\circ\varphi \in (\mathrm{pullForm}\,\varphi\,B).\mathrm{thetaSpace}(\chi\circ\varphi)$。
2. 積のトーラスと、pullForm の和で入るアペル・ハンベールのデータの一般の文。
3. ヴェイユのモデルの関手性（格子を同種で変えたときの entireTheta の対応）。
4. 多変数の同種による整数性。
5. 正方でない同種（E のトーラスから楕円曲線の積へ）を表す対象。

**見込み**：短くなるのは多くても数十行で、新しく要るもの（1〜5）の方が重い。数学の見通しとして「これは同種による引き戻しだ」と注釈やドキュメントに書く価値はあるが、証明の経路として切り替える利点は小さい。

## 4. compact との比べ

（エージェントの調査。数は `dg.py` と depgraph の閉包。）

- **compact は辞書の関数の等式を証明しない**（確認）。
  - 関数の等式が出るのは、フレームに沿ったベクトル $F$ の段まで（`exists_finitePart_of_isTightFrame`、`grh-compact/src/New/Curve/FrameSections.lean:89`。grh の `IsResolutionProduct` にあたる）。
  - そこから先は `Parameters.norm_jetSeries_le`（`Curve/ConjugatesOfJets.lean:55`）で、「θ 積の族 `thetaProducts` のすべての元で $\lvert\iota_p L(\Theta)\rvert \le r$ なら、標準データ $f$ でも $\lvert\iota_p L(\mathrm{jetSeries}\,f)\rvert \le r$」と、一次形式 $L$ の上界として受け渡す。
  - 一つの曲線の整数性は、正規形の側（`thetaProducts_normal_form`、`exists_formal_parameter`）に置かれている。
  - $F$ の存在と真空の展開は、Lib に入っている（`Space.exists_entireTheta_eq`、`Lib/Weil/Construction/FockThetaFunctions.lean:66`、`Space.VacuumExpansion`）。
- **大きさ**（共有の補助の証明を除く見方）：

  | 版 | 宣言 | 閉包 | うち New |
  |---|---|---:|---:|
  | grh | 辞書 | 2765 | 218 |
  | compact | `norm_jetSeries_le` | 1984 | 103 |

  Lib の上位フォルダの比べ：Lib.CM は grh 415 に対し compact 166、Lib.Weil は 672 に対し 418。compact は真空の展開の一部を Lib に入れているので、New の数をそのまま比べることはできない（推測）。
- **同種の経路に近いのは grh**（推測）。grh の辞書は、結論が関数の等式「標準データのテータ級数 = 一次形式に沿った θ の積の $N$ 乗 × 整な級数」で、引き戻しと同種公式の形が主張に残っている。compact は、等式を一次形式の上界の受け渡しに置き換えているので、幾何の形は表に出ない。代わりに、辞書の段そのものが小さい。

## 5. ほかの使われ方（grh。確認）

辞書を直接使う宣言は二つ。

| 直接使う宣言 | それを使う宣言 |
|---|---|
| `exists_hasNormalForm_jetSeries`（Vacuum/Divisibility.lean）：③ の側。$\delta = 1$ で正規形と組み合わせる | `norm_jet_minorProd_jetSeries_le`、`norm_schurJet_jetSeries_le_of_charges` |
| `norm_jet_jetSeries_le_one`（同）：**すべての素数での jet の整数性**。一般の $\delta$ を使う | `norm_jet_jetSeries_le_pow`、`New.Rows.norm_modKernelScale_mul_modKernelStdSpace_le_one` |

辞書に依存する宣言は 128（すべて New）。多いのは OneLift.ComparisonOperator.GluingMaps 33、Reduction.ShortAndEnough 20、OneLift.LiftVolumeHeight 10、UpperBound.Divisibility.LocalDivisibility 7。経路を変えても辞書の主張を保てば、影響はこのファイルの中に収まる（主張は不変なので）。

## 材料と道具

- `study/tools/dictionary_parts.py` → `study/data/grh/dictionary-parts.md`：部品ごとの閉包、外したときに減る量、主張の閉包、使う側。
- compact の数は `study/tools/dg.py`（`info`、`closure`）と `depgraph.Graph(drop_shared_proofs=True)` で数えた。その場の計算で、ファイルには残していない。
- 読んだソース：
  - grh：`New/Derivatives/Vacuum/StandardDataProducts.lean`、`TightFrames.lean`、`Lib/CM/Integrality/IsogenyIntegrality.lean`、`Lib/Weil/Construction/FourierInversion.lean`、`Lib/Shimura/ComplexTheta/DimensionFormula.lean`、`Lib/Shimura/Uniformisation/TorusModel.lean`、`Lib/Shimura/AbelianScheme/Basic.lean`
  - compact：`New/Curve/ThetaProducts.lean`、`ConjugatesOfJets.lean`、`FrameSections.lean`、`FormalParameter.lean`
