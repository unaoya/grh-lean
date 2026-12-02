# Lib の下調べ：保型形式とテータの系統（Adelic、Weil、SiegelWeil、GLn、DiscreteSeries、CM）

## 結論（30 行以内）
1. 六つのフォルダの宣言は 7,716（自動生成の補題は親に寄せた数）。どこからも届かない宣言は 238。使い手が New の一つのフォルダだけのものは 2,323（30%）。四つ以上のフォルダが使うものは約 3,800。
2. 使い手が一つの主題に偏る大きな塊が六つある（ファイルの単位）。合わせて約 3,000 宣言。
   - 跡公式 `Adelic/TraceFormula`：484。使い手は AutomorphicForm だけ。
   - 交換：`SiegelWeil/{Tower,SingularForms,LineParabolics}` と `Weil/{LineSlices,TameGaussSum}` で約 430。
   - ポアンカレ写像：`DiscreteSeries/{Bessel,Bruhat,ArchimedeanCells}`、`SiegelWeil/OneVector`、`Adelic/Reduction/LatticeCovolumes` で約 670。
   - テータ関数と jet：`CM` の全部と `Weil/ThetaExpansions` ほかで約 810。
   - 下界・ThetaLift：`GLn/{Branching,Dual}`、`DiscreteSeries/Holomorphic`、`Weil/HolomorphicTheta`、`SiegelWeil/{RallisInner,UnramifiedSeries,LatticeNeighbours}`。
   - 上界：`Weil/Periods` の半分。
3. フォルダの名前と、実際の主題・使い手が合わない所が多い。
   - `DiscreteSeries/{Bessel,Bruhat,ArchimedeanCells}`（名前空間 `New.Floors`）と `SiegelWeil/OneVector` は、ポアンカレ写像の局所の理論である。
   - Lib にある `New.Exchange.` の名前空間の宣言は 478。そのうち SiegelWeil に 283、Weil に 176。
   - `Weil/DualPair/Defs` は数体の法 `Modulus` を持っている。
   - `Weil/Construction/WeilData` は CM 体の算術のデータである。
   - `Weil/Unramified/HeckeGL` は $GL_n(\mathcal O_w)$ の局所ヘッケ代数である。
   - `Adelic/Hecke/{WeightsAndPolynomials,MatrixWeightsAndSubstitutions}` は、行列の多項式環の代数である。
4. 輪の原因は、フォルダの中身が主題の上下にまたがっていることにある。「下」の部品を下へ動かせば、多くはほどける。
   - Weil の下の部品 `Modulus`、`WeilData`、`HeckeGL`、ℂ の一般の instance を下ろす。
   - Adelic の下の部品 `QuotientMeasure.Basic`、`AdelicMatrixSpaces`、`Hecke` の多項式を下ろす。
   - GLn の代数の部分を、DiscreteSeries の Haar より下に置く。
   - 主題の順の案（plan3、8 節）を依存のデータで確かめた。逆向きの辺は、今の 568（ファイルと行き先の対の数）から 14 に減る。残りは補題を 1〜2 本ずつ動かす種類のもの。Lean では試していない。
5. New との境目には、分ける理由が見当たらない所が多い。
   - `New/DiscreteSeries` は 9 ファイル・319 宣言すべてが D なしの一般論である。New の中で依存するのは `YoungDiagram.SteepParameters` の `IsSteep` だけ。
   - `New/Exchange` も D なし。その Lib 側が、上に挙げた交換の塊である。
   - `New/AutomorphicForm/General`（約 75）、`New/ThetaLift/{DescentPair,EdgePairs,Chains}`（約 450）、`New/ThetaFunction/{CurveTheta,LeastValuation,ThetaProducts,General}`（約 280）は、Lib の同じ主題の上にじかに乗る一般論である。
6. Mathlib との関係。
   - すでに Mathlib を使っているもの：`𝔸f`（`FiniteAdeleRing`）、`FinPlace`（`HeightOneSpectrum`）、`LocField`（`adicCompletion`）、`IsCMField`、`PeriodPair`・℘・$g_2,g_3$、`ℂ_[p]`。
   - 二重の定義（同じ概念を自前で定義し直しているもの）：アデール環 `𝔸 E := (InfinitePlace E → ℂ) × 𝔸f E` と Mathlib の `NumberField.AdeleRing`／`IdeleGroup`。`U 1` と `Matrix.unitaryGroup`。商の測度と `IsFundamentalDomain`。
   - 余分な instance が一つある：`instance : SMulCommClass ℂ ℝ ℂ := inferInstance`。
   - CM の形式群は、Mathlib の `FormalGroup` を使っていない。
7. 本当に不要と見る宣言は、約 130。
   - 使われない定理 102、使われない定義 3。
   - Lib の中だけで使われる定義と `_spec` の組で、全体が死んでいるもの約 26。
   - 残りは、自動生成の名前 46、simp・ext の補題 44、coe 系などの instance 17。データに出ないだけのものとして残す。
8. 証明に固有の事情。
   - 5040 の根（`HasPrimitiveRoot5040`）を、`WeilData` を通じて Weil の 48 ファイル・SiegelWeil の 20 ファイルが仮定している。ヴェイユ表現の構成そのものが 5040 に縛られている。
   - CM はすべて $d\equiv7\pmod 8$（`PrimeSevenModEight`）の上にある。

## 0. 材料と作ったもの
読み方：作ったものの一覧。

- リポジトリに書いたのは、まとまりの表 `/Users/sugakubunka/LEAN_Projects/grh-lean/study/tools/lib-automorphic-clusters.json`（L1〜L18。`thetalift-clusters.json` と同じ形）だけ。
- 作業用のフォルダ `/private/tmp/claude-501/-Users-sugakubunka-LEAN-Projects-grh-lean/cfbc0813-e9dd-4a25-90eb-a16cb1697976/scratchpad/lib3/` に置いたもの。

| ファイル | 中身 |
|---|---|
| `mod_users.py`、`mod_users.tsv`、`sub_users.tsv` | モジュールごと・サブフォルダごとの使い手の分布 |
| `folder_edges.py`、`edges.md` | フォルダの対の辺（寄せた後）と、細い辺の宣言の単位の一覧 |
| `pair_modules.py`、`pair_modules{,2,3}.md` | フォルダの対の辺を、モジュールの対ごとに数えたもの |
| `direct_users.py` | Lib の単位を直接使う New のモジュール |
| `new_modules.py`、`new_modules.md` | New のモジュールごとの D（`New.Setting`）の使用と、使う Lib の単位 |
| `unreached.py`、`unreached.tsv` | 届かない宣言の分類 |
| `namespaces.md` | 名前空間の分布 |
| `cluster_deps.md` | `cluster_deps.py` の出力 |
| `layout_check_lib.py`、`plan1.json`〜`plan3.json`、`split3.tsv` | 配置の案の検査 |

- `layout_check_lib.py` は `layout_check.py` の写しである。Lib のモジュールにも規則が当たるように、一行だけ変えた。
- Lean は書き換えていない。ビルドも git の操作もしていない。

## 1. 主題の地図（サブフォルダの単位）
読み方：ファイルの冒頭の注釈を、機械で抜き出して読んだ（`headers.py`）。証明は読んでいない。文献はほとんど拾っていない。

**Adelic**（85 ファイル、31,881 行）
| サブフォルダ | 主題 |
|---|---|
| FiniteAdeles | `𝔸f E`（= Mathlib `FiniteAdeleRing`）、`𝔸 E`$=\prod_{w\mid\infty}\mathbb C\times\mathbb A_f$、`Ô`、局所体、標準の加法指標 |
| Adeles | イデールの絶対値 `ideleAbs`、ハール測度の伸び、CM 体の判定、組の分解 |
| AdelicMatrixSpaces | 行列の構成（`blockDiagAlg`、`diagTorus`）と対角の埋め込み |
| Unitary | CM 体の上のアデールのユニタリ群 $G=G_\infty\times G_f$、`Space`（エルミート空間）、レベル、強近似 |
| UnitaryArithmetic | 素点ごとの成分、合同部分群、有理点、弱近似 |
| HermitianIsometries | Witt の定理（体と `Ô` の上）、Landherr、岩澤分解、ハッセ原理 |
| QuotientMeasure | 切り落とし（cutoff）による商の測度、展開（unfolding）、周期のフーリエ |
| Reduction | 簡約理論、Mahler の判定、有限体積、Minkowski の定理、格子の余体積 |
| Hecke | 抽象群のレベル空間・ヘッケ作用素・類和。行列の多項式（`MatrixPoly`、`diagramWeight`） |
| SemilocalAnalysis | 有限個の完備化の積、局所因子、馴分岐の局所指標 |
| AutomorphicForms | 保型形式、ペテルソン積、尖点性、代数的保型形式、p 進ゲージ |
| TraceFormula | 単純な跡公式による跡の比較（尖点的な試験関数、直線の固定群） |

**Weil**（67 ファイル、35,576 行）
| サブフォルダ | 主題 |
|---|---|
| HeisenbergRepresentation | 抽象のハイゼンベルク模型、真空、シューアの補題、ヴェイユ作用素 |
| Construction | `WeilData`、アデールのヴェイユ表現 $\mathcal S(V)$、有限の乗数とコサイクル、シュワルツ・ブリュア、真空の射影 |
| Fock | $U(\varepsilon)$ のフォック模型、調和行列係数、多項式ベクトル |
| OscillatorData | フォックの双対対の操作 |
| MixedModel | 等方的な分解（Witt 分解）、混合模型、テータの不変性、零項 |
| DualPair | 双対対 $U(S)\times U(T)$ のヴェイユ作用とテータ核、法 $\mathfrak m$ を法とする核、収束、ガロアの法則 |
| DualPairIntegrals | 適合した分解、テータ積分 |
| ThetaFunctionals | テータ汎関数の選び方によらないこと |
| ThetaExpansions | 有理ベクトルとテータ関数の辞書、jet の級数 |
| Lift、Seesaw、CompactLift、HolomorphicTheta | テータ持ち上げ、シーソー、定値群の間の持ち上げ、正則データ |
| Periods | 次数つきのエルミート空間 $X\oplus J_s$、ベッセル部分群、定数項、シーソーの展開 |
| LineSlices、TameGaussSum | 直線の放物型での切り口、局所ガウス和（交換のため） |
| Unramified | 素点での $GL_n$ のヘッケ、分解する素点のヘッケ多項式、持ち上げを通るヘッケ |

**SiegelWeil**（27 ファイル）
| サブフォルダ | 主題 |
|---|---|
| Formula | ラグランジアン、ヴェイユの範囲でのシーゲル・ヴェイユ公式、強近似 |
| RallisInner | 倍化、ラリスの内積公式（`IsSharp`）、再生公式 |
| UnramifiedSeries、LatticeNeighbours | 真空の係数、標準格子の隣 |
| Tower | 定数項のテイト積分、関数等式、$L_*$（交換の塔） |
| SingularForms、LineParabolics | 単項係数で決まる特異形式、直線の項 |
| OneVector | 一つのベクトルのシーゲル・ヴェイユ、局所密度（ポアンカレ写像のため） |
| Mass | 定値の格子の質量 |

**GLn**（14 ファイル）
| サブフォルダ | 主題 |
|---|---|
| SchurModule | 多項式模型のシューア加群、小行列式の積の基底、ワイル核、シューアの直交性、偏極 |
| Branching | $GL(n+1)\to GL(n)\times GL(1)$ の整な分岐写像と、ノルムの評価 |
| Dual | 整な表現の双対、カルタン積 |

**DiscreteSeries**（40 ファイル、24,680 行）
| サブフォルダ | 主題 |
|---|---|
| Haar | ケイリー座標による $U(J)$ の明示的なハール測度、グラム写像、$U(n)$ の全質量 1 |
| UnitaryLieActions、Rigidity、HighestWeightCoefficients | $\mathfrak{gl}_n$ 加群、カシミール、最高ベクトル、極大コンパクト |
| HarishChandra、FlenstedJensen、FlagIntegrals | 離散系列のパラメータ、$c_\lambda$、$e_\lambda$、二乗可積分性 |
| Character | 形式次数（Harish-Chandra）、ワイルの指標公式、軌道積分 |
| OscillatorActions、Theta | フォックの双対対、結合調和、局所テータ対応（Howe） |
| Holomorphic | 正則離散系列、尖点から離れた頂点 |
| Bessel、Bruhat、ArchimedeanCells | 名前空間 `Floors`・`Shape`・`RealPlace`。ベッセル関数、ブリュア分解、床の測度、ℂ での極座標 |

**CM**（17 ファイル）
- Sigma：$\sigma$・℘、CM 格子、テータ切断。
- Integrality：整性、良い還元、$\log\theta$。
- FormalGroup：形式パラメータ、非分離次数。
- KroneckerLimit、ChowlaSelberg、ConjugateCurve、FiniteLattices。
- 前提はすべて $K=\mathbb Q(\sqrt{-d})$、$d\equiv7\pmod8$。

## 2. 使い手で分けたまとまり
読み方：機械の集計（`lib-users.tsv` を、モジュールとサブフォルダの単位で集めたもの）。
- 「広い」は使い手が 4 つ以上。
- 良いひねりの D への当てはめが LowerBound にあるので、「GoodTwists+LowerBound」は良いひねりと読む。
- SiegelWeil の `RallisInner`・`UnramifiedSeries`・`LatticeNeighbours` に GoodTwists が付くのは、Lib の `GaloisRep/Main/ThetaLift` を通るためである。

**フォルダごと**（`lib-users.md` から）
| フォルダ | 宣言 | 届かない | 使い手 1 | 2〜3 | 4 以上 | 使い手が一つのものの内訳 |
|---|---:|---:|---:|---:|---:|---|
| Adelic | 2246 | 93 | 618 | 317 | 1218 | AutomorphicForm 414、PoincareMap 96、Exchange 53 |
| Weil | 2242 | 82 | 489 | 518 | 1153 | Exchange 157、UpperBound 120、LowerBound 107 |
| SiegelWeil | 726 | 12 | 458 | 196 | 60 | Exchange 338、PoincareMap 81 |
| GLn | 456 | 14 | 59 | 170 | 213 | LowerBound 38 |
| DiscreteSeries | 1399 | 26 | 527 | 206 | 640 | PoincareMap 463、LowerBound 55 |
| CM | 647 | 11 | 172 | 452 | 12 | ThetaFunction 171（2〜3 も JetEstimates+ThetaFunction） |

**まとまり**（`lib-automorphic-clusters.json`。大きさは `cluster_deps.py` の出力）
| まとまり | 中身（今のファイル） | 宣言 | 使い手 |
|---|---|---:|---|
| L1 数体とアデール | Adelic/{FiniteAdeles,Adeles} | 299 | 広い |
| L2 群・測度・ヘッケの道具 | Adelic/{QuotientMeasure,Hecke,AdelicMatrixSpaces} | 292 | 広い |
| L3 エルミート空間とユニタリ群 | Adelic/{Unitary,UnitaryArithmetic,HermitianIsometries,Reduction}、Weil/MixedModel/IsotropicSplitting | 786 | 広い |
| L4 半局所の解析 | Adelic/SemilocalAnalysis | 87 | PoincareMap・Exchange |
| L5 保型形式とヘッケ | Adelic/AutomorphicForms、GLn/Dual、Weil/Unramified/{SplitHecke,HeckeGL}、DS/CuspKernel | 521 | 広い |
| L6 跡公式 | Adelic/TraceFormula | 484 | AutomorphicForm だけ |
| L7 シューア加群 | GLn/SchurModule | 328 | 広い |
| L8 GL の分岐 | GLn/Branching | 57 | LowerBound+ThetaLift |
| L9 実の $U(J)$ の解析と離散系列 | DS/{Haar,UnitaryLieActions,HighestWeightCoefficients,HarishChandra,FlenstedJensen,FlagIntegrals,Rigidity}、Weil/Construction/MatrixRepresentations | 532 | 広い |
| L10 指標と軌道積分 | DS/Character | 135 | 跡公式（AutomorphicForm）と主不等式 |
| L11 ヴェイユ表現の構成 | Weil/{HeisenbergRepresentation,Construction,OscillatorData,ThetaFunctionals} | 516 | 広い |
| L12 フォック模型と局所テータ対応 | Weil/Fock、DS/{OscillatorActions,Theta} | 332 | 広い |
| L13 双対対とテータ核 | Weil/{DualPair,MixedModel,DualPairIntegrals} | 583 | 広い／交換・下界 |
| L14 持ち上げ・シーソー・ラリス | Weil/{Lift,Seesaw,CompactLift,HolomorphicTheta,Unramified/HeckeTransfer}、DS/Holomorphic、SW/{Formula,RallisInner,UnramifiedSeries,LatticeNeighbours} | 485 | 下界・ThetaLift |
| L15 ベッセル周期と次数つき格子 | Weil/Periods | 373 | 上界・PoincareMap・EdgePairs |
| L16 交換だけ | SW/{Tower,SingularForms,LineParabolics,Formula/StrongApproximation}、Weil/{LineSlices,TameGaussSum} | 429 | Exchange |
| L17 ポアンカレ写像だけ | DS/{Bessel,Bruhat,ArchimedeanCells}、SW/{OneVector,Mass}、Adelic/Reduction/LatticeCovolumes | 667 | PoincareMap（＋BesselPoincare） |
| L18 テータ関数と jet だけ | CM、Weil/ThetaExpansions、Weil/DualPair/GaloisLaw、Weil/Construction/{AlgebraicMultiplier,TightFrames,RealThetaFunctions} | 810 | ThetaFunction（＋JetEstimates） |

**使い手の違う宣言が一つのファイルに混ざっている所**（代表）
| ファイル | 内訳 |
|---|---|
| Weil/Periods/{Equivariant,Grading,PointLattice,ConstantTerm} | UpperBound、PoincareMap、AutomorphicForm、ThetaLift+UpperBound が混ざる。DescentVanishing は LowerBound 36 |
| Weil/DualPair/Flip | LowerBound 17、Exchange+LowerBound+ThetaLift 7、広い 3 |
| Weil/DualPair/Defs | 広い 46 と、数体の `Modulus`（ClassField が 75 辺で使う） |
| Adelic/SemilocalAnalysis/LocalFactors | Exchange 14、広い 14、Exchange+PoincareMap 8 |
| GLn/Dual | LowerBound+ThetaLift 35、LowerBound 32 |
| GLn/SchurModule/GramMatrix | LowerBound+ThetaLift 13、広い 8、LowerBound 6、ThetaLift 5 |
| Weil/MixedModel/IsotropicSplitting | 広い 120。中身はエルミート空間の Witt 分解（Adelic の主題）と、ヴェイユの混合法則（`IsMixedLaw`）が同居している |

**名前と使い手・主題が合わない所**
| 場所 | ずれ |
|---|---|
| DS/{Bessel,Bruhat,ArchimedeanCells} | 離散系列ではない。ポアンカレ写像の局所の理論（`Floors` 259 宣言） |
| SW/OneVector | ポアンカレ写像の局所密度 |
| SW/{Tower,SingularForms,LineParabolics} | 名前空間 `New.Exchange.`（283） |
| Weil/LineSlices | 名前空間 `New.Exchange.`。使い手は Exchange だけ |
| Adelic/Hecke/{WeightsAndPolynomials,MatrixWeightsAndSubstitutions} | ヘッケではない。行列の多項式環で、GLn が 549 辺で使う |
| Adelic/FiniteAdeles/AdditiveCharacter | $U(n)$ の位相の instance（局所コンパクト・ポーランド）が入っている |
| Weil/HeisenbergRepresentation/HeisenbergModel | ℂ の一般の instance、`coe_fourierChar_eq_exp`、`Variety.frameCoords`（Shimura が使う）が入っている |
| Weil/Construction/WeilData | CM 体の算術のデータ。ClassField の Grunwald・SplittingCharacters が使う |
| Weil/Unramified/HeckeGL | $GL_n(\mathcal O_w)$ の局所ヘッケ。LocalGL・Shimura・GaloisRep が使う |
| DS/Holomorphic、Weil/HolomorphicTheta | LowerBound だけ |
| SW/LatticeNeighbours | New からの直接の使い手が 0。SW/UnramifiedSeries/VacuumCoefficients だけが使う |

## 3. 輪を作っている辺
読み方：機械の集計。依存のデータから作った。
- 自動生成の補題は親に寄せ、共有の `_proof_N` だけの辺は除いた（`folder_edges.py`）。
- 辺の数は宣言の対の数。`folder-matrix.md` の数（寄せる前）とは少し違う。
- 「動かす先」は案で、Lean では確かめていない。

| 辺（寄せた後） | 使う側 → 使われる側（代表） | 動かす案 |
|---|---|---|
| Adelic → GaloisRep 7 | `exists_orthonormal_frame_Ô`（WittTheorem）と `U.hasse_principle_coboundary`（Landherr）が、`GaloisRep.Hilbert90.{TameActions,UnitaryGroups}` と `IsProfiniteRing` を使う | Hilbert 90 の部品を基礎へ下ろす（他の組の担当） |
| Adelic → LocalGL 32 | `TraceFormula/CuspidalType` が Green の τ 関数・Hall 代数を使う | 跡公式を Adelic から出し、LocalGL より上へ |
| Adelic → Shimura 43 | `TraceFormula/{ChangingSigns,TraceComparison}` が `Variety.numberedRoots`（Shimura/HeckeTower/HeckeData）を使う（19）。`Reduction/LatticeCovolumes` が `Shimura/Uniformisation/AdelicFrames`（`AdelicTorsion`、`classLattice`）を使う。逆向きに Shimura → `ChangingSigns` が 8 | `numberedRoots` を `ChangingSigns` の側へ下ろす。`LatticeCovolumes` はポアンカレ写像の側（Shimura より上）へ |
| Adelic → ClassField 54 | `adeleExtension`・`placeOfEmb`（Places.ValuationSubrings）を PAdicGauge が使う。`SplittingChar.υ`・`HeckeChar` を LocalFactors が使う。`idelesUnitOff` を IdeleModulus が使う。`hasse_norm` を Landherr が使う | ClassField.Places を Adelic のユニタリ群より下へ。υ の値の補題（`upsilon_*`）を ClassField へ |
| Adelic → Weil 127 | IwasawaDecomposition → `Space.Splitting`（83）、`WeilData`（19）。AdelicPairSplit → `Modulus`（9）。TraceFormula → HeckeGL（8）。AutomorphicForms → SplitHecke（6） | `Space.Splitting`（IsotropicSplitting の前半）を Adelic へ。`WeilData`・`Modulus` を数体の層へ。`HeckeGL` を LocalGL へ。`SplitHecke` を保型形式の層へ |
| Weil → LocalGL 4 ⇄ LocalGL → Weil 26 | どちらも `Weil/Unramified/HeckeGL` | HeckeGL を LocalGL へ |
| Weil → Shimura 63 | すべて `ThetaExpansions` → `Shimura/ComplexTheta`（アペル・フンベルトのテータ） | ComplexTheta をテータ関数の主題へ下ろす。CM も 224 辺で使う |
| Weil → SiegelWeil 12 | `LineSlices` → `LineParabolics.LineTerms`（`New.Exchange.lineTerm*`） | 両方を交換のまとまりへ |
| GaloisRep → SiegelWeil 9 | `GaloisRep/Main/ThetaLift`（`exists_theta_lift_heckePoly`）が `IsSharp`、`rallis_inner_product_cosetTerm_spec` を使う | Main.ThetaLift をテータ持ち上げの主題へ |
| GLn → DiscreteSeries 11 ⇄ DS → GLn 44 | GLn の Polarisation・SchurOrthogonality → `measureSpaceU`（DS/Haar）。DS の WeylCharacterFormula・FockDualPair → SchurModule の代数（`schur`、`BasisTableau`、`fockPairing`） | GLn を「代数」（Basic、MinorBasis、SchurMatrix、WeylKernel、GramMatrix、TensorModel、LeadingRows）と「ユニタリ群の上」に分け、DS/Haar を間に |
| SiegelWeil → GLn 12 | `RallisInner/Reproduction` の 3 宣言 → SchurModule | 下向きなので、そのまま |
| SiegelWeil → DS 72 | OneVector → Bruhat（Floors、20）。Tower・RallisInner → `measureSpaceU`（約 30） | OneVector をポアンカレ写像の局所へ。Haar は下の層なので、残りはそのまま |
| Shimura → DS 3 | `Transfer.WeightOccurs` → `WeylCharacterFormula`（`det_zpow_add`、`trace_weylRep`） | Character を Shimura より下に置けば、そのまま |
| ClassField → GLn 6 | `Avatar.LocalGlobalCompatibility` → `WeylIndex`、`Space.weightRep` | GLn をこれより下に置けば、そのまま |
| CM → Weil 6 | `instSMulCommClassComplexReal_lib`、`coe_fourierChar_eq_exp` | 基礎へ。前者は Mathlib で推論できる余分な instance |
| ClassField → Weil 197 | `Modulus`（DualPair.Defs、91）、`WeilData`（約 50）、`𝒮`・真空（SplitTameCharacters、約 20） | `Modulus`・`WeilData` を下ろす。SplitTameCharacters の Weil 依存の部分は Weil より上へ（他の組と相談） |
| Shimura → Weil 133 | HeckeGL（約 30）、HeisenbergModel の一般の instance（約 50）、`Variety.frameCoords` | 上の移動で消える |
| General → Adelic 1 | `FinPlace` → `FinPlace.comap` | import で届かない見かけの辺（`layout_check` も除く） |
| DS → GaloisRep 12（寄せる前の数） | 寄せて共有の証明を除くと 0 | 見かけ |

あるべき上下の順の案（下から）：
1. 基礎
2. 一般の代数と測度（行列の多項式、シューア加群の代数、`AdelicMatrixSpaces`、商の測度、抽象のヘッケ）
3. 実の $U(J)$ の解析と離散系列
4. シューア加群のユニタリ群の上の部分
5. 数体とアデール（`Modulus`、`WeilData` を含む）
6. エルミート空間とアデールのユニタリ群
7. 保型形式
8. ヴェイユ表現（フォック、局所テータ対応を含む）
9. テータ関数と jet
10. テータ持ち上げ
11. 交換
12. ポアンカレ写像の局所
13. 跡公式

8 節の検査では、この順で逆向きの辺 14 が残る。

## 4. New との境目
読み方：機械の集計（`new_modules.md`。D は `New.Setting` を直接使う宣言の数）と、findings の結論。
- 証明は読んでいない。
- New の側は、印 snap-13 のフォルダ構成で見た（findings の印より新しい）。

| Lib | New | 何で分かれているか | 分ける理由 |
|---|---|---|---|
| DS/{Haar,HarishChandra,HighestWeightCoefficients,…} | `New/DiscreteSeries`（9 ファイル・319、D 0） | 区別が見当たらない。New の側はラプラス法、単位元の近くの小行列式、停留する位置で、Lib の HarishChandra・HighestWeightCoefficients と Lib.General だけで書けている | 無い。New の中で依存するのは `YoungDiagram.SteepParameters` の `IsSteep` だけ（34 辺）。これを下ろせば合わせられる |
| DS/{Bessel,Bruhat,ArchimedeanCells}、SW/OneVector | `New/PoincareMap`（97% が D なし） | Lib の側は PoincareMap だけが使う局所の理論。名前空間 `Floors`・`Filling` を共有している | 無い。ポアンカレ写像の主題の局所の部分に合わせる |
| Adelic/AutomorphicForms、TraceFormula | `New/AutomorphicForm` | New の `General/`（12 ファイル、約 75、D 0）と `Spaces/{GradedLattices,StandardLines}`（56、D 0）は一般論。D を使うのは `FormSpaces`・`Levels`・`SourceForms` | General と Spaces の D なしの部分には、無い。依存は `NumberTheory.Fields.SplitLevel` の `IsSplitLevel`（約 30 辺）。跡公式は AutomorphicForm の `FormSpaces/{HeckeEigensystems,GoodFormMultiplicities}` だけが使う |
| Weil/{Lift,Seesaw,CompactLift,DualPair}、SW/{RallisInner,UnramifiedSeries}、GaloisRep/Main/ThetaLift | `New/ThetaLift` | New の `DescentPair`（約 180）、`EdgePairs`（約 260）、`Chains`（大部分）は D なしの一般の持ち上げの理論で、Lib の Weil・Periods・AutomorphicForms にじかに乗っている。D の層は `SingleLifts`・`UpperRow`・`LowerRow`・`PairLifts` | 一般の部分には、無い。EdgePairs は `NumberTheory.Fields.SplitLevel`（`IsSplitSquarefree`、`IsSplitLevel`、約 100 辺）を使う |
| Weil/ThetaExpansions、CM、Shimura/ComplexTheta | `New/ThetaFunction` | CM は 100% ThetaFunction（＋JetEstimates）のため。New の側の D なし（CurveTheta、LeastValuation、ThetaProducts、General、SpaceTheta/JetLines。約 280）は CM の上に乗る | 無い |
| SW/{Tower,SingularForms,LineParabolics}、Weil/{LineSlices,TameGaussSum,DualPairIntegrals} | `New/Exchange`（全部 D なし） | Lib の側は Exchange だけが使う（約 430）。名前空間も `New.Exchange` | 無い。New.Exchange の中で依存するのは `NumberTheory.Twist.SpaceCharacters` の 1 宣言（4 辺）だけ |

合わせた時の、主題の並べ方の案：
- アデールとエルミート空間 → 実のユニタリ群の調和解析（Lib の DS の解析の部分＋New/DiscreteSeries）→ シューア加群 → 保型形式（Lib/Adelic/AutomorphicForms＋New/AutomorphicForm の D なし。跡公式はその中のサブフォルダ）→ ヴェイユ表現 → テータ関数（ComplexTheta、ThetaExpansions、CM、New/ThetaFunction）→ テータ持ち上げ（Lib の Lift 系＋New/ThetaLift の D なし）→ 交換（Lib の L16＋New/Exchange）→ ポアンカレ写像（L17＋New/PoincareMap）。
- D の当てはめ（AutomorphicForm の FormSpaces・Levels、ThetaLift の D の層）は、それぞれの主題の最上段か、使う側へ置く。
- 下ろすべき New の宣言：`IsSteep`、`IsSplitLevel`、`IsSplitSquarefree`、`spaceChar_mul_spaceChar_eq_iff`。

## 5. Mathlib との関係
読み方：調べた範囲は、主な定義と、名前から一般的と分かるもの、約 40 項目。
- Mathlib（`grh-snapshot/.lake/packages/mathlib`）を grep した。
- Lib の側の定義の行も grep で見た。
- 証明の中身の比較はしていない。

| 区分 | Lib | Mathlib |
|---|---|---|
| (a) すでに使っている | `𝔸f E` | `FiniteAdeleRing (𝓞 E) E`（`Adelic/FiniteAdeles/Basic.lean:75`） |
| (a) | `FinPlace`、`LocField` | `HeightOneSpectrum`、`adicCompletion` |
| (a) | `IsCMField` | `NumberTheory/NumberField/CMField.lean` のもの |
| (a) | CM の `PeriodPair`、℘、$g_2,g_3$ | `Analysis/SpecialFunctions/Elliptic/Weierstrass.lean`。σ（`PeriodPair.σ`）は Lib が足している |
| (a) | `ℂ_[p]`、`kroneckerMap`、Minkowski の凸体定理 | Mathlib のものを使う（`FirstMinimumShortBases` が `exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure` を使う） |
| (a) 重複 | `instance : SMulCommClass ℂ ℝ ℂ := inferInstance`（`HeisenbergModel.lean:61`） | 推論で出る。消せる |
| (b) **二重の定義** | `𝔸 E := (InfinitePlace E → ℂ) × 𝔸f E`、`(𝔸 E)ˣ`、`ideleAbs` | `NumberField.AdeleRing`（$\prod_v K_v\times\mathbb A_f$）、`IdeleGroup`、`IdeleClassGroup`、ノルム $\|x\|=\|x_1\|\|x_2\|$。全複素体なら同型。名前空間の決め方と、ℂ の CM 型による同一視が足りない |
| (b) | `U J`（$g^HJg=J$ の `Subgroup (GL n R)`）、`Gf := U 1` | `Matrix.unitaryGroup`（$J=1$ だけ。`Submonoid`）。一般の $J$ は無い |
| (b) | `haarU`（ケイリー座標、全質量 1） | `MeasureTheory.Measure.haar` と一意性（Lib も `haarMeasure_unique` を使う）。明示的な正規化 `volU` は無い |
| (b) | `IsCutoff`・商の測度（`QuotientMeasure/Basic`） | `IsFundamentalDomain`、`QuotientMeasureEqMeasurePreimage`（`Measure/Haar/Quotient.lean`） |
| (b) | `BasisTableau`（`Classical.epsilon` で選んだ充填） | `SemistandardYoungTableau`、`YoungDiagram`。シューア加群の基底定理は無い |
| (b) | CM の形式群（`FormalGroup/`） | `RingTheory/FormalGroup/Basic.lean` の `FormalGroup`。Lib は使っていない |
| (b) | 有限・局所のガウス和（`TameGaussSum`、`ClassGaussSums`、`FiniteCocycle`） | `gaussSum`（有限環の上だけ） |
| (b) | `coe_fourierChar_eq_exp` | `Real.fourierChar_apply`（形が少し違う） |
| (c) 無い | ハイゼンベルク・ヴェイユ表現、フォック模型、局所テータ対応、離散系列・Harish-Chandra・ワイルの指標公式、エルミート形式の Witt の定理、Landherr、岩澤・ブリュア分解、シーゲル・ヴェイユ、ラリス、跡公式、抽象のヘッケ作用素、Kronecker の極限公式、Chowla–Selberg、カシミール、逐次最小 | — |

## 6. 届かない宣言
読み方：機械の集計（`unreached.tsv`）。
- 属性はソースの宣言の頭を正規表現で見た。
- 「誰も使わない」は、依存のデータに使い手が一人もいないもの。

| 種類 | 数 | 扱い |
|---|---:|---|
| 自動生成の名前（`ctorIdx`、`match_*.splitter`、`_inherited_default`） | 46 | データの都合。無視してよい |
| simp・ext の補題 | 44 | simp の集合からの使用はデータに出ない。残す |
| instance | 17 | 多くは Coe・CoeFun（`instCoe𝔸f`、`instCoeGfG` など）。強制は展開されて出ないことがある。残す |
| Lib の中だけで使われる定義 15・定理 11 | 26 | 多くは「定義＋`_spec`」の組で、組ごと死んでいる |
| 誰も使わない定理 | 102 | 不要と見る |
| 誰も使わない定義 | 3 | `ValuationPairOps.residueRing`、`ProjectedLevelForm`、`instCoeFunRepForallEndV_lib` |

死んでいる「定義＋`_spec`」の組：`Space.wittTransport`、`liftLocalFamily`、`Space.firstArchApproximation`、`fieldSkewElement`/`skewBasisIndex`、`Core.extendSuccessiveMinima`/`minimumLengthCandidate`、`Space.schrodingerOpFromRangeSection`、`conjLevelForm`/`peterssonLiftScale`、`stdChar`/`stdKernel`、`Space.algFormEquivOfChar`、`levelSpaceInclusion`。

フォルダごとに、不要と見る数（使われない定理と定義、Lib の中だけのもの）：
- Adelic 54、Weil 65、DS 15、GLn 5、CM 5、SiegelWeil 3。

ファイルごとの代表：
| ファイル | 代表 |
|---|---|
| Weil/DualPair/WeilAction（6） | `pairThetaKer_θ`、`pairThetaKer_ω`、`realPairWeil_vacVector` |
| Weil/DualPair/ThetaLiftConvergence（5） | `ThetaKernel.swap_θ`、`swap_ω`、`isModerate_lift` |
| Weil/Lift（5） | `IsEdge.petersson_lift_eq_mul_of_convolvers`、`ParamsCorrespond.prod_eq_smul_jointHarmonic` |
| DS/OscillatorActions/FockDualPair（5） | `IsPreJointHarmonic.*` |
| Adelic/QuotientMeasure/Basic（4） | `chosenCutoff` の補題 |
| Adelic/Reduction/MinkowskiTheorems（5） | — |
| Adelic/TraceFormula | `*_apply` の小補題 8 |

## 7. この証明に固有の事情が入り込んでいる所
読み方：grep の結果と、`findings-parameters-generality.md`・`PARAMETERS_B.md`。証明は読んでいない。

- **5040**：`HasPrimitiveRoot5040` は `General/NumberTheory/NumberFieldEmbeddings.lean:130` にある。`WeilData extends HasPrimitiveRoot5040 E, SplittingChar E`（`Weil/Construction/WeilData.lean:63`）。
  - `WeilData` を使うファイルは、Weil 48・SiegelWeil 20・Adelic 2。5040 を直接書くファイルは、Adelic 12・Weil 6・SiegelWeil 5。
  - 使い道は、Landherr（$i$ で二平方和）、WittTheorem、TraceComparison、Periods/GradedLattice、LatticeNeighbours（√−1 と跡 1 の元）、Mass。
  - ヴェイユ表現の構成そのもの（`adelicHeisenberg`、有限の乗数）が `WeilData` を取る。そのため、一般のヴェイユ表現が 5040 に縛られている。$j$ と $\alpha$ だけを取る形に分けられるかは、確かめていない。
- **$d\equiv7\pmod8$**：CM の 13 ファイルが `PrimeSevenModEight` を取る。曲線 $y^2+a_1xy=x^3+x$ に固有である。
- **名前空間が使い道のもの**：Lib に `New.Exchange.` が 478（SiegelWeil 283、Weil 176、Adelic 19）。ほかに `New.Floors.`（343）、`New.Filling.`（45）、`New.Seesaw.`、`New.Rows.`。全部の宣言が `New.` の下にあり、Lib と New の区別はない（6 フォルダで `New.` でないのは約 45 だけ）。
- **使い道で付けた名前**（ファイル・フォルダ）：`SiegelWeil/Tower`、`SiegelWeil/OneVector`、`Weil/LineSlices/TargetZeroTerm`、`RallisInner/SharpData`、`Adelic/Reduction/LatticeCovolumes`（中身は `primitiveBlocks` など PoincareMap のための格子）。
- **定数**：`TraceFormula/KernelBound` の主張に $\|y_\infty\|^{-8n^2-1}$、$\mathrm{Ht}(x)^{4fn^2}$ がある。丸めた選び方かどうかは読んでいない。

## 8. 整理の案（大まかに）
読み方：
- 依存のデータの上で、`layout_check.py` の写し（Lib にも規則が当たるようにしたもの）で確かめた。
- `--drop-shared-proofs` を付けた。
- Lean では試していない。
- 他の組のフォルダ（ClassField、GaloisRep、Shimura、LocalGL、p 進）は、まとまりに入れずに外とした。

- **plan1**（今のフォルダを、ほぼそのまま主題の順に並べたもの）：逆向きは 568（ファイルと行き先の対）、宣言の対では 2,077。
- **plan2**（3 節の順で、ファイルを動かす）：69（宣言の対 105）。
- **plan3**（plan2 に、`split3.tsv` で 59 宣言を動かすのを足したもの）：14（宣言の対 22）。
  - 59 宣言の内訳：`Modulus` の算術の部分、$U(n)$ の位相の instance、`MarkedTriple`、`toFinGL`、`wittTransportOrdered`、`negCount_neg_add`、ℂ の instance、`adelicHeisenberg`、`instNontrivial𝔸f` など、`IsMixedLaw` の組。
  - 加えて `SchurNorm`、`WeightRepresentation` を保型形式の層へ、`Formula/StrongApproximation` を交換へ動かす。
  - 残る 14 は、`WittTheorem` の補助 3、`Modulus` の補助 3、`IsotropicSplitting` と `MixedLaw` の分け目（`isOrthoIntegral_hyperbolicSpace`、`adaptedPoint_spec`）6 など。どれも、もう 1〜2 本の補題を一緒に動かす種類のもの。
  - 分けた後のファイルの輪は 2。原因は `AdelicPairSplitCore` の置き場所と、MixedLaw の分け目。

まとまりの案（New と合わせた形）：

| 主題 | Lib から | New から |
|---|---|---|
| 一般の代数と測度 | Hecke の多項式、SchurModule の代数、AdelicMatrixSpaces、QuotientMeasure.Basic、抽象ヘッケ | — |
| 実のユニタリ群の調和解析 | DS の解析の部分、`MatrixRepresentations` | New/DiscreteSeries（`IsSteep` を下ろす） |
| 数体とアデール | FiniteAdeles、Adeles、SemilocalAnalysis、`Modulus`、`WeilData` の算術 | — |
| エルミート空間とユニタリ群 | Unitary、UnitaryArithmetic、HermitianIsometries、Reduction、`Space.Splitting` | — |
| 保型形式 | AutomorphicForms、GLn/Dual、SplitHecke、CuspKernel。跡公式はサブフォルダ | AutomorphicForm/General、Spaces の D なし |
| ヴェイユ表現 | Heisenberg、Construction、Fock、DualPair、MixedModel、DualPairIntegrals、DS/{OscillatorActions,Theta} | — |
| テータ関数 | ThetaExpansions、CM、GaloisLaw、Shimura/ComplexTheta | New/ThetaFunction |
| テータ持ち上げ | L14、Periods、GaloisRep/Main/ThetaLift | ThetaLift の D なし |
| 交換 | L16 | New/Exchange |
| ポアンカレ写像 | L17 | New/PoincareMap |

`cluster_deps.py` の L1〜L18 の間の依存は、ほぼ下三角である。逆向きの辺は 10 本ほど：L1→L2（12）、L1→L13（9）、L3→L9（20）、L3→L11（113）、L7→L9（11）、L11→L12（137 ⇄ 644）。plan3 の移動のうち、`Space.Splitting`、`Modulus`、GLn の分割の三つが、この逆向きの辺に当たる。

## 確かでない所
- 「使い手」の数え方の偏り。`lib-users.tsv` は Lib の中の依存だけをたどる。そのため、Lib の `GaloisRep/Main/ThetaLift` を通る GoodTwists のように、Lib の中の上の層を経由した使い手が付く。「広い」と出ても、大きな定義（`Space`、`G`、`measureSpaceU`）を通るだけのものがある。
- `DiscreteSeries.Character` の使い手「AutomorphicForm+BesselPoincare+MainInequality」。直接の使い手は MainInequality と BesselPoincare が 3 辺ずつで、AutomorphicForm は跡公式を通る。主不等式の段が離散系列の指標を直接使う理由は、読んでいない。
- instance・Coe・simp の補題が「届かない」のは、データに出ないだけか、本当に不要か。判定していない。`Floors.complexPlace_*` が instance に分類されたのは、属性の正規表現の当たり方による可能性がある。
- plan3 は、逆向きの辺の数だけを見た。動かした宣言の証明が、移動先の import で閉じるかは見ていない。他の組のフォルダの内部の順（ClassField と p 進の輪など）は扱っていない。
- Mathlib の (b) の判定は、名前と定義の行による。`𝔸 E` と `NumberField.AdeleRing` の同型が、全複素の CM 体で実用になるか（ℂ の CM 型による同一視の手間）は確かめていない。Poisson の和公式（`Unitary/StrongApproximation` の「片側」の版）を Mathlib の `Real.tsum_eq_tsum_fourierIntegral` で置き換えられるかも、見ていない。
- 1 節の主題は、冒頭の注釈を 240〜300 字で切って読んだだけで、ファイルの本文は読んでいない。文献はほぼ拾っていない。
- New の側の D の数は「`New.Setting` を直接使う宣言」で、閉包ではない。`DescentPair/AuxiliaryPair` などが D なしというのは、直接の依存での判定である。
