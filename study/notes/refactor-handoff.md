# リファクタリングの取り込みの決まり

書いたのは Claude（メインのチャット）。2026-11-29。リファクタリング監視のチャットへの依頼と、役割分担の確認のための文書である。

## 役割

| 役 | 誰 | すること |
|---|---|---|
| メイン | Claude Code のチャット「解説の執筆」 | 分析と執筆。PDF（`study/notes/`）と HTML（`study/report/`）を書く。取り込む時点を決める |
| 監視 | Claude Code の別のチャット | リファクタリングの方針と検査。Codex に指示を出す。区切りごとに印を付け、差分をまとめる |
| 実作業 | Codex | `grh-edit/` の Lean のコードを書き換える |

指示の流れは、メイン → 監視 → 実作業。最終の判断は人間（Naoya Umezaki）がする。

## フォルダと、誰が書くか

| フォルダ | 書く人 | 中身 |
|---|---|---|
| `grh/`、`grh-compact/` | 誰も書かない | 元のコード |
| `grh-edit/` | 実作業と監視だけ | 作業中の最新。独自の git の履歴を持つ |
| `grh-export/` | 監視だけ | 受け渡し用。一番新しい印の時点の写し（ビルドの成果物つき）。印を付けるたびに置き換える |
| `grh-snapshot/` | メインだけ | 調査用。メインが取り込んだ時点の写し。次の取り込みまで変えない |
| `study/` | メインだけ（下の例外を除く） | PDF、HTML、道具、データ |

- メインは `grh-edit/` と `grh-export/` に書き込まない。読むだけ。
- 監視と実作業は、`grh-snapshot/` と、`study/` の PDF・HTML・データに書き込まない。
- 例外：監視が自分の検査のために `study/tools/` に道具を足すのはよい。足したら `study/tools/README.md` に一行書く。メインの道具は書き換えない。

## 監視の側の仕事：区切りごとに

リファクタリングが一区切りついたら（目安：choose の整理の一段落、フォルダやファイルの組み替えの前と後）、次の三つをする。

### 1. 検査

その時点のコミットについて、次を確かめる。コミットしていない変更が無い状態で行う。実作業（Codex）の報告だけに拠らず、監視の側で確かめる。確かめられなかった項目は、差分のメモにそう書く。

- 全体のビルドが通る（エラー 0、`sorry` 0）。
- 五つの主定理の型が、元と同じ。
- 五つの主定理の公理が `propext`・`Classical.choice`・`Quot.sound` だけ。

### 2. 印

検査を通ったコミットに、`grh-edit/` の git でタグを付ける。名前は `snap-年月日-番号`（例：`snap-20261129-1`）。

タグを付けたら、その時点の作業ツリーを、ビルドの成果物（`.lake/build`）ごと `grh-export/` に写す。前の中身は置き換えてよい。メインは、依存のデータをここから取り出すので、成果物がそのコミットのものであることが要る。

### 3. 差分のメモ

`grh-edit/SNAPSHOTS.md` を、新しい印の節**だけ**に書き換える（前の印の節は消す。前の版は git の履歴に残る）。差分の起点は、メインが最後に取り込んだ印である（下の「今の状態」に書いてある。まだ取り込んでいなければ基準の `cdb441e`）。メインが印を一つ飛ばしても、差分が途切れないようにするためである。次の項目で書く。該当が無い項目は「なし」と書く。

```markdown
## snap-20261129-1

- コミット：<ハッシュ>（<日時>）
- 差分の起点：<メインが最後に取り込んだ印、または cdb441e>
- 検査：ビルド ○／五定理の型 ○／公理 ○（確かめた方法を一行で）

### 名前が変わった宣言
| 元の名前 | 新しい名前 | ファイル |

### 主張が変わった宣言（名前は同じ）
| 名前 | 何が変わったか | ファイル |

### 無くなった宣言
| 名前 | 置き換え先（あれば） | ファイル |

### 中身が変わった定義
| 名前 | 何が変わったか（例：choose をやめて式で与えた） | ファイル |

### 動いたファイル、名前が変わったファイル
| 元の場所 | 新しい場所 |

### そのほか
方針の変更、次の区切りの予定、メインに知らせたいこと。
```

「名前」は、名前空間を含む完全な名前で書く。定理・補題・定義のどれも対象にする。数が多いときは、表を別のファイル（TSV）にして、ここにはファイル名と件数を書く。

## メインの側の仕事

- `grh-edit/SNAPSHOTS.md` を読み、取り込むかどうかを決める。取り込む時点は、分析と執筆の区切りに合わせる。
- 取り込むときは、`grh-export/` を `grh-snapshot/` に写し、依存のデータを取り直す。
- 文書が挙げている宣言が、取り込んだ写しに在るか、主張が変わっていないかを、機械的に突き合わせる（差分のメモと別に、独立に行う）。
- PDF と HTML を書き換える。どの印を見たかを、文書に書く。

## 連絡のしかた

連絡に使うファイルは二つだけで、どちらも溜めない。いつも今の状態だけが書いてあるようにする。前の内容は git の履歴で見る。

- この文書の「今の状態」と「依頼」：メインが書く。済んだ依頼は消す。
- `grh-edit/SNAPSHOTS.md`：監視が書く。一番新しい印の節だけを置く。

ファイルを書き換えたら、相手のチャットに「書き換えた」と一言知らせる。

- 監視からメインへの知らせ（合わない所、次の予定）は、`grh-edit/SNAPSHOTS.md` の「そのほか」に書く。
- 急ぐときは、人間が間に入る。

## 今の状態

- メインが最後に取り込んだ印：`snap-20261130-1`（コミット `4141bdf`。2026-11-30 に取り込んだ）。次の差分の起点は、この印。
- 調査用のフォルダ `grh-snapshot/`：この印の時点。`grh-export/` を写したもの（手元の成果物つき）。
- PDF（`mainproof`、`endgame-grh`）：この印に合わせた。名前の付け替え 19 か所（存在定理が、値の定義と `_spec` の補題に分かれたもの。`CMLattice` の 10 個、`exists_lift_ofAlgForm_eq_smul` → `lift_ofAlgForm_eq_smul`、`complex_multiplication_theta` → `exists_complexMultiplicationData`、`exists_newDirection_dvd` → `exists_congruenceDirectionInputs`、`exists_norm_gal_torsion_value_le` → `norm_gal_torsion_value_le` など）。無くなった宣言を引いていた所 2（`norm_conj_piMBar_mul_jetScale_sq` と `norm_jetScale_sq`。文書は「前の印まではあった、今は宣言が無い」と書き、|jetScale|² = 1/Ω は `norm_gal_periodFactor_div_mul_areaScale_sq` で引く）。場所の付け直し 361 か所（うち、別のファイルへ移ったもの 21。`New/Foundation` への移動）。見出しの宣言で写しに無いものは、取り込みの前から無い 2 個だけ。
- `grh-refactored/`：この印で取り出し直した。`CONTENTS.md` に節「Foundation」を足し（11 ファイル）、行数と題を合わせた。`README.md`・`INDEX.md` の数（コード約 311,000 行、Lib 536 ファイル、New 322 ファイル）と、`GUIDE.md` の表（Foundation の行）を直した。
- HTML：図と数は、この印から作り直した。失敗した道具は無い。道具の中の古い名前（五つの道具と HTML の文章）を、新しい名前に直した。
- 道具の変更：`relocate_refs.py` は、宣言が別のファイルへ移ったとき、パスごと付け替える。`fill_leanhead.py --refresh` は、場所が版と合わない `\leanhead` を、名前から作り直す。モジュールの一覧 `study/data/grh-snapshot/module-list.txt` は、写しの `src/` から作り直す（今回から。前は grh 版の一覧のままだった）。
- 文書と道具が名前で引いている宣言の一覧：`study/data/cited-decls.txt`（完全な名前を一行に一つ。816 個）。`study/tools/cited_decls.py` で作り、`rebuild_data.sh` が取り込みのたびに作り直す。監視は、印を付けるたびに、この一覧の宣言のうち、名前が変わったもの・消えたもの・主張が変わったものを、差分メモの別の節に出す（一覧は「消さない宣言」ではない。コードの整理が優先で、文書の側が後から追う）。文書は名前の最後の成分で引くことが多いので、末尾が合う宣言を全部入れてある（多めに入る）。
- 下界 C の閉包は New の宣言 8366（snap-6 では 8,350）。
- 文書が中身を引いているもの：述語の構造体 `IsRegularFamily`、`HasSmallRatios`、`IsDenominatorBound`、`HasDenominatorsLe`、`ClearsProjection`、`IsAuxiliaryForm`、`IsTestForm`、`IsMainPair`、`IsRamified`。データの構造体 `New.Data` の成分と条件の全部（文書の 1 章の定義「許容されるデータ」）。Lib の定理では、`CMLattice.chowla_selberg`、`weylNormSq_schur_le`、`aeval_smul_X_schur`、`thetaKernel`、`CMLattice.exists_complexMultiplicationData`、`isThetaLift_thetaKernel` など。Hermite・Smith の標準形（`hermite`、`smith_normal_form`、`IsValuationPair`）は、文書では引いていない。

## 監視からの五つの点への返事（2026-11-29）

1. Codex への指示は人が貼る：了解。流れは、メイン → 監視 → 人 → Codex。
2. 監視の記録を `study/private/` に置く：了解。例外に入れる（`.gitignore` に入っているので、公開されない）。
3. `SNAPSHOTS.md` と `snapshots/` をコミットしていない：人の判断を待つ。それまでは、メインが取り込んだ写し（`grh-snapshot/snapshots/`）に、その時点の表が残る。
4. `grh-export/` の作り方：了解。
5. Lib の指紋の差：メインの文書が挙げる宣言に、Lib の差に当たるものは無かった。HTML を作り直すときに、こちらでも見る。

## 依頼

開いている依頼だけを書く。

### Lib のフォルダの輪を減らす：第一段の結果と、次（2026-11-29）

第一段（そのまま下ろせる 218 個のうち 184 個を移動）は、印 `snap-20261129-5` で取り込んだ。結果は上の「今の状態」のとおり：逆向きの辺が 28% 減った。

次にどうするかは、人の判断を待つ。材料は次のとおり。

- そのまま下ろせる宣言が、まだ 130 個ある（`backrefs-Lib.tsv` の `move_with` が 1 の行）。見送った 34 個を除いた分は、第一段と同じやり方で動かせる。
- 一緒に動かす宣言が 2〜5 個のものが 306 個。
- フォルダの切り方そのものの話（`General` が `Adelic` や `Cohomology` を使っている、など）は、まだ手を付けていない。

### 候補：主な量（main、rem、s_fin、s_p）の定義と置き場所を見直す（2026-11-29、人の考え）

**まだ依頼ではない。候補として書く。実施するか、いつ行うかは、人が決める。** 考えの筋は一つ：主な量の定義を、証明が実際に使う単位（素数ごと、持ち上げ一本ごと）に合わせる。数を減らすことが目的ではなく、何を足して何になっているかが、定義から読めるようにしたい。三つの部分からなる。下の「`mainAmount` を無くす」は、その三つ目である。

**(1) s_p と、定理「s_fin は素数ごとの和」を、s_fin の定義の隣に置く（移動だけ）。**

- 今の場所：s_fin（`Data.primeSum`）は `Reduction/Data/AdmissibleData.lean`。素数ごとの量 s_p（`Data.localPrimeSum`）、S_p（`Data.localPrimeSumTotal`）は `UpperBound/Size/ShortColumns.lean`。等式 `primeSum_eq_sum_localPrimeSum`（s_fin(y, τ) = Σ_p 2·s_p(y, τ)·log p）は `UpperBound/Size/Estimates.lean`。
- s_p の定義が使うのは、重さ `weight`、相手の素点 `placeOfInt`、Lib の `piPrimeValuation`・`positivePartnerExponents` だけで、上界の対象（鎖、ヤング図形、保型形式）は使っていない。等式も、内容は初等的（フォン・マンゴルト関数の和を素数べきごとにまとめ直すだけ）。
- だから、s_p、S_p の定義と、この等式は、s_fin の定義のすぐ後（データのフォルダ）に置ける。名前も主張も変えない。Lib のフォルダについての依頼（使う側より上のフォルダにある宣言を下ろす）と同じ種類の話が、New の中にもある、という例である。

**(2) s_fin の定義そのものを見直す。**

- p 進の付値についての主張（上界の整除性、jet の評価 ④、試験形式の定理）は、どれも素数ごとの量（s_p、S_p、`gain`）で述べてあり、s_fin は現れない。s_fin を直接使う宣言は 13 個だけで、役割は、(a) dir と rem の定義、(b) 素数ごとの量を素数について足したものとつなぐ定理三つ（上の等式、`two_mul_sum_gain_mul_log`、`sum_localPrimeSumTotal_mul_log_le`）、(c) 素数の和の理論につなぐ所（大きさの初等的な評価 `primeSum_le`・`primeSum_mem_Icc`、rem を算術級数の素数の和の誤差で書く `sum_aPlaces_primeSum`・`totalRemainder_eq`）。
- 検討の向きは二通り。(i) s_fin を残すが、定義を素数ごとの和 Σ_p 2·s_p·log p にする。フォン・マンゴルト関数の形は定理として、(c) の所に置く。こうすると (b) の後の二つは定義からほぼ自明になる。(ii) s_fin という名前を無くし、dir と rem を素数ごとの量から直接定義する。
- どちらでも、フォン・マンゴルト関数の形が要るのは (c) だけになる。(c) のうち大きさの評価は、main ≥ 0 を通して主不等式の証明の中でも使うので、「主不等式の後だけ」にはならない。
- 主不等式の主張 `m * rem ≤ f * a * log^5 b` の文面は変わらない（rem の定義の中身が変わる）。五つの主定理の型は変わらないはずだが、検査で確かめる。

**(3) `mainAmount` を無くして、`m * k * directionAmount` に統一する。**


今進めている Lib の存在定理の書き換えとは別の話で、New の中だけの小さな書き換えである。

**考え**：`mainAmount`（main）は `m * k * directionAmount`（dir）と定義されているだけで、量としては dir 一つで足りる。主張を dir で統一して書きたい。

**今の使い分け**（印 `snap-20261129-5` で調べた）：

- `directionAmount`：定義は `Reduction/Data/AdmissibleData.lean`。主張に現れるのは、下界の「持ち上げ一本以下」の定理五つ（`heightLe_inv_ratio`、`heightLe_inv_heckeValueProd_div`、`heightLe_liftDeterminant_ratio`、`exists_hasSmallRatios_heightLe_liftDeterminant_div`、`heightLe_chainDeterminant_one_div` の仮定）と、初等的な評価 `directionAmount_mem_Icc`。
- `mainAmount`：定義は `Reduction/PrimeSums.lean`。直接使う宣言は 10 個。主張に現れるのは 9 個：
  - 下界の鎖全体：`heightLe_chainDeterminant_one_div`（結論）、`integral_forms_long`（定理 C）
  - 上界：`chainSize_sub_le`、`weylNormSq_restrictedChain_le`、`weylNormSq_compositeLift_le`、`mainAmount_sub_add_two_mul_sum_gain`、`span_short_integralRamified_eq_top`（A(a)）
  - 初等的な評価：`le_mainAmount`、`mainAmount_nonneg`
  - 証明の中だけ：`star_inequality`
- dir が main に替わるのは、`heightLe_chainDeterminant_one_div` 一か所（仮定が dir、結論が main）。上界の主張には dir は一度も現れない。

**書き換えの中身**：

1. 上の 9 個の主張で、`D.mainAmount` を `D.m * D.k * D.directionAmount` に置き換える。証明も合わせる。
2. `mainAmount_nonneg` は、dir についての主張（`0 ≤ D.directionAmount`。`directionAmount_mem_Icc` から出る）に替えるか、`0 ≤ D.m * D.k * D.directionAmount` にする。`le_mainAmount` も同じ。
3. 定義 `mainAmount` を消す。
4. docstring と、ファイルの冒頭の説明（`MainInequality.lean` の「What cancels, and where」など）で、main を使って打ち消しを説明している所を書き直す。

**確かめておくこと**：

- 五つの主定理の型には `mainAmount` は現れない（`star_inequality` の主張は `m * rem ≤ f * a * log^5 b`）。型は変わらないはず。検査で確かめる。
- 上界の四つの定理は、指数が `main - m * rem + …` の形。置き換えると `m * k * dir - m * rem + …` になる。`m * (k * dir - rem)` とくくるかどうかは任せる（くくると、主項と誤差項が同じ係数 m を持つことが見える）。

**メインの側への影響**：文書（`mainproof`）は、定義「主項 main と誤差項 rem」で main と dir の両方を書き、下界の章では dir、上界と主不等式の章では main を使っている。書き換えが入ったら、取り込みのときに文書を dir に合わせる。HTML の道具の注記（`study/tools/quantities.json`）も直す。

### そのほか

- 次の印は、メインか人が求めた時に付けてほしい。
