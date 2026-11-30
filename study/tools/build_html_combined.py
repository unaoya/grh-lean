"""分析の HTML を作る。読むだけ（study/report にだけ書く）。対象は grh だけ（2026-11-28 から。compact は見ない）。

使い方：python3 -I study/tools/build_html_combined.py [--no-build]
1. build_html.py で grh のページ（中間のもの）を study/report/parts/grh/ に作る（--no-build で省く）。
2. そのページを節（<section id=…>）ごとに分け、二枚のページに並べ直す。
   - study/report/index.html：本体。部の並びは二つの軸による。
       (a) 鍵となる主張と、その依存（主不等式 ← 上界・下界 ← jet の評価 ← 正規形）。一番下の主張は証明の構造を、
           その間は、途中の宣言の鎖を見せる。
       (b) 概念ごと（テータ持ち上げ、ヤング図形、ガロア表現）。
     そのあとに、コードの構造（書き換えの検討のための節）。
   - study/report/ref.html：参照用の表（宣言の表、主定理から下る木、引用数など）と、古い切り方の集計。大きいデータはこちらだけに入れる。
   - 同じことを別の切り方で数えていた節は、一つの節にまとめる（MERGE。もとの節は小見出しになり、もとの id で飛べる）。
   - 各節（小見出し）の最初に、文書 study/notes/mainproof.pdf のどこに対応するかを一行入れる（PDFREF）。
     文書は数学の流れ、この HTML は依存の図と数、という分担。
"""
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
STUDY = os.path.dirname(HERE)
# 版：--edition <版> で変える（既定は grh）。P は節の id に付ける頭で、前のページとリンクが切れないよう変えない
ED = sys.argv[sys.argv.index("--edition") + 1] if "--edition" in sys.argv else "grh"
P = "grh--"
TITLE = "grh-lean 依存地図（grh）"
DOC = "文書「主不等式の証明：テータ持ち上げを中心に」"
PDF = "../notes/mainproof.pdf"  # study/report から見た場所。公開ページでも同じ並び（report/ と notes/）
HTMLDOC = "../mainproof/"       # 同じ文書の HTML 版（公開ページでの場所。study/site/mainproof/ がサイトの根の下に並ぶ）

# まとめる節：新しい id → （題、もとの節の id の並び）
MERGE = {
    "keychain": ("主不等式 ← 上界 A・B と下界 C", ["deduction", "bounds", "mainsrc"]),
    "ubchain": ("上界 A(a)・A(b) ← 合成持ち上げ ← ① ③", ["sizediv", "upper2e1", "upper2e3"]),
    "lbchain": ("下界 C ← ② ④（と ①）", ["lower2e24", "lower2e1", "lowerinputs"]),
    "jets": ("四つの評価の全体：形と依存", ["jetshape", "jetgraph"]),
    "nf": ("⓪ 正規形の証明の構造", ["nfproof", "nfhyp", "nfmulti"]),
    "e3": ("③ の証明の構造：正規形、勘定、辞書", ["nfto3", "e3parts", "dictionary"]),
    "e4": ("④ の証明の構造：鋭さ", ["nfto4", "e4proof"]),
    "galoisarith": ("ガロア表現と数論幾何は、どこから入るか", ["galois", "arith"]),
}
# 本体のページ
MAIN = [
    ("はじめに", "見取り図と用語", "目標と全体の形", ["overview", "sixparts"]),
    ("主要な量と、データの成分の位置づけ", "main、rem、s_∞、s_fin、s_main が主張に現れる定理を一つずつ。データ D の成分（尺度、階数、体、素点、レベル）が、どこで何のために使われるか",
     "目標と全体の形（定義「主項 main と誤差項 rem」）、テータ持ち上げの章の「体、データ、ひねり」", ["quantities", "dataroles"]),
    ("鍵となる主張と、その依存", "主不等式 ← 上界・下界の不等式 ← 合成持ち上げ・L 値の比 ← jet の評価。間にある宣言の鎖",
     "上界、下界、主不等式", ["keymap", "jet2bounds", "keychain", "ubchain", "lbchain"]),
    ("一番下の主張（jet の評価）の証明の構造", "四つの評価 ① ② ③ ④ と、正規形 ⓪。部品と依存", "jet の評価、付録",
     ["jets", "e1proof", "e2proof", "nf", "e3", "e4"]),
    ("概念ごとに見る", "テータ持ち上げ、ヤング図形、ひねり、ガロア表現の宣言が、どこにどう現れるか", "テータ持ち上げ、下界",
     ["conceptmap", "thetalift", "young", "twist", "galoisarith"]),
    ("コードの構造", "依存の水準、フォルダの構造、choose。コードの書き換えの検討のための節", "（文書には無い）", ["todo", "borders", "levels", "new", "choose"]),
]
# 参照のページ
REF = [
    ("参照用の表", "宣言・定義・モジュールの表と、主定理から下る木", "", ["top", "decls", "defs", "modules", "cites"]),
    ("大きな集計と、古い切り方の集計", "主定理の枝ごとのグラフ、古い文書の部への振り分け、古い文書の付録", "", ["star", "parts", "moved"]),
    ("材料と道具", "", "", ["sources"]),
]
SKIP = {"editions", "concept"}
OPEN = {"overview", "sixparts", "keymap", "conceptmap", "todo", "quantities"}
# ページごとに埋め込むデータ（表を出す節があるものだけ）
BLOBS = {"index.html": {"d-choose"}, "ref.html": {"d-decls", "d-defs", "d-modules", "d-imports", "d-topdown", "d-steps"}}
PDFREF = {
    "thetalift": "テータ持ち上げの章（一般論と、Alpöge の証明で使う持ち上げ）",
    "young": "テータ持ち上げの章の「Alpöge の証明で使う重さ：ヤング図形と、長い行」（段落「ヤング図形が現れる所」）",
    "twist": "テータ持ち上げの章の「体、データ、ひねり」（定義「ひねり」と「ひねりはどこで使われるか」）",
    "jetshape": "jet の評価の章の「登場するテータ関数と、その関係」（四つの評価の表）",
    "jetgraph": "jet の評価の章の「登場するテータ関数と、その関係」",
    "e1proof": "jet の評価の章の「無限素点：① 大きさの上界」と、付録「① の証明：四つの段」",
    "e2proof": "jet の評価の章の「無限素点：② 大きさ ＝ L 値」",
    "nfproof": "jet の評価の章の「有限素点：⓪ 正規形」と、付録「⓪ 正規形：一変数の証明の流れ」",
    "nfhyp": "付録「⓪ 正規形：一変数の証明の流れ」の「仮定の役割」",
    "nfmulti": "jet の評価の章の「有限素点：⓪ 正規形」の「一変数から多変数へ」",
    "nfto3": "jet の評価の章の「有限素点：③ 付値の下界」",
    "e3parts": "jet の評価の章の「有限素点：③ 付値の下界」の「証明の組み立て」と、付録「③ の証明：辞書と勘定」",
    "dictionary": "付録「③ の証明：辞書と勘定」の「辞書の構造」",
    "nfto4": "jet の評価の章の「有限素点：④ 鋭さ」",
    "e4proof": "jet の評価の章の「有限素点：④ 鋭さ」",
    "upper2e1": "上界の章の「大きさの側：① から、合成持ち上げの大きさへ」",
    "upper2e3": "上界の章の「整除性の側：③ から、合成持ち上げの整除性へ」",
    "sizediv": "上界の章の「骨組み：上の鎖の値は jet の積の和で、それを二つの物差しで測る」",
    "lower2e24": "下界の章の「共通の部分」「② に特有の部分」「④ に特有の部分」",
    "lower2e1": "下界の章の「① に特有の部分：二つの道」",
    "lowerinputs": "下界の章の「三つの道のまとめと、入力」",
    "quantities": "目標と全体の形の章の定義「主項 main と誤差項 rem」、上界の章の「誤差項 rem はどこから来るか」、主不等式の章",
    "dataroles": "テータ持ち上げの章の「体、データ、ひねり」「Alpöge の証明で使う重さ」",
    "galois": "下界の章の「良いひねりと、ガロア表現」",
    "arith": "下界の章の「良いひねりと、ガロア表現」",
    "star": "主不等式の章の「組み立て」",
    "parts": "主不等式の章",
    "deduction": "主不等式の章の「組み立て」",
    "bounds": "上界の章と下界の章のゴールの節",
    "mainsrc": "主不等式の章の「なぜ main が消えて、rem が残るか」",
    "jet2bounds": "jet の評価の章の「四つの評価が、後の章のどこで使われるか」の表",
}


SHORT = {"star": "主不等式", "Aa": "A(a)", "Ab": "A(b)", "B": "B", "seesaw": "シーソー", "size": "鎖の大きさ", "div": "鎖の整除性",
         "only": "衝突", "one1": "一本の大きさ", "C": "C", "covol": "積公式", "vol": "体積の比", "lift1": "一本の体積", "ratio": "L 値の比",
         "twist": "良いひねり", "aux": "補助", "e1": "①", "e2": "②", "e3p": "③′", "e3": "③", "dict": "辞書", "e4": "④", "nf": "⓪", "conj": "共役"}
GROUPS = ["主不等式", "上界", "下界", "jet の評価"]


def esc(x):
    return str(x).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def keymap_sections():
    """key_map.py の出力から、二つの節（鍵となる主張の地図、概念と主張の表）を作る。"""
    path = os.path.join(STUDY, "data", ED, "key-map.json")
    if not os.path.exists(path):
        return {}
    K = json.load(open(path, encoding="utf-8"))
    keys = K["keys"]
    # --- 図：上界の側と下界の側の二枚 ---
    lab = {k["id"]: k for k in keys}

    def diagram(ids, rows):
        """rows：上から下へ並べる段（id の並び）。段ごとに横一列にそろえる。"""
        mer = ["flowchart TD"]
        for n, row in enumerate(rows):
            mer.append(f'  subgraph r{n}[" "]')
            mer.append("    direction LR")
            for i in row:
                mer.append(f'    {i}["{lab[i]["label"]}"]')
            mer.append("  end")
        for a, b in K["edges"]:
            if a in ids and b in ids:
                mer.append(f"  {a} --> {b}")
        for i in ids:
            mer.append(f'  click {i} href "#{lab[i]["sec"]}"')
        for n in range(len(rows)):
            mer.append(f"  style r{n} fill:none,stroke:none")
        return chr(10).join(mer)
    up_rows = [["star"], ["Aa", "Ab", "B"], ["seesaw", "size", "div"], ["one1", "only", "e3p"], ["e1", "e3"], ["conj", "dict", "nf"]]
    lo_rows = [["star"], ["C"], ["covol", "vol", "lift1", "aux", "twist"], ["ratio"], ["e2", "e4", "e1"], ["conj", "dict", "nf"]]
    up = diagram({i for r in up_rows for i in r}, up_rows)
    lo = diagram({i for r in lo_rows for i in r}, lo_rows)
    arrow = lambda e: f'{esc(lab[e[0]]["label"])} → {esc(lab[e[1]]["label"])}'
    om = "、".join(arrow(e) for e in K.get("edges_omitted", [])) or "なし"
    ex = "、".join(arrow(e) for e in K.get("edges_extra_full", [])) or "なし"
    top = max(k["new"] + k["lib"] for k in keys)
    rows = ""
    for grp in GROUPS:
        rows += f'<tr class="grp"><td colspan="4">{grp}</td></tr>'
        for k in keys:
            if k["group"] != grp:
                continue
            wn, wl = 100 * k["new"] / top, 100 * k["lib"] / top
            rows += (f'<tr><td><a href="#{k["sec"]}"><b>{esc(k["label"])}</b></a><div class="dn"><code>{esc(k["decl"])}</code></div></td>'
                     f'<td>{esc(k["note"])}</td>'
                     f'<td class="barc"><div class="bar"><i class="bn" style="width:{wn:.1f}%"></i><i class="bl" style="width:{wl:.1f}%"></i></div></td>'
                     f'<td class="r">{k["new"]:,}＋{k["lib"]:,}</td></tr>')
    keymap = f'''<h2>鍵となる主張の地図</h2>
<p class="lead">文書で名前を付けた主張 {len(keys)} 個と、その間の依存 <span class="tag der" title="生データから機械で計算した値">集計</span>（<code>study/tools/key_map.py</code>）。
矢印 X → Y は「X の証明が、ほかの鍵となる主張を通らずに Y に届く」。遠回りで説明できる矢印は省いてある。箱を選ぶと、その主張の節に飛ぶ。</p>
<div class="two"><div><h3>上界の側</h3><pre class="mermaid">{up}</pre></div><div><h3>下界の側</h3><pre class="mermaid">{lo}</pre></div></div>
<ul class="how"><li>辺の見方は「定義の中の定理を除く」：choose で作った定義を使うだけで、存在定理の証明の全体が依存に入るのを除いてある。</li>
<li>上界の側は、A(a)・A(b) → シーソー恒等式と合成持ち上げ（大きさ・整除性）→ 持ち上げ一本 → ①・③。下界の側は、C → 体積の比・一本の持ち上げ → L 値の比 → ②・④。</li>
<li>B（十分な数）は、この見方では、ほかの鍵となる主張に届かない。別の議論（張る理論）である。</li></ul>
<h3>図と、実際の依存の差</h3>
<p class="lead">この図は、依存のデータから機械で作ったものだが、見やすくするために省いたものがある。実際の依存は、これより多い。</p>
<ul class="how">
<li><b>名前を付けた主張 {len(keys)} 個だけを残している</b>。矢印一本は、「ほかの鍵となる主張を通らずに届く」という意味で、その間には名前を付けていない宣言がいくつもある（どれだけあるかは、下の閉包の大きさと、各節の「道にある宣言」の表）。</li>
<li><b>遠回りで説明できる矢印を省いた</b>（{len(K.get("edges_omitted", []))} 本）：{om}。たとえば「合成持ち上げの整除性」は、③′ と ③ を通るほかに、辞書と正規形を直接も使う。</li>
<li><b>定義を通るだけの依存を除いた</b>（{len(K.get("edges_extra_full", []))} 本）：{ex}。これらは、主張に出てくる定義（正規化したポアンカレ写像）の中で、存在定理から値を選んでいる（choose）ために生じる依存で、証明の議論としては使っていない。辺の見方を「全部」にすると現れる。</li>
<li><b>上界の側と下界の側を、別の図に分けた</b>。両方に出てくる主張（①、辞書、正規形、jet のガロア共役）は、二枚に重ねて描いてある。</li>
</ul>
<h3>主張の一覧と、閉包の大きさ</h3>
<p class="lead">棒は、その主張の証明が（推移的に）使う宣言の数。濃い所が New、薄い所が Lib。</p>
<div class="tw"><table class="keys"><thead><tr><th>主張</th><th>一言</th><th>閉包</th><th class="r">New＋Lib</th></tr></thead><tbody>{rows}</tbody></table></div>'''
    # --- 概念 × 主張 ---
    head = "".join(f'<th class="vh" title="{esc(k["label"])}"><span>{SHORT.get(k["id"], k["id"])}</span></th>' for k in keys)
    # 数字は、その主張で新しく入る分。色は、独立だった場合の期待値との比
    import math
    U = K.get("universe", 0)
    KS = K.get("key_sizes", {})

    def ratio_table(field, size_field):
        hrow = "".join(f'<td class="hc">{KS[k["id"]][size_field]:,}</td>' for k in keys)
        out = f'<tr class="grp"><td colspan="2">主張ごとの大きさ（この数え方での宣言の数）</td>{hrow}</tr>'
        for scope, cap in (("全体", "全体に効く概念"), ("一か所", "入る所が限られると見ていた概念")):
            out += f'<tr class="grp"><td colspan="{len(keys) + 2}">{cap}</td></tr>'
            for c in K["concepts"]:
                if c["scope"] != scope:
                    continue
                cells = ""
                for k in keys:
                    v = c[field][k["id"]]
                    exp = c["size"] * KS[k["id"]][size_field] / U if U else 0
                    cls, a_, shown = "", 0.0, (v if v else "")
                    if exp >= 3 or v >= 3:
                        r = (v / exp) if exp > 0 else float("inf")
                        if v == 0:
                            cls, a_, shown = " lo", 1.0, "0"
                        elif r >= 1:
                            cls, a_ = " hi", min(1.0, math.log2(r) / 3) if r != float("inf") else 1.0
                        else:
                            cls, a_ = " lo", min(1.0, -math.log2(r) / 3)
                    tip = f'{c["label"]} × {k["label"]}：実際 {v}、独立なら {exp:.1f}' + (f'、比 {v / exp:.2f}' if exp > 0 else "")
                    cells += f'<td class="hc{cls}" style="--a:{a_:.2f}" title="{esc(tip)}">{shown}</td>'
                out += f'<tr><td><b>{esc(c["label"])}</b></td><td class="r">{c["size"]:,}</td>{cells}</tr>'
        return out
    body_own = ratio_table("own_row", "own") if KS else ""
    # 集中している所：新しく入る概念の宣言が、少ない入口を通して入っている所
    def frow(f):
        s1, s3 = 100 * f["top_reach"] / f["members"], 100 * f["top3_reach"] / f["members"]
        others = "、".join(f"<code>{esc(x)}</code>" for x in f["top3"][1:])
        return (f'<tr><td><b>{esc(f["key_label"])}</b></td><td>{esc(f["concept_label"])}</td><td class="r">{f["members"]:,}</td><td class="r">{f["n_entries"]}</td>'
                f'<td><code>{esc(f["top"])}</code>（{esc(f["top_kind"])}）<div class="dn">{esc(f["top_doc"])}</div>'
                + (f'<div class="dn">次に大きい入口：{others}</div>' if others else "") +
                f'</td><td class="barc"><div class="bar"><i class="bn" style="width:{s1:.0f}%"></i></div><div class="dn">一つで {s1:.0f}%、三つで {s3:.0f}%</div></td></tr>')
    F = [f for f in K.get("focus", []) if not f["self"]]
    tight = [f for f in F if f["n_entries"] <= 25 and f["top3_reach"] >= 0.9 * f["members"]]
    loose = [f for f in F if f not in tight]
    frows = "".join(frow(f) for f in tight)
    lrows = "".join(frow(f) for f in loose)
    n_self = sum(1 for f in K.get("focus", []) if f["self"])
    # 少ないが 0 でない所
    def trow(t):
        def one(r):
            cls = "ok" if r["class"].startswith("本物") else "ng"
            tip = f'{r["class"]}／{r["kind"]}／{r["module"]}／概念の中で使う数 {r["inside"]}' + (f'／使う側：{"、".join(r["users"])}' if r["users"] else "")
            return f'<span class="chip {cls}" title="{esc(tip)}"><code>{esc(r["decl"].split(".0.")[-1].split(".")[-1])}</code></span>'
        return (f'<tr><td><b>{esc(t["concept_label"])}</b></td><td>{esc(t["key_label"])}</td><td class="r">{t["n"]}</td><td class="r">{t["expected"]:.0f}</td>'
                f'<td class="r">{t["real"]}</td><td class="r">{t["placed"]}</td><td>{" ".join(one(r) for r in t["rows"])}</td></tr>')
    TH = K.get("thin", [])
    placed_only = sorted((t for t in TH if t["real"] == 0), key=lambda t: (t["concept_label"], t["n"]))
    with_real = sorted((t for t in TH if t["real"] > 0), key=lambda t: (t["concept_label"], t["n"]))
    prow = "".join(trow(t) for t in placed_only)
    rrow = "".join(trow(t) for t in with_real)
    n_placed = len({r["decl"] for t in TH for r in t["rows"] if not r["class"].startswith("本物")})
    n_real = len({r["decl"] for t in TH for r in t["rows"] if r["class"].startswith("本物")})
    thead = '<thead><tr><th>概念</th><th>主張</th><th class="r">数</th><th class="r">期待</th><th class="r">本物</th><th class="r">置き場所</th><th>宣言（触れると、分類と場所と使う側が出る）</th></tr></thead>'
    defs = "".join(f'<tr><td>{esc(c["label"])}</td><td>{"、".join(f"<code>{esc(x)}</code>" for x in c["core"]) or "—"}</td>'
                   f'<td>{"、".join(f"<code>{esc(x)}</code>" for x in c["prefixes"]) or "—"}</td>'
                   f'<td>{"、".join(f"{esc(f)} {n}" for f, n in c["new_folders"]) or "—"}</td></tr>' for c in K["concepts"])
    concept = f'''<h2>概念と、鍵となる主張</h2>
<p class="lead">概念ごとに、その概念に属する宣言が、鍵となる主張の所で<b>新しく入る</b>数 <span class="tag der" title="生データから機械で計算した値">集計</span>（<code>study/tools/key_map.py</code>）。
各主張について、その閉包（証明が推移的に使う宣言）から、閉包の中にあるほかの鍵となる主張の閉包を引いた残りだけを数える。だから、ます目は「この概念は、この主張の所で初めて使われる」を表す。</p>
<div class="tw"><table class="heat"><thead><tr><th>概念</th><th class="r">宣言</th>{head}</tr></thead><tbody>{body_own}</tbody></table></div>
<ul class="how"><li><b>数字</b>は、実際の宣言の数。一番上の行は、各主張で新しく入る宣言の総数。</li>
<li><b>色</b>は、「概念と主張が無関係だった場合に入るはずの数」との比。<b>橙</b>は期待より多い（濃いほど多い。8 倍以上で最も濃い）、<b>青</b>は期待より少ない。0 と書いたます目は、期待が 3 以上あるのに一つも無い所。期待も実際も 3 未満のます目には、色を付けない。ます目に触れると、期待値と比が出る。行（概念）の大きさにも、列（主張）の大きさにも左右されない。</li>
<li>「宣言」の列は、主不等式の閉包の中で、その概念に属する宣言の数。属する宣言＝概念のフォルダの中の宣言と、芯の宣言を直接使う宣言（下の表）。フォルダで数えているので、概念の中心でない宣言も入る。</li>
<li><b>注意</b>：引いているのは、地図で下にある主張の閉包だけである。横に並ぶ主張（たとえば辞書、正規形、jet の共役）に共通の土台は、それぞれの列に数えられる。また、下に鍵となる主張が無い列（シーソー恒等式、体積の比など）は、閉包がそのまま残る。地図に入れる主張を変えると、数も変わる。</li></ul>
<h3>少ない入口に集中している所</h3>
<p class="lead">上の表で、ある主張の所で新しく入る概念の宣言が 100 個以上ある所について、それが<b>少ない入口</b>を通して入っているかを調べた <span class="tag der" title="生データから機械で計算した値">集計</span>。
<b>入口</b>とは、主張から依存をたどって、最初に当たる概念の宣言である（概念の宣言を通らずに届く宣言が、直接使っているもの）。入口が 25 個以下で、大きい方から三つの入口だけで、新しく入る宣言の 90% 以上に届く所を並べる。
こういう所は、宣言の数は多いが、主張との接点は補題や定義の一つ二つである。</p>
<div class="tw"><table class="keys"><thead><tr><th>主張</th><th>概念</th><th class="r">新しく入る宣言</th><th class="r">入口の数</th><th>一番大きい入口</th><th>届く割合</th></tr></thead><tbody>{frows}</tbody></table></div>
<ul class="how"><li>調べた所は {len(F) + n_self} 個。そのうち {n_self} 個は、主張そのものが概念に属するので、入口の話にならない（表から除いた）。残り {len(F)} 個のうち、集中している所が {len(tight)} 個、そうでない所が {len(loose)} 個。</li>
<li>入口が一つに集まっていない所は、その主張の証明が、概念の宣言をあちこちで直接使っている所である。</li></ul>
<details class="bg"><summary>集中していない所（{len(loose)} 個）</summary>
<div class="tw"><table class="keys"><thead><tr><th>主張</th><th>概念</th><th class="r">新しく入る宣言</th><th class="r">入口の数</th><th>一番大きい入口</th><th>届く割合</th></tr></thead><tbody>{lrows}</tbody></table></div></details>
<h3>少ないが 0 でない所：切れる依存か、本物の依存か</h3>
<p class="lead">上の表で、青い（期待の半分未満）のに 0 でないます目（数が 30 以下のもの）を全部並べ、宣言ごとに、依存が見かけか本物かを機械的に分けた <span class="tag der" title="生データから機械で計算した値">集計</span>。全部で {len(TH)} 個のます目。</p>
<ul class="how">
<li><span class="chip ok">本物</span>：概念の芯の宣言である、または芯の宣言に（推移的に）依存する。置き場所を変えても消えない依存で、数学として確かめる対象。</li>
<li><span class="chip ng">置き場所</span>：芯の宣言に依存しない。概念のフォルダに置かれているために、その概念に数えられているだけ。フォルダやファイルを直せば、このます目は 0 になる。概念のほかの宣言を 3 個以下しか使わないものを「独立」、4 個以上使うものを「道具」と呼ぶ（触れると出る）。</li>
<li>概念の線引き（芯の宣言とフォルダ）は、人が決めた規則である（下の「概念の決め方」）。分類はその規則を機械的に当てはめたもので、目安である。芯の宣言を持たない概念（張る理論、ガロア表現と数論幾何など、フォルダだけで決めた概念）では、すべて「置き場所」になる。そこでは、概念の中で使う数が大きい宣言は、本物の依存かもしれない。</li>
<li>重複を除くと、置き場所の宣言は {n_placed} 個、本物の宣言は {n_real} 個。</li></ul>
<h4>全部が置き場所のます目（{len(placed_only)} 個）：置き場所を直せば 0 になる候補</h4>
<div class="tw"><table class="keys">{thead}<tbody>{prow}</tbody></table></div>
<h4>本物の依存を含むます目（{len(with_real)} 個）：数学として確かめる所</h4>
<div class="tw"><table class="keys">{thead}<tbody>{rrow}</tbody></table></div>
<details class="bg"><summary>概念の決め方（芯の宣言、フォルダ）と、属する New の宣言のフォルダ</summary>
<div class="tw"><table><thead><tr><th>概念</th><th>芯の宣言</th><th>フォルダ</th><th>属する New の宣言（フォルダごと）</th></tr></thead><tbody>{defs}</tbody></table></div></details>'''
    out = {"keymap": keymap, "conceptmap": concept}
    if K.get("parts6"):
        P6 = K["parts6"]
        name = {p["id"]: p["label"] for p in P6}
        top = max(p["size"] for p in P6)
        rows = "".join(
            f'<tr><td><b>{esc(p["label"])}</b><div class="dn">{"、".join(f"<code>{esc(x)}</code>" for x in p["prefixes"])}</div></td><td>{esc(p["note"])}</td>'
            f'<td class="barc"><div class="bar"><i class="bn" style="width:{100 * p["size"] / top:.0f}%"></i></div><div class="dn">{p["size"]:,}</div></td>'
            f'<td class="r">{p["lift_direct"]:,}</td></tr>' for p in sorted(P6, key=lambda p: -p["size"]))
        mx = max(v for p in P6 for v in p["uses"].values()) or 1
        mhead = "".join(f'<th class="vh"><span>{esc(p["label"])}</span></th>' for p in P6)
        mrows = "".join(
            f'<tr><td><b>{esc(p["label"])}</b></td>' + "".join(
                f'<td class="hc" style="--a:{min(1.0, p["uses"][q["id"]] / mx):.2f}">{p["uses"][q["id"]] or ""}</td>' for q in P6) + "</tr>" for p in P6)
        ideal = {("jets", "frame"), ("upper", "jets"), ("upper", "frame"), ("lower", "jets"), ("lower", "arith"), ("lower", "frame"),
                 ("spanning", "frame"), ("arith", "frame"), ("frame", "upper"), ("frame", "lower"), ("frame", "spanning")}
        tmx = max(v for p in P6 for v in p["thm"].values()) or 1
        trows = ""
        for p in P6:
            cells = ""
            for q in P6:
                if p["id"] == q["id"]:
                    cells += "<td></td>"
                    continue
                t, d = p["thm"][q["id"]], p["def"][q["id"]]
                mark = "" if (p["id"], q["id"]) in ideal else (" extra" if t else "")
                tip = "、".join(f"{m} {n}" for m, n in p["thm_mods"][q["id"]])
                cells += f'<td class="hc{mark}" style="--a:{min(1.0, t / tmx):.2f}" title="{esc(tip)}">{t if t or d else ""}<span class="dn"> {("(" + str(d) + ")") if d else ""}</span></td>'
            trows += f'<tr><td><b>{esc(p["label"])}</b></td>{cells}</tr>'
        brows = ""
        for b in K["borders"]:
            ths = "、".join(f'<code>{esc(t["decl"].split(".")[-1])}</code>' for t in b["top_thm"]) or "—"
            brows += (f'<tr><td>{esc(name[b["from"]])} → {esc(name[b["to"]])}</td><td class="r">{b["n_used"]}</td><td class="r">{b["n_thm"]}</td><td>{ths}</td></tr>')
        out["sixparts"] = f'''<h2>全体の形：六つの部分</h2>
<p class="lead">主不等式の証明が使う New の宣言（約 9,800）を、フォルダで六つの部分に分ける <span class="tag der" title="生データから機械で計算した値">集計</span>（<code>study/tools/key_map.py</code>）。
互いに独立な三つの塊（jet の評価、張る理論、数論幾何）があり、テータ持ち上げの議論（上界の鎖、下界の体積の比）が、jet の評価を主不等式につなぐ。</p>
<h3>理想の形（模式図）</h3>
<p class="lead">この図は、<b>手で描いた模式図</b>で、機械で計算したものではない。数学の議論の形を表し、主な矢印だけを残してある。実際のコードの依存は、下の「実際の依存」のとおり、これより多い。この図の形に近づけることが、コードの整理の目標の一つになる。</p>
<pre class="mermaid">flowchart LR
  jets["jet の評価<br/>① ② ③ ④ と正規形"]
  upper["上界の鎖<br/>（テータ持ち上げ）"]
  lower["下界の体積の比<br/>（テータ持ち上げ）"]
  sp["張る理論<br/>定理 B"]
  ar["数論幾何<br/>良いひねりの族"]
  A["上界 A(a)・A(b)"]
  C["下界 C"]
  star["主不等式"]
  jets --> upper --> A --> star
  jets --> lower --> C --> star
  sp --> star
  ar --> lower
</pre>
<div class="tw"><table class="keys"><thead><tr><th>部分</th><th>性格</th><th>宣言の数</th><th class="r">テータ持ち上げを直接使う宣言</th></tr></thead><tbody>{rows}</tbody></table></div>
<ul class="how">
<li><b>jet の評価は、数学の中心だが、コードの量では小さい</b>。量が大きいのは、張る理論と数論幾何。</li>
<li><b>張る理論と数論幾何は、テータ持ち上げの理論を、証明の道具としては使わない</b>（直接使う宣言は 17 と 11 で、どれも同じフォルダにある小さな道具）。</li>
<li><b>張る理論（定理 B）は、主不等式の所で初めて入る</b>。上界・下界の議論とは、対象（空間、パラメータ、保型形式の空間）の定義を共有するだけで、並列。</li>
<li><b>数論幾何は、下界の途中に、定理一つ（良いひねりの族の存在）で入る</b>。その定理の主張は、テータ持ち上げで定義した対象（主な組、L 値の比、持ち上げへの射影の分母）についてのもので、数論幾何の側は、下界の側の定義を多く使う。証明は持ち上げと独立。</li>
</ul>
<h3>実際の依存：模式図で省略したもの</h3>
<p class="lead">行の部分が、列の部分の<b>定理</b>をいくつ使っているか（括弧は、使っている定義の数）。<span class="exmark">枠で囲んだ枡</span>は、模式図に矢印が無いのに、定理への依存がある所。</p>
<div class="tw"><table class="heat"><thead><tr><th>使う側 ＼ 使われる側</th>{mhead}</tr></thead><tbody>{trows}</tbody></table></div>
<ul class="how">
<li><b>「組み立て」は、全部の部分が使う土台</b>（データの定義と、その基本的な性質）。模式図では「主不等式」としてしか描いていない。</li>
<li><b>下界は、上界のフォルダの定理を 100 個ほど使う</b>。模式図では上界と下界を並列に描いたが、実際には並列ではない。大半は、対象の定義のフォルダ（<code>UpperBound.Objects</code>）にある基本的な事実（鎖の本数、基底の添字の数、パラメータの間隔、降下の組の性質）。ほかに、jet の大きさの評価の周りの定理（<code>UpperBound.Kernels</code>）を使う。これが「下界が ① に依存する」道。</li>
<li><b>張る理論と数論幾何も、上界のフォルダの定理を 30〜40 個使う</b>。これも、対象の定義のフォルダの基本的な事実。数論幾何は、下界の定理も 35 個使う（主な組の性質など）。</li>
<li><b>張る理論と数論幾何が「jet の評価」から使う定理（9 と 15）は、jet の定理ではない</b>。jet の評価のフォルダに置かれている、体と素点の基本的な事実（<code>Derivatives.Field</code>）。①〜④ や正規形は使っていない。</li>
<li><b>つまり、「三つの独立な塊」は、共通の土台の上で独立</b>、というのが正確。その土台（データ、体と素点、空間や降下の組といった対象の定義）は、いまは独立したフォルダになっておらず、組み立て・jet の評価・上界のフォルダに分かれて入っている。土台を独立させれば、模式図の形に近づく。</li>
</ul>
<details class="bg"><summary>宣言の数で見た、部分どうしの直接の依存</summary>
<p class="lead">行の部分の宣言のうち、列の部分の宣言を直接使うものの数。</p>
<div class="tw"><table class="heat"><thead><tr><th>使う側 ＼ 使われる側</th>{mhead}</tr></thead><tbody>{mrows}</tbody></table></div></details>
<h3>部分の境目：どの定理が使われるか</h3>
<p class="lead">使われる宣言の数と、そのうちの定理の数。定義だけを共有しているのか、定理に依存しているのかを見る。</p>
<div class="tw"><table><thead><tr><th>使う側 → 使われる側</th><th class="r">使われる宣言</th><th class="r">うち定理</th><th>よく使われる定理</th></tr></thead><tbody>{brows}</tbody></table></div>
<ul class="how">
<li>下界 → 数論幾何は、定理 4 個だけ（良いひねりの族の存在と、素点についての小さな補題）。</li>
<li>下界 → 張る理論は、定理 7 個。「目標の空間が 0 でない」と、重複度についての定理（目標の次元 ＝ 一本ずつの持ち上げの源の空間の次元、など）。重複度の部分（2 ファイル）は、張る理論のフォルダにあるが、二次モーメントの議論とは別の内容に見える。</li>
<li>組み立て → 張る理論は、定理 B の本体。</li>
</ul>'''
    bpath = os.path.join(STUDY, "data", ED, "borders.json")
    if os.path.exists(bpath):
        B = json.load(open(bpath, encoding="utf-8"))
        sp = lambda x: esc(x.removeprefix("New."))
        prow = ""
        for p in B["parts"]:
            tot = max(1, p["n_border"])
            seg = "".join(f'<span class="chip">{esc(k)} {v}</span>' for k, v in p["merge"])
            prow += (f'<tr><td><b>{esc(p["label"])}</b></td><td class="r">{p["n_thm"]:,}</td><td class="r">{p["n_border"]}</td>'
                     f'<td class="r">{p["one_user"]}</td><td>{seg}</td></tr>')
        F = B["foundation"]
        frow = "".join(f'<tr><td><code>{esc(t["decl"])}</code><div class="dn">{sp(t["module"])}</div></td><td>{"定理" if t["kind"] == "thm" else "定義など"}</td>'
                       f'<td class="r">{t["n"]}</td><td>{"、".join(esc(x) for x in t["parts"])}</td></tr>' for t in F["top"][:15])
        fmod = "、".join(f'<code>{esc(m)}</code> {n}' for m, n in F["by_module"][:8])
        M = B["misplaced"]
        mpair = "".join(f'<tr><td>{esc(a)}</td><td>{esc(b)}</td><td class="r">{n}</td></tr>' for a, b, n in M["pairs"][:10])
        mrow = "".join(f'<tr><td><code>{esc(t["decl"])}</code><div class="dn">{sp(t["module"])}</div></td><td>{"定理" if t["kind"] == "thm" else "定義など"}</td>'
                       f'<td class="r">{t["n"]}</td><td>{esc(t["to"])}</td></tr>' for t in M["top"][:15])
        R = B["free"]
        rpart = "".join(f'<tr><td>{esc(a)}</td><td class="barc"><div class="bar"><i class="bn" style="width:{100 * n / max(1, t):.0f}%"></i></div></td>'
                        f'<td class="r">{n:,} / {t:,}（{100 * n / max(1, t):.0f}%）</td></tr>' for a, n, t in R["by_part"])
        rfol = "".join(f'<tr><td><code>{esc(f)}</code></td><td class="r">{n:,} / {t:,}</td></tr>' for f, n, t in R["by_folder"][:12])
        D = B["folders"]
        brow = "".join(f'<tr><td><code>{sp(b["from"])}</code> → <code>{sp(b["to"])}</code></td><td class="r">{b["n"]}</td></tr>' for b in D["back_all"][:16])
        MV = B.get("move", {"pairs": [], "n_place": 0, "n_real": 0})
        mvrow = ""
        for m in MV["pairs"]:
            us = ""
            for u in m["used"][:6]:
                tag = '<span class="chip ok">置き場所だけ</span>' if u["class"] == "置き場所だけ" else f'<span class="chip ng">上の段の {u["reach"]} 個に届く</span>'
                us += f'<div><code>{esc(u["decl"].split(".")[-1] if len(u["decl"]) > 46 else u["decl"])}</code> <span class="dn" style="display:inline">{"定理" if u["kind"] == "thm" else "定義"}・{u["n"]} 回</span> {tag}</div>'
            mvrow += f'<tr><td><code>{sp(m["from"])}</code> → <code>{sp(m["to"])}</code></td><td class="r">{m["n"]}</td><td>{us}</td></tr>'
        blk = ""
        for b in B.get("blocks", []):
            fr = "".join(f'<tr><td><code>{esc(f["file"].split(".")[-1])}</code></td><td class="r">{f["n"]}</td>'
                         f'<td>{"、".join(f"{esc(k)} {v}" for k, v in f["deps"]) or "—"}</td><td>{"、".join(f"{esc(k)} {v}" for k, v in f["users"]) or "—"}</td></tr>' for f in b["files"])
            blk += (f'<details class="bg"><summary>{esc(b["label"])}（<code>{sp(b["prefix"])}</code>、宣言 {b["n"]}）：ファイルごとの、外への依存と外からの利用</summary>'
                    f'<div class="tw"><table><thead><tr><th>ファイル</th><th class="r">宣言</th><th>外への依存（土台のフォルダを除く）</th><th>外から使う部分</th></tr></thead><tbody>{fr}</tbody></table></div></details>')
        out["borders"] = f'''<h2>境目と合流点：土台、置き場所、フォルダの輪</h2>
<p class="lead">コードを整理する場所を探すための集計 <span class="tag der" title="生データから機械で計算した値">集計</span>（<code>study/tools/borders.py</code>）。機械的に拾った候補で、数学の内容は見ていない。部分は「全体の形」の六つの部分。</p>
<h3>1. 部分の境目の定理と、その合流点</h3>
<p class="lead"><b>境目の定理</b>＝ある部分の定理で、ほかの部分から直接使われるもの。<b>合流点</b>＝その定理を使う道が全部通る、一番近い宣言（支配木）。宣言ごとに一つ決まるので、宣言のグループ分けに頼らずに「どこで合流するか」が言える。</p>
<div class="tw"><table class="keys"><thead><tr><th>部分</th><th class="r">定理</th><th class="r">境目の定理</th><th class="r">使う宣言が 1 個だけ</th><th>合流点がある部分</th></tr></thead><tbody>{prow}</tbody></table></div>
<ul class="how">
<li>New の定理の 95% は、使う部分が一つだけ。境目の定理は全部で 470 個ほど。</li>
<li><b>数論幾何と張る理論は、境目が小さい</b>（4 個と 21 個）。数論幾何の 4 個は、下界の一つの定理で合流する。</li>
<li><b>上界の鎖と jet の評価の境目の定理は、合流点が「組み立て」（主不等式の側）まで上がるものが多い</b>。あちこちの部分から別々に使われている。これが、土台の候補。</li>
<li>上界の鎖の境目の定理のうち 52 個は、合流点が下界にある。上界のフォルダにあるが、下界の側でまとめて使われている。</li>
</ul>
<h3>2. 土台の候補</h3>
<p class="lead">自分の部分の外の、二つ以上の部分から使われ、合流点が「組み立て」まで上がる宣言：{F["n"]} 個。多いモジュール：{fmod}。</p>
<div class="tw"><table><thead><tr><th>宣言</th><th>種類</th><th class="r">使う宣言</th><th>使う部分（自分の部分のほか）</th></tr></thead><tbody>{frow}</tbody></table></div>
<p class="lead">対象の定義のフォルダ（<code>UpperBound.Objects</code>）と、体と素点のフォルダ（<code>Derivatives.Field</code>）に集まっている。「全体の形」で見た、土台が独立していないという点と合う。</p>
<h3>3. 置き場所の候補</h3>
<p class="lead">使う宣言が全部、置いてある部分とは別の一つの部分にある宣言：{M["n"]} 個。</p>
<div class="two"><div><div class="tw"><table><thead><tr><th>置いてある部分</th><th>使う部分</th><th class="r">宣言</th></tr></thead><tbody>{mpair}</tbody></table></div></div>
<div><div class="tw"><table><thead><tr><th>宣言</th><th>種類</th><th class="r">使う宣言</th><th>使う部分</th></tr></thead><tbody>{mrow}</tbody></table></div></div></div>
<h3>4. データによらない宣言</h3>
<p class="lead">New の宣言のうち、主張にも中身にも、パラメータ <code>Parameters</code> もデータ <code>Data</code> も（推移的にも）現れないもの：<b>{R["n"]:,} / {R["n_new"]:,}（{100 * R["n"] / R["n_new"]:.0f}%）</b>。「New にあるが、Alpöge の証明のデータによらない一般の形で書かれている」ものの目安。Lib と New の切り分けを考える材料。</p>
<div class="two"><div><div class="tw"><table class="keys"><thead><tr><th>部分</th><th>割合</th><th class="r">データによらない / 全部</th></tr></thead><tbody>{rpart}</tbody></table></div></div>
<div><div class="tw"><table><thead><tr><th>フォルダ</th><th class="r">データによらない / 全部</th></tr></thead><tbody>{rfol}</tbody></table></div></div></div>
<ul class="how">
<li><b>張る理論は、95% がデータによらない</b>。二次モーメントの評価のほとんどは、一般の形で書かれていて、Alpöge の証明のデータに当てるのは最後だけ。</li>
<li>数論幾何（79%）、上界の鎖（60%）、下界（50%）にも、データによらない宣言が多い。例外的な素数の単因子の議論（<code>UpperBound.ElementaryDivisors</code>）は、全部がデータによらない。</li>
<li>「データによらない」ことは、「既知の一般論である」ことを意味しない。Alpöge の証明のために新しく書かれた、一般の形の補題も含む。</li>
</ul>
<h3>5. フォルダの輪と、理想の並びに逆らう辺</h3>
<p class="lead">New のフォルダ（三段目まで。{D["n"]} 個）の間の依存を見ると、{len(D["sccs"][0]) if D["sccs"] else 0} 個のフォルダが一つの輪になっている。ところが、フォルダを理想の並び（土台 → jet の評価 → 上界 → 下界 → 張る理論 → 数論幾何 → 主不等式）に置くと、<b>並びに逆らう辺は {D["n_back_all"]} 組、宣言の辺で {D["back_all_total"]} 本だけ</b>（フォルダをまたぐ辺 {D["total_all"]:,} 本のうち。定理だけなら {D["n_back"]} 組、{D["back_total"]} 本）。輪は、少数の辺でできている。</p>
<div class="tw"><table><thead><tr><th>逆らう辺（使う側 → 使われる側）</th><th class="r">宣言の辺</th></tr></thead><tbody>{brow}</tbody></table></div>
<ul class="how">
<li>ファイルの間には、もとから輪は無い（Lean が import の輪を許さない）。輪があるのは、フォルダの水準だけ。</li>
<li><code>Reduction.Data → Derivatives.Field</code>：データの定義が、jet の評価のフォルダにある体と素点の事実を使う。体と素点は、土台に置くべきもの。</li>
<li><code>Determinant.* → Spanning.Multiplicities</code>：下界が、張る理論のフォルダにある重複度の定理を使う。重複度の部分は、置き場所だけが張る理論になっている可能性がある。</li>
<li><code>UpperBound.Size → Reduction.PrimeSums</code>、<code>Derivatives.Sharpness → UpperBound.Size</code>：素数の和の定義と性質が、主不等式の側と上界の側に分かれて置かれている。</li>
</ul>
<h3>6. 動かせるか</h3>
<p class="lead">理想の並びに逆らう辺の一本一本について、使われる側の宣言を見た。その宣言の証明や中身が、使う側より上の段にほとんど届かなければ（2 個以下）、<b>置き場所だけ</b>の問題で、宣言を下に移せば辺が消える。届くなら、上の段の中身に本当に依存している。機械の判定：置き場所だけ {MV["n_place"]} 本、上の段に届く {MV["n_real"]} 本。</p>
<div class="tw"><table class="keys"><thead><tr><th>逆らう辺</th><th class="r">本</th><th>使われる宣言</th></tr></thead><tbody>{mvrow}</tbody></table></div>
<p class="lead">「上の段に届く」とされたものを、中身を見て分けると、三種類になる。</p>
<ul class="how">
<li><b>置き場所だけ（約 55 本）</b>：素数の和の定義（主項、期待値、rem、素数ごとの和）、小さな補題、定義の置き場所。使われる宣言は上の段の中身を使っていない。下の段に移すだけで辺が消える。機械の判定の 49 本に、<code>totalRemainder</code>（届く先は定義 3 個だけ）と、目標の格子の定義の周りを足したもの。</li>
<li><b>まとまりごと動かせる（約 30 本）</b>：
  <ul><li><b>重複度</b>（2 ファイル、59 宣言）：届く先は、自分のまとまりの中だけ。張る理論のほかのファイルには一つも依存していない。外への依存は、土台と、対象の定義と、下界の一つのファイルの 3 宣言。<b>張る理論から出して、下界の側に置ける</b>。</li>
  <li><b>体と素点</b>（3 ファイル、155 宣言）：外への依存は、データの定義のフォルダだけ（と、真空のファイルへの 1 本）。<b>土台に置ける</b>。ただし、次の項の事情がある。</li></ul></li>
<li><b>本当の依存（6 本）</b>：
  <ul><li>データの定義 → 真空の理論（3 本、<code>vacuumBoundConst</code>）。データの定数 <code>constantBound</code> の定義が、「真空を整にできる」という定理から選んだ定数を使っている。その定理は CM の主定理を使う。<b>土台は、初等的なものだけではできていない</b>。</li>
  <li>下界 → 張る理論（1 本、「目標の空間は 0 でない」）。接点が一つの所。</li>
  <li>下界 → 数論幾何（1 本、良いひねりの族の存在）。理想の図にある矢印で、並びの置き方の問題。数論幾何を、下界の最後の段（定理 C）より前に置けばよい。</li>
  <li>下界 → 離散系列の付録（1 本）。付録は一般の形の理論で、置く段を下げればよい。</li></ul></li>
</ul>
{blk}
<ul class="how">
<li><b>対象の定義のフォルダ</b>は、12 ファイルのうち 7 ファイル（降下の組、基底の添字、鎖、パラメータ、重さ、など）が、土台にしか依存していない。そのまま土台に移せる。残りの 5 ファイルは、シーソー恒等式のフォルダなどへの依存が数本ずつある。</li>
</ul>'''
    out["todo"] = '''<h2>調査の結果と、今後の課題</h2>
<p class="lead">コードの整理に向けた調査（2026-11-28〜29）のまとめ。<b>調査だけで、Lean のコードはまだ変えていない</b>。詳しい記録は <code>study/notes/refactor-ideas.md</code>。</p>
<h3>分かったこと</h3>
<ul class="how">
<li><b>全体は六つの部分</b>（<a href="#sixparts">全体の形</a>）。互いに独立な三つの塊（jet の評価、張る理論、数論幾何）を、テータ持ち上げの議論（上界の鎖、下界の体積の比）が主不等式につなぐ。これは理想の形で、実際のコードの依存はこれより多い。</li>
<li><b>大きな塊への依存は、接点が一つのことが多い</b>（<a href="#conceptmap">概念と、鍵となる主張</a>）。下界が張る理論を使うのは「目標の空間は 0 でない」という補題一つ、数論幾何は良いひねりの族の存在定理一つを通して入る。宣言の数で測った依存は粗い。</li>
<li><b>土台が独立していない</b>。みんなが使う定義と事実（体と素点、空間や降下の組といった対象の定義）が、jet の評価のフォルダと上界のフォルダの中にある（<a href="#borders">境目と合流点</a>）。</li>
<li><b>New の宣言の 70% は、Alpöge の証明のデータによらない</b>。張る理論は 95%。Lib と New の切り分けを考え直す材料。</li>
<li><b>フォルダの輪は、少数の辺でできている</b>。35 個のフォルダが一つの輪だが、理想の並びに逆らう辺は 92 本だけで、そのうち本当の依存は 6 本。残りは、定義の置き場所（約 55 本）と、まとまりの置き場所（約 30 本）。</li>
</ul>
<h3>今後の課題</h3>
<div class="tw"><table><thead><tr><th>課題</th><th>中身</th><th>種類</th><th>状態</th></tr></thead><tbody>
<tr><td><b>choose で作った定義を分ける</b></td><td>存在定理から値を選ぶ定義を、データと性質に分ける。定義を通るだけの依存（B → シーソー恒等式、A(a) → 張る理論、データ → 真空の理論）が消える</td><td>機械的</td><td>別の作業で進行中</td></tr>
<tr><td><b>定義を下の段に移す</b></td><td>素数の和の定義（主項、期待値、rem）、小さな補題など。約 55 本の逆向きの辺が消える</td><td>機械的</td><td>候補の一覧あり</td></tr>
<tr><td><b>重複度の部分を、張る理論から出す</b></td><td>2 ファイル、59 宣言。張る理論のほかのファイルに依存していない。下界の側に置く</td><td>機械的</td><td>動かせることを確認</td></tr>
<tr><td><b>土台を独立したフォルダにする</b></td><td>体と素点（3 ファイル）、対象の定義のうち土台にしか依存しない 7 ファイル。残りの 5 ファイルは一本ずつ見る</td><td>機械的（一部は判断が要る）</td><td>動かせることを確認</td></tr>
<tr><td><b>接点が補題一つの所を切り離す</b></td><td>「目標の空間は 0 でない」を、張る理論を使わずに示せるか。示せなければ、名前で切り出して理由を注釈に書く</td><td>数学</td><td>未着手（軽い証明があるかは未確認）</td></tr>
<tr><td><b>Lib と New の切り分け</b></td><td>データによらない宣言（70%）のうち、一般論として Lib に置くべきものはどれか</td><td>判断が要る</td><td>数だけ出した</td></tr>
<tr><td><b>宣言のグループ分け</b></td><td>フォルダによる六つの部分は仮の物差し。数学の内容に沿った分け方を、機械的にどう作るか</td><td>方法の検討</td><td>課題として持つ</td></tr>
<tr><td><b>共通している議論をまとめる</b></td><td>上界の大きさの側と整除性の側（骨組みは共通で、物差しだけが違う）、jet の評価の段のそろえ方、一般論とAlpöge の証明への当てはめの分け方。文書で整理した見方が、コードでどうなっているかを調べる</td><td>数学</td><td>未着手</td></tr>
<tr><td><b>張る理論を読む</b></td><td>New で一番大きい部分（約 3,000 宣言）だが、文書ではほとんど読んでいない</td><td>数学</td><td>未着手</td></tr>
</tbody></table></div>
<h3>進めるときの決まり</h3>
<ul class="how">
<li>元のフォルダは触らない。作業用の写しで行う。一つの案ごとに一つのまとまり。</li>
<li>書き換えの前後で、主張と公理が変わっていないことを、機械で確かめる。</li>
<li>効果は、宣言の数ではなく、接点と、理想の並びに逆らう辺の数で測る。</li>
</ul>'''
    return out


def build_parts():
    out = os.path.join(STUDY, "report", "parts", ED)
    os.makedirs(os.path.join(out, "data"), exist_ok=True)
    subprocess.run([sys.executable, "-I", os.path.join(HERE, "build_html.py"), os.path.join(STUDY, "data", ED), out], check=True)


def split(page):
    body_start = page.index("</head><body>") + len("</head><body>")
    blobs = page[body_start:page.index("<div class=\"wrap\">")]
    head = page[:page.index("</head><body>")]
    nav = re.search(r"<nav aria-label=\"目次\">(.*?)</nav>", page, re.S).group(1)
    main = page[page.index("<main>") + len("<main>"):page.index("</main>")]
    sections = {m.group(1): m.group(2) for m in re.finditer(r'<section id="([\w-]+)"[^>]*>(.*?)</section>', main, re.S)}
    scripts = re.findall(r"<script>(.*?)</script>", page[page.index("</main>"):], re.S)
    return head, blobs, nav, sections, scripts


def prefix_ids(html):
    html = re.sub(r'<a class="other"[^>]*>.*?</a>', "", html)
    return re.sub(r'\bid="([^"]+)"', lambda m: f'id="{P}{m.group(1)}"', html)


def prefix_js(js):
    # 表の無いページでも止まらないように、表の要素が無ければ何もしない
    js = js.replace("function setup(id, data, keyFn, filterFn, rowFn) {",
                    'function setup(id, data, keyFn, filterFn, rowFn) {\n  if (!document.getElementById("q-" + id)) return;')
    js = js.replace("if (TD) {", 'if (TD && document.getElementById("tree")) {')
    js = js.replace('getElementById("', f'getElementById("{P}')
    js = js.replace('querySelector("#t-"', f'querySelector("#{P}t-"')
    js = js.replace('document.querySelectorAll(".tab")', f'document.querySelectorAll("#{P}top .tab")')
    return "(() => {\n" + js + "\n})();"


# 節ごとの、短い前書き。数学の説明は文書に任せ、ここは「何を数えた節か」と、分かったことだけを書く。
SUMMARY = {
    "jet2bounds": "四つの jet の評価の頂点から、上界・下界の不等式までの道にある宣言。どの評価がどの不等式に届くかを見る。",
    "deduction": "主不等式の証明が直接使う宣言。定理 A(a)・A(b)・B・C とハダマールの補題を組み合わせるだけで、70 行ほど。",
    "bounds": "上界の三つの定理と下界の定理の閉包を、フォルダごとに比べる。上界だけ、下界だけ、共通の宣言の数。",
    "mainsrc": "上界で主項が出る補題と、下界で主項が出る補題の閉包が、どこで重なるか。重なるのは jet の評価の土台。",
    "sizediv": "合成持ち上げの大きさ（① の側）と整除性（③ の側）の閉包を比べる。共有する道具と、両方に依存する極小の宣言（合流点は A(a)）。",
    "upper2e1": "A(a) から ① までの道にある宣言。一本道で、4 宣言。",
    "upper2e3": "上界の三つの定理から ③ までの道にある宣言 30 個。すべての道が、合成持ち上げの整除性の定理を通る。",
    "lower2e24": "下界 C から ② と ④ までの道にある宣言。どちらも、体積の比 → 一本の持ち上げ → L 値の比、という高さの鎖を通る。",
    "lower2e1": "下界 C から ① までの道。二本ある：補助の保型形式の大きさと、空の行を持つ組の核の値。",
    "lowerinputs": "下界 C が直接使う五つの定理と、その下にある宣言の数。体積の比の補題の下は小さく、量の大半は比較作用素と良いひねりの存在にある。",
    "quantities": "五つの量が主張に現れる定理を全部拾い、主張の式と役割を一つずつ書いた。上界の側、下界の側、初等的な評価、主不等式の後の四つの組。",
    "dataroles": "データ D の成分ごとに、使う宣言の数と場所、役割。どこにでも現れるもの、特定の場所でだけ働くもの、条件、の三種類。",
    "jetshape": "四つの評価と正規形の頂点の宣言、主張の形、互いの依存。",
    "jetgraph": "四つの評価の閉包の大きさと重なり。正規形を使うのは ③ と ④ だけ。",
    "e1proof": "① の頂点の証明を、四つの段に分けて測る。段ごとの宣言の数、段の間の依存、Lib のどのフォルダを使うか。",
    "e2proof": "② の頂点の証明を、三つの部品（正規化、ガロア共役、L 値）に分けて測る。Lib の宣言が一番多い（内積公式）。",
    "nfproof": "一変数の正規形の証明の依存。フロベニウス合同と、四つの段。",
    "nfhyp": "一変数の正規形の仮定（d ≡ 7 mod 8、CM 格子の条件）を、どの宣言が直接使うか。",
    "nfmulti": "多変数の正規形の証明の依存。一変数の正規形は箱として扱う。この段で新しく入る宣言。",
    "nfto3": "③ の証明の依存を、正規形にたどり着く部分と、それ以外の入力に分ける。",
    "e3parts": "③ ＝「標準データのテータ級数は正規形を持つ」＋「勘定」。二つの部品の閉包と、使う Lib。",
    "dictionary": "辞書の証明の依存。三つの部品（真空の展開、平行移動、一つの曲線の整数性）。",
    "nfto4": "④ の証明の依存を、正規形にたどり着く部分と、それ以外の入力に分ける。",
    "e4proof": "④ の頂点の証明を、部品に分けて測る。閉包の大部分は、一つの曲線での鋭さ。",
    "thetalift": "テータ持ち上げの定義（核、持ち上げ、テータ核）を、New のどの宣言が使うか。New の中で作られる核は少数で、型に出る形で広がる。",
    "young": "重さのヤング図形（特定の図形 c と、一般の図形の理論）を、どの宣言が使うか。jet の評価は特定の図形を使わない。",
    "twist": "ひねり（持ち上げの指標を取り替える U(1) の指標）を、どの宣言が使うか。核の指標とレベルを変える。上界にも下界にも現れ、jet の評価 ①・③ には入らない。",
    "galois": "ガロア表現、ガロアコホモロジー、合同とセルマー群の宣言が、主な部品の閉包にいくつ入るか。入るのは下界 C だけ。",
    "arith": "主定理の閉包から良いひねりの存在定理を取り除くと、Lib の数論幾何のフォルダに届かなくなることの確認。",
    "levels": "依存を、フォルダ・ファイル・宣言の三つの水準で見る。フォルダの間の行列、輪（強連結成分）、フォルダを一列に並べたときの逆向きの辺。",
    "new": "New の中の構造。支配木（その宣言を通らないと届かない宣言）、主不等式の枝の中身、よく使われる宣言、New から Lib への出口。",
    "choose": "存在定理から値を選んで（choose）作った定義の一覧と、選ばれた値が構成的に書けるかどうかの判定。",
}


def concise(sid, inner):
    """長い前書きと説明の箇条書きを折りたたみ、短い前書きを置く。"""
    def fold_first(m):
        return (f'<p class="lead">{SUMMARY[sid]}</p><details class="bg"><summary>数え方と、分かったことの詳しい説明</summary>'
                f'<p class="lead">{m.group(1)}</p>{m.group(2) or ""}</details>')
    if sid in SUMMARY:
        inner = re.sub(r'<p class="lead">(.*?)</p>\s*(<ul class="how">.*?</ul>)?', fold_first, inner, count=1, flags=re.S)
    parts = re.split(r'(<details class="bg"><summary>数え方と、分かったことの詳しい説明</summary>.*?</details>)', inner, maxsplit=1, flags=re.S)
    tail = parts[-1]
    tail = re.sub(r'(<ul class="how">.*?</ul>)', r'<details class="bg"><summary>説明</summary>\1</details>', tail, flags=re.S)
    return "".join(parts[:-1]) + tail


NUM = re.compile(r"^[-+]?[\d,]+(\.\d+)?%?$")
FOLD = {"場所", "モジュール", "docstring の最初の文"}


def pretty_tables(html):
    """道具が出した表を読みやすくする：場所と docstring は名前の下に小さく添える。数の列には棒を付ける。長い表は最初の 12 行だけ見せる。"""
    def one(m):
        cls, head, body = m.group(1), m.group(2), m.group(3)
        ths = re.findall(r"<th[^>]*>(.*?)</th>", head, re.S)
        names = [re.sub(r"<[^>]+>", "", t).strip() for t in ths]
        rows = [re.findall(r"<td[^>]*>(.*?)</td>", r, re.S) for r in re.findall(r"<tr>(.*?)</tr>", body, re.S)]
        if not rows or len(names) < 2 or any(len(r) != len(names) for r in rows):
            return m.group(0)
        fold = [i for i, n in enumerate(names) if n in FOLD and i > 0]
        keep = [i for i in range(len(names)) if i not in fold]
        plain = lambda c: re.sub(r"<[^>]+>", "", c).strip()
        num = {i for i in keep if i > 0 and all(not plain(r[i]) or NUM.match(plain(r[i])) for r in rows) and any(plain(r[i]) for r in rows)}
        mx = {}
        for i in num:
            vals = [float(plain(r[i]).replace(",", "").rstrip("%")) for r in rows if plain(r[i])]
            mx[i] = max(vals) if vals and max(vals) > 0 and len(vals) > 1 else 0
        out = [f'<div class="tw"><table class="{cls} pt"><thead><tr>']
        out += [f'<th class="{"r" if i in num else ""}">{ths[i]}</th>' for i in keep]
        out.append("</tr></thead><tbody>")
        for n, r in enumerate(rows):
            if n == 12 and len(rows) > 15:
                out.append(f'</tbody><tbody class="more" hidden>')
            cells = ""
            for i in keep:
                c = r[i]
                if i == keep[0]:
                    c += "".join(f'<div class="dn">{r[j]}</div>' for j in fold if plain(r[j]))
                if i in num and mx[i] and plain(c):
                    w = 100 * float(plain(c).replace(",", "").rstrip("%")) / mx[i]
                    cells += f'<td class="r nb" style="--w:{w:.0f}%">{c}</td>'
                else:
                    cells += f'<td class="{"r" if i in num else ""}">{c}</td>'
            out.append(f"<tr>{cells}</tr>")
        out.append("</tbody></table>")
        if len(rows) > 15:
            out.append(f'<button class="edb morebtn" data-n="{len(rows) - 12}">残りの {len(rows) - 12} 行を見る</button>')
        out.append("</div>")
        return "".join(out)
    return re.sub(r'<div class="tw"><table class="([^"]*)"><thead><tr>(.*?)</tr></thead><tbody>(.*?)</tbody></table></div>', one, html, flags=re.S)


def title_of(inner):
    m = re.search(r"<h[12][^>]*>(.*?)</h[12]>", inner, re.S)
    return re.sub(r'<a class="other"[^>]*>.*?</a>', "", m.group(1)).strip() if m else ""


def block(sid, inner, lazy):
    """一つのもとの節の中身（見出しを除く）。図は、開いたときに描く。"""
    inner = prefix_ids(re.sub(r"<h[12][^>]*>.*?</h[12]>", "", inner, count=1, flags=re.S))
    if sid not in ("keymap", "conceptmap", "overview", "sixparts", "borders", "todo"):
        inner = concise(sid, inner)
    if sid not in ("keymap", "conceptmap", "choose", "sixparts", "borders", "todo"):
        inner = pretty_tables(inner)
    if lazy:
        inner = inner.replace('class="mermaid"', 'class="mermaid-later"')
    ref = f'<p class="pdfref">数学の説明：<a href="{HTMLDOC}">{DOC}</a>（<a href="{PDF}">PDF</a>）の{PDFREF[sid]}</p>' if sid in PDFREF else ""
    return ref + f'<div class="ed" id="{P}{sid}">{inner}</div>'


def render(fname, layout, head, blobs, sections, scripts, labels, other):
    parts_order = []
    for t, d, doc, ids in layout:
        ok = [i for i in ids if (i in sections) or (i in MERGE and any(x in sections for x in MERGE[i][1]))]
        parts_order.append((t, d, doc, ok))
    def label(i):
        return MERGE[i][0] if i in MERGE else labels.get(i, title_of(sections[i]))
    nav = ""
    for k, (t, d, doc, ids) in enumerate(parts_order):
        nav += f'<div class="navpart">{k + 1}. {t}</div>' + "".join(f'<a href="#{i}">{label(i)}</a>' for i in ids)
    nav += f'<div class="navpart">ほかのページ</div><a href="{other[0]}">{other[1]}</a>'
    nav += '<div class="navtools"><button class="edb" id="open-all">全部開く</button><button class="edb" id="close-all">全部閉じる</button></div>'
    keep = BLOBS[fname]
    blob_html = "".join(m.group(0) for m in re.finditer(r'<script type="application/json" id="([^"]+)">.*?</script>', blobs, re.S) if m.group(1) in keep)
    out = [re.sub(r"<title>.*?</title>", f"<title>{TITLE}</title>", head, count=1, flags=re.S), "</head><body>", prefix_ids(blob_html),
           '<div class="wrap">\n<nav aria-label="目次">' + nav + "</nav>\n<main>"]
    for k, (pt, pd, doc, ids) in enumerate(parts_order):
        out.append(f'<div class="partbanner" id="part-{k + 1}"><span>{k + 1}</span><div><b>{pt}</b><small>{pd}</small></div></div>')
        for sid in ids:
            opened = sid in OPEN
            out.append(f'<section id="{sid}"><details class="sec"{" open" if opened else ""}>')
            if sid in MERGE:
                out.append(f"<summary><h2>{MERGE[sid][0]}</h2></summary>")
                subs = [x for x in MERGE[sid][1] if x in sections]
                out.append('<p class="lead">もとは別々の節だったもの：' + "、".join(f'<a href="#{x}">{title_of(sections[x])}</a>' for x in subs) + "。</p>")
                for x in subs:
                    out.append(f'<div class="sub" id="{x}"><h3 class="subh">{title_of(sections[x])}</h3>{block(x, sections[x], True)}</div>')
            else:
                inner = sections[sid]
                h = re.search(r"<h[12][^>]*>.*?</h[12]>", inner, re.S).group(0)
                h = re.sub(r'<a class="other"[^>]*>.*?</a>', "", h)
                if sid == "overview":
                    h = re.sub(r"(<h1[^>]*>).*?(</h1>)", lambda m: m.group(1) + TITLE + m.group(2), h, flags=re.S)
                out.append("<summary>" + h + "</summary>")
                if sid == "overview":
                    rows = "".join(f"<tr><td>{n + 1}. {t}</td><td>{d}</td><td>{doc}</td></tr>" for n, (t, d, doc, _) in enumerate(parts_order))
                    if ED != "grh":
                        out.append(f'<div class="guide"><p><b>どの時点のコードか。</b>図と数は、grh 版をリファクタリングしている作業用の写しの、ある時点（データの名前 <code>{ED}</code>。印は <code>study/notes/refactor-handoff.md</code> の「今の状態」）から取り直した。'
                                   '説明の文は、元の grh 版について書いたもののままで、まだ見直していない。文の中の宣言の名前や数が、図や表と食い違う所がある。</p></div>')
                    out.append(f'''<div class="guide"><p><b>このページの読み方。</b>数学の流れは、{DOC}（<a href="{HTMLDOC}">HTML</a>　／　<a href="{PDF}">PDF</a>）に書いてある。
このページは、Lean のコードの<b>依存の図と数</b>（どの宣言がどの宣言を使うか、閉包の大きさ、部品ごとの宣言の数）を置く。対象は grh 版だけ。見方は二つある。</p>
<ul><li><b>鍵となる主張と、その依存</b>（部 2、部 3）：主不等式から下へ、鍵となる主張をたどる。一番下の主張（jet の評価）は証明の構造を、その間は、途中にある宣言の鎖を見る。</li>
<li><b>概念ごと</b>（部 4）：テータ持ち上げ、ヤング図形、ガロア表現といった概念の宣言が、どこにどう現れるかを見る。</li></ul>
<div class="tw"><table><thead><tr><th>部</th><th>中身</th><th>文書の対応する章</th></tr></thead><tbody>{rows}</tbody></table></div>
<p>宣言の表、主定理から下る木、引用数などの参照用の表は、<a href="ref.html">参照のページ</a>に分けた。</p></div>''')
                out.append(block(sid, inner, not opened))
            out.append("</details></section>")
    out.append("</main></div>")
    out.append('<script src="https://cdnjs.cloudflare.com/ajax/libs/mermaid/10.9.1/mermaid.min.js"></script>')
    out.append("<script>" + scripts[0] + "</script>")
    for js in scripts[1:]:
        out.append("<script>" + prefix_js(js) + "</script>")
    out.append("""<script>
(() => {
  async function draw(det) {
    const pend = [...det.querySelectorAll("pre.mermaid-later")].filter(p => !p.closest("details:not([open])"));
    if (pend.length) { pend.forEach(p => p.className = "mermaid"); try { await mermaid.run({ nodes: pend }); } catch (e) {} }
  }
  document.querySelectorAll("details.sec").forEach(d => d.addEventListener("toggle", () => { if (d.open) draw(d); }));
  function openTarget(id) {
    const s = document.getElementById(id);
    const d = s && (s.querySelector(":scope > details.sec") || s.closest("details.sec"));
    if (d && !d.open) d.open = true;
    if (s && s.classList.contains("sub")) s.scrollIntoView();
  }
  document.querySelectorAll('a[href^="#"]').forEach(a => a.addEventListener("click", () => openTarget(a.getAttribute("href").slice(1))));
  if (location.hash) openTarget(location.hash.slice(1));
  window.addEventListener("hashchange", () => openTarget(location.hash.slice(1)));
  document.querySelectorAll(".morebtn").forEach(b => b.addEventListener("click", () => {
    const tb = b.previousElementSibling.querySelector("tbody.more"); tb.hidden = !tb.hidden;
    b.textContent = tb.hidden ? `残りの ${b.dataset.n} 行を見る` : "たたむ"; }));
  document.getElementById("open-all").addEventListener("click", () => document.querySelectorAll("details.sec").forEach(d => { d.open = true; }));
  document.getElementById("close-all").addEventListener("click", () => document.querySelectorAll("details.sec").forEach(d => { d.open = false; }));
})();
</script>""")
    out.append("</body></html>\n")
    page = "\n".join(out).replace("</style>", STYLE + "</style>", 1)
    open(os.path.join(STUDY, "report", fname), "w", encoding="utf-8").write(page)
    print("wrote", os.path.join(STUDY, "report", fname), f"{len(page) / 1e6:.1f} MB")


STYLE = """
.edbar, .edall { display: flex; gap: .4em; align-items: center; margin: .3em 0 .8em; flex-wrap: wrap; }
.edall { margin: 0 0 .8em; font-size: .85em; }
.guide { margin: .4em 0 1em; padding: .6em .9em; border: 1px solid var(--line); border-radius: 6px; background: var(--panel); }
.guide p { margin: 0 0 .6em; }
.pdfref { margin: .2em 0 .8em; padding: .35em .7em; font-size: .9em; border-left: 3px solid var(--der); background: color-mix(in srgb, var(--der) 8%, transparent); border-radius: 3px; }
/* 目次は本文と独立にスクロールする（広い画面だけ。狭い画面では目次は本文の上に並ぶ） */
@media (min-width: 761px) {
  nav { max-height: calc(100vh - 32px); overflow-y: auto; overscroll-behavior: contain; scrollbar-width: thin; padding-bottom: 1em; }
}
.navpart { margin: .9em 0 .15em; padding: 0 8px; font-size: .75em; font-weight: bold; letter-spacing: .04em; color: var(--muted); }
.navpart:first-child { margin-top: 0; }
.navtools { display: flex; gap: .4em; margin-top: .9em; padding: 0 8px; font-size: .85em; }
.partbanner { display: flex; gap: .8em; align-items: center; margin: 2.4em 0 .6em; padding: .6em .9em; border-left: 4px solid currentColor; background: color-mix(in srgb, currentColor 6%, transparent); border-radius: 4px; }
.partbanner span { font-size: 1.6em; font-weight: bold; opacity: .6; }
.partbanner b { display: block; font-size: 1.1em; }
.partbanner small { color: var(--muted); }
main > section { margin: 0; }
details.sec { border-bottom: 1px solid color-mix(in srgb, currentColor 15%, transparent); padding: .2em 0 .4em; }
details.sec > summary { list-style: none; cursor: pointer; }
details.sec > summary::-webkit-details-marker { display: none; }
details.sec > summary > :is(h1, h2) { display: inline; }
details.sec > summary::before { content: "▸"; display: inline-block; width: 1.2em; opacity: .6; transition: transform .15s; }
details.sec[open] > summary::before { transform: rotate(90deg); }
details.sec > summary > h2 { font-size: 1.15em; }
.edb { font: inherit; font-size: .85em; padding: .15em .7em; border: 1px solid currentColor; border-radius: 999px; background: transparent; color: inherit; cursor: pointer; opacity: .65; }
.edb[aria-pressed="true"] { opacity: 1; font-weight: bold; }
.sub { margin: 1.2em 0 0; padding-top: .6em; border-top: 1px dashed var(--line); scroll-margin-top: 16px; }
.subh { font-size: 1.05em; margin: 0 0 .4em; }
.two { display: grid; grid-template-columns: repeat(auto-fit, minmax(420px, 1fr)); gap: 16px; }
.two h3 { margin: 0 0 .3em; font-size: 1em; }
table.pt td { vertical-align: top; }
table.pt td.nb { background: linear-gradient(to left, color-mix(in srgb, var(--accent) 22%, transparent) var(--w), transparent var(--w)); font-variant-numeric: tabular-nums; }
table.pt td:first-child { min-width: 14em; }
table.pt .dn { display: -webkit-box; -webkit-line-clamp: 2; -webkit-box-orient: vertical; overflow: hidden; }
.morebtn { margin: .4em 0 0; }
.dn { font-size: .8em; color: var(--muted); overflow-wrap: anywhere; }
tr.grp td { background: color-mix(in srgb, var(--fg) 7%, transparent); font-weight: bold; font-size: .9em; }
table.keys td { vertical-align: top; }
.barc { min-width: 180px; }
.bar { display: flex; height: 12px; width: 100%; background: color-mix(in srgb, var(--fg) 5%, transparent); border-radius: 2px; overflow: hidden; margin-top: 4px; }
.bar i { display: block; height: 100%; } .bar .bn { background: var(--accent); } .bar .bl { background: color-mix(in srgb, var(--accent) 35%, transparent); }
table.heat th.vh { vertical-align: bottom; padding: 4px 2px; min-width: 2.1em; }
table.heat th.vh span { writing-mode: vertical-rl; white-space: nowrap; font-weight: normal; font-size: .85em; }
table.heat td.hc { text-align: right; font-size: .78em; padding: 3px 4px; font-variant-numeric: tabular-nums;
  background: color-mix(in srgb, var(--der) calc(var(--a) * 85%), transparent); }
table.heat td.hc.hi { background: color-mix(in srgb, #e8590c calc(var(--a) * 75%), transparent); }
table.heat td.hc.lo { background: color-mix(in srgb, #1c7ed6 calc(var(--a) * 55%), transparent); }
table.heat td:first-child { min-width: 14em; }
table.heat td.extra { outline: 2px solid var(--ai); outline-offset: -2px; }
.chip.ok { border-color: var(--accent); color: var(--accent); } .chip.ng { border-color: var(--ai); color: var(--ai); }
.chip { display: inline-block; margin: 0 .4em .2em 0; padding: 0 .5em; border: 1px solid var(--line); border-radius: 999px; font-size: .85em; }
.exmark { outline: 2px solid var(--ai); padding: 0 .3em; }
"""


def main():
    if "--no-build" not in sys.argv:
        build_parts()
    page = open(os.path.join(STUDY, "report", "parts", ED, "index.html"), encoding="utf-8").read()
    head, blobs, nav, sections, scripts = split(page)
    sections = {k: v for k, v in sections.items() if k not in SKIP}
    sections.update(keymap_sections())
    labels = dict(re.findall(r'<a href="#([\w-]+)">(.*?)</a>', nav))
    used = set()
    for layout in (MAIN, REF):
        for _, _, _, ids in layout:
            for i in ids:
                used.update(MERGE[i][1] if i in MERGE else [i])
    rest = [s for s in sections if s not in used]
    if rest:
        REF[-1][3].extend(rest)
        print("置き場所の無い節を参照のページの最後に足した：", rest)
    render("index.html", MAIN, head, blobs, sections, scripts, labels, ("ref.html", "参照のページ（表）"))
    render("ref.html", REF, head, blobs, sections, scripts, labels, ("index.html", "本体のページ"))


if __name__ == "__main__":
    main()
