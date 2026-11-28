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
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
STUDY = os.path.dirname(HERE)
ED, P = "grh", "grh--"
TITLE = "grh-lean 依存地図（grh）"
DOC = "文書「主不等式の証明：テータ持ち上げを中心に」"

# まとめる節：新しい id → （題、もとの節の id の並び）
MERGE = {
    "keychain": ("主不等式 ← 上界 A・B と下界 C", ["deduction", "bounds", "mainsrc"]),
    "ubchain": ("上界 A(a)・A(b) ← 合成持ち上げ ← ① ③", ["sizediv", "upper2e1", "upper2e3"]),
    "lbchain": ("下界 C ← ② ④（と ①）", ["lower2e24", "lower2e1"]),
    "jets": ("四つの評価の全体：形と依存", ["jetshape", "jetgraph"]),
    "nf": ("⓪ 正規形の証明の構造", ["nfproof", "nfhyp", "nfmulti"]),
    "e3": ("③ の証明の構造：正規形、勘定、辞書", ["nfto3", "e3parts", "dictionary"]),
    "e4": ("④ の証明の構造：鋭さ", ["nfto4", "e4proof"]),
    "galoisarith": ("ガロア表現と数論幾何は、どこから入るか", ["galois", "arith"]),
}
# 本体のページ
MAIN = [
    ("はじめに", "見取り図と用語", "目標と全体の形", ["overview"]),
    ("鍵となる主張と、その依存", "主不等式 ← 上界・下界の不等式 ← 合成持ち上げ・L 値の比 ← jet の評価。間にある宣言の鎖",
     "上界、下界、主不等式", ["jet2bounds", "keychain", "ubchain", "lbchain"]),
    ("一番下の主張（jet の評価）の証明の構造", "四つの評価 ① ② ③ ④ と、正規形 ⓪。部品と依存", "jet の評価、付録",
     ["jets", "e1proof", "e2proof", "nf", "e3", "e4"]),
    ("概念ごとに見る", "テータ持ち上げ、ヤング図形、ガロア表現の宣言が、どこにどう現れるか", "テータ持ち上げ、下界",
     ["thetalift", "young", "galoisarith"]),
    ("コードの構造", "依存の水準、フォルダの構造、choose。コードの書き換えの検討のための節", "（文書には無い）", ["levels", "new", "choose"]),
]
# 参照のページ
REF = [
    ("参照用の表", "宣言・定義・モジュールの表と、主定理から下る木", "", ["top", "decls", "defs", "modules", "cites"]),
    ("大きな集計と、古い切り方の集計", "主定理の枝ごとのグラフ、古い文書の部への振り分け、古い文書の付録", "", ["star", "parts", "moved"]),
    ("材料と道具", "", "", ["sources"]),
]
SKIP = {"editions", "concept"}
OPEN = {"overview"}
# ページごとに埋め込むデータ（表を出す節があるものだけ）
BLOBS = {"index.html": {"d-choose"}, "ref.html": {"d-decls", "d-defs", "d-modules", "d-imports", "d-topdown", "d-steps"}}
PDFREF = {
    "thetalift": "テータ持ち上げの章（一般論と、この証明で使う持ち上げ）",
    "young": "テータ持ち上げの章の「この証明で使う重さ：ヤング図形と、長い行」（段落「ヤング図形が現れる所」）",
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
    "lower2e24": "下界の章の「主な組の L 値の比：四つの因子」",
    "lower2e1": "下界の章の「部品と、① への二つの道」",
    "galois": "下界の章の「良いひねりと、ガロア表現」",
    "arith": "下界の章の「良いひねりと、ガロア表現」",
    "star": "主不等式の章の「組み立て」",
    "parts": "主不等式の章",
    "deduction": "主不等式の章の「組み立て」",
    "bounds": "上界の章と下界の章のゴールの節",
    "mainsrc": "主不等式の章の「なぜ main が消えて、rem が残るか」",
    "jet2bounds": "jet の評価の章の「四つの評価が、後の章のどこで使われるか」の表",
}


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


def title_of(inner):
    m = re.search(r"<h[12][^>]*>(.*?)</h[12]>", inner, re.S)
    return re.sub(r'<a class="other"[^>]*>.*?</a>', "", m.group(1)).strip() if m else ""


def block(sid, inner, lazy):
    """一つのもとの節の中身（見出しを除く）。図は、開いたときに描く。"""
    inner = prefix_ids(re.sub(r"<h[12][^>]*>.*?</h[12]>", "", inner, count=1, flags=re.S))
    if lazy:
        inner = inner.replace('class="mermaid"', 'class="mermaid-later"')
    ref = f'<p class="pdfref">数学の流れは、{DOC}の{PDFREF[sid]}。ここには、依存の図と数を置く。</p>' if sid in PDFREF else ""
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
                    out.append(f'''<div class="guide"><p><b>このページの読み方。</b>数学の流れは、{DOC}（<code>study/notes/mainproof.pdf</code>）に書いてある。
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
"""


def main():
    if "--no-build" not in sys.argv:
        build_parts()
    page = open(os.path.join(STUDY, "report", "parts", ED, "index.html"), encoding="utf-8").read()
    head, blobs, nav, sections, scripts = split(page)
    sections = {k: v for k, v in sections.items() if k not in SKIP}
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
