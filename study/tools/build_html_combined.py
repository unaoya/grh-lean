"""分析の HTML を一枚にまとめる。読むだけ（study/report にだけ書く）。

使い方：python3 -I study/tools/build_html_combined.py [--no-build] [--with-compact]
1. build_html.py で版ごとのページを study/report/parts/<版>/ に作る。
2. ページを節（<section id=…>）ごとに分け、部（PARTS）の順に並べて study/report/index.html に書く。
   - 既定は grh だけ（2026-11-28 から。compact は基本見ない）。部の並びは、文書 study/notes/mainproof.pdf の章立てに合わせる。
   - 各節の最初に、文書のどこに対応するかを一行入れる（PDFREF）。文書は数学の流れ、この HTML は依存の図と数、という分担。
   - --with-compact を付けると、二つの版を並べ、各節の見出しの下のボタンで切り替える（以前の形）。
   - 要素の id には版ごとの接頭辞（grh-- ／ cmp--）を付け、各版の JavaScript もその id を探すように書き換える。
   - 見えていない図（mermaid）は、初めて表示したときに描く。
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
STUDY = os.path.dirname(HERE)
EDS = [("grh", "grh--"), ("grh-compact", "cmp--")] if "--with-compact" in sys.argv else [("grh", "grh--")]
BOTH = len(EDS) > 1
TITLE = "grh-lean 依存地図（grh と grh-compact）" if BOTH else "grh-lean 依存地図（grh）"

# 節の並び：文書 mainproof.pdf の章立て（テータ持ち上げ → jet の評価 → 上界 → 下界 → 主不等式）に合わせ、
# そのあとにコードの構造（書き換えの検討につながる節）と、参照用の表を置く。ここに無い節は最後の部に足す。
PARTS = [
    ("はじめに", "見取り図と用語", ["overview"]),
    ("テータ持ち上げ", "テータ持ち上げと重さの図形の宣言が、どこにどう現れるか", ["thetalift", "young"]),
    ("jet の評価", "四つの評価 ① ② ③ ④ と、正規形 ⓪。証明の構造と依存",
     ["jetshape", "jetgraph", "e1proof", "e2proof", "nfproof", "nfhyp", "nfmulti", "nfto3", "e3parts", "dictionary", "nfto4", "e4proof"]),
    ("上界", "上界の不等式 ← ① ③", ["upper2e1", "upper2e3", "sizediv"]),
    ("下界", "下界の不等式 ← ② ④ ①。ガロア表現の入る所", ["lower2e24", "lower2e1", "galois", "arith"]),
    ("主不等式", "主不等式 ← 上界・下界の不等式。主項と誤差項", ["star", "parts", "deduction", "bounds", "mainsrc", "jet2bounds"]),
    ("コードの構造", "依存の水準、フォルダの構造、choose。コードの書き換えの検討につながる節", ["levels", "new", "concept", "choose", "modules", "moved"]),
    ("参照：表と道具", "宣言・定義の表と、材料", ["top", "cites", "decls", "defs", "sources"]),
]
GUIDE = {"はじめに": "目標と全体の形", "テータ持ち上げ": "テータ持ち上げ", "jet の評価": "jet の評価、付録", "上界": "上界", "下界": "下界",
         "主不等式": "主不等式", "コードの構造": "（文書には無い。コードの書き換えの検討のための節）", "参照：表と道具": "（文書には無い）"}
# grh だけのときは出さない節（二つの版を比べる節）
SKIP = set() if BOTH else {"editions"}
# 文書 mainproof.pdf のどこに対応するか。文書は数学の流れ、この HTML は依存の図と数。
DOC = "文書「主不等式の証明：テータ持ち上げを中心に」"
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
OPEN = {"overview"}


def build_parts():
    for ed, _ in EDS:
        out = os.path.join(STUDY, "report", "parts", ed)
        os.makedirs(os.path.join(out, "data"), exist_ok=True)
        subprocess.run([sys.executable, "-I", os.path.join(HERE, "build_html.py"), os.path.join(STUDY, "data", ed), out], check=True)


def split(page):
    head = page[:page.index("<div class=\"wrap\">")]
    body_start = page.index("</head><body>") + len("</head><body>")
    blobs = page[body_start:page.index("<div class=\"wrap\">")]
    head = page[:page.index("</head><body>")]
    nav = re.search(r"<nav aria-label=\"目次\">(.*?)</nav>", page, re.S).group(1)
    main = page[page.index("<main>") + len("<main>"):page.index("</main>")]
    sections = {}
    order = []
    for m in re.finditer(r'<section id="([\w-]+)"[^>]*>(.*?)</section>', main, re.S):
        sections[m.group(1)] = m.group(2)
        order.append(m.group(1))
    scripts = re.findall(r"<script>(.*?)</script>", page[page.index("</main>"):], re.S)
    return head, blobs, nav, sections, order, scripts


def prefix_ids(html, P):
    html = re.sub(r'<a class="other"[^>]*>.*?</a>', "", html)
    return re.sub(r'\bid="([^"]+)"', lambda m: f'id="{P}{m.group(1)}"', html)


def prefix_js(js, P, key):
    js = js.replace('getElementById("', f'getElementById("{P}')
    js = js.replace('querySelector("#t-"', f'querySelector("#{P}t-"')
    js = js.replace('document.querySelectorAll(".tab")', f'document.querySelectorAll("#{P}top .tab")')
    js = js.replace('document.querySelectorAll("details.bg")', f'document.querySelectorAll("[data-ed=\'{key}\'] details.bg")')
    return "(() => {\n" + js + "\n})();"


def main():
    if "--no-build" not in sys.argv:
        build_parts()
    parts = {}
    for ed, P in EDS:
        page = open(os.path.join(STUDY, "report", "parts", ed, "index.html"), encoding="utf-8").read()
        parts[ed] = split(page)
    head = parts["grh"][0]
    head = re.sub(r"<title>.*?</title>", f"<title>{TITLE}</title>", head, count=1, flags=re.S)
    navs = sorted((p[2] for p in parts.values()), key=len)[-1]
    present = []
    for ed, _ in EDS:
        for sid in parts[ed][4]:
            if sid not in present and sid not in SKIP:
                present.append(sid)
    labels = dict(re.findall(r'<a href="#([\w-]+)">(.*?)</a>', navs))
    placed = {sid for _, _, ids in PARTS for sid in ids}
    parts_order = [(t, d, [i for i in ids if i in present]) for t, d, ids in PARTS]
    rest = [sid for sid in present if sid not in placed]
    if rest:
        parts_order[-1] = (parts_order[-1][0], parts_order[-1][1], parts_order[-1][2] + rest)
    navs = ""
    for k, (t, d, ids) in enumerate(parts_order):
        navs += f'<div class="navpart">{k + 1}. {t}</div>' + "".join(f'<a href="#{i}">{labels.get(i, i)}</a>' for i in ids)
    navs += '<div class="navtools"><button class="edb" id="open-all">全部開く</button><button class="edb" id="close-all">全部閉じる</button></div>'
    out = [head, "</head><body>"]
    for ed, P in EDS:
        out.append(prefix_ids(parts[ed][1], P))
    out.append('<div class="wrap">\n<nav aria-label="目次">')
    if BOTH:
        out.append('<div class="edall" role="group" aria-label="全部の節の版"><span>全部の節：</span>'
                   '<button class="edb" data-all="grh">grh</button><button class="edb" data-all="grh-compact">compact</button></div>')
    out.append(navs + "</nav>\n<main>")
    for k, (pt, pd, ids) in enumerate(parts_order):
      out.append(f'<div class="partbanner" id="part-{k + 1}"><span>{k + 1}</span><div><b>{pt}</b><small>{pd}</small></div></div>')
      for sid in ids:
        opened = sid in OPEN
        out.append(f'<section id="{sid}"><details class="sec"{" open" if opened else ""}>')
        title = ""
        for ed, P in EDS:
            inner = parts[ed][3].get(sid)
            if inner:
                m = re.search(r"<h[12][^>]*>.*?</h[12]>", inner, re.S)
                if m and not title:
                    title = re.sub(r'<a class="other"[^>]*>.*?</a>', "", m.group(0))
        if sid == "overview":
            title = re.sub(r"(<h1[^>]*>).*?(</h1>)", lambda m: m.group(1) + TITLE + m.group(2), title, flags=re.S)
        out.append("<summary>" + title + "</summary>")
        if BOTH:
            out.append(f'<div class="edbar" role="group" aria-label="この節の版">'
                       f'<button class="edb" data-sec="{sid}" data-show="grh" aria-pressed="true">grh</button>'
                       f'<button class="edb" data-sec="{sid}" data-show="grh-compact" aria-pressed="false">grh-compact</button></div>')
        if sid == "overview" and not BOTH:
            rows = "".join(f"<tr><td>{k + 1}. {t}</td><td>{d}</td><td>{GUIDE.get(t, '')}</td></tr>" for k, (t, d, _) in enumerate(parts_order))
            out.append(f'''<div class="guide"><p><b>このページの読み方。</b>数学の流れは、{DOC}（<code>study/notes/mainproof.pdf</code>）に書いてある。
このページは、その文書の章立てに沿って、Lean のコードの<b>依存の図と数</b>（どの宣言がどの宣言を使うか、閉包の大きさ、部品ごとの宣言の数）を置く。対象は grh 版だけ。</p>
<div class="tw"><table><thead><tr><th>部</th><th>中身</th><th>文書の対応する章</th></tr></thead><tbody>{rows}</tbody></table></div></div>''')
        if sid in PDFREF:
            out.append(f'<p class="pdfref">数学の流れは、{DOC}の{PDFREF[sid]}。ここには、依存の図と数を置く。</p>')
        for i, (ed, P) in enumerate(EDS):
            inner = parts[ed][3].get(sid)
            hidden = "" if i == 0 else " hidden"
            if inner is None:
                out.append(f'<div class="ed" data-ed="{ed}" data-sec="{sid}"{hidden}><p class="lead">この版には、この節は無い。</p></div>')
                continue
            inner = re.sub(r"<h[12][^>]*>.*?</h[12]>", "", inner, count=1, flags=re.S)
            inner = prefix_ids(inner, P)
            if i > 0 or not opened:
                inner = inner.replace('class="mermaid"', 'class="mermaid-later"')
            out.append(f'<div class="ed" data-ed="{ed}" data-sec="{sid}" id="{P}{sid}"{hidden}>{inner}</div>')
        out.append("</details></section>")
    out.append("</main></div>")
    out.append('<script src="https://cdnjs.cloudflare.com/ajax/libs/mermaid/10.9.1/mermaid.min.js"></script>')
    # mermaid の初期化（grh の版の最初のスクリプト）は一度だけ
    out.append("<script>" + parts["grh"][5][0] + "</script>")
    for ed, P in EDS:
        for js in parts[ed][5][1:]:
            out.append("<script>" + prefix_js(js, P, ed) + "</script>")
    out.append("""<script>
(() => {
  async function show(sec, ed) {
    document.querySelectorAll(`.ed[data-sec="${sec}"]`).forEach(d => { d.hidden = d.dataset.ed !== ed; });
    document.querySelectorAll(`.edb[data-sec="${sec}"]`).forEach(b => b.setAttribute("aria-pressed", String(b.dataset.show === ed)));
    const vis = document.querySelector(`.ed[data-sec="${sec}"][data-ed="${ed}"]`);
    const det = vis && vis.closest("details.sec");
    if (vis && (!det || det.open)) {
      const pend = [...vis.querySelectorAll("pre.mermaid-later")];
      if (pend.length) { pend.forEach(p => p.className = "mermaid"); try { await mermaid.run({ nodes: pend }); } catch (e) {} }
    }
  }
  function current(sec) {
    const b = document.querySelector(`.edb[data-sec="${sec}"][aria-pressed="true"]`);
    return b ? b.dataset.show : "grh";
  }
  document.querySelectorAll("details.sec").forEach(d => d.addEventListener("toggle", () => {
    if (d.open) show(d.parentElement.id, current(d.parentElement.id));
  }));
  function openTarget(id) {
    const s = document.getElementById(id);
    const d = s && s.querySelector(":scope > details.sec");
    if (d && !d.open) d.open = true;
  }
  document.querySelectorAll('nav a[href^="#"]').forEach(a => a.addEventListener("click", () => openTarget(a.getAttribute("href").slice(1))));
  if (location.hash) openTarget(location.hash.slice(1));
  window.addEventListener("hashchange", () => openTarget(location.hash.slice(1)));
  document.getElementById("open-all").addEventListener("click", () => document.querySelectorAll("details.sec").forEach(d => { d.open = true; }));
  document.getElementById("close-all").addEventListener("click", () => document.querySelectorAll("details.sec").forEach(d => { d.open = false; }));
  document.querySelectorAll(".edb[data-sec]").forEach(b => b.addEventListener("click", () => show(b.dataset.sec, b.dataset.show)));
  document.querySelectorAll(".edb[data-all]").forEach(b => b.addEventListener("click", () => {
    document.querySelectorAll("section[id]").forEach(s => show(s.id, b.dataset.all));
  }));
})();
</script>""")
    out.append("</body></html>\n")
    page = "\n".join(out)
    style = """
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
"""
    page = page.replace("</style>", style + "</style>", 1)
    open(os.path.join(STUDY, "report", "index.html"), "w", encoding="utf-8").write(page)
    print("wrote", os.path.join(STUDY, "report", "index.html"), f"{len(page) / 1e6:.1f} MB")


if __name__ == "__main__":
    main()
