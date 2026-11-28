"""二つの版の HTML を一枚にまとめる。各節の見出しの下のボタンで、その節の表示を版ごとに切り替える。読むだけ（study/report にだけ書く）。

使い方：python3 -I study/tools/build_html_combined.py
1. build_html.py で版ごとのページを study/report/parts/<版>/ に作る（そのまま開いても読めるが、読むのは一枚の方）。
2. 二つのページを節（<section id=…>）ごとに分け、版ごとの中身を並べて study/report/index.html に書く。
   - 要素の id には版ごとの接頭辞（grh-- ／ cmp--）を付け、各版の JavaScript もその id を探すように書き換えて、
     版ごとに別々に動かす（表の絞り込み、主定理から下る木など）。
   - 見えていない側の図（mermaid）は、初めて表示したときに描く。
   - 片方の版にしか無い節（compact の概念の木）は、無い側に「この版には無い」と書く。
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
STUDY = os.path.dirname(HERE)
EDS = [("grh", "grh--"), ("grh-compact", "cmp--")]

# 節の並び：話の流れ（主不等式から下へ：主不等式 ← 上界・下界 ← jet の評価 ← 正規形）と、参照用の表。
# ここに無い節は最後の部に足す。
PARTS = [
    ("はじめに", "見取り図と用語、依存の全体の形", ["overview", "levels", "new", "concept"]),
    ("主不等式の組み立て", "主不等式 ← 上界・下界の不等式。主項と誤差項、数論幾何の入り口",
     ["star", "parts", "deduction", "bounds", "mainsrc", "arith"]),
    ("jet の評価", "上界・下界 ← jet の四つの評価（① ② ③ ④）", ["jet2bounds", "upper2e3", "upper2e1", "jetshape", "jetgraph", "e1proof", "sizediv"]),
    ("正規形（⓪）", "③・④ ← 正規形 ← 一変数の正規形", ["nfproof", "nfhyp", "nfmulti", "nfto3", "e3parts", "dictionary", "nfto4"]),
    ("下界の側：② と ④", "② ④ の証明の構造と、下界 C との間（① への二本の道、ガロア表現の入る所も）", ["e2proof", "e4proof", "lower2e24", "lower2e1", "galois"]),
    ("道具の分布：ヤング図形とテータ持ち上げ", "重さの図形とテータ持ち上げの宣言が、どこにどう現れるか", ["young", "thetalift"]),
    ("その他の調査", "choose、二つの版の比べ、文書から移した分析", ["choose", "editions", "moved"]),
    ("参照：表と道具", "宣言・定義・モジュールの表と、材料", ["top", "cites", "decls", "defs", "modules", "sources"]),
]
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
    head = re.sub(r"<title>.*?</title>", "<title>grh-lean 依存地図（grh と grh-compact）</title>", head, count=1, flags=re.S)
    navs = sorted((p[2] for p in parts.values()), key=len)[-1]
    present = []
    for ed, _ in EDS:
        for sid in parts[ed][4]:
            if sid not in present:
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
            title = re.sub(r"(<h1[^>]*>).*?(</h1>)", r"\1grh-lean 依存地図（grh と grh-compact）\2", title, flags=re.S)
        out.append("<summary>" + title + "</summary>")
        out.append(f'<div class="edbar" role="group" aria-label="この節の版">'
                   f'<button class="edb" data-sec="{sid}" data-show="grh" aria-pressed="true">grh</button>'
                   f'<button class="edb" data-sec="{sid}" data-show="grh-compact" aria-pressed="false">grh-compact</button></div>')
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
