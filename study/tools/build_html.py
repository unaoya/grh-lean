"""study のデータを一つの HTML（と横に置く JSON）にまとめる。読むだけ（study/report/ にだけ書く）。

使い方：python3 -I study/tools/build_html.py <版のデータのフォルダ> <出力のフォルダ>
例：python3 -I study/tools/build_html.py study/data/grh-compact study/report/grh-compact

出どころの印：
- 生（raw）：Lean から機械で取った値（dump_decls.lean・extract_defs.lean・PrintAxioms・ビルドのログ）
- 集計（derived）：生データから機械で計算した値（summarize_decls.py・graph_new.py・deps_levels.py・concept_tree.py の機械の部分）
- AI（agent）：エージェントが読んで判断したもの（concept/agent/ の CSV と Markdown）
"""
import collections
import csv
import html
import json
import os
import re
import sys

sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from depgraph import base  # noqa: E402

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from summarize_decls import read_tsv, fold_parents  # noqa: E402


def esc(s):
    return html.escape(str(s), quote=True)


def md_table_to_rows(md, header_prefix):
    """Markdown の中の、header_prefix で始まる表を [行] で返す。"""
    lines = md.splitlines()
    for i, ln in enumerate(lines):
        if ln.startswith(header_prefix):
            rows = []
            for ln2 in lines[i:]:
                if not ln2.startswith("|"):
                    break
                if re.match(r"^\|[-:| ]+\|$", ln2):
                    continue
                rows.append([c.strip() for c in ln2.strip("|").split("|")])
            return rows
    return []


def main(datadir, outdir):
    os.makedirs(os.path.join(outdir, "data"), exist_ok=True)
    pre = os.path.join(datadir, "decls")
    rows = {r["name"]: r for r in read_tsv(pre + ".decls.tsv")}
    parent = fold_parents(rows)
    closure = {r["name"]: r for r in read_tsv(pre + ".closure.tsv")}
    dom = {r["name"]: r for r in read_tsv(pre + ".domtree.tsv")} if os.path.exists(pre + ".domtree.tsv") else {}
    concept_dir = os.path.join(datadir, "concept")
    tree = {}
    tree_path = os.path.join(concept_dir, "tree.tsv")
    if os.path.exists(tree_path):
        tree = {r["name"]: r for r in read_tsv(tree_path)}

    # 宣言の表（親に寄せた後）
    cites = {r["name"]: r for r in read_tsv(pre + ".cites.tsv")} if os.path.exists(pre + ".cites.tsv") else {}
    decl_rows = []
    for n, c in closure.items():
        r = rows.get(n, {})
        d = dom.get(n, {})
        t = tree.get(n, {})
        decl_rows.append([n, c["module"], c["kind"], r.get("line", ""), r.get("doc_len", ""),
                          c["distance"], d.get("new_idom", ""), d.get("dominated_new", ""), d.get("height", ""),
                          t.get("concept", ""), t.get("subconcept", ""), t.get("how", ""), t.get("branch", ""),
                          cites.get(n, {}).get("users", ""), cites.get(n, {}).get("users_type", ""),
                          cites.get(n, {}).get("users_value", ""), cites.get(n, {}).get("dependents", "")])
    json.dump(decl_rows, open(os.path.join(outdir, "data", "decls.json"), "w", encoding="utf-8"), ensure_ascii=False)

    # 定義の読み札
    defs = []
    defs_path = os.path.join(datadir, "defs.tsv")
    agent_assign = {}
    agent_dir = os.path.join(concept_dir, "agent")
    if os.path.isdir(agent_dir):
        for f in sorted(os.listdir(agent_dir)):
            if f.startswith("assign-") and f.endswith(".csv"):
                for r in csv.DictReader(open(os.path.join(agent_dir, f), encoding="utf-8")):
                    agent_assign[r["definition"]] = r
    if os.path.exists(defs_path):
        for r in read_tsv(defs_path):
            a = agent_assign.get(r["name"], {})
            defs.append([r["name"], r["module"], r["kind"], r["line"], r["doc"], r["type"],
                         a.get("concept", ""), a.get("subconcept", ""), a.get("confidence", ""), a.get("note", "")])
    json.dump(defs, open(os.path.join(outdir, "data", "defs.json"), "w", encoding="utf-8"), ensure_ascii=False)

    # モジュールと import（依存の三つの水準）
    lv = json.load(open(os.path.join(datadir, "deps-levels.json"), encoding="utf-8"))
    json.dump(lv["imports"], open(os.path.join(outdir, "data", "imports.json"), "w", encoding="utf-8"), ensure_ascii=False)
    mod_rows = []
    decl_count = collections.Counter(c["module"] for c in closure.values())
    in_clos = collections.Counter(c["module"] for c in closure.values() if c["distance"] != "")
    imports = collections.defaultdict(list)
    importers = collections.Counter()
    for r in lv["imports"]:
        imports[r["from"]].append(r)
        importers[r["to"]] += 1
    for line in open(pre + ".modules.tsv", encoding="utf-8"):
        m, _, imps = line.rstrip("\n").partition("\t")
        k = collections.Counter(r["kind"] for r in imports[m])
        mod_rows.append([m, ".".join(m.split(".")[:2]), decl_count[m], in_clos[m], len(imps.split()), importers[m],
                         k["直接使う"], k["経由で要る"], k["要らない候補"]])
    json.dump(mod_rows, open(os.path.join(outdir, "data", "modules.json"), "w", encoding="utf-8"), ensure_ascii=False)

    # フォルダの行列（import の本数と、宣言の辺の本数）
    fe = lv["folder_edges"]
    folders = sorted({e["from"] for e in fe} | {e["to"] for e in fe})
    fsize = collections.Counter(".".join(c["module"].split(".")[:2]) for c in closure.values())

    # 概要の数字
    summary_md = open(os.path.join(datadir, "summary.md"), encoding="utf-8").read()
    graph_md = open(os.path.join(datadir, "new-graph.md"), encoding="utf-8").read()
    edition = os.path.basename(os.path.normpath(datadir))
    ax_path = os.path.join(os.path.dirname(datadir), f"axioms-{edition}.txt")
    axioms_txt = open(ax_path, encoding="utf-8").read() if os.path.exists(ax_path) else ""
    build_log = os.path.join(os.path.dirname(datadir), f"build-{edition}.log")
    build_info = ""
    if os.path.exists(build_log):
        txt = open(build_log, encoding="utf-8", errors="replace").read()
        m = re.search(r"Build completed successfully \((\d+) jobs\)", txt)
        warns = len(re.findall(r"^warning:", txt, re.M))
        errs = len(re.findall(r"^error", txt, re.M))
        build_info = f"{'成功' if m else '失敗または未完'}（ジョブ {m.group(1) if m else '?'}、警告 {warns}、エラー {errs}）"

    # 支配木（Markdown のコードブロック）
    dtree = re.search(r"## 3\. 支配木.*?```\n(.*?)```", graph_md, re.S)
    dtree_lines = dtree.group(1).rstrip("\n").split("\n") if dtree else []
    hub_rows = md_table_to_rows(graph_md, "| 宣言 | 種類 | 使う New の宣言 |")
    branch_rows = md_table_to_rows(graph_md, "| 枝 | 宣言 | 主なフォルダ")
    folder_order_rows = md_table_to_rows(graph_md, "| フォルダ | 宣言 | 高さの中央値 |")
    lib_exit_rows = md_table_to_rows(graph_md, "| Lib のフォルダ | 出口の宣言 |")
    folder_summary_rows = md_table_to_rows(summary_md, "| フォルダ | モジュール | 宣言 |")

    # 概念（AI の結果と機械の割り当て）
    concept_md = ""
    for f in sorted(os.listdir(os.path.join(concept_dir, "agent"))) if os.path.isdir(os.path.join(concept_dir, "agent")) else []:
        if f.startswith("concepts-") and f.endswith(".md"):
            concept_md += f"\n\n# エージェントの一覧：{f}\n\n" + open(os.path.join(concept_dir, "agent", f), encoding="utf-8").read()
    merge_rows = []
    mp = os.path.join(concept_dir, "merge-map.csv")
    if os.path.exists(mp):
        merge_rows = [[r["source"], r["old_concept"], r["new_concept"], r["reason"]] for r in csv.DictReader(open(mp, encoding="utf-8"))]
    tree_md = open(os.path.join(concept_dir, "tree.md"), encoding="utf-8").read() if os.path.exists(os.path.join(concept_dir, "tree.md")) else ""
    concept_level_rows = md_table_to_rows(tree_md, "| 段 | 概念 | 定義 |")
    concept_branch_rows = md_table_to_rows(tree_md, "| 概念 | ")

    cites_md = open(os.path.join(datadir, "cites.md"), encoding="utf-8").read() if os.path.exists(os.path.join(datadir, "cites.md")) else ""
    fo_path = os.path.join(datadir, "folder-order.md")
    folder_order_md = open(fo_path, encoding="utf-8").read() if os.path.exists(fo_path) else ""
    notes_path = os.path.join(os.path.dirname(os.path.dirname(datadir)), "notes", "findings-" + os.path.basename(datadir) + ".md")
    findings_md = open(notes_path, encoding="utf-8").read() if os.path.exists(notes_path) else ""
    ss_md = open(os.path.join(datadir, "star-structure.md"), encoding="utf-8").read() if os.path.exists(os.path.join(datadir, "star-structure.md")) else ""
    ss = json.load(open(os.path.join(datadir, "star-structure.json"), encoding="utf-8")) if os.path.exists(os.path.join(datadir, "star-structure.json")) else None
    mer = ""
    if ss:
        lines = ["flowchart TB", f'  R["{ss["root"]}<br/>New の宣言 {ss["size"]}"]']
        bid = {}
        for i, b in enumerate(ss["branches"]):
            bid[b["head"]] = f"B{i}"
            libs = "、".join(f"{k.split('.')[1]}" for k in list(b["lib"])[:3])
            lines.append(f'  B{i}["{b["label"] or b["head"]}<br/><small>{b["head"]}</small><br/>{b["size"]} 宣言・深さ {b["depth"]}<br/><small>Lib：{libs}</small>"]')

        for h in ss.get("root_uses", []):
            lines.append(f"  R ==> {bid[h]}")
        for a, b in ss.get("head_edges", []):
            lines.append(f"  {bid[a]} --> {bid[b]}")
        for j, g in enumerate([g for g in ss["shared"] if g["size"] >= 20]):
            top = "、".join(list(g["concepts"])[:2])
            lines.append(f'  S{j}[("共有 {g["size"]}<br/><small>{top}</small>")]')
            for h in g["branches"]:
                if h in bid:
                    lines.append(f"  {bid[h]} -.-> S{j}")
        mer = "\n".join(lines)
    branch_graphs = []
    if ss and ss.get("graphs"):
        palette = ["#2f6b55", "#5b5fa8", "#b0571f", "#8a6d1d", "#2b7a8c", "#9a3d6b", "#55753a", "#7a5230", "#4a5d9b", "#a14646"]
        for b in ss["branches"]:
            g = ss["graphs"][b["head"]]
            fols = sorted({".".join(m.split(".")[:2]) for m in g["modules"].values()})
            color = {f: palette[i % len(palette)] for i, f in enumerate(fols)}
            ids = {n: f"n{i}" for i, n in enumerate(g["nodes"])}
            lines = ["flowchart TB"]
            for n in g["nodes"]:
                lab = n.rsplit(".", 1)[-1] if n.count(".") else n
                if len(lab) > 34:
                    lab = lab[:32] + "…"
                extra = f"<br/><small>{g['sizes'][n]}</small>" if g["kind"] == "domtree" else ""
                shape = ("[", "]") if g["kinds"][n] == "thm" else ("([", "])")
                lines.append(f'  {ids[n]}{shape[0]}"{lab}{extra}"{shape[1]}')
            for u, v in g["edges"]:
                lines.append(f"  {ids[u]} --> {ids[v]}")
            for f in fols:
                cls = "c" + str(fols.index(f))
                lines.append(f"  classDef {cls} fill:{color[f]}22,stroke:{color[f]},color:inherit")
                members_f = [ids[n] for n in g["nodes"] if ".".join(g["modules"][n].split(".")[:2]) == f]
                if members_f:
                    lines.append(f"  class {','.join(members_f)} {cls}")
            lines.append(f"  style {ids[b['head']]} stroke-width:3px")
            legend = "、".join(f'<span style="color:{color[f]}">■</span> {f}' for f in fols)
            note = (f"枝の中の宣言 {len(g['nodes'])} と、枝の中の辺（推移的に冗長な辺を除いた {len(g['edges'])} 本）。矢印は「使う」。"
                    if g["kind"] == "full" else
                    f"枝の中の支配木の骨組み：支配する宣言が {g['threshold']} 以上のもの {len(g['nodes'])} 個（数はそれぞれが支配する宣言の数）。矢印は「親が子を使い、子は親のためだけにある」。")
            branch_graphs.append((b, "\n".join(lines), note + " 四角は定理、丸は定義。色はフォルダ：" + legend))
    bl_path = os.path.join(datadir, "branch-layout.md")
    bl_md = open(bl_path, encoding="utf-8").read() if os.path.exists(bl_path) else ""
    ek_path = os.path.join(datadir, "edge-kinds.md")
    ek_md = open(ek_path, encoding="utf-8").read() if os.path.exists(ek_path) else ""
    # 2026-11-28 に加えた調査（部とステップ、主項の出どころ、上界と下界、数論幾何への到達、choose、二つの版）
    sd = os.path.dirname(os.path.dirname(datadir))  # study/
    ed = os.path.basename(datadir.rstrip("/"))

    def rd(*parts):
        q = os.path.join(sd, *parts)
        return open(q, encoding="utf-8").read() if os.path.exists(q) else ""
    extra = dict(
        parts_md=rd("data", "parts", f"parts-{ed}.md"),
        steps_md=rd("data", "parts", f"steps-{ed}-def.md"),
        frontier_md=rd("data", ed, "main-term-frontier.md"),
        bounds_md=rd("data", ed, "bound-composition.md"),
        bounds2_md=rd("data", ed, "bound-composition-def.md" if not ed.startswith("grh-compact") else "bound-composition-hyp.md"),
        fp_md=rd("data", "editions", "fingerprints-compare.md"),
        jetshape_md=rd("data", f"jet-estimates-shape-{ed}.md"),
        moved_md=rd("notes", "code-analysis.md"),
        deduction_md=rd("data", ed, "deduction-layer.md"),
        jet2bounds_md=rd("data", ed, "jet-to-bounds.md"),
        jetgraph_md=rd("data", ed, "jet-estimates-graph.md"),
        nfusers_md=rd("data", ed, "normal-form-users.md"),
        nfproof_md=rd("data", ed, "normal-form-proof.md"),
        nfmulti_md=rd("data", ed, "nf-multi.md"),
        nfmultiin_md=rd("data", ed, "nf-multi-inputs.md"),
        nfhyp_md=rd("data", ed, "nf-hypotheses.md"),
        nfto3_md=rd("data", ed, "nf-to-3.md"),
        nfto4_md=rd("data", ed, "nf-to-4.md"),
        e3parts_md=rd("data", ed, "e3-parts.md"),
        e3count_md=rd("data", ed, "count-proof.md"),
        e3jsnf_md=rd("data", ed, "jetseries-nf.md"),
        e3lib_md=rd("data", ed, "e3-lib-inputs.md"),
        dicstruct_md=rd("data", ed, "dictionary-structure.md"),
        dicproof_md=rd("data", ed, "dictionary-proof.md"),
        upper2e3_md=rd("data", ed, "upper-to-e3.md"),
        contract_md=rd("data", ed, "contract-upper.md"),
        young_md=rd("data", ed, "young-diagram.md"),
        twist_md=rd("data", ed, "twist-position.md"),
        thetalift_md=rd("data", ed, "theta-lift.md"),
        e1parts_md=rd("data", ed, "e1-parts.md"),
        e1proof_md=rd("data", ed, "e1-proof.md"),
        e1layers_md=rd("data", ed, "e1-layers.md"),
        thetalinks_md=rd("data", ed, "theta-links.md"),
        sizediv_md=rd("data", ed, "size-vs-div.md"),
        upper2e1_md=rd("data", ed, "upper-to-e1.md"),
        e2parts_md=rd("data", ed, "e2-parts.md"),
        e2proof_md=rd("data", ed, "e2-proof.md"),
        e2lib_md=rd("data", ed, "e2-lib-inputs.md"),
        galois_md=rd("data", ed, "galois-entry.md"),
        e4parts_md=rd("data", ed, "e4-parts.md"),
        e4proof_md=rd("data", ed, "e4-proof.md"),
        lower2e2_md=rd("data", ed, "lower-to-e2.md"),
        lower2e4_md=rd("data", ed, "lower-to-e4.md"),
        lower2e1_md=rd("data", ed, "lower-to-e1.md"),
        quantities_md=rd("data", ed, "quantities.md"),
        dataroles_md=rd("data", ed, "data-roles.md"),
        cinputs_md=rd("data", ed, "c-inputs.md"),
        singleinputs_md=rd("data", ed, "single-inputs.md"),
        costinputs_md=rd("data", ed, "cost-inputs.md"),
        volratioinputs_md=rd("data", ed, "volratio-inputs.md"),
        auxinputs_md=rd("data", ed, "aux-inputs.md"),
    )
    reach = rd("data", "lib-arith-reach.txt")
    extra["reach_md"] = ""
    for blk in reach.split("## ")[1:]:
        if blk.startswith(ed + " ") or blk.startswith(ed + "\u3000") or blk.split()[0] == ed:
            extra["reach_md"] = "## " + blk
    wsum = rd("data", "choose", "witness-summary.md")
    extra["choose_md"] = ""
    if wsum:
        head_, *secs = wsum.split("\n## ")
        for sec in secs:
            if sec.startswith(ed + "（"):
                extra["choose_md"] = "\n".join(head_.split("\n")[2:]) + "\n## " + sec
    sj = os.path.join(sd, "data", "parts", f"steps-{ed}-def.json")
    if os.path.exists(sj):
        st_ = json.load(open(sj, encoding="utf-8"))
        json.dump([[r["name"], r["module"], r["kind"], r["owner"], r["heads"], r["foundation"]] for r in st_["rows"]],
                  open(os.path.join(outdir, "data", "steps.json"), "w", encoding="utf-8"), ensure_ascii=False)
        extra["step_labels"] = st_["labels"]
    else:
        extra["step_labels"] = []
    cj = os.path.join(sd, "data", "choose", "witness-summary.json")
    if os.path.exists(cj):
        cw = json.load(open(cj, encoding="utf-8")).get(ed, [])
        json.dump([[r["definition"], r["theorem"], r["closure"], r["short"], r["category"], r["path"], r["function"]] for r in cw],
                  open(os.path.join(outdir, "data", "choose.json"), "w", encoding="utf-8"), ensure_ascii=False)
    S = lv["summary"]
    ctx = dict(cites_md=cites_md, ss_md=ss_md, mer=mer, ek_md=ek_md, bgraphs=branch_graphs, bl_md=bl_md, folder_order_md=folder_order_md, findings_md=findings_md,
        S=S, build_info=build_info, axioms=axioms_txt, folders=folders, fe=fe, fsize=fsize,
        dtree=dtree_lines, hubs=hub_rows, branches=branch_rows, forder=folder_order_rows, libexit=lib_exit_rows,
        fsum=folder_summary_rows, concept_md=concept_md, clevel=concept_level_rows, cbranch=concept_branch_rows,
        n_decls=len(closure), n_in=sum(1 for c in closure.values() if c["distance"] != ""), n_defs=len(defs),
        n_agent=len(agent_assign), n_modules=len(mod_rows), merge=merge_rows, edition=edition, **extra,
    )
    page = render(ctx)
    # ローカルで開けるように、データをページに埋め込む（file:// からは fetch できないため）
    blobs = []
    td = os.path.join(datadir, "topdown.json")
    if os.path.exists(td):
        open(os.path.join(outdir, "data", "topdown.json"), "w", encoding="utf-8").write(open(td, encoding="utf-8").read())
    for name in ("decls", "defs", "modules", "imports", "topdown", "steps", "choose"):
        if not os.path.exists(os.path.join(outdir, "data", name + ".json")):
            continue
        txt = open(os.path.join(outdir, "data", name + ".json"), encoding="utf-8").read().replace("</", "<\\/")
        blobs.append(f'<script type="application/json" id="d-{name}">{txt}</script>')
    head = ('<!doctype html>\n<html lang="ja"><head><meta charset="utf-8">'
            '<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">')
    page = page.replace("<style>", "<style>\n:root { padding-top: env(safe-area-inset-top, 0px); padding-bottom: env(safe-area-inset-bottom, 0px); }\nbody { margin: 0; }", 1)
    page = head + page.replace("<div class=\"wrap\">", "</head><body>" + "".join(blobs) + "<div class=\"wrap\">", 1) + "</body></html>\n"
    other = "grh-compact" if edition == "grh" else "grh"
    page = re.sub(r'(<section id="([\w-]+)"[^>]*><h2>)(.*?)(</h2>)',
                  lambda m: f'{m.group(1)}{m.group(3)} <a class="other" href="../{other}/index.html#{m.group(2)}">{other} の同じ節 →</a>{m.group(4)}',
                  page)
    page = page.replace("</style>", "h2 a.other { font-size: .62em; font-weight: normal; margin-left: .6em; white-space: nowrap; }\n</style>", 1)
    open(os.path.join(outdir, "index.html"), "w", encoding="utf-8").write(page)
    print("wrote", os.path.join(outdir, "index.html"))


TAG = {"raw": '<span class="tag raw" title="Lean から機械で取った値">生</span>',
       "der": '<span class="tag der" title="生データから機械で計算した値">集計</span>',
       "ai": '<span class="tag ai" title="エージェントが読んで判断したもの">AI</span>'}


def table(head, rows, tags=None, cls=""):
    tags = tags or [""] * len(head)
    numre = re.compile(r"^[-+]?[\d,]+(\.\d+)?%?$")
    numeric = [bool(rows) and all((not r[i]) or numre.match(r[i]) for r in rows if i < len(r)) and any(i < len(r) and r[i] for r in rows)
               for i in range(len(head))]
    out = [f'<div class="tw"><table class="{cls}"><thead><tr>']
    for i, (h, t) in enumerate(zip(head, tags)):
        out.append(f'<th class="{"r" if numeric[i] else ""}">{esc(h)} {TAG.get(t, "")}</th>')
    out.append("</tr></thead><tbody>")
    for r in rows:
        r = (list(r) + [""] * len(head))[:len(head)] if len(r) != len(head) else r
        out.append("<tr>" + "".join(f'<td class="{"r" if numeric[i] else ""}">{md_inline(c)}</td>' for i, c in enumerate(r)) + "</tr>")
    out.append("</tbody></table></div>")
    return "".join(out)


def md_inline(s):
    s = esc(s)
    s = re.sub(r"`([^`]+)`", r"<code>\1</code>", s)
    s = re.sub(r"\*\*([^*]+)\*\*", r"<b>\1</b>", s)
    return s


def md_block(md):
    """簡単な Markdown → HTML（見出し・箇条・表・段落）。"""
    out, para, i = [], [], 0
    lines = md.splitlines()

    def flush():
        if para:
            out.append("<p>" + md_inline(" ".join(para)) + "</p>")
            para.clear()
    while i < len(lines):
        ln = lines[i]
        if ln.startswith("```"):
            flush()
            lang = ln[3:].strip()
            body = []
            i += 1
            while i < len(lines) and not lines[i].startswith("```"):
                body.append(lines[i])
                i += 1
            txt = html.escape("\n".join(body), quote=False)
            out.append(f'<pre class="mermaid">{txt}</pre>' if lang == "mermaid" else f"<pre>{txt}</pre>")
        elif ln.startswith(("<details", "</details")):
            flush()
            m = re.match(r"<details><summary>(.*)</summary>", ln)
            out.append(f"<details><summary>{md_inline(m.group(1))}</summary>" if m else ln)
        elif ln.startswith("#"):
            flush()
            k = len(ln) - len(ln.lstrip("#"))
            out.append(f"<h{min(k + 2, 6)}>{md_inline(ln[k:].strip())}</h{min(k + 2, 6)}>")
        elif ln.startswith("|"):
            flush()
            tbl = []
            while i < len(lines) and lines[i].startswith("|"):
                if not re.match(r"^\|[-:| ]+\|$", lines[i]):
                    tbl.append([c.strip() for c in lines[i].strip("|").split("|")])
                i += 1
            out.append(table(tbl[0], tbl[1:]))
            continue
        elif re.match(r"^\s*[-*] ", ln):
            flush()
            items = []
            while i < len(lines) and re.match(r"^\s*[-*] ", lines[i]):
                items.append("<li>" + md_inline(re.sub(r"^\s*[-*] ", "", lines[i])) + "</li>")
                i += 1
            out.append("<ul>" + "".join(items) + "</ul>")
            continue
        elif not ln.strip():
            flush()
        else:
            para.append(ln.strip())
        i += 1
    flush()
    return "\n".join(out)


def render(c):
    S = c["S"]
    kinds = S["import_kinds"]
    n_imp = S["imports"]
    # フォルダの行列
    fe = {(e["from"], e["to"]): e for e in c["fe"]}
    folders = sorted(c["folders"], key=lambda f: (not f.startswith("New"), f))
    short = {f: f.replace("Lib.", "L.").replace("New.", "N.") for f in folders}
    mat = ['<div class="tw"><table class="matrix"><thead><tr><th>使う側 ＼ 使われる側</th>']
    mat += [f'<th class="v"><span>{esc(short[f])}</span></th>' for f in folders]
    mat.append("</tr></thead><tbody>")
    for a in folders:
        mat.append(f"<tr><th>{esc(short[a])}</th>")
        for b in folders:
            e = fe.get((a, b))
            if a == b:
                mat.append('<td class="diag"></td>')
            elif not e:
                mat.append("<td></td>")
            else:
                imp, dec = e["imports"], e["decl_edges"]
                cls = "both" if imp and dec else ("imp" if imp else "dec")
                tip = f"{a} → {b}：直接の import {imp} 本、宣言の辺 {dec} 本"
                mat.append(f'<td class="{cls}" title="{esc(tip)}">{imp or ""}<small>{dec if dec else ""}</small></td>')
        mat.append("</tr>")
    mat.append("</tbody></table></div>")

    dtree_html = []
    for ln in c["dtree"]:
        depth = (len(ln) - len(ln.lstrip(" "))) // 2
        m = re.match(r"\s*(\S+)\s+\[(\d+)\]\s+\((.*)\)", ln)
        if m:
            name, size, mod = m.groups()
            dtree_html.append(f'<div class="dn" style="--d:{depth}"><span class="bar" style="--w:{min(100, int(size) / 30)}"></span>'
                              f'<code>{esc(name)}</code> <b>{size}</b> <span class="mod">{esc(mod)}</span></div>')

    concept_section = ""
    if c["concept_md"] or c["clevel"]:
        concept_section = f"""
<section id="concept"><h2>概念の木（New）</h2>
<p class="lead">New の定義 {c['n_agent']} 個を、エージェントが主張（型と docstring）を読んで概念に分けた {TAG['ai']}。
定義でない宣言（定理など）は、主張に現れる定義の概念から機械で割り当てた {TAG['der']}。Lib の定義はまだ読んでいないので、仮に Lib のフォルダを概念にしている。</p>
<ol class="how">
<li><b>定義の分類</b> {TAG['ai']}：New の定義 1,044 個を、エージェント二人が主張（型と docstring）を読んで、概念と小概念に分けた。ファイル・名前では分けない。</li>
<li><b>土台</b> {TAG['der']}：概念 A の定義のうち、概念 B の定義を（型か中身で）使うものが 5% 以上あり、その割合が逆向きの割合の 2 倍を超えるとき、B を A の土台とする。推移的に閉じる。</li>
<li><b>段</b> {TAG['der']}：土台をたどって一番下（段 0）まで下る最長の段数。Lib の仮の概念も土台に数える。</li>
<li><b>定理などの割り当て</b> {TAG['der']}：主張に現れる定義の概念を集め、他の概念の土台になっているものを除く。一つ残ればその概念（小概念は、主張に現れる定義のうち一番高いものの小概念）。二つ以上残れば、段の一番高い概念に入れ、小概念を「〈残りの概念〉との関係」とする。主張に本体の定義が無ければ証明の中身で同じことをし、それも無ければ「Mathlib の概念だけ」。</li>
</ol>
<h3>概念の段と土台 {TAG['der']}（概念名は {TAG['ai']}）</h3>
{table(c['clevel'][0], c['clevel'][1:]) if c['clevel'] else ''}
<h3>概念と議論の枝 {TAG['der']}</h3>
{table(c['cbranch'][0], c['cbranch'][1:], cls='num') if c['cbranch'] else ''}
<h3>二人のエージェントの語彙の統合 {TAG['ai']}</h3>
<p>エージェント 1 は数論側（Data・Seesaw・Columns・TwistedHecke・Curve・Trace・Selmer・Lift など 510 定義、31 概念）、エージェント 2 は解析側（Filling・RealPlace・DiscreteSeries・Exchange・Rows の 534 定義、30 概念）を、互いに見ずに分類した。同じ対象を別に立てたものだけを、Claude がまとめた（55 概念）。エージェントの生の分類は「定義の読み札」の表にそのまま出している。</p>
{table(["担当", "エージェントの概念", "統合後の概念", "理由"], c['merge']) if c['merge'] else ''}
<details><summary>エージェントの概念の一覧（生のまま） {TAG['ai']}</summary><div class="md">{md_block(c['concept_md'])}</div></details>
</section>"""

    return f"""<title>{c['edition']} 依存地図</title>
<meta name="claude:viewport-fit-sides" content="cover">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=IBM+Plex+Sans+JP:wght@400;500;700&family=IBM+Plex+Mono:wght@400;500&display=swap">
<style>
/* 調査ノートの道具：左に目次、右に節。表は横スクロールの箱に。出どころは色の印で */
:root {{
  --bg: #f6f7f5; --panel: #ffffff; --fg: #1d2420; --muted: #5d6a63; --line: #d9dfdb;
  --accent: #2f6b55; --raw: #2f6b55; --der: #5b5fa8; --ai: #b0571f;
  --imp: #e6eef7; --dec: #fbeee2; --both: #e4f1ea;
  --sans: "IBM Plex Sans JP", "Hiragino Sans", "Noto Sans JP", system-ui, sans-serif;
  --mono: "IBM Plex Mono", ui-monospace, "SF Mono", Menlo, monospace;
}}
@media (prefers-color-scheme: dark) {{ :root:not([data-theme="light"]) {{
  --bg: #141917; --panel: #1b211e; --fg: #e3e9e5; --muted: #98a59e; --line: #2e3833;
  --accent: #7cc4a5; --raw: #7cc4a5; --der: #a3a6ef; --ai: #f0a26c;
  --imp: #1e2a36; --dec: #35281d; --both: #1f3329; color-scheme: dark; }} }}
:root[data-theme="dark"] {{
  --bg: #141917; --panel: #1b211e; --fg: #e3e9e5; --muted: #98a59e; --line: #2e3833;
  --accent: #7cc4a5; --raw: #7cc4a5; --der: #a3a6ef; --ai: #f0a26c;
  --imp: #1e2a36; --dec: #35281d; --both: #1f3329; color-scheme: dark; }}
body {{ background: var(--bg); color: var(--fg); font-family: var(--sans); font-size: 14px; line-height: 1.6; }}
.wrap {{ display: grid; grid-template-columns: 200px minmax(0, 1fr); gap: 32px; max-width: 1400px; margin: 0 auto;
  padding-left: max(16px, env(safe-area-inset-left, 0px)); padding-right: max(16px, env(safe-area-inset-right, 0px)); padding-block: 24px; }}
nav {{ position: sticky; top: calc(env(safe-area-inset-top, 0px) + 16px); align-self: start; display: grid; gap: 4px; }}
nav a {{ color: var(--muted); text-decoration: none; padding: 4px 8px; border-radius: 4px; }}
nav a:hover, nav a:focus-visible {{ color: var(--fg); background: var(--panel); outline: none; }}
html, body {{ overflow-x: clip; }}
main {{ min-width: 0; display: grid; gap: 40px; overflow-wrap: anywhere; }}
main > section {{ min-width: 0; scroll-margin-top: calc(env(safe-area-inset-top, 0px) + 16px); }}
.tw, .dtree, pre {{ overflow-wrap: normal; }}
h1 {{ font-size: 24px; margin: 0; text-wrap: balance; }}
h2 {{ font-size: 19px; margin: 0 0 8px; text-wrap: balance; border-bottom: 1px solid var(--line); padding-bottom: 6px; }}
h3 {{ font-size: 15px; margin: 20px 0 8px; }}
h4, h5, h6 {{ font-size: 14px; margin: 14px 0 6px; }}
p, li {{ max-width: 72ch; }}
ol.how {{ padding-left: 1.4em; display: grid; gap: 4px; }}
.lead {{ color: var(--muted); }}
code {{ font-family: var(--mono); font-size: 12.5px; }}
.tag {{ display: inline-block; font-size: 10.5px; letter-spacing: .04em; padding: 0 5px; border-radius: 3px; border: 1px solid; vertical-align: 1px; font-weight: 500; }}
.tag.raw {{ color: var(--raw); }} .tag.der {{ color: var(--der); }} .tag.ai {{ color: var(--ai); }}
.legend {{ display: flex; flex-wrap: wrap; gap: 16px; padding: 10px 12px; background: var(--panel); border: 1px solid var(--line); border-radius: 6px; }}
.stats {{ display: grid; grid-template-columns: repeat(auto-fill, minmax(190px, 1fr)); gap: 12px; }}
.stat {{ background: var(--panel); border: 1px solid var(--line); border-radius: 6px; padding: 10px 12px; }}
.stat b {{ display: block; font-size: 20px; font-variant-numeric: tabular-nums; }}
.stat span {{ color: var(--muted); font-size: 12.5px; }}
.tw {{ overflow-x: auto; max-width: 100%; border: 1px solid var(--line); border-radius: 6px; background: var(--panel); }}
table {{ border-collapse: collapse; width: auto; font-variant-numeric: tabular-nums; }}
table.big {{ width: 100%; }}
th.r, td.r {{ text-align: right; }}
.tw {{ width: fit-content; }}
.tw:has(table.big), .tw:has(table.matrix) {{ width: auto; }}
th, td {{ text-align: left; padding: 5px 8px; border-bottom: 1px solid var(--line); vertical-align: top; }}
thead th {{ position: sticky; top: 0; background: var(--panel); font-weight: 500; white-space: nowrap; }}
table.num th, table.num td {{ text-align: right; }} table.num th:first-child, table.num td:first-child {{ text-align: left; }}
#t-mods th:nth-child(2), #t-mods td:nth-child(2) {{ text-align: left; }}
table.matrix {{ width: auto; font-size: 11.5px; }}
table.matrix td {{ text-align: center; min-width: 30px; padding: 2px 3px; line-height: 1.15; }}
table.matrix td small {{ display: block; color: var(--muted); font-size: 10px; }}
table.matrix th.v {{ height: 110px; vertical-align: bottom; padding: 2px; }}
table.matrix th.v span {{ writing-mode: vertical-rl; transform: rotate(180deg); white-space: nowrap; }}
table.matrix tbody th {{ white-space: nowrap; font-weight: 400; position: sticky; left: 0; background: var(--panel); }}
td.imp {{ background: var(--imp); }} td.dec {{ background: var(--dec); }} td.both {{ background: var(--both); }}
td.diag {{ background: var(--line); }}
.key {{ display: flex; flex-wrap: wrap; gap: 14px; font-size: 12.5px; color: var(--muted); margin: 8px 0; }}
.key i {{ display: inline-block; width: 14px; height: 14px; vertical-align: -2px; border: 1px solid var(--line); margin-right: 4px; }}
.dtree {{ background: var(--panel); border: 1px solid var(--line); border-radius: 6px; padding: 10px; overflow-x: auto; }}
.dn {{ padding-left: calc(var(--d) * 18px); white-space: nowrap; position: relative; line-height: 1.9; }}
.dn .bar {{ display: inline-block; height: 8px; width: calc(var(--w) * 1px + 2px); background: var(--accent); opacity: .55; border-radius: 2px; margin-right: 6px; }}
.dn .mod {{ color: var(--muted); font-size: 12px; }}
.tool {{ display: flex; flex-wrap: wrap; gap: 8px; align-items: center; margin: 8px 0; }}
input[type=search], select {{ font: inherit; padding: 5px 8px; border: 1px solid var(--line); border-radius: 4px; background: var(--panel); color: var(--fg); min-width: 0; }}
input[type=search] {{ flex: 1 1 260px; }}
input:focus-visible, select:focus-visible, summary:focus-visible {{ outline: 2px solid var(--accent); outline-offset: 1px; }}
.count {{ color: var(--muted); font-size: 12.5px; }}
.big td {{ font-size: 12.5px; }} .big td.t {{ font-family: var(--mono); font-size: 11.5px; max-width: 60ch; }}
.big td.d {{ max-width: 50ch; color: var(--muted); }}
details {{ background: var(--panel); border: 1px solid var(--line); border-radius: 6px; padding: 8px 12px; margin-top: 12px; }}
summary {{ cursor: pointer; font-weight: 500; }}
.gloss {{ display: grid; grid-template-columns: max-content minmax(0, 1fr); gap: 4px 16px; margin: 0; }}
.gloss dt {{ font-weight: 500; }} .gloss dd {{ margin: 0; color: var(--muted); max-width: 80ch; }}
@media (max-width: 600px) {{ .gloss {{ grid-template-columns: minmax(0, 1fr); }} .gloss dd {{ margin-bottom: 6px; }} }}
.tabs {{ display: flex; flex-wrap: wrap; gap: 6px; align-items: center; margin: 8px 0; }}
.tab {{ font: inherit; padding: 5px 12px; border: 1px solid var(--line); border-radius: 4px; background: var(--panel); color: var(--fg); cursor: pointer; }}
.tab[aria-selected="true"] {{ border-color: var(--accent); color: var(--accent); font-weight: 500; }}
.tab:focus-visible {{ outline: 2px solid var(--accent); outline-offset: 1px; }}
.chk {{ color: var(--muted); font-size: 12.5px; margin-left: 8px; }}
.tree {{ background: var(--panel); border: 1px solid var(--line); border-radius: 6px; padding: 8px 10px; overflow-x: auto; }}
.tree ul {{ list-style: none; margin: 0; padding-left: 20px; }}
.tree > ul {{ padding-left: 0; }}
.tree li {{ white-space: nowrap; line-height: 1.85; }}
.tree li p {{ display: none; }}
.tree .tg {{ font: inherit; width: 22px; border: 0; background: none; color: var(--accent); cursor: pointer; padding: 0; }}
.tree .tg:disabled {{ color: var(--line); cursor: default; }}
.tree .tg:focus-visible {{ outline: 2px solid var(--accent); }}
.tree .meta {{ color: var(--muted); font-size: 12px; margin-left: 6px; font-variant-numeric: tabular-nums; }}
.tree .k {{ display: inline-block; min-width: 3.2em; font-size: 11px; color: var(--muted); }}
.tree .seen {{ color: var(--ai); font-size: 11.5px; margin-left: 6px; }}
.findings {{ background: var(--panel); border: 1px solid var(--line); border-left: 3px solid var(--ai); border-radius: 6px; padding: 4px 16px 12px; }}
pre.mermaid-lazy {{ white-space: pre; overflow-x: auto; }}
details.bg pre {{ max-height: none; }}
pre.mermaid {{ background: var(--panel); text-align: center; font-family: var(--sans); }}
pre {{ font-family: var(--mono); font-size: 12px; background: var(--panel); border: 1px solid var(--line); border-radius: 6px; padding: 10px; overflow-x: auto; }}
@media (max-width: 760px) {{ .wrap {{ grid-template-columns: minmax(0, 1fr); }} nav {{ position: static; display: flex; flex-wrap: wrap; }} }}
@media (prefers-reduced-motion: reduce) {{ * {{ scroll-behavior: auto !important; }} }}
</style>
<div class="wrap">
<nav aria-label="目次">
  <a href="#overview">概要</a><a href="#levels">依存の三つの水準</a><a href="#new">New の構造</a>
  {'<a href="#concept">概念の木</a>' if concept_section else ''}<a href="#star">star_inequality から Lib まで</a><a href="#parts">部とステップ</a><a href="#mainsrc">主項の出どころ</a><a href="#jetshape">jet の四つの評価の形</a><a href="#bounds">上界と下界の閉包</a><a href="#deduction">主不等式を出す段</a><a href="#jetgraph">jet の評価の証明の依存</a><a href="#e1proof">① の証明の構造</a><a href="#sizediv">上界での ① と ③ の道具</a><a href="#e2proof">② の証明の構造</a><a href="#e4proof">④ の証明の構造</a><a href="#lower2e24">下界と ②・④ の間</a><a href="#lower2e1">下界と ① の間</a><a href="#galois">ガロア表現はどこから入るか</a><a href="#nfproof">正規形の証明（一変数）</a><a href="#nfhyp">一変数の正規形の仮定</a><a href="#nfmulti">一変数から多変数へ</a><a href="#nfto3">正規形から ③ へ</a><a href="#e3parts">③ の組み立て</a><a href="#dictionary">辞書の構造</a><a href="#nfto4">正規形から ④ へ</a><a href="#jet2bounds">jet から上界・下界へ</a><a href="#upper2e3">上界と ③ の間</a><a href="#upper2e1">上界と ① の間</a><a href="#young">ヤング図形の位置</a><a href="#thetalift">テータ持ち上げの位置</a><a href="#arith">数論幾何はどこから</a><a href="#choose">choose は構成的か</a><a href="#editions">二つの版の主張</a><a href="#moved">文書から移したコードの分析</a><a href="#top">主定理から下る</a><a href="#cites">引用数</a><a href="#decls">宣言の表</a><a href="#defs">定義の読み札</a><a href="#modules">モジュールと import</a><a href="#sources">材料と道具</a>
</nav>
<main>
<section id="overview">
<h1>{c['edition']} 依存地図</h1>
<p class="lead">リポジトリ grh-lean の {'compact 版' if c['edition'] == 'grh-compact' else '読みやすい版'}（コミット 72fead1）を、Lean の環境から機械で取り出した依存と、その集計、エージェントの読みで整理したもの。理解のための見取り図で、数字だけを根拠に何かを決めない。</p>
<div class="legend">{TAG['raw']} Lean から機械で取った値 {TAG['der']} 生データから機械で計算した値 {TAG['ai']} エージェントが読んで判断したもの</div>
<h3>用語</h3>
<dl class="gloss">
<dt>ファイル ＝ モジュール</dt><dd>Lean では一つの <code>.lean</code> ファイルが一つのモジュール。<code>src/Lib/Adelic/Adeles/AdeleTopology.lean</code> がモジュール <code>NumberTheory.NumberFields.Adelic.Adeles.AdeleTopology</code>。</dd>
<dt>ディレクトリ（フォルダ）</dt><dd>このページでは 2 段目まで（<code>Lib.Adelic</code>、<code>New.Filling</code> など）。</dd>
<dt>宣言</dt><dd>名前の付いた定数の全部：定理、定義、構造体・帰納型、instance。自動で作られる補助の宣言（等式補題、構造体の構成子、<code>_proof_1</code> など）は、親の宣言に寄せて一つに数える。</dd>
<dt>定義</dt><dd>宣言のうち、定理でも instance でもないもの（<code>def</code>、構造体、帰納型）。宣言の中の部分ではなく、宣言の種類の一つ。</dd>
<dt>本体／本体の外</dt><dd>本体＝このリポジトリの <code>Lib</code>・<code>New</code>・<code>Main</code>・<code>Statements</code>。本体の外＝Mathlib、Batteries、Lean の標準ライブラリ。</dd>
<dt>支配・支配木</dt><dd>根（ここでは主定理 <code>New.grh</code> か主不等式 <code>star_inequality</code>）から依存をたどるとき、宣言 w へのどの道も宣言 v を通るなら、「v が w を支配する」という。w を支配する宣言のうち w に一番近いもの（直接の支配者）を親にすると、全部の宣言が一本の木になる。これが支配木（グラフ理論とコンパイラの用語。dominator tree）。v の下の部分木は、根から見ると v を通らないと届かない宣言、つまり v の証明か中身のためだけにある宣言の集まり。</dd>
<dt>枝・枝の中と外</dt><dd>支配木で根の直下にある宣言を頂点として、その下の部分木を「枝」と呼ぶ。枝の中＝頂点に支配される宣言（頂点を含む）。枝の外＝頂点を通らずに根から届く宣言（共有の土台や、ほかの枝）。</dd>
<dt>依存（宣言の）</dt><dd>宣言 A の主張（型）か証明・中身（値）に、宣言 B が現れること。暗黙の引数やインスタンスとして入ったものも含む（カーネルが検査した項に現れるもの）。</dd>
</dl>
<h3>調査の要約 {TAG['ai']}</h3>
<p class="lead">Claudeが、下の集計とソースの主張・docstring を読んでまとめたもの。数字は集計から写した。<code>study/notes/findings-{c['edition']}.md</code>。二つの版の比較は <code>study/notes/editions-overview.md</code>。</p>
<div class="md findings">{md_block(c['findings_md'].split(chr(10), 3)[-1])}</div>
<h3>検査 {TAG['raw']}</h3>
<p>ビルド：{esc(c['build_info'])}</p>
<pre>{esc(c['axioms'])}</pre>
<h3>規模 {TAG['der']}</h3>
<div class="stats">
<div class="stat"><b>{c['n_modules']}</b><span>モジュール</span></div>
<div class="stat"><b>{c['n_decls']:,}</b><span>宣言（自動生成を親に寄せた後）</span></div>
<div class="stat"><b>{c['n_in']:,}</b><span>New.grh の閉包に入る宣言（{c['n_in'] / c['n_decls']:.1%}）</span></div>
<div class="stat"><b>{c['n_defs']:,}</b><span>定義（instance を除く）</span></div>
</div>
<h3>フォルダごと {TAG['der']}</h3>
{table(c['fsum'][0], c['fsum'][1:], cls='num') if c['fsum'] else ''}
</section>

<section id="levels"><h2>依存の三つの水準</h2>
<p class="lead">ディレクトリ（2 段目のフォルダ）、ファイル（モジュールの import）、宣言（型と値が使う宣言）の依存を突き合わせた {TAG['der']}。材料は Lean の環境 {TAG['raw']}。</p>
<ol class="how">
<li><b>宣言の依存</b>：ビルド済みの環境から、宣言ごとに型と値に現れる本体の宣言を読む。カーネルが検査した項そのものなので、取りこぼしが無い。</li>
<li><b>ファイルの依存</b>：各ファイルの <code>import</code>。宣言の依存を、宣言の属するファイルどうしの辺にまとめて比べる。Lean では、使う宣言のファイルは import を推移的にたどって必ず届く。これが成り立つかを最初に確かめる（材料の検査）。</li>
<li><b>直接の import の分類</b>：A が B を直接 import するとき、A の宣言が B の宣言を使えば「直接使う」。使わなくても、A が使う宣言のどれかが B を通らないと届かなければ「経由で要る」。どちらでもなければ「要らない候補」。</li>
<li><b>ディレクトリの依存</b>：ファイルの import と宣言の依存の両方を、フォルダどうしの辺にまとめて比べる。フォルダの間の輪も比べる。</li>
</ol>
<div class="stats">
<div class="stat"><b>{S['outside']}</b><span>宣言の依存のうち import の推移閉包の外を指す組（同名の private 定義による 1 件。下の注）</span></div>
<div class="stat"><b>{S['module_pairs_used']:,} / {S['module_pairs_closure']:,}</b><span>import の推移閉包のうち、宣言で実際に使われるモジュールの組（{S['module_pairs_used'] / S['module_pairs_closure']:.1%}）</span></div>
<div class="stat"><b>{kinds.get('直接使う', 0)} / {n_imp}</b><span>直接の import のうち、宣言を直接使うもの</span></div>
<div class="stat"><b>{kinds.get('経由で要る', 0)}</b><span>直接は使わないが、その import を通らないと届かない宣言を使うもの</span></div>
<div class="stat"><b>{kinds.get('要らない候補', 0)}</b><span>宣言の依存からは要らない import（記法・属性・simp・インスタンスのためかもしれない候補）</span></div>
<div class="stat"><b>{S['folder_edges_import']} / {S['folder_edges_decl']}</b><span>フォルダの辺：import から / 宣言から</span></div>
</div>
<h3>フォルダの間の行列 {TAG['der']}</h3>
<p>数字は上が直接の import の本数、下（小さい字）が宣言の辺の本数。宣言の辺は、直接の import が無くても、推移的に届けば現れる。</p>
<div class="key"><span><i style="background:var(--both)"></i>両方ある</span><span><i style="background:var(--imp)"></i>import だけ（その import を通って宣言を直接は使わない）</span><span><i style="background:var(--dec)"></i>宣言だけ（推移的に届いて使う）</span></div>
{''.join(mat)}
<h3>輪（強連結成分） {TAG['der']}</h3>
<ul>{''.join(f"<li>import の水準：{len(x)} フォルダ（{esc('、'.join(x))}）</li>" for x in S['scc_import'])}
{''.join(f"<li>宣言の水準：{len(x)} フォルダ（{esc('、'.join(x))}）</li>" for x in S['scc_decl'])}</ul>
<p>Lib の 16 フォルダと New の 18 フォルダが、どちらの水準でもそれぞれ一つの輪になっている。モジュール（ファイル）の水準では Lean が輪を許さないので、輪はフォルダに分けた所でだけ生じている。</p>
<h3>フォルダを一列に並べると {TAG['der']}</h3>
<p>フォルダの輪を、ファイルを動かすだけで解くとどれくらいになるかの目安。並びは近似（貪欲に並べてから隣どうしを入れ替えて改善）。Lib は New を使わないので、別々に並べる。</p>
<div class="md">{md_block(c['folder_order_md'].split(chr(10), 3)[-1])}</div>
<details><summary>注：閉包の外の 1 件と、補助の定理の扱い</summary>
<p>Lean が必要になった時に作る補助の定理（等式補題 <code>eq_1</code>、simp の補助 <code>_simp_1</code>、<code>hcongr_5</code> など）は、最初に作ったモジュールに属して表に出る。Mathlib などの外の定数のものは本体の宣言として数えず、本体の定数のものは親の宣言に寄せた。使う側は、実際に作られたモジュールで数えた。残る 1 件は、二つのモジュールが同じ名前の private な定義 <code>compUpTo</code> を持ち、後から作られた <code>compUpTo.eq_def</code> が別のファイルの補助を指すもの。</p></details>
</section>

<section id="new"><h2>New の構造</h2>
<p class="lead">ノードは自動生成を親に寄せた宣言、辺は「型か値が使う」。New.grh の閉包だけ {TAG['der']}。</p>
<ol class="how">
<li><b>閉包</b>：New.grh から依存をたどって届く宣言。届かない宣言は証明に使われていない。</li>
<li><b>支配木</b>：宣言 v が w を支配する ＝ New.grh から w への依存の道が全部 v を通る。各宣言を、一番近い支配者の子にすると一本の木になる（冒頭の用語を参照）。w は v の証明（か中身）のためだけにある。v の下にぶら下がる宣言の数は「v を読めば、その下は v の部品として後回しにできる量」。</li>
<li><b>高さ</b>：その宣言から依存を下って、本体の外（Mathlib など）だけを使う宣言に着くまでの最長の段数。補題一つ・定義一つが一段。議論の段数ではなく、定義と補題の積み重ねの深さ。</li>
<li><b>ハブ</b>：New の中で、何個の New の宣言から直接使われるか（型と値の両方。証明の中に現れるものも数える）。</li>
<li><b>出口</b>：New の宣言が直接使う Lib の宣言。</li>
</ol>
<h3>支配木（議論の関所） {TAG['der']}</h3>
<p>v が w を支配する ＝ New.grh から w への依存の道は、どれも v を通る。数は v が支配する New の宣言の数。支配される宣言は、v の証明のためだけにある。棒の長さはその数。</p>
<div class="dtree">{''.join(dtree_html)}</div>
<h3><code>star_inequality</code> の枝の中身 {TAG['der']}</h3>
{table(c['branches'][0], c['branches'][1:]) if c['branches'] else ''}
<h3>フォルダの高さ {TAG['der']}</h3>
<p>高さ＝葉（本体の外だけを使う宣言）までの最長の段数。フォルダの順は高さの中央値。</p>
{table(c['forder'][0], c['forder'][1:], cls='num') if c['forder'] else ''}
<h3>ハブ：New の中で多く使われる宣言 {TAG['der']}</h3>
{table(c['hubs'][0], c['hubs'][1:]) if c['hubs'] else ''}
<h3>New から直接使われる Lib の宣言（出口） {TAG['der']}</h3>
{table(c['libexit'][0], c['libexit'][1:], cls='num') if c['libexit'] else ''}
</section>
{concept_section}
<section id="star"><h2><code>star_inequality</code> から Lib まで</h2>
<p class="lead">主不等式 <code>star_inequality</code> から、New の宣言だけを New の辺でたどり、Lib に入った所で止める {TAG['der']}。Lib は New を使わないので、New の宣言は全部 New の道で届く。枝は支配木で <code>star_inequality</code> の直下にあるもの。太線は <code>star_inequality</code> が直接使う枝、細い実線は枝から枝へ（推移的に簡約した到達関係）、点線は枝から共有の部分へ（その共有の宣言に届く枝）。枝の役割の名前は GUIDE と <code>New/Main.lean</code> の冒頭による。</p>
<details open><summary>枝の中と外、支配木の読み方</summary>
<ol class="how">
<li><b>支配</b>：<code>star_inequality</code> から New の宣言だけをたどるとき、宣言 w へのどの道も宣言 h を通るなら、h が w を支配する。h を取り除くと、<code>star_inequality</code> から w には届かない。</li>
<li><b>支配木</b>：各宣言を、それを支配する宣言のうち一番近いもの（直接の支配者）の子にした木。依存のグラフ（輪の無い有向グラフ）から一本の木が決まる。</li>
<li><b>枝</b>：支配木で <code>star_inequality</code> の直下にある宣言 h（頂点）と、その下の部分木。<b>枝の中</b>は h の証明か中身のためだけにある宣言。<b>枝の外</b>は h を通らずに届く宣言で、ほかの枝や <code>star_inequality</code> 自身からも使われる（共有の土台など）。</li>
<li><b>このことから</b>：枝の外から枝の中へ入る辺は、頂点への辺しかない（主定理から使われる宣言の中では）。枝の中から外へは自由に出る（共有の土台や Lib を使う）。だから、枝の中を読むには、頂点の主張と、枝が使う外の宣言（共有の土台と Lib）の主張があれば足りる。外を読むには、枝の中を知らなくてよい。</li>
<li><b>例</b>：ベッセルの系の枝の 59 宣言は、どれも <code>besselSystem_spec</code> を通らないと届かない。この枝は、枝の外の New の宣言 226 個（filling やシーソーとも共有するもの）と、Lib の宣言 382 個を使う。</li>
<li><b>注意</b>：中か外かは、どの辺でたどるかで変わる。表とグラフは全部の辺の見方。下の「辺の種類で見直す」のとおり、存在定理を <code>choose</code> する辺と <code>finrank_rows_ne_zero</code> の辺を除くと、filling・シーソー・ベッセルの系は A＋B の枝の中に入る（A＋B は 256 → 1,212 宣言）。外に見える宣言の一部は、数学としての共有ではなく、この二種類の辺のために外に出ている。</li>
<li><b>支配木は依存の全部ではない</b>：支配木の親子は「子は親のためだけにある」ことを示すが、子が使う他の宣言（枝の外のもの）への辺は木には出ない。</li>
</ol>
</details>
<pre class="mermaid">{esc(c['mer'])}</pre>
<div class="md">{md_block(c['ss_md'].split(chr(10), 3)[-1])}</div>
<h3>枝ごとの宣言のグラフ {TAG['der']}</h3>
<p>開くと描く。枝の外（共有の土台）と Lib への辺は描かない。</p>
{''.join(f'<details class="bg"><summary>{esc(b["label"])}：<code>{esc(b["head"])}</code>（{b["size"]} 宣言）</summary><p class="count">{note}</p><pre class="mermaid-lazy">{esc(m)}</pre></details>' for b, m, note in c['bgraphs'])}
<h3>枝の形と、ファイル・フォルダへの配置 {TAG['der']}</h3>
<p>枝の形は、支配木の一本道を「→」で縮め、枝分かれの点で一段下げたもの。各点に、その宣言のファイルを添える。ファイルの表は、そのファイルの宣言がどの枝に属するか（純度＝一番多い枝の割合）。<code>study/tools/branch_layout.py</code>。</p>
<div class="md">{md_block(c['bl_md'].split(chr(10), 3)[-1])}</div>
<h3>辺の種類で見直す {TAG['der']}</h3>
<p>Lean の依存の辺には、数学的な依存の強さが違うものが混ざっている。定義の値の中で存在定理が <code>choose</code> で選ばれる辺は、数学的には「その命題が成り立つこと」だけを使う（証明の無関係性）が、Lean の項は定理の証明を参照するので、依存グラフでは「定義 → 証明の全体」の辺になる。選ばれている所は Lean の環境から拾った {TAG['raw']}（<code>study/tools/choose_uses.lean</code>）。「仮に整理の案 2 も」は、実際のコードではなく、整理の案（<code>study/notes/refactor-ideas.md</code>）を仮に当てた見方。</p>
<div class="md">{md_block(c['ek_md'].split(chr(10), 3)[-1])}</div>
</section>

<section id="parts"><h2>部とステップ：主不等式の宣言の振り分け</h2>
<p class="lead">古い大枠の文書（<code>study/notes/archive/outline-jet.pdf</code>：jet の評価を軸にした証明の整理。いまの文書 <code>mainproof.pdf</code> の前のもの）の部に、主不等式 <code>star_inequality</code> の閉包の New の宣言を振り分けた。振り分け表と頂点の表は {TAG['ai']}、数は {TAG['der']}。作業記録は <code>study/notes/parts-and-steps.md</code>。</p>
<details open><summary>やり方</summary>
<ol class="how">
<li><b>部への振り分け</b>（モジュール単位）：0 設定 < 0b 対象 < 1 jet の評価 < 2 橋渡し・4 誤差の制御と定理 B < 3 上界・下界の組み立て < 3主 格子と主不等式。下の部が上の部を使う辺を「逆向き」と数える（<code>study/tools/parts_assign.py</code>）。</li>
<li><b>ステップ固有と共通の土台</b>（宣言単位）：議論のステップの頂点（主張）から依存をたどり、ほかの頂点に着いたら止める。ちょうど一つの頂点から届く宣言はそのステップ固有、二つ以上から届く宣言は共通の土台。土台にはモジュールで名前を付けた {TAG['ai']}（<code>study/tools/step_owners.py</code>）。</li>
<li><b>辺の見方</b>：定義の値の中の定理への辺（choose で作る定義など）はたどらない。たどると、定義を使うだけで存在定理の証明全体が依存に入るため（下の「choose は構成的か」）。「目標の空間は 0 でない」は定理 B の機構全体で示されているので、定理 B と同じステップとして扱った。</li>
</ol></details>
<h3>部への振り分け {TAG['der']}</h3>
<div class="md">{md_block(c['parts_md'].split(chr(10), 3)[-1])}</div>
<h3>ステップ固有の宣言と共通の土台 {TAG['der']}</h3>
<div class="md">{md_block(c['steps_md'].split(chr(10), 3)[-1])}</div>
<h3>宣言ごとの振り分け {TAG['der']}</h3>
<div class="tool"><input type="search" id="q-steps" placeholder="名前・モジュール・頂点・土台で絞る（空白区切りで AND）" aria-label="振り分けを絞る">
<select id="f-steps" aria-label="範囲"><option value="">全部</option><option value="共通">共通の土台</option>{''.join(f'<option value="{esc(l)}">{esc(l)} の固有</option>' for l in c['step_labels'])}</select>
<span class="count" id="c-steps"></span></div>
<div class="tw"><table class="big" id="t-steps"><thead><tr><th>宣言</th><th>モジュール</th><th>種類</th><th>持ち主（頂点か共通）</th><th>届く頂点</th><th>土台の名前</th></tr></thead><tbody></tbody></table></div>
</section>

<section id="mainsrc"><h2>主項の出どころ：上界と下界の合流点</h2>
<p class="lead">上界で主項 main が出る補題と、下界で出る補題（主要な組の L 値の比）から依存をたどり、閉包の共通部分のうち極大なもの（二つの導出が合流する地点）を並べた {TAG['der']}（<code>study/tools/common_frontier.py</code>）。両版とも、合流点は CM テータ関数の jet の三つの部品（アルキメデス的な大きさ、標準データの持ち上げの付値、非分解素数でのテータ積の正規形）だった。上界は「大きさ ≤ s_∞、付値 ≥ s_fin」、下界は「大きさ ＝ s_∞（L 値の等式）、付値 ≤ s_fin（鋭さ）」と反対向きに使う。数学の説明は <code>study/notes/mainproof.pdf</code> の主不等式の章「なぜ main が消えて、rem が残るか」{TAG['ai']}。</p>
<div class="md">{md_block(c['frontier_md'].split(chr(10), 1)[-1])}</div>
</section>

<section id="upper2e3"><h2>上界の不等式と ③（標準データの jet の評価）の間</h2>
<p class="lead">上界の不等式（A(a) <code>span_short_integralRamified_eq_top</code>・A(b) <code>indexLe_normalizedPoincare</code>・B <code>exists_le_finrank_iSup_map_goodPoincare</code>）から、標準データの jet の評価（③ <code>norm_schurJet_jetSeries_le_of_charges</code> と目印・電荷付きの版 <code>norm_schurJet_jetSeries_le_of_charges</code>）までの道の上の宣言（橋）と、橋が使うそれ以外の入力 {TAG['der']}（<code>study/tools/upper_to_e3.py</code>）。目標は箱。</p>
<ul class="how">
<li><b>grh の橋は 30 宣言で、一点を通る</b>：三つの根から目標への道は、すべて <code>exists_err_gaugeLe_compositeLift</code>（合成持ち上げの各素数での整除性と、失う分 err_p）を通る（これを除くと目標に届かない）。根の側では、それを choose した <code>divisibilityError</code> から c_B（<code>invGainFactor</code>）と <code>normalizedPoincare</code> を作り、A(a)（大きさ、<code>log_invGainFactor_le</code>）・A(b)（整数性と指数）・B（定義の中の c_B を経由）がそれを使う。</li>
<li><b>その下で二本に分かれる</b>：普通の素数は衝突の勘定（<code>gaugeLe_restrictedChain_collisionSum</code>）から持ち上げ一本 ③′ を経て ③ へ。例外的な素数は印を付けた素点のヘッケ作用素（<code>ValuationAtNonSplitPrimes</code>）を経て、目印・電荷付きの版へ。</li>
<li><b>ほかの入力</b>（下の表。入口から届く数は重なりを含む）：B の張る理論とポアンカレ級数（<code>Spanning</code>）、A(a) のアルキメデス的な大きさ（<code>UpperBound.Size</code>、①）、鎖と重さの対象（<code>UpperBound.Objects</code>）、整除性の基盤（<code>UpperBound.Divisibility</code>：鎖の付値、指数、印の作用素、単因子）、目標の格子（<code>Reduction.IntegralTargetForms</code>、<code>Determinant.Chain</code>）、主項と誤差項（<code>Reduction.PrimeSums</code>）、データ（<code>Reduction.Data</code>）。</li>
</ul>
<div class="md">{md_block(c['upper2e3_md'].split(chr(10), 2)[-1])}</div>
<h3>縮約グラフ：① ③ と上界・下界・主不等式（辺の見方を変えて） {TAG['der']}</h3>
<p class="lead">名前を挙げた宣言だけを残し、間の宣言を飛ばした依存（<code>study/tools/contract_graph.py</code>）。辺の見方は三つ：全部／存在を除く（定義の値の中で存在定理を choose する辺を除く）／定義の中の定理を除く。、B → ③ は choose を除くと消えるが、A(a) → ③ は残る。A(a) は err_p の和の上界を、choose した値の性質（<code>choose_spec</code>）として取り出す<b>定理</b> <code>sum_divisibilityError_mul_log_le</code> を通るので、辺の見方では切れない。err_p は実際には明示的な定義 <code>allowedLoss</code> なので、書き換えれば外せるはず（未検証。<code>study/notes/refactor-ideas.md</code> の案 1 への追記 4）。</p>
<div class="md">{md_block(c['contract_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="e1proof"><h2>① の証明の構造：アルキメデス的な jet の大きさ</h2>
<p class="lead">jet の四つの評価のうち ①（jet の大きさ ≤ s_∞）の頂点の宣言の証明を、部品に分けて測った {TAG['der']}（<code>study/tools/decl_parts.py</code> と <code>study/tools/decl_graph.py</code>）。頂点は <code>Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination</code>（<code>UpperBound/Kernels/JetConjugatesAndBounds.lean:876</code>）。辺は共有の補助の証明 <code>_proof_N</code> だけを通る辺を除いた見方。</p>
<details open><summary>主張と、証明の四つの層</summary>
<ol class="how">
<li><b>主張</b>（grh）：f は整な真空の平行移動の有限和 f = Σ r_x ϱ(x) θ° で、すべての σ ∈ Aut ℂ について Σ ‖σ(r_x)‖ ≤ B（<code>IsVacuumCombination</code>）。これを有限アデールの点 g, h でヴェイユ表現 <code>pairWeil</code> で動かし、テータ関数のテイラー級数 F（尺度 c · <code>jetScale</code>）をとる。重さ κ のシューア行列の成分 Q で Q(∂)F(0) を並べた <code>schurJet κ F</code> は、どの共役 σ についても、ベクトルのグラムのノルムを高々 <code>jetSizeBound</code>(B, L, w) 倍にする。w = <code>schurGrowthExponent</code> は、図形の行の長さ l についての (l/L + log l! + l log t) の和の半分で、t = ‖σc‖²/Ω。<b>すべての共役 σ</b> について言うので、代数的な数の、すべての無限素点での大きさの評価になっている。</li>
<li><b>一段目（根）</b>：双対性（Lib <code>sqrt_weylNormSq_le_of_dual</code>）で、行列の評価を、多項式 Q = <code>schurCoeffPoly y ξ</code> の jet のスカラーの評価に直す。二つの部品を合わせるだけで、39 行。</li>
<li><b>二段目、部品 (a)：シューア行列の係数の増え方</b> <code>hasConjugateGrowth_schurCoeffPoly</code>。閉包は New 27・Lib 218 と小さく、Lib はほぼ <code>AutomorphicTheory.AutomorphicForm.GLn.SchurModule</code>（シューア行列のノルム <code>weylNormSq_schur_le</code>：ノルムの二乗 ≤ ∏ ρ<sup>l</sup>、l は行の長さ）。あとは初等的な不等式 <code>sqrt_prod_pow_le_exp</code>（ρ<sup>l</sup> ≤ l! e<sup>…</sup>）。<b>ヤング図形が入るのはここ</b>（行の長さ <code>diagramWeight</code>）。図形は一般の κ（節「ヤング図形の位置」）。</li>
<li><b>二段目、部品 (b)：一般の多項式の jet の評価</b> <code>norm_jet_le_of_isVacuumCombination</code>。Q の共役が指数的にしか増えない（<code>HasConjugateGrowth</code>）なら jet は小さい。f を平行移動の和に展開し、有限の点でのヴェイユ作用は「1 のべき根倍 × 平行移動」（Lib <code>pairWeil_apply</code> など）なので、平行移動一つの評価に帰着する。閉包の大部分（New 221・Lib 2805）はこちら。</li>
<li><b>三段目：コーシーの評価</b> <code>norm_jet_translate_le</code>。共役した jet をガウス積分で書き（<code>map_jet_eq_integral</code>、Lib のフォック模型 <code>jet_jetSeries_eq_theta</code>・<code>theta_integrated</code>）、多項式の増え方 e<sup>LR</sup> と真空の e<sup>−|y|²/2</sup> を掛けて e<sup>−R</sup> にして積分する。解析の部分そのものは小さい（この部品だけの New は数個）。</li>
<li><b>四段目：jet のガロア共役と真空の大きさ</b>（閉包の大部分はここ）。<code>exists_isJetConjugation</code>：σ について σ 半線形な写像 Λ があって、σ(F の jet) = (ΛF の jet)（素点の名前を付け替え、尺度を t に）。CM 理論（Lib <code>Shimura.Uniformisation</code>、<code>CM.ConjugateCurve</code>、<code>Weil.DualPair.GaloisLaw</code>）から、<code>exists_isJetConjugate_translates</code>（<code>Derivatives/Vacuum/IntegralVacuum</code>）を通して来る。<code>IsJetConjugation.norm_map_intVacuum_le</code>：整な真空の平行移動の Λ による像は e<sup>M</sup> 以下（M = <code>constantBound</code> · (q₁ · 階数 + 1)²）。整な真空の共役の大きさ <code>norm_gal_intVacuum_le</code> と、定符号の空間での真空の評価 <code>norm_omega_vac_le</code> から。</li>
<li><b>まとめ</b>：① は「代数の部分（jet のガロア共役が CM 理論で再び CM テータ関数の jet になる、真空の共役の大きさ）」の上に「解析の部分（ガウス積分によるコーシーの評価）」と「組合せの部分（シューア行列の係数の増え方、行の長さ）」を乗せた形。重いのは代数の部分で、解析と組合せは薄い。これが正しい読みかどうかは、数学の文書でまだ確かめていない {TAG['ai']}。</li>
</ol>
</details>
<h3>層ごとの主な宣言と、その間の依存（縮約グラフ）</h3>
<p class="lead">上の四つの層から主な宣言を選び、間の宣言を飛ばした依存 {TAG['der']}（<code>study/tools/e1_layers.py</code>）。X → Y は、X からほかの選んだ宣言を通らずに Y に届くこと。色は Claude が付けた種類（代数・解析・組合せ）。表には機械の判定として、閉包に入る Lib の宣言の数を出した。代数は <code>Lib.Shimura</code>（CM の一意化と複素テータ）で数える。データの土台（<code>Lib.ClassField</code>・<code>AutomorphicTheory.ThetaFunction.CM</code>）はどの宣言にも入るので、代数の目印にはならない。</p>
<ul class="how">
<li><b>組合せは、根で合流するだけの別の枝</b>：(a) の枝（<code>hasConjugateGrowth_schurCoeffPoly</code> → <code>weylNormSq_schur_le</code>）は、シューア加群の宣言（grh 151）だけを使う。CM 理論（Shimura 0）も、jet の積分表示も使わない。(b) の枝がシューア加群に届くのは、データの土台の数個（6〜7）だけ。二つの枝は一段目の根でだけ出会う。</li>
<li><b>解析は代数の上に立つ</b>：三段目のコーシーの評価 <code>norm_jet_translate_le</code> は、四段目の二つを入力に使う。一つは jet のガロア共役が存在すること（<code>exists_isJetConjugation</code>）、もう一つは共役した真空の大きさ（<code>norm_map_intVacuum_le</code>）。順番は「代数（σ(jet) を Λ F の jet に置き換える）→ 解析（それをガウス積分で抑える）→ 組み立て（平行移動の和、(b)）」。だから四段目は三段目より「下」（先に要る土台）にある。</li>
<li><b>CM 理論の本体は四段目からだけ入る</b>：<code>Lib.Shimura</code> の宣言 123 個は、すべて <code>exists_isJetConjugate_translates</code>（四段目、共役の存在）を通って入る。三段目の <code>map_jet_eq_integral</code> も 90 個に届くが、これは主張に出てくる尺度 <code>jetScale</code> の定義（CM 周期 <code>cmPeriod</code>、Chowla–Selberg の <code>periodFactor</code>）を通る道で、証明で CM 理論を使うのではない。</li>
<li><b>四段目の中は、代数と解析が混ざる</b>：真空の大きさ <code>norm_map_intVacuum_le</code> は、ガロア則（<code>ScalesTranslations.map_omega</code>）、整な真空の共役（<code>norm_gal_intVacuum_le</code>）、定符号の空間での真空のガウス型の評価（<code>norm_omega_vac_le</code>、解析）を合わせる。</li>
<li><b>jet を積分で書く基本の式</b>（<code>jet_jetSeries_eq_theta</code>・<code>theta_integrated</code>、Lib）には、ほぼすべての節点が届く。jet とテータ関数の定義の土台だからで、図では三段目からの辺だけを描いた。</li>
</ul>
<div class="md">{md_block(c['e1layers_md'].split(chr(10), 2)[-1])}</div>
<h3>① と ③ の、二種類のテータ関数のつなぎ方 {TAG['der']}</h3>
<p class="lead">(A) ヴェイユ表現の側のテータ関数（<code>Sch(V)</code> のベクトル、真空の平行移動の組み合わせ）と、(B) CM 楕円曲線のテータ関数の積。① も ③ も評価の対象は (A) で、同じ持ち上げの核を ① は無限素点で、③ は p で測る。(B) とのつなぎ方が違う（<code>study/tools/theta_links.py</code>、grh）。</p>
<ul class="how">
<li><b>③ は辞書を使う</b>：任意の標準データの (A) を、ℂ_p で (B)^N × 整な級数 と書き（<code>exists_jetSeries_map_eq_thetaProd_pow_mul</code>）、(B) に正規形を当てる。辞書・真空の展開・正規形は ① の閉包に入らない。</li>
<li><b>① は辞書を使わない</b>：テータ関数がちょうど (B) になる一つのベクトル（<code>exists_isThetaProduct</code>）を使い、CM の主定理で共役を計算する（第 4 段）。評価そのもの（第 3 段）は (A) のままガウス積分で行う。</li>
<li><b>共通の土台</b>：タイトなフレームから積の分解（<code>exists_isResolutionProduct_of_isTightFrame</code>）と「テータ関数が積なら jet の級数も積」（<code>jetSeries_eq_prod_of_entireTheta_smul</code>）。③ の閉包にある <code>exists_isThetaProduct</code> と CM の主定理は、整な真空の尺度の choose（θ° の定義）を通る道だけ。</li>
</ul>
<div class="md">{md_block(c['thetalinks_md'].split(chr(10), 2)[-1]) if c['thetalinks_md'] else '<p>（grh だけ）</p>'}</div>
<h3>部品ごとの大きさ</h3>
<p class="lead">「この部品だけ」は、同じ段のほかの部品の閉包に入らない宣言。</p>
<div class="md">{md_block(c['e1parts_md'].split(chr(10), 2)[-1])}</div>
<h3>New の部分の依存の図</h3>
<div class="md">{md_block(c['e1proof_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="sizediv"><h2>上界での大きさの側（①）と整除性の側（③）：共有する道具と合流点</h2>
<p class="lead">① と ③ は、同じ合成持ち上げの、すべての無限素点での大きさと、各素数での整除性に使われる。上界の不等式に至るまでに、二つの側が同じ道具を使うのか、違う道具を使うのかを比べた {TAG['der']}（<code>study/tools/size_vs_div.py</code>）。大きさの側は <code>weylNormSq_compositeLift_le</code>、整除性の側は <code>exists_err_gaugeLe_compositeLift</code>。それぞれの閉包の New の宣言から、jet の評価の閉包とデータの設定を除いて比べた。</p>
<ul class="how">
<li><b>対象は同じ</b>：シーソー恒等式（<code>exists_lowerChain_poincare_eq</code>）で、下の鎖の持ち上げ（ポアンカレ級数を通したもの）が合成持ち上げ <code>compositeLift ϑ Ψ φ</code> に等しくなる。大きさも整除性も、この合成持ち上げについて述べる。</li>
<li><b>枠組みの道具は共有</b>（grh：大きさの側 233 宣言のうち 182）：合成持ち上げの対象（鎖 <code>chain</code>、貼り合わせ、Y への制限、分岐）、鎖のデータを真空の平行移動の和に展開する部分（<code>ChainDatumExpansion</code>）、鎖を持ち上げの核の積の和に書く <code>sum_chain_eq_sum_kernelProduct</code>、ヤング図形 <code>columnCount</code> と重さ。どちらも「合成持ち上げを一本ずつの核の積の和に展開し、各核に一本の評価（① か ③′）を当てる」形。</li>
<li><b>仕上げの道具は違う</b>：大きさの側だけのもの（約 50）は数の帳簿付け（核の評価を掛け合わせる、類数、Stirling で行の大きさを整理）。整除性の側だけのもの（約 900）は、単因子の理論（<code>ElementaryDivisors</code>）、印を付けた素数でのヘッケ作用素、持ち上げの法則の mod N 版、衝突の勘定で、例外的な素数と衝突を扱うために大きい。</li>
<li><b>合流点は A(a)</b>（<code>span_short_integralRamified_eq_top</code>）：両方の側に依存する極小の宣言。写像 𝔭 = <code>normalizedPoincare</code> は正規化の因子 c_B = <code>invGainFactor</code>（対数はおおよそ −Σ (gain_l − err_l) log l）を掛けたもの。A(b) は c_B を掛けても整であること（整除性の側）、A(a) は c_B を掛けるとすべての σ で小さいこと（大きさの側。大きさの評価の +2 Σ gain_l log l が log c_B と打ち消し合う、証明のコメント "the gains cancel"）。grh の B は整除性の側だけを使う（c_B の定義を通る。節「上界と ③ の間」の縮約グラフ）。</li>
<li>{TAG['ai']} 同じ因子 c_B で、有限素点では「整」、無限素点では「小さい」を両立させる、積公式の形。</li>
</ul>
<div class="md">{md_block(c['sizediv_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="e2proof"><h2>② の証明の構造：大きさ ＝ L 値</h2>
<p class="lead">jet の四つの評価のうち ②（大きさ ＝ s_∞、L 値の等式）の頂点の証明を部品に分けて測った {TAG['der']}（<code>study/tools/decl_parts.py</code>、<code>study/tools/decl_graph.py</code>）。頂点は <code>CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize</code>（<code>OneLift/HeckeValues/AlgebraicPartSize.lean:330</code>）。</p>
<ul class="how">
<li><b>主張</b>（grh）：σ ∈ Aut(ℂ/K) ごとに定数 c があって、組 p = (ν, z)（|n| = 2z ≥ 4、ν の重さ −negWeight）の、ひねりなしの正規化した持ち上げ φ について log |σ‖φ‖²| = c + r + Σ_τ jetSize(negWeight τ − z)、−4f ≤ r（行がすべて空なら r ≤ 4f も）。jetSize j = log j! + j log(M/Ω)。</li>
<li><b>三つの部品</b>：(1) <b>正規化</b> <code>norm_trivialLift_sq_eq_mul_inner</code>：‖φ‖² = |真空の尺度|² · M<sup>J</sup> · ⟨A, A⟩（J は行の長さの和）。(2) <b>ガロア共役</b> <code>exists_norm_map_inner_trivialLift_eq_mul</code>：σ⟨A, A⟩ = Ω<sup>−J</sup> · a · ‖（共役な指標の持ち上げ）‖²。中身は <code>LValueData.map_trivialLift</code>（持ち上げの σ 共役は、共役な指標の持ち上げの定数倍）。(3) <b>L 値</b> <code>exists_log_norm_inner_trivialLift_eq</code>：ラリスの内積公式 <code>LValueData.inner_trivialLift_self_eq_L</code>（Lib の離散系列・Flensted-Jensen・ジーゲル–ヴェイユ）で ⟨φ, φ⟩ を L 値と hook 数（Π (行の長さ)!、<code>hookNumber_eq_prod_factorial</code>）で書き、k ≥ 2 でのオイラー積の評価で r を抑える。</li>
<li><b>① との関係</b>：② の閉包には ① の第 4 段の <code>exists_isJetConjugation</code>（jet のガロア共役）と CM の主定理が入る。共役を計算するのに同じ道具を使う。③ の辞書と正規形は使わない。</li>
<li><b>大きさ</b>：閉包は New 448・Lib 5108。四つの評価の中で Lib が一番多い（ラリスの内積公式の Lib）。</li>
</ul>
<h3>外部からの入力：L 値に関する Lib の定理 {TAG['der']}</h3>
<p class="lead">② の閉包の New の宣言が直接使う、L 値・ジーゲル–ヴェイユ・保型形式の Lib の定理（<code>study/tools/lib_inputs.py</code>、フォルダ <code>AutomorphicTheory.ThetaLift.SiegelWeil</code>・<code>NumberTheory.ClassField.HeckeL</code>・<code>Lib.DiscreteSeries</code>・<code>AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms</code>・<code>AutomorphicTheory.ThetaLift.Weil.CompactLift.RallisFormula</code>）。</p>
<ul class="how">
<li><b>中心はラリスの内積公式</b>（ジーゲル–ヴェイユ公式から来る、二重化の形）：<code>SiegelWeil.IsSharp.petersson_lift_eq_integral</code>（「Inner product formula」、閉包 2658、<code>AutomorphicTheory/ThetaLift/SiegelWeil/RallisInner/SharpData</code>）。持ち上げのペーターソンノルムを局所積分の積で書く。局所の積分を「鋭いデータ」（<code>IsSharp</code>）について計算する補題群も同じ所。</li>
<li><b>局所積分の和 = L 値 / オイラー積</b>：grh <code>vacuumSum_eq_L_div_eulerProd</code>（「The Euler product in rank one」）。階数 1 の場合に、真空の係数の和を L 値をオイラー積で割ったものとして書く。</li>
<li><b>オイラー積の評価</b>（<code>NumberTheory/ClassField/HeckeL/EulerProduct</code>）：|a_v| ≤ 1、s ≥ σ ≥ 2 でオイラー積は 0 でなく、|log| ≤ 2[K:ℚ]·2<sup>2−σ</sup>（<code>eulerProd_ne_zero_and_abs_log_norm_le</code>）。有限個の素点を除く補正（<code>eulerProd_erase</code>）。<b>L 値は s = k ≥ 2（絶対収束する所）でだけ使う</b>（証明のコメント「The L-value is taken at k ≥ 2, where the Euler product is bounded」）。関数等式や解析接続はここでは使わない。</li>
<li><b>ヘッケ指標</b>：U(1) の保型指標 ν から x ↦ ν(x/x̄) がタイプ 2e のヘッケ指標になる（<code>AutChar.HasWeight.isHeckeOfType</code>）、係数の大きさ（<code>norm_heckeCoeff_le</code>）。</li>
<li><b>保型形式と代数的な形式の行き来</b>（<code>AutomorphicTheory/AutomorphicForm/Adelic/AutomorphicForms</code>）：ペーターソン内積 = 類の上のグラム形式の和（<code>classSum_gramForm_eq_mul_petersson</code>）、保型形式と代数的保型形式の同型（<code>toAlgForm</code>・<code>ofAlgForm</code>）、内積のガロア共役（<code>LevelPlaces.map_inner_self_eq</code>）。</li>
<li><b>アルキメデス成分</b>（<code>Lib/DiscreteSeries</code>）：フォック模型の結合調和多項式と最低 K 型（<code>IsJointHarmonic</code>、<code>lowestKType_eq</code>）。</li>
<li><b>L 値と jet を結ぶ議論は、既知の型のもの</b>（注釈の文献の記述による。この形式化が文献の主張と正確に一致するかは確かめていない）：Lib <code>SiegelWeil/RallisInner/SharpData.lean</code> の注釈は「CM 体の臨界的なヘッケ L 値は、U(1) からのテータ持ち上げのノルムの二乗」とし、出典に Shimura 1975、方法に T. Yang 1997、Harris–Li–Skinner 2005、Finis 2006 を挙げる。二重化によるラリスの内積公式の出典は Rallis 1987、J.-S. Li 1992（<code>Doubling.lean</code>）。Lib にあるのは内積公式と、局所の和・オイラー積。ノルムの公式そのものは New の <code>LValueData.inner_trivialLift_self_eq_L</code>（<code>OneLift/HeckeValues/CharacterLiftNorm.lean:569</code>）：階数 2k（k &gt; 1）で、持ち上げのノルムの二乗 = 体積から来る定数 × 選んだ素点の因子 × <b>hook 数</b> × 次元 × L(k) × N(Q)<sup>n−1</sup>。</li>
<li><b>jet の大きさ s_∞(j) = log j! + j log(M/Ω) の出どころ</b>：log j! は hook 数（jet の方向の多項式のフォックのノルム = Π (行の長さ)!、<code>hookNumber_eq_prod_factorial</code>）から。j log(M/Ω) は正規化から：持ち上げは尺度 (π̄·jetScale)<sup>J</sup> を掛けて定義され、共役の絶対値の二乗が M、ガロア共役で Ω<sup>−J</sup> が出る（<code>norm_trivialLift_sq_eq_mul_inner</code>、<code>exists_norm_map_inner_trivialLift_eq_mul</code>）。</li>
</ul>
<div class="md">{md_block(c['e2lib_md'].split(chr(10), 2)[-1])}</div>
<h3>部品ごとの大きさ</h3>
<div class="md">{md_block(c['e2parts_md'].split(chr(10), 2)[-1])}</div>
<h3>New の部分の依存の図</h3>
<div class="md">{md_block(c['e2proof_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="e4proof"><h2>④ の証明の構造：鋭さ</h2>
<p class="lead">④（付値 ≤ s_fin、鋭さ）の頂点の証明を部品に分けて測った {TAG['der']}。頂点は <code>sharpnessVacuumScale_spec</code>（<code>Derivatives/Sharpness/BoundAttained.lean:371</code>）。</p>
<ul class="how">
<li><b>主張</b>（grh）：重さ κ ≤ l ≤ κ + x<sup>42</sup> の次数 l について、共役がすべて exp(f m b / k) 以下の 0 でない数 t があって、すべての素数 p と ι<sub>p</sub> について、指標のデータ <code>indicatorDatum</code> のテイラー級数の次数 l のある係数 × 真空の尺度<sup>12</sup> × Π l! の付値が S_p + v(t) 以下（S_p = <code>localPrimeSumTotal</code>）。③ の「付値 ≥」に対する「付値 ≤」で、ある係数で下界が達成されることを言う。</li>
<li><b>部品</b>：(1) <b>タイトなフレームの存在</b> <code>exists_isTightFrame</code>。(2) <b>曲線への帰着</b> <code>exists_le_norm_coeff_indicatorDatum</code>：テータ積 × 整な級数 の積の係数を、整な値のベクトル（フーリエ反転で真空の平行移動に展開）のテイラー係数に直す。(3) <b>一つの曲線での鋭さ</b> <code>leastValLE_twelve</code>（閉包の大部分、New 570）：素数が分解する場合・小さい場合・それ以外に分けて（<code>Sharpness/Cases</code>）、形式群（Lib <code>CM.FormalGroup</code>）で最小の付値を数える。(4) <b>t の共役の大きさ</b> <code>norm_map_mul_intVacuum_le</code>。</li>
<li><b>ほかの評価との関係</b>：④ の閉包には正規形（多変数 <code>hasNormalForm_atRoot</code>、一変数 <code>exponentAtRoot_spec</code>）が入るが、③ の辞書（<code>exists_jetSeries_map_eq_thetaProd_pow_mul</code>）と真空の展開は入らない。曲線への帰着は辞書に似た形だが別の宣言。テータ積のベクトル <code>exists_isThetaProduct</code> とフレームからの積の分解は ①・② と共有。</li>
</ul>
<h3>部品ごとの大きさ</h3>
<div class="md">{md_block(c['e4parts_md'].split(chr(10), 2)[-1])}</div>
<h3>New の部分の依存の図</h3>
<div class="md">{md_block(c['e4proof_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="quantities"><h2>五つの量が、どの主張に、どう現れるか</h2>
<p class="lead">主不等式 m·rem ≤ f·a·(log b)<sup>5</sup> は、実数 rem についての不等式で、証明は main、s<sub>∞</sub>、s<sub>fin</sub>、s<sub>main</sub> という実数を経由する。これらの量が<b>主張に現れる</b>宣言を全部拾い、一つずつ Lean の主張を読んで、式と役割を書いた {TAG['der']}（<code>study/tools/quantity_uses.py</code>。宣言の一覧・依存・使う側は機械で、「主張（式）」と「役割」は <code>study/tools/quantities.json</code> の注記）。証明は読んでいない（注記したものを除く）。</p>
<ul class="how">
<li><b>量が主張に現れる定理は、全部で 30 個ほど</b>で、四つの組に分かれる：式についての初等的な評価、上界の側（A(a) へ）、下界の側（C へ）、主不等式の後（GRH へ）。</li>
<li><b>上界の側</b>：s<sub>∞</sub> は、① を一本の核に当てた指数（行の長さについての和）として入る。それを足した chainSize（s<sub>∞</sub> だけの式）を、等式 <code>mainAmount_sub_add_two_mul_sum_gain</code> で main − m·rem + 2Σ gain<sub>p</sub> log p の形に書き直す。<b>この等式が、五つの量が全部現れるただ一つの主張</b>で、main と rem がこの形で定義されている理由にあたる。素数の和 s<sub>fin</sub> は、gain（③ の側の整除性）を通して入り、等式の中で打ち消す。</li>
<li><b>下界の側</b>：s<sub>∞</sub> は ②（持ち上げのノルムの大きさ）から、s<sub>fin</sub> は ④（素数ごとの S<sub>p</sub>）を足したものとして入り、一つの組について dir になる。それが k 倍、d 倍、m 倍されて main になる。<b>下界の側には rem も s<sub>main</sub> も現れない</b>（長い行が無いので）。</li>
<li><b>rem が現れるのは、上界の側の四つの定理と、主不等式、rem を素数の和の誤差で書く等式（<code>totalRemainder_eq</code>）だけ</b>。最後の等式は主不等式の証明には入らず、主不等式から GRH への側で使う。</li>
<li><b>上界と下界の両方が使う補題は、二つだけ</b>：<code>jetSize_le_add</code>（行の長さがずれたときの s<sub>∞</sub>）と <code>primeSum_eq_sum_localPrimeSum</code>（s<sub>fin</sub> を素数ごとに分ける）。量そのものの定義のほかには、上界と下界は、量についての事実をほとんど共有していない。</li>
</ul>
<h3>s<sub>∞</sub> を「jet の大きさ」と呼ぶ理由と、Ω の出どころ</h3>
<ul class="how">
<li><b>定義の式に jet は出てこない</b>：s<sub>∞</sub>(j) = log j! + j·log(M/Ω)。名前は、この式が何の大きさを表すかから来ている（Lean の主張で確かめた）。</li>
<li><b>jet の尺度</b>：テータ関数のテイラー級数を、変数を c₀ = π̄<sub>M</sub>·jetScale 倍して取る。|c₀|² = M/Ω（印 snap-20261129-8 までは補題 norm_conj_piMBar_mul_jetScale_sq としてあった。今の版では、主定理に使われないので消されている）。</li>
<li><b>階数 l の jet の大きさ</b>：① は、階数 l の jet の共役のノルムの二乗が、定数倍を除いて l!·(M/Ω)<sup>l</sup> = exp(s<sub>∞</sub>(l)) 以下であることを言う。l! は l 回の微分から、(M/Ω)<sup>l</sup> は変数の尺度から出る。② は、持ち上げのノルムについては等式であることを言う。上界で、持ち上げ一本の核の大きさの指数が、行の長さについての s<sub>∞</sub> の和（<code>rowSizeSum</code>）になるのは、このため。</li>
<li><b>Ω は CM 楕円曲線の周期から来る</b>：jetScale = （周期の因子）·√(2π/√d)/Ω₀ で、Ω₀ は K に虚数乗法を持つ楕円曲線の周期（<code>cmPeriod</code>）。|jetScale|² = 1/Ω が、どの共役についても成り立つ（<code>norm_gal_periodFactor_div_mul_areaScale_sq</code>）。値を与えるのは Chowla–Selberg の公式（<code>CMLattice.chowla_selberg</code>）：共役した CM 格子の面積は、p 進の単数倍を除いて π·exp(γ − Re L′/L(1, χ<sub>K</sub>))·2π/√d。</li>
<li><b>記号</b>：γ はオイラーの定数。rd<sub>E</sub> は E の根判別式（root discriminant）|d<sub>E</sub>|<sup>1/[E:ℚ]</sup>（Mathlib の <code>NumberField.rootDiscr</code>）。{TAG['ai']} 公式の √d が Ω で rd<sub>E</sub> に替わるのは、真空を E の上で正規化する因子（<code>vacuumRoot</code>）のためと読めるが、確かめていない。</li>
<li><b>同じ定数が s<sub>main</sub> にもある</b>：c₁ = −1 − (γ − Re L′/L(1, χ<sub>K</sub>))（<code>re_logDerivMean_one</code>）。s<sub>∞</sub>(a) − s<sub>main</sub> でこの定数が打ち消し、a·( log w̄ + log(M·rd<sub>E</sub>/2π) ) 程度が残る（<code>jetSize_sub_mainPrimeSum_le</code>）。残りを打ち消すのがレベル N。無限素点の側の定数（周期）と、有限素点の側の定数（素数の和の主要部）が、同じ L′/L(1, χ<sub>K</sub>) で書けている。</li>
</ul>
<h3>行とヤング図形：量の評価のどこに出るか</h3>
<ul class="how">
<li><b>ヤング図形は、無限素点ごとに一つ</b>。保型形式の重さ（値の空間の表現）を、素点 τ ごとに図形を一つ与えて決める。「素点 τ の行」は、τ の図形の中の行のこと。行の長さが、その素点で取る jet の微分の階数になる。</li>
<li><b>図形はデータから一つに決まる</b>（図形 c、<code>columnCount</code>）。列の高さは 1、k、n₁、n₂、… だけ。高さ 1 の列は a-place にだけ a 本あり、これが<b>長い行</b>（長さ a）。高さ k の列が、長さ約 w(τ) の<b>短い行</b>を作り、各素点に約 k 本ある。短い行の長さは素点の重さ w(τ) で決まり、長い行の長さは尺度 a = x·b そのもの。この図形は、鎖のどの段でも持ち上げの重さの条件を満たす（<code>isLiftWeight_columnCount</code>）。列の本数がなぜその値なのかは、読んでいない。</li>
<li><b>大きさ（上界）</b>：核一本の大きさの指数は、図形の行についての s<sub>∞</sub>(行の長さ) の和。足すと、長い行から #Φ<sub>a</sub>·s<sub>∞</sub>(a)、短い行から k·Σ<sub>τ</sub> s<sub>∞</sub>(w(τ)) が出る（<code>sum_range_jetSize_add_eq</code>、<code>chainSize</code>）。main = m·k·dir の k は、短い行の本数である。</li>
<li><b>整除性（上界）</b>：③ の予測される整除性は図形の言葉で書かれていて、それを素数の和 s<sub>fin</sub> に直す（<code>le_divisibilityBound</code>、<code>two_mul_sum_gain_mul_log</code>）。</li>
<li><b>下界</b>：主な組の持ち上げは、各素点で行が一本だけの図形（対称冪）で、長さは w(τ) 以上 w(τ) + x<sup>42</sup> 以下。長い行は無い。だから下界には rem も s<sub>main</sub> も現れない。</li>
</ul>
<div class="md">{md_block(c['quantities_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="dataroles"><h2>データ D の成分は、何のためにあるか</h2>
<p class="lead">主不等式は「任意の許容されるデータ D について」の主張で、D は 40 個ほどの成分（尺度、本数と階数、体、素点の集合、重さ、レベルの素数と、それらの間の条件）を持つ構造体である（<code>New.Data</code>、<code>New/Reduction/Data/AdmissibleData.lean</code>）。成分ごとに、直接使う宣言の数、フォルダごとの数、jet の評価と主な定理の閉包に入るかを数えた {TAG['der']}（<code>study/tools/decl_usage.py</code>）。「役割」は、定義の注釈と、使う宣言の名前・主張を見て書いた注記である（<code>study/tools/data-roles.json</code>）。{TAG['ai']} の所は推測を含む。</p>
<ul class="how">
<li><b>成分は、使われ方で三種類に分かれる</b>。(1) どこにでも現れるもの：体 E、無限素点 Φ、本数 m、階数 r・k・t。対象の型そのものに入っている。(2) 特定の場所でだけ働くもの：a-place とレベル N は上界、b-place の疎さは ④ と良いひねりの存在、など。(3) 条件：尺度の不等式や合同条件。直接使う宣言は数個で、フォルダ <code>Reduction/Data</code> の中で使いやすい形に直してから全体に配る。</li>
<li><b>a-place とレベル N は、上界のためにある</b>。a-place は長い行を置く素点で、rem の和の範囲。N は、長い行の大きさの超過を打ち消す大きさに選んである。π<sub>N</sub> と a-place は、② と ④ の閉包に入らない。</li>
<li><b>b-place には、条件が三つ付いている</b>：類が −1 mod q₀、疎である、十分多い。それぞれ使い手が違う。類が −1 であることから、rem の式に算術級数（法 q₀）の素数の和が出る。疎であることは、④ と良いひねりの存在の二か所でだけ使う。十分多いことは、main が大きいことと、主不等式の後の片側評価で使う。</li>
<li><b>jet の評価 ① と ③ は、データ D を使わない</b>。閉包に入るのはパラメータ P（q₀、d、K）だけで、D の成分は一つも入らない。① と ③ は一般の重さと階数についての主張で、D の重さ（図形）に当てはめるのは上界の章の側である。② と ④ は、D の言葉（組、短い行の範囲）で述べてある。</li>
<li><b>体 E は、ユニタリ群のためだけにあるのではない</b>（下の表「成分は、何を通して主張に入るか」）。E が主張に現れる宣言 約 1,600 のうち、同じ主張にユニタリ群・エルミート空間・保型形式が現れるものは 44%、E の有限素点・剰余体・指標（レベル、ひねり）が現れるものは 67%。E は、群を定義する体であると同時に、素点と指標を動かす場でもある。数えたのは主張に直接現れるものだけなので、定義の中に隠れている分は入っていない。</li>
<li><b>m、r、t は、添字の型を通して入る</b>。m は「持ち上げの番号 1 ≤ j ≤ m」「m 重のひねり」「鎖の空間 X_j、Y_j の添字」として、r は「階数 r の空間の基底の添字」（<code>RowIndex</code>）として、t は「Y_j の添字に足すブロックの長さ」として現れる。実数として不等式の中に現れる宣言は、m で 2 割、r で 2 割、t で 1 割ほど。k は逆で、半分が不等式の中（main = m·k·dir の k）。</li>
<li><b>概念の分類との関係は、弱くしか出ない</b>（下の表「成分 × 概念」）。どの成分でも、使う宣言の半分以上は「どの概念でもない」。概念に属する宣言を「概念のフォルダの宣言と、芯の宣言を直接使う宣言」と狭く決めているためである。出ている傾向：n_j と a-place は図形 c（上界の重さ）に、d と K はテータ関数と CM に、Ω はテータ関数と jet に集まる。</li>
<li><b>尺度は、対数の形で使う宣言の方が多い</b>。尺度の間の不等式を、対数の一次式の比較として処理する仕組み（<code>HasLogBound</code>）を通すためで、数学の中身ではなく、書き方の都合である。</li>
</ul>
<div class="md">{md_block(c['dataroles_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="lower2e24"><h2>下界 C と ②・④ の間</h2>
<p class="lead">下界の不等式 C（<code>integral_forms_long</code>）から ② と ④ の頂点までの橋 {TAG['der']}（<code>study/tools/upper_to_e3.py</code>）。</p>
<ul class="how">
<li><b>どちらも高さの鎖を通る</b>： C → <code>heightLe_liftDeterminant_ratio</code>（良いひねりの族で、比 Z_j(1)/Z_j(ξ<sup>j</sup>) の高さが小さい）→ <code>heightLe_liftDeterminant_ratio</code>（持ち上げ一本の費用）→ <code>heightLe_inv_heckeValueProd_div</code> → <code>heightLe_inv_ratio</code>（L 値の比の逆数の高さ）。そこから ② へは <code>heightLe_norm_trivialLift_sq</code>（ひねりなしの持ち上げのノルムの二乗の高さ）、④ へは <code>exists_isTestForm_le_norm_inner_trivialLift</code>（対が小さい形式）。</li>
<li>{TAG['ai']} 高さ（<code>HeightLe</code>）は、無限素点での大きさ（②：L 値で正確に）と、有限素点での付値（④：ある係数で付値が小さい）を合わせたもの。上界で ①（大きさ ≤）と ③（付値 ≥）を合わせたのと、反対向きの組。</li>
<li><b>L 値と jet の結び方は、無限素点と有限素点で違う</b>（主張で確かめた）。共通の出発点は、持ち上げ φ（値はテータ関数の jet）のノルムの二乗が L 値であること。目標は L 値の比の逆数の高さ（<code>heightLe_inv_ratio</code>）。
<ul>
<li><b>無限素点（②）：公式で正確に書く</b>。ノルムの公式（ラリスの内積公式）で ‖φ‖² を L 値 × hook 数 × 定数と等式で書き、大きさの等式 log|σ‖φ‖²| = c + r + Σ s_∞ を得る。ひねりなしの持ち上げのノルムの二乗の高さ（<code>heightLe_norm_trivialLift_sq</code>：高さ ≤ denominatorBudget − Σ_τ jetSize(κ τ)）に入る。</li>
<li><b>有限素点（④）：試験形式との対で押さえる</b>。ノルムの公式を p 進的に評価するのではない。<code>exists_isTestForm_le_norm_inner_trivialLift</code>（「A form with small pairing」）：各素数 l と ι_l、法が l と素なひねり ϑ について、試験形式 Ξ があって、対 ⟨Ξ, φ⟩ の付値が v(c₀·比) + S_l 以下（S_l = <code>localPrimeSumTotal l</code>、c₀ は共役が小さい 0 でない数）。φ の値は jet なので、④ により、ある係数の付値は S_l + v(t) 以下（割り切れすぎない）。それを対の付値に直す。</li>
</ul>
{TAG['ai']} 無限素点では L 値の大きさが公式から正確に分かるので等式で済む。有限素点では L 値の付値を直接計算する公式がないので、「持ち上げの jet がある係数で下界を達成する」という鋭さを、対を通して L 値の付値に移している、と読める。試験形式 <code>IsTestForm</code> の中身と、対の付値から比の高さに移る計算は、まだ読んでいない。</li>
</ul>
<h3>下界から ② へ</h3>
<div class="md">{md_block(c['lower2e2_md'].split(chr(10), 2)[-1])}</div>
<h3>下界から ④ へ</h3>
<div class="md">{md_block(c['lower2e4_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="lower2e1"><h2>下界 C と ① の間：二本の道</h2>
<p class="lead">下界の依存のグラフでは C が ① にも依存し、しかも二本の道を通る。その道を橋として取り出した {TAG['der']}（<code>study/tools/upper_to_e3.py</code>、根 C、目標 ①）。</p>
<ul class="how">
<li><b>道 1：L 値の比の高さ</b>（grh）：C → 良いひねりの族（<code>heightLe_liftDeterminant_ratio</code>）→ … → <code>heightLe_inv_ratio</code> → 対が小さい形式 <code>exists_isTestForm_le_norm_inner_trivialLift</code> → 代数的部分の積の根 <code>exists_root_prod_integralAlgebraicPart</code> → 平坦な組の代数的部分のすべての共役の評価 <code>norm_map_integralAlgebraicPart_le</code> → 平坦な組のテータ核の値の評価 <code>sqrt_weylNormSq_pointKernel_le</code> → ①。高さを抑えるには、L 値の代数的部分（代数的な数）のすべての共役が小さいことが要り、その評価にテータ核の値の大きさとして ① を使う（重さ 0、平坦な組）。② と ④ に届く鎖と同じ道の途中から分かれる。</li>
<li><b>道 2：補助形式</b>（grh）：C → 補助形式 <code>span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer</code> → 整で小さい持ち上げを持つ補助形式が全体を張る <code>span_short_lifts_eq_top</code> → 下の鎖の持ち上げが整で小さい <code>lowerChain_integral_and_weylNormSq_le</code> → 最後の道の周期の共役 <code>norm_lastPathPeriod_le</code> → 最後の道の核の大きさ <code>sqrt_weylNormSq_lastPathKernel_le</code> → ①。上界の A(a)（整で小さい形式が張る）と同じ形の議論を、下界の側の補助形式について行う。</li>
<li>{TAG['ai']} ① は「すべての共役での大きさ」の評価なので、高さ（積公式）の議論があればどこでも使われる。上界では A(a) の一か所だけだが、下界では L 値の代数的部分の高さと、補助形式の整で小さい持ち上げの二か所で使われる。</li>
</ul>
<div class="md">{md_block(c['lower2e1_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="lowerinputs"><h2>下界 C の直接の入力：体積の比と、その下</h2>
<p class="lead">下界 C（<code>integral_forms_long</code>）の証明が直接使う定理を並べ、それぞれの下にある New の宣言の数と、① ② ④・良いひねりの族の存在に届くかを数えた {TAG['der']}（<code>study/tools/direct_inputs.py</code>）。橋（上の二つの節）が「jet の評価がどこで使われるか」を見るのに対して、ここは「C の証明の量が、どの入力の下にあるか」を見る。</p>
<ul class="how">
<li><b>C が直接使う定理は、実質五つ</b>：良いひねりでの一本の持ち上げ（<code>heightLe_liftDeterminant_ratio</code>）、補助の保型形式（<code>span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer</code>）、体積の比（<code>heightLe_chainDeterminant_one_div</code>）、持ち上げの単射性（<code>injective_lift_targetLattice</code>）、積公式のまとめ（<code>covolume_add_index_nonneg</code>）。ほかの直接の入力は、定義と小さな補題。</li>
<li><b>体積の比の補題の下は小さい</b>。この補題は、一本ずつの体積の比の高さを<b>仮定</b>に取り、鎖の体積の比の高さを出す。下にあるのは、鎖を一本ずつに分ける等式（<code>exists_chainDeterminant_one_div_eq</code>）だけで、jet の評価にも、良いひねりの存在にも届かない。体積の比を評価する仕事の大部分は、仮定を満たす側（一本の持ち上げ）にある。</li>
<li><b>一本の持ち上げの下に、三つの塊がある</b>：比較作用素の性質（<code>isComparisonOperator_comparisonOp</code>。一番大きい。① ② ④ に届かない）、良いひねりの族の存在（<code>exists_isRegularFamily</code>。① ② ④ に届かない）、L 値の積の比（<code>heightLe_inv_heckeValueProd_div</code>。① ② ④ に届くのはここだけ）。</li>
<li>列「この入力だけ」は、根の閉包のうち、ほかの直接の入力からは届かない New の宣言の数。「閉包」が大きくても「この入力だけ」が小さい入力は、ほかの入力と土台を共有している。</li>
</ul>
<h3>C の直接の入力</h3>
<div class="md">{md_block(c['cinputs_md'].split(chr(10), 2)[-1])}</div>
<h3>体積の比（<code>heightLe_chainDeterminant_one_div</code>）の直接の入力</h3>
<div class="md">{md_block(c['volratioinputs_md'].split(chr(10), 2)[-1])}</div>
<h3>良いひねりでの一本の持ち上げ（<code>heightLe_liftDeterminant_ratio</code>）の直接の入力</h3>
<div class="md">{md_block(c['singleinputs_md'].split(chr(10), 2)[-1])}</div>
<h3>一本の持ち上げの費用（<code>heightLe_liftDeterminant_ratio</code>）の直接の入力</h3>
<div class="md">{md_block(c['costinputs_md'].split(chr(10), 2)[-1])}</div>
<h3>補助の保型形式（<code>span_isAuxiliaryForm_eq_top_of_firstPathPeriodTransfer</code>）の直接の入力</h3>
<div class="md">{md_block(c['auxinputs_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="galois"><h2>ガロア表現はどこから入るか</h2>
<p class="lead">ガロア表現・ガロアコホモロジー・セルマー群が、② ④ と下界のどこで使われるかを、主な部品の閉包に入る宣言の数と、下界 C から New の合同・セルマーのフォルダへの入口で調べた {TAG['der']}（<code>study/tools/galois_entry.py</code>）。</p>
<ul class="how">
<li><b>② でも ④ でもなく、下界 C で入る</b>：grh で C の閉包には Lib のガロア表現 746、New の合同・セルマー（<code>New.Congruences</code>）1644 が入るが、② は 53・0、④ は 47・0。② ④（と ① ③）に入る数十のガロア表現（<code>Lib.GaloisRep.Hilbert90</code> など）とガロアコホモロジー 115 は、体 E と素点の設定（ヒルベルト 90 など）の土台で、どの部品にも同じくらい入る。</li>
<li><b>入口はほぼ一か所</b>（grh）：C → <code>heightLe_liftDeterminant_ratio</code>（良いひねりの族で比の高さが小さい）→ <code>exists_isRegularFamily</code>（<b>合同の少ないひねり</b>：各素数 ℓ と ι : ℂ ≃ ℚ̄<sub>ℓ</sub> に m 重のひねり θ_ι があって、その最初の m 乗で、L 値の比の逆数の高さが x₁ 以下、持ち上げへの射影の分母の対数の和が予算以下）。閉包 16645。ほかの入口は選んだ素点の性質の小さい補題。</li>
<li><b>中身</b>：<code>New/Congruences/FitTwistsExist.lean</code> の注釈によれば「セルマー群の議論の結論」。持ち上げへの射影の分母はセルマー類を与え、ひねるとセルマー階数が下がる（関連：Prasanna 2006、Klosin 2009、Mazur–Rubin 2010）。フォルダは一次の合同（<code>FirstOrder</code> 473）、持ち上げ（<code>Lifting</code> 444）、セルマー（<code>Selmer</code> 441）、ガロア表現（<code>GaloisRepresentations</code> 159）、局所の損失（<code>LocalLoss</code> 108）。</li>
<li><b>② ④ との関係</b>：「良いひねりの族」の定理（<code>heightLe_liftDeterminant_ratio</code>）が、三つを並べて使う。ひねりの族がある（ガロア表現、合同）／その比の高さの無限素点の側（②）／有限素点の側（④）。ガロア表現は ② と ④ の<b>間</b>に入るのではなく、二つと並ぶ第三の入力として、同じ定理で合わさる（節「下界 C と ②・④ の間」）。</li>
<li><b>良いひねりは何のために要るか</b>（下界 C <code>integral_forms_long</code> の証明と注釈から）：目標の形式は「ひねり付きの格子」（<code>TwistedLattice</code>）：ひねり ξ ごとに持ち上げ Θ_ξ（ひねった指標での持ち上げの鎖）があり、ξ の法のノルムが素数 l と素なとき、Θ_ξ の像の中で l での整数性が意味を持つ。中心の補題は <code>TwistedLattice.covolume_add_index_nonneg</code>（「A twist for each prime」）：各素数 l と ι にひねり ξ_ι を一つ選び、その素数での整数性は Θ_{{ξ_ι}} で、無限素点での大きさはひねりのない Θ₁ で測る。代わりに、比 Z(1)/Z(ξ_ι)（持ち上げの行列式の比）の高さが費用として入る。C の入力は四つ：補助形式（基底に延ばす。節「下界 C と ① の間」の道 2）、ひねりの族 ξ_ι、持ち上げ Θ_ξ の単射性、比の高さ。比の高さを小さくするために、各 (ℓ, ι) で「合同の少ない」ひねり（L 値の比の逆数の高さと、持ち上げへの射影の分母が小さい）が要り、その存在が <code>exists_isRegularFamily</code>。{TAG['ai']} ひねりなしの持ち上げだけでは、ある素数で L 値が余分に割り切れる（合同）ことがあり、整数性の評価で損をする。素数ごとに合同の少ないひねりに取り替えて測り、取り替えの費用を ② と ④ で抑えている、と読める。</li>
</ul>
<div class="md">{md_block(c['galois_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="twist"><h2>ひねりの位置</h2>
<p class="lead">ひねり（テータ持ち上げに使う指標を取り替える、U(1) の指標）が、証明のどこに、どう現れるかを数えた {TAG['der']}（<code>study/tools/concept_position.py</code>、対象は <code>study/tools/twist-position.json</code>）。下の箇条書きは、定義の注釈と、使う宣言の主張を見て書いた。</p>
<ul class="how">
<li><b>ひねりは何か</b>：CM 体 E のノルム 1 のアデール U(1)(𝔸) の指標で、E の元の上で自明なもの（<code>AutChar</code>）のうち、重さが 0 で、有限個の素点の集合 Q（モジュラス）でだけ分岐するもの。E のヘッケ指標（イデール類群の指標）そのものではなく、底変換 x ↦ ϑ(x/x̄) でヘッケ指標になる。組 (ν, z) の ν や、持ち上げの指標 μ<sub>j</sub> も同じ型の指標だが、ひねりとは別のもの（重さが 0 でない）。</li>
<li><b>ひねりが変えるものは二つ</b>（下の 3 の表）：(1) <b>核の指標</b>。鎖の j 本目の持ち上げの指標 μ<sub>j</sub> を μ<sub>j</sub>·ϑ<sup>j</sup> に替える（<code>chainChar</code>、<code>liftKernel</code>、<code>descentPair</code>、<code>lValueData</code>）。(2) <b>レベル</b>。ひねりのモジュラス Q の素点が、レベルの素点に加わる（<code>levelPlaces</code>、<code>twistModulus</code>、<code>gridModulus</code>、<code>levelY</code>）。保型形式（入力）は変えない。</li>
<li><b>ひねりは、上界にも下界にも現れる</b>。上界：シーソー恒等式はひねりごとに成り立ち、合成持ち上げの整除性（A(b) の側）は、レベルが p と素なすべてのひねりについて述べる。大きさ（A(a) の側）は自明なひねりだけ（主張に現れるのは、自明なひねり 1 として）。下界：素数ごとに良いひねりを選び、鎖、一本の持ち上げ、階数 1 の持ち上げ、補助の保型形式のどれにもひねりが掛かる。</li>
<li><b>上界で全部のひねりが要るのは、下界のため</b>：下界は、素数 l ごとに都合のよいひねり ϑ<sub>ι</sub> を選び、Θ<sub>ϑ<sub>ι</sub></sub> y が整であることを使う。そのために、上界で作る保型形式が、どのひねりで持ち上げても整であることを、先に示しておく。{TAG['ai']}</li>
<li><b>jet の評価 ①・③・正規形には、ひねりは入らない</b>（閉包に入らない）。② と ④ は閉包には入るが、主張には現れない。積公式の補題（素数ごとのひねり）は、ひねりの集合を一般の集合 T として述べてあり、ひねりの型は使わない。</li>
<li><b>m 重のひねり</b>（<code>MFoldTwist</code>）を使うのは、ほとんどが下界の鎖の側（Determinant）。上界と一本の持ち上げは、ふつうのひねり（<code>Twist</code>、<code>TameChar</code>）で述べてある。</li>
</ul>
<div class="md">{md_block(c['twist_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="young"><h2>ヤング図形の位置</h2>
<p class="lead">持ち上げで使う重さのヤング図形（素点 τ ごとに、高さ h の列の本数）が、コードのどこにどう現れるか {TAG['der']}（<code>study/tools/young_diagram.py</code>）。図形そのものは <code>New.Data.columnCount</code>（<code>UpperBound/Objects/Weights.lean:53</code>）。どちらも同じ式：高さ 1 の列は a 箇所の素点で a 本（長い行）、高さ k の列は κ_1(τ) − ⌊(k+t+1)/2⌋ 本、高さ h &gt; k で h ≡ k (mod t+1) の列は 𝗁 − (t+1) 本、ほかは 0。辺は共有の補助の証明 <code>_proof_N</code> だけを通る辺を除いた見方。</p>
<ul class="how">
<li><b>二層になっている</b>：Lib の一般論 <code>AutomorphicTheory.AutomorphicForm.GLn.SchurModule</code> は、ヤング図形を<b>任意の</b>関数 κ : Φ → ℕ → ℕ（素点ごとの、高さ h の列の本数）として受け取る（<code>Tableau N k</code>、<code>WeylIndex n κ</code>、<code>nablaBasis</code>、<code>hookNumber</code> など）。New の <code>columnCount</code>／<code>κ</code> は、Alpöge の証明で使う<b>特定の</b>図形。</li>
<li><b>jet の評価は特定の図形を使わない</b>：① ② ③ ④ と ⓪ 正規形は、一般の図形について述べた定理で、<code>columnCount</code> には依存しない。一般論にはすべて依存する。特定の図形が入るのは、上界の組み立て（合成持ち上げ、「衝突だけが失う」、A(a)・A(b)・B）と下界 C から。</li>
<li><b>下界も図形を使う</b>：下界 C <code>integral_forms_long</code> は、Y 側の重さの列 <code>columnsY</code>（X の図形から一つ低い段への分岐）を通って図形に届く（両版）。</li>
<li><b>分布</b>：図形を直接使う宣言は 243（主張・型に出るもの 200）。大半は型に出る。つまり図形は「どの空間の保型形式か」（重さ）を決める引数として現れ、証明の中で値として計算されることは少ない。中身で使う定義は、形式の空間（<code>SourceForm</code>・<code>FormX</code>／<code>Column</code>・<code>Stage</code>）、持ち上げと制限（<code>liftKernel</code>、<code>restrictToY</code>、<code>branching</code>）、箱の数え（<code>lowColumns</code>・<code>lowBoxes</code>、<code>divisibilityBound</code>／<code>jetExponent</code>）、行の長さ（<code>rowSizeSum</code>、<code>rowMainLength</code>）。</li>
<li><b>依存する宣言は New の 4%</b>（365／10305）で、上界のフォルダ（<code>UpperBound.Divisibility</code> 35%・<code>UpperBound.Size</code> 30%）と、上界・下界をまとめる段（<code>Reduction</code>／<code>Endgame</code>、<code>Main</code>）に集まる。一方、一般論を直接使う New の宣言は 854 で、単因子、比較作用素、ヘッケ値、合同など、特定の図形と関係ない所にも広がる。</li>
<li><b>解釈（推測を含む）</b>：図形の二つの役割（重さとしての図形と、jet の方向・次数としての図形）が、コードでは「特定の図形は上界の対象の型に、一般の図形は Lib の jet の理論に」と分かれている。jet の評価を一般の κ で証明しておき、上界で κ = <code>columnCount</code> と置く作り {TAG['ai']}。</li>
</ul>
<div class="md">{md_block(c['young_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="upper2e1"><h2>上界の不等式 A(a) と ①（アルキメデス的な jet の大きさ）の間</h2>
<p class="lead">上界の不等式から ① の頂点までの道の上の宣言（橋）と、橋が使うほかの入力 {TAG['der']}（<code>study/tools/upper_to_e3.py</code> を <code>--roots</code>・<code>--targets</code> で使った）。根は grh A(a) <code>span_short_integralRamified_eq_top</code>。① に届く上界の不等式は  A(a) だけ（節「上界での ① と ③ の道具」）。</p>
<ul class="how">
<li><b>橋は一本道</b>（4 宣言）：A(a) → 合成持ち上げの大きさ <code>weylNormSq_compositeLift_le</code> → 制限した鎖の大きさ <code>weylNormSq_restrictedChain_le</code> → 持ち上げ一本の大きさ <code>translateDatum_mem_conjGrowth</code> → ①。</li>
<li><b>持ち上げ一本</b>（<code>translateDatum_mem_conjGrowth</code>）：① を、重さ κ = <code>columnCount</code>（特定のヤング図形、<code>isLiftWeight_columnCount</code>）、尺度 c = π̄_M（共役の絶対値の二乗が M）、増え方 L = a + 1 で使う。結論の指数のうち行の大きさの和 <code>rowSizeSum</code> 以外は x<sup>50</sup> 以下にまとめる。</li>
<li><b>鎖</b>（<code>weylNormSq_restrictedChain_le</code>）：m 本の核の評価、類の数、係数の大きさ、Y への制限の評価の四つを掛ける。結論は exp(B + β)、β = 主項 − m·rem + 2 Σ gain_p log p + 小さい項。行の大きさの和を主項と rem に直すのは <code>chainSize_sub_le</code>（数の計算、<code>Reduction.PrimeSums</code>）。</li>
<li><b>合成持ち上げと A(a)</b>：合成持ち上げを鎖の和に展開して鎖の評価を当て、A(a) で正規化の因子 c_B を掛けて gain を打ち消す。</li>
</ul>
<div class="md">{md_block(c['upper2e1_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="thetalift"><h2>テータ持ち上げの位置</h2>
<p class="lead">テータ持ち上げに関係する定義と定理が、コードのどこにどう現れるか {TAG['der']}（<code>study/tools/theta_lift.py</code>。節「ヤング図形の位置」と同じ角度）。中心は Lib の三つ：抽象的なテータ核 <code>Kernel</code>（データの上のヴェイユ表現 ω と、データにワイル加群の間の写像を対応させる <code>jetMap</code> の組）、持ち上げ <code>Kernel.lift</code>（(θ<sub>Φ</sub>φ)(h) = ∫ jetMap(ω(g,h)Φ)(φ(g)) dg）、定値の対のテータ核 <code>thetaKernel</code>（jetMap の行列がシューア jet）。数学の説明は <code>study/notes/mainproof.pdf</code> のテータ持ち上げの章。辺は共有の補助の証明 <code>_proof_N</code> だけを通る辺を除いた見方。</p>
<ul class="how">
<li><b>Lib の一般論は小さい</b>：<code>AutomorphicTheory.ThetaLift.Weil.CompactLift</code> は grh で 34 宣言（<code>ThetaKernelDefs</code> と <code>DefiniteThetaLift</code>）。ヴェイユ表現そのもの（<code>Lib.Weil.DualPair</code>、<code>Lib.Weil.Construction</code> など）は別のフォルダにあり、そちらが大きい。</li>
<li><b>jet の評価そのものは核を使わない</b>：① ③ ④ ⓪ の頂点は <code>Kernel</code> に依存しない（シューア jet や小行列式の積の jet として述べる）。核に入れて「持ち上げの評価」にするのは ③′（持ち上げ一本）と、上界の ① の側の持ち上げ一本 <code>translateDatum_mem_conjGrowth</code>。② は階数 1 の持ち上げのノルム（L 値）なので核に依存する。</li>
<li><b>New の中の持ち上げは四系統</b>：(1) 上界の鎖の核 <code>Data.liftKernel</code>（<code>UpperBound/Objects/Columns</code>）と、鎖 <code>chain</code>・核の積 <code>kernelProduct</code>・二重の持ち上げ（<code>UpperBound/Objects/LiftChains</code>）、合成持ち上げ <code>compositeLift</code>、下の鎖 <code>lowerChain</code>。(2) ② の階数 1 の核 <code>LValueData.liftKernel</code> と持ち上げ <code>trivialLift</code>（<code>OneLift/HeckeValues</code>）。(3) 下界の補助形式の最後の道の核 <code>lastPathKernel</code>（<code>Determinant/AuxiliaryForms</code>。節「下界 C と ① の間」の道 2）。(4) 行列式の側の <code>DescentPair.thetaLift</code>（<code>Determinant/Norms</code>）は <code>Kernel</code> を使わない別の構成（フォック模型の最高ベクトルのデータでの持ち上げ）。</li>
<li><b>分布</b>：中心を直接使う New の宣言は 55（主張・型に出る 39）。推移的に依存する New の宣言は 243（New の 2%）で、② の側 <code>OneLift.HeckeValues</code>（36%）、上界の <code>UpperBound.Divisibility</code>（15%）・<code>UpperBound.Objects</code>、まとめの <code>Reduction.ShortAndEnough</code>（80%）、下界の <code>Determinant</code> に集まる。ヤング図形（New の 4%）と同じく、少数の宣言の型に出て、上界・下界のまとめに広がる形。</li>
<li><b>核の持ち上げが本物のテータ持ち上げであること</b>：Lib <code>isThetaLift_thetaKernel</code>（<code>DefiniteThetaLift.lean:273</code>）は、jet の核の持ち上げがテータ積分（<code>IsThetaLift</code>）を計算していると述べる（docstring：Howe の (GL n′, GL n) 双対性の帰結）。これを直接使う New の宣言はシーソーの展開の一か所だけ（<code>exists_unfoldStage_eq_algFormCoeff_of_sourceFn</code>）で、依存するのは A(a)・A(b)・B（とその上）。① ③ と下界 C は使わない。{TAG['ai']} jet の評価と持ち上げの評価は「jet の核」として閉じた形で行い、それが本当のテータ対応であることは、シーソー恒等式（下の鎖のポアンカレ級数 = 合成持ち上げ）を示す所でだけ要る。</li>
</ul>
<div class="md">{md_block(c['thetalift_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="jetshape"><h2>jet の四つの評価の依存グラフ</h2>
<p class="lead">文書（<code>study/notes/mainproof.pdf</code>）の jet の評価の章の四つの評価（① jet の大きさ ≤ s_∞、② L 値の大きさ ＝ s_∞、③ 付値 ≥ s_fin、④ 付値 ≤ s_fin（鋭さ））の頂点の宣言から依存をたどり、グラフの形を測った {TAG['der']}（<code>study/tools/dg.py shape</code>、結果 <code>study/data/jet-estimates-shape-{c['edition']}.md</code>）。</p>
<details open><summary>読み方と、評価どうしの関係</summary>
<ol class="how">
<li><b>閉包</b>：頂点から依存をたどって届く宣言（New と Lib）。<b>New の中の最長の鎖</b>：頂点から New の葉までの最長の段数。<b>段ごとの幅</b>：頂点からの最短の段数ごとの New の宣言の数。<b>New から Lib へ出る辺</b>：New の宣言が直接使う Lib の宣言。</li>
<li><b>⓪ 正規形は評価ではなく準備</b>：jet を計算しやすい形にする（フロベニウス合同から、テータ積を「整な級数 × 結合の級数の指数関数」に書く）。不等式ではなく、③ と ④ の両方の土台。</li>
<li><b>③ は二段</b>：⓪ 正規形（<code>hasNormalForm_atRoot</code>）の上に、③ jet の付値（<code>norm_schurJet_jetSeries_le_of_charges</code>）→ ③′ 持ち上げ一本（<code>mem_raises_predictedDivisibility</code>）。閉包が順に丸ごと含まれる。</li>
<li><b>④ は正規形から横に分かれる</b>：④ は ⓪（正規形）を使うが ③ は使わない（両版）。同じ正規形から、反対向きの評価として分かれる。</li>
<li><b>① と ② は正規形を使わない</b>：③・④ と共有するのは共通の土台（データ・CM 体・素点・整な真空。各閉包の New のうち grh で 160〜200）だけ。② には L 値を持ち上げのノルムとして書く橋（持ち上げの対象、ヘッケ値）が入り、Lib の量が一番多い。</li>
<li><b>全体の形</b>：どの評価も New の中は浅く広く（頂点からの段数は 10〜16）、閉包の大部分は Lib。ステップ固有の宣言（上の「部とステップ」）は ①・③・③′ で 2 個ずつしかなく、頂点の主張は共通の土台の上の薄い仕上げ {TAG['ai']}。</li>
</ol>
<pre>         ③′ 持ち上げ一本
           │
         ③ jet の付値           ④ 鋭さ
           │                     │
           └──── ⓪ 正規形（準備）──┘
                   │
   ①  ②       共通の土台：データ・CM 体・素点・整な真空</pre>
</details>
<div class="md">{md_block(c['jetshape_md'].split(chr(10), 1)[-1])}</div>
</section>

<section id="bounds"><h2>上界と下界の依存閉包</h2>
<p class="lead">上界の定理（A・B）と下界の定理（C）の閉包を、フォルダごとに比べた {TAG['der']}（<code>study/tools/bound_composition.py</code>）。誤差項の和 rem は上界の閉包にだけ入り、下界には主項 main だけが入る（両版で確かめた）。</p>
<div class="md">{md_block(c['bounds_md'].split(chr(10), 3)[-1])}</div>
<details><summary>辺の見方を変えた版</summary><div class="md">{md_block(c['bounds2_md'].split(chr(10), 3)[-1])}</div></details>
</section>

<section id="deduction"><h2>主不等式を出す段：上界と下界の不等式から</h2>
<p class="lead">上界と下界の不等式の証明は箱として扱い、その二つから主不等式を出す証明（推論の段）だけについて、使う宣言と依存を出した {TAG['der']}（<code>study/tools/deduction_layer.py</code>）。「推論の段だけ」は、主不等式の閉包のうち上界・下界のどちらの閉包にも入らない宣言。役割の「共有」は、上界・下界の閉包にも入る補題。</p>
<div class="md">{md_block(c['deduction_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="jetgraph"><h2>jet の評価の証明の依存</h2>
<p class="lead">jet の四つの評価それぞれの証明の依存（New の部分）{TAG['der']}（<code>study/tools/jet_estimates_graph.py</code>）。閉包の New の宣言が 80〜676 個あり、宣言ごとの図では読めないので、モジュール単位の図（推移的な辺を省き、フォルダで枠をまとめた）と、評価の証明が直接使う定理の表にした。図の二重枠は評価そのもののモジュール、丸は証明の中で使う別の評価のモジュール、括弧の数はモジュールの中で閉包に入る宣言の数。Lib は数だけ。</p>
<div class="md">{md_block(c['jetgraph_md'].split(chr(10), 2)[-1])}</div>
<h3>⓪ 正規形を使う評価 {TAG['der']}</h3>
<p class="lead">正規形・フロベニウス合同のモジュールにある宣言ごとに、それを閉包に含む評価を調べた（<code>study/tools/normal_form_users.py</code>）。①・②は正規形の宣言を一つも使わず、⓪ と共有するのはデータ・体・素点の定義だけ。③・③′・④ は ⓪ の閉包を丸ごと含む（両版）。⓪ は分解しない素数での p 進の主張なので、p 進の整除性を数える ③・④ に要り、アルキメデス的な大きさを測る ①・② には要らない {TAG['ai']}。正規形の正確な主張は <code>study/notes/mainproof.pdf</code> の jet の評価の章「有限素点：⓪ 正規形」。</p>
<div class="md">{md_block(c['nfusers_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="nfproof"><h2>正規形（⓪）の証明：一変数の場合</h2>
<p class="lead">正規形の主張（<code>study/notes/mainproof.pdf</code> の jet の評価の章「有限素点：⓪ 正規形」）は、まず一つの曲線（一変数）で示し、恒等の分解で多変数に広げる。ここは一変数の場合の依存 {TAG['der']}（<code>study/tools/decl_graph.py</code>）。grh では命題 6 <code>CMLattice.exponentAtRoot_spec</code>（<code>Derivatives/FormalGroup/Exponent.lean</code>）で、証明はファイルの注釈どおり四段：(1) 平均で −log θ の次数 ≡ p+1 (mod q_p−1) の部分 g♭ を取り出し、残りの exp は整、(2) フロベニウス合同から指数 Ξ₁ = −g♭(ϖz)/c_ϖ の関数方程式、(3) それを次数ごとに解いて Ξ₁ ≡ λY<sup>p+1</sup>（惰性）、(4) λ が単元。尺度 ϖ と Y ≡ Σ z<sup>q<sup>j</sup></sup> は Lib の <code>scaledFormalSeries_spec</code> から来る。</p>
<div class="md">{md_block(c['nfproof_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="nfhyp"><h2>一変数の正規形の仮定の使われ方</h2>
<p class="lead">一変数の正規形の仮定（d ≡ 7 (mod 8) と、CM 格子 <code>CMLattice</code> のフィールド）を、根の閉包の中でどの宣言が直接使うか {TAG['der']}（<code>study/tools/hypothesis_uses.py</code>）。要の補題の閉包には格子のフィールドが全部入る（θ や 𝒪[[y]] の定義が格子と t を通して全部に関わる）ので、効く所は「直接使う宣言」で見る。 d ≡ 7 (mod 8)（<code>mod_eight</code>）は <code>chiK_two</code>（2 は分解する）を通ってだけ届く。</p>
<div class="md">{md_block(c['nfhyp_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="nfmulti"><h2>正規形：一変数から多変数へ</h2>
<p class="lead">多変数の正規形（<code>hasNormalForm_atRoot</code>）の証明の依存。一変数の正規形は箱として扱い、中には入らない {TAG['der']}（<code>study/tools/decl_graph.py --stop</code>）。</p>
<div class="md">{md_block(c['nfmulti_md'].split(chr(10), 2)[-1])}</div>
<h3>この段で新しく入るもの {TAG['der']}</h3>
<p class="lead">一変数の正規形の閉包には無く、この段で新しく入る New のモジュールと Lib（<code>study/tools/nf_multi_inputs.py</code>）。grh では新しい Lib は 91 宣言で、ほとんどが円分拡大の素点とガロア群（<code>Lib.ClassField.Places</code>）と冪級数の補題。</p>
<div class="md">{md_block(c['nfmultiin_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="nfto3"><h2>正規形から ③（付値 ≥ s_fin）へ</h2>
<p class="lead">③（jet の付値 <code>norm_schurJet_jetSeries_le_of_charges</code>）の証明の依存を、<b>正規形にたどり着く議論</b>（正規形の存在定理か定義に届く宣言）と、<b>それ以外の入力</b>に分けた {TAG['der']}（<code>study/tools/nf_to_estimate.py</code>）。正規形の存在定理と定義は箱。「性質：」は、存在定理には届かず定義にだけ届く宣言（正規形を仮定にとる補題）。</p>
<div class="md">{md_block(c['nfto3_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="e3parts"><h2>③ の組み立て：正規形を持つことと勘定</h2>
<p class="lead">③ の証明を二つの部品に分けた {TAG['der']}（<code>study/tools/e3_parts.py</code>、図は <code>decl_graph.py</code>）。grh の ③ <code>norm_schurJet_jetSeries_le_of_charges</code> の証明本体は 2 行で、(1) 標準データのテータ級数が正規形を持つ（<code>hasNormalForm_jetSeries_atRoot</code>）を取り出し、(2) 勘定（<code>norm_jet_minorProd_le_of_charges</code>。正規形の<b>定義</b>だけを仮定にとる）を当てる。勘定の閉包には正規形の存在定理が入らない（両版）。</p>
<ul class="how">
<li><b>(1) 正規形を持つこと</b>（grh）：多変数の正規形 <code>hasNormalForm_atRoot</code> と、標準データのテータ級数が「テータ積の N 乗 × 整な級数」になること（<code>exists_jetSeries_map_eq_thetaProd_pow_mul</code>、<code>Vacuum/StandardDataProducts</code>。タイトなフレーム＝整な恒等の分解を作る <code>Vacuum/TightFrames</code>・<code>ShortVectors</code> を使う）と、尺度の変更（<code>HasNormalForm.rescale</code>）を組み合わせる。</li>
<li><b>(2) 勘定</b>（grh、<code>norm_jet_minorProd_le_of_charges</code> の証明の注釈の三段）：<b>段 1</b> 新しい方向（<code>exists_congruenceDirectionInputs</code>、<code>Divisibility/NullFrames</code>）：各素点・各高さで整な行列 g を取り、新しい方向の結合 Γ_e が π_p で割り切れるようにする。行列式の付値は差し引き分（v(π_p)·Σ <code>deductionTerm</code>）以下。連鎖律（<code>norm_jet_columnDetProd_subst</code>）で、元の jet と新しい変数での jet の比を出す。<b>段 2</b> 正規形の性質「零錐の上の整数性」（<code>HasNormalForm.norm_coeff_subst_le_one</code>）で、代入した級数が次数 B で整。<b>段 3</b> ルジャンドルの評価（<code>norm_jet_le_of_isHomogeneous</code>）で付値 ≥ B/(p−1) − 誤差。合わせて γ_p·B − v(π_p)·Σ deductionTerm − 誤差。最後に <code>mul_sum_deductionTerm_le</code>（差し引き分 ≤ γ_p·B − D）で、予測される整除性 D の形にする。</li>
</ul>
<div class="md">{md_block(c['e3parts_md'].split(chr(10), 2)[-1])}</div>
{('<h3>二つの部品が使う Lib と、辞書と正規形の関係 ' + TAG['der'] + '</h3><p class="lead">勘定はデータの設定（体と素点）を除くと Lib 96 宣言（冪級数、記号の定義、シューア加群）で、組み合わせと整数環の上の線形代数が主。正規形を持つことの部品の重さは、標準データのテータ級数を θ の積に書き直す辞書（ヴェイユ表現、アデール、CM のテータ）から来る。辞書は正規形を使わない（<code>study/tools/e3_lib_inputs.py</code>）。</p><div class="md">' + md_block(c['e3lib_md'].split(chr(10), 2)[-1]) + '</div>') if c['e3lib_md'] else ''}
<h3>(2) 勘定の証明の依存 {TAG['der']}</h3>
<div class="md">{md_block(c['e3count_md'].split(chr(10), 2)[-1])}</div>
<h3>(1) 正規形を持つことの証明の依存 {TAG['der']}</h3>
<div class="md">{md_block(c['e3jsnf_md'].split(chr(10), 2)[-1]) if c['e3jsnf_md'] else '<p>この版では、評価の頂点が多変数の正規形を直接使う（上の表）。</p>'}</div>
</section>

<section id="dictionary"><h2>辞書の構造：標準データのテータ級数 ＝ θ の積 × 整な級数</h2>
<p class="lead">辞書 <code>exists_jetSeries_map_eq_thetaProd_pow_mul</code>（<code>Derivatives/Vacuum/StandardDataProducts.lean:478</code>）の証明の依存 {TAG['der']}（<code>study/tools/dictionary_structure.py</code>、図は <code>decl_graph.py</code>）。</p>
<ul class="how">
<li><b>証明本体の形</b>：標準データ f は「整な真空の平行移動」の p 整な一次結合なので、生成元についての帰納法で、「θ の積の N 乗の倍数（× 整な級数）」の加群 <code>thetaMultiples</code> に入ることを示す。生成元は、真空の展開で一つのベクトル F の平行移動の和に書き、F の平行移動ごとに、一つの曲線の整数性を当てる。</li>
<li><b>真空の展開</b>（<code>exists_isVacuumExpansion</code>、一番大きい部品）：(a) 長さが q₁ と p と素なタイトなフレームを作る（<code>exists_isTightFrame_coprime</code>、<code>ShortVectors</code>。1 の冪根と双対基底、跡の計算）。(b) フレームに沿って曲線の単項式の切断（θ、σ²、y·θ³ の積）を引き戻したものが、値が整なベクトル F のテータ関数になる（<code>exists_isResolutionProduct_of_isTightFrame</code>、<code>TightFrames</code>）。(c) フーリエ反転で、整な真空を F の平行移動の p 整な一次結合で書く（<code>exists_intVacuum_eq_sum_of_fourierRepresentatives</code>）。ここにヴェイユ表現の Lib（<code>AutomorphicTheory.Weil.MixedModel</code>・<code>Construction</code>）が集中する。</li>
<li><b>一つの曲線の整数性</b>（<code>mem_thetaMultiples_of_jetSeries_eq_prod</code> → <code>CMLattice.twistedTranslateThetaProdQuotient_spec</code>）：θ を δ 等分点で平行移動して δ̄z で見ると θ^N × 整な級数。Lib の CM の整数性（<code>AutomorphicTheory.ThetaFunction.CM.Integrality</code>）を使う。</li>
<li><b>テータ級数とテイラー級数</b>（<code>TightFrames</code> の「直線に沿った jet series」）：フォックの座標のテータ級数を、整関数のテイラー級数の積として読む。</li>
<li><b>定義が持ち込む分</b>：整な真空 <code>intVacuum</code> は尺度 <code>vacuumScale</code> を存在定理 <code>exists_mul_vacElem_integral_bounded</code> から choose して作るので、その証明が定義の閉包に入る（全部の辺で New 145・Lib 2336、定義の中の定理への辺を除くと New 32・Lib 338）。その存在定理自体も、タイトなフレームに沿った θ の積（<code>exists_isResolutionProduct_of_isTightFrame</code>）で示されている。</li>
</ul>
<div class="md">{md_block(c['dicstruct_md'].split(chr(10), 2)[-1]) if c['dicstruct_md'] else '<p>この版には辞書が無い。</p>'}</div>
<h3>辞書の証明の依存 {TAG['der']}</h3>
<div class="md">{md_block(c['dicproof_md'].split(chr(10), 2)[-1]) if c['dicproof_md'] else ''}</div>
</section>

<section id="nfto4"><h2>正規形から ④（付値 ≤ s_fin、鋭さ）へ</h2>
<p class="lead">④（<code>sharpnessVacuumScale_spec</code>）の証明の依存を、前の節と同じく、正規形にたどり着く議論とそれ以外の入力に分けた {TAG['der']}（<code>study/tools/nf_to_estimate.py</code>）。</p>
<div class="md">{md_block(c['nfto4_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="jet2bounds"><h2>jet の評価から上界・下界へ</h2>
<p class="lead">jet の四つの評価（節「jet の四つの評価の形」）から上界・下界の不等式を出す段（橋の段）{TAG['der']}（<code>study/tools/jet_to_bounds.py</code>）。橋の段は、上界（下界）の根の閉包のうち、jet の評価の頂点のどれかを使う宣言、つまり根から頂点への道の上にある宣言。評価の中身と、jet を通らない材料（シーソー、ポアンカレ級数、ひねりの選び方など）は箱として扱い、表の「ほかの材料」に、直接使う橋の外の New の定理の数だけを出す。図は、根（二重枠）から評価の頂点（丸）へ。</p>
<div class="md">{md_block(c['jet2bounds_md'].split(chr(10), 2)[-1])}</div>
</section>

<section id="arith"><h2>数論幾何はどこから届くか</h2>
<p class="lead">主定理の閉包から、良いひねりの存在の定理（<code>exists_isRegularFamily</code>）を取り除いてたどり直し、Lib の各フォルダにどれだけ届くかを数えた {TAG['der']}（<code>study/tools/lib_arith_reach.py</code>）。、ガロア表現・p 進ホッジ・p 進比較・スキームのコホモロジー・円分体・志村多様体の数論的な部分には、良いひねりの存在からしか届かない。</p>
<div class="md">{md_block(c['reach_md'])}</div>
</section>

<section id="choose"><h2>choose は構成的か</h2>
<p class="lead">定義の値の中で <code>choose</code> される存在定理の証明を、Lean の証明の項からたどって分類した {TAG['raw']}（<code>study/tools/choose_witness.lean</code>）。依存を大きく膨らませていた定義（grh の <code>besselForm</code>・<code>twistFactor</code>・<code>divisibilityError</code>・<code>filling</code> など）は、どれも値そのものは具体的に作られていて、重いのは性質の証明の方だった。書き換えの案は <code>study/notes/refactor-ideas.md</code> の案 1 {TAG['ai']}（記録だけ。実施しない）。</p>
<div class="md">{md_block(c['choose_md'])}</div>
<h3>choose の箇所ごと {TAG['raw']}</h3>
<div class="tool"><input type="search" id="q-choose" placeholder="定義・定理・分類で絞る" aria-label="choose を絞る"><span class="count" id="c-choose"></span></div>
<div class="tw"><table class="big" id="t-choose"><thead><tr><th>定義</th><th>選ばれる定理</th><th>定理の閉包</th><th>分類</th><th>分類（詳細）</th><th>経路</th><th>関数</th></tr></thead><tbody></tbody></table></div>
{'''<h3>choose されない「存在する」の主張 ''' + TAG['ai'] + '''</h3>
<p>上の表は、定義の中で choose される所だけ。定理の主張が ∃ の形で、使う側が <code>obtain</code> で取り出すだけのものは出てこない。その例が正規形の一変数 <code>CMLattice.exponentAtRoot_spec</code>（<code>Exponent.lean:702</code>）。主張は「ϖ、Ξ、W、λ が存在する」だが、本当に選んでいるのは ϖ（ϖ<sup>q<sub>p</sub>−1</sup> = −π<sub>p</sub>/b₁ の根を一つ。Lib の <code>scaledFormalSeries_spec</code>）だけで、Ξ = −g<sup>♭</sup>(ϖz)/c<sub>ϖ</sub>、W = exp(g<sup>♭</sup> − g)(ϖz)、λ（惰性では −1 × (q<sub>p</sub>g(z) − g(π<sub>p</sub>z))/π<sub>p</sub> の T<sup>p+1</sup> の係数）は ϖ から式で決まる。途中の補題も、上の多変数・③・④ の正規形も、全部 ∃ の形で積み重なる。値を定義に起こす案は <code>study/notes/refactor-ideas.md</code> の「案 1 への追記 2」（記録だけ。実施しない）。</p>
''' if c['edition'] == 'grh' else ''}
</section>

<section id="editions"><h2>二つの版の主張の比べ</h2>
<p class="lead">grh と grh-二つの版は独立した書き直しで、Lib も中身まで同じファイルは無い。Lib の同じ名前の宣言の約 7 割は、主張が同じ（名前空間の修飾とインスタンス引数を除けば）。</p>
<div class="md">{md_block(c['fp_md'].split(chr(10), 3)[-1])}</div>
</section>

<section id="moved"><h2>文書から移したコードの分析</h2>
<p class="lead">古い数学の文書（<code>study/notes/archive/mainineq-grh.pdf</code>、<code>study/notes/archive/outline-jet.pdf</code>。いまの文書 <code>mainproof.pdf</code> の前のもの）にあった Lean のコードの分析（依存の閉包、フォルダの集計、各部の Lean での場所の表）を移したもの {TAG['der']}{TAG['ai']}。両版を並べた表が多いので、二つの版のページで同じ内容。元の文面は <code>study/notes/code-analysis.md</code>。</p>
<div class="md">{md_block(c['moved_md'].split(chr(10), 3)[-1])}</div>
</section>

<section id="top"><h2>主定理から下る</h2>
<p class="lead">主定理 <code>New.grh</code> から、直接使うものを一段ずつ開く {TAG['der']}。▸ を押すと、その下に直接使うものが出る。ファイルとディレクトリは、宣言の辺をまとめた辺でたどる（数はまとめた宣言の辺の本数）。「上にも出る」は、根からもっと近い所にも現れるもの。</p>
<div class="tabs" role="tablist">
<button role="tab" class="tab" data-level="decl" aria-selected="true">宣言</button>
<button role="tab" class="tab" data-level="mod" aria-selected="false">ファイル</button>
<button role="tab" class="tab" data-level="fol" aria-selected="false">ディレクトリ</button>
<input type="search" id="root-name" list="root-list" placeholder="根にする宣言・ファイル・フォルダの名前" aria-label="根にする名前" style="flex:1 1 260px">
<datalist id="root-list"></datalist>
<button class="tab" id="root-reset">主定理に戻す</button>
<label class="chk"><input type="checkbox" id="only-new" checked> New と Main だけ（Lib を出さない）</label>
<label class="chk"><input type="checkbox" id="hide-inst" checked> instance を出さない</label>
</div>
<div class="tree" id="tree"></div>
</section>

<section id="cites"><h2>引用数と背骨</h2>
<p class="lead">宣言ごとに、それを直接使う宣言の数（主張で使うか、証明で使うか）と、推移的に依存する宣言の数 {TAG['der']}。全部の宣言の値は「宣言の表」で並べ替えられる。</p>
<div class="md">{md_block(c['cites_md'].split('\n', 3)[-1])}</div>
</section>

<section id="decls"><h2>宣言の表</h2>
<p class="lead">自動生成を親に寄せた全宣言。名前・モジュール・種類は {TAG['raw']}、距離・支配・高さは {TAG['der']}、概念は {TAG['ai']}（定義）と {TAG['der']}（定理など。決め方の欄）。</p>
<div class="tool"><input type="search" id="q-decls" placeholder="名前・モジュール・概念で絞る（空白区切りで AND）" aria-label="宣言を絞る">
<select id="f-decls" aria-label="範囲"><option value="">全部</option><option value="New">New と Main</option><option value="Lib">Lib</option><option value="out">閉包の外</option></select>
<select id="s-decls" aria-label="並べ方"><option value="">名前の順</option><option value="13">直接使う宣言の多い順</option><option value="16">推移的に依存する宣言の多い順</option><option value="5">根から近い順</option></select>
<span class="count" id="c-decls"></span></div>
<div class="tw"><table class="big" id="t-decls"><thead><tr>
<th>名前 {TAG['raw']}</th><th>モジュール {TAG['raw']}</th><th>種類 {TAG['raw']}</th><th>行 {TAG['raw']}</th><th>根からの距離 {TAG['der']}</th>
<th>直接使う宣言 {TAG['der']}</th><th>うち主張で</th><th>うち証明で</th><th>推移的に依存 {TAG['der']}</th>
<th>New の直接の支配者 {TAG['der']}</th><th>支配する New の宣言 {TAG['der']}</th><th>高さ {TAG['der']}</th><th>概念 {TAG['ai']}/{TAG['der']}</th><th>小概念</th><th>決め方</th><th>枝 {TAG['der']}</th>
</tr></thead><tbody></tbody></table></div>
</section>

<section id="defs"><h2>定義の読み札</h2>
<p class="lead">instance を除く定義の、型（整形）と docstring {TAG['raw']}、エージェントの分類 {TAG['ai']}。概念の木の材料。</p>
<div class="tool"><input type="search" id="q-defs" placeholder="名前・型・docstring・概念で絞る" aria-label="定義を絞る">
<select id="f-defs" aria-label="範囲"><option value="">全部</option><option value="New">New</option><option value="Lib">Lib</option><option value="guess">エージェントが「推測」としたもの</option></select>
<span class="count" id="c-defs"></span></div>
<div class="tw"><table class="big" id="t-defs"><thead><tr>
<th>名前 {TAG['raw']}</th><th>モジュール {TAG['raw']}</th><th>型 {TAG['raw']}</th><th>docstring {TAG['raw']}</th><th>概念 {TAG['ai']}</th><th>小概念 {TAG['ai']}</th><th>確かさ {TAG['ai']}</th><th>注 {TAG['ai']}</th>
</tr></thead><tbody></tbody></table></div>
</section>

<section id="modules"><h2>モジュールと import</h2>
<p class="lead">モジュールごとの宣言の数 {TAG['der']}、直接の import と、その分類 {TAG['der']}（材料 {TAG['raw']}）。</p>
<div class="tool"><input type="search" id="q-mods" placeholder="モジュール名で絞る" aria-label="モジュールを絞る"><span class="count" id="c-mods"></span></div>
<div class="tw"><table class="big num" id="t-mods"><thead><tr>
<th>モジュール</th><th>フォルダ</th><th>宣言</th><th>閉包に入る</th><th>import する</th><th>import される</th><th>直接使う</th><th>経由で要る</th><th>要らない候補</th>
</tr></thead><tbody></tbody></table></div>
<h3>直接の import {TAG['der']}</h3>
<div class="tool"><input type="search" id="q-imps" placeholder="モジュール名で絞る" aria-label="import を絞る">
<select id="f-imps" aria-label="分類"><option value="">全部</option><option>直接使う</option><option>経由で要る</option><option>要らない候補</option></select>
<span class="count" id="c-imps"></span></div>
<div class="tw"><table class="big" id="t-imps"><thead><tr><th>import する側</th><th>import される側</th><th>分類</th><th>宣言の辺</th></tr></thead><tbody></tbody></table></div>
</section>

<section id="sources"><h2>材料と道具</h2>
<ul>
<li>{TAG['raw']} <code>study/data/{c['edition']}/decls.*.tsv</code>（<code>study/tools/dump_decls.lean</code>）、<code>defs.tsv</code>（<code>extract_defs.lean</code>）、<code>study/data/axioms-{c['edition']}.txt</code>、<code>build-{c['edition']}.log</code></li>
<li>{TAG['der']} 2026-11-28 に加えた調査：<code>study/data/parts/</code>（<code>parts_assign.py</code>・<code>step_owners.py</code>）、<code>study/data/{c['edition']}/main-term-frontier.md</code>（<code>common_frontier.py</code>）、<code>study/data/jet-estimates-shape-*.md</code>（<code>dg.py shape</code>）、<code>bound-composition*.md</code>（<code>bound_composition.py</code>）、<code>study/data/lib-arith-reach.txt</code>（<code>lib_arith_reach.py</code>）、<code>study/data/choose/</code>（<code>choose_witness.lean</code>・<code>choose_summary.py</code>）、<code>study/data/editions/</code>（<code>type_fingerprints.lean</code>・<code>compare_fingerprints.py</code>）。一回限りの調査のスクリプトは <code>study/tools/adhoc/</code></li>
<li>{TAG['der']} <code>summary.md</code>・<code>decls.closure.tsv</code>（<code>summarize_decls.py</code>）、<code>new-graph.md</code>・<code>decls.domtree.tsv</code>（<code>graph_new.py</code>）、<code>deps-levels.*</code>（<code>deps_levels.py</code>）、<code>concept/tree.*</code>（<code>concept_tree.py</code>）</li>
<li>{TAG['ai']} <code>concept/agent/</code>（エージェントの分類 CSV と概念の一覧）</li>
<li>{TAG['ai']} 調査の要約 <code>study/notes/findings-grh-compact.md</code>、Lean のコードの整理の案（記録だけ。実施しない）<code>study/notes/refactor-ideas.md</code></li>
<li>このページ：<code>study/tools/build_html.py</code> で作り直せる</li>
</ul>
</section>
</main></div>
<script src="https://cdnjs.cloudflare.com/ajax/libs/mermaid/10.9.1/mermaid.min.js"></script>
<script>
try {{ mermaid.initialize({{ startOnLoad: true, securityLevel: "loose", theme: (matchMedia("(prefers-color-scheme: dark)").matches && document.documentElement.dataset.theme !== "light") || document.documentElement.dataset.theme === "dark" ? "dark" : "neutral", flowchart: {{ htmlLabels: true }} }}); }} catch (e) {{}}
</script>
<script>
document.querySelectorAll("details.bg").forEach(d => d.addEventListener("toggle", async () => {{
  const pre = d.querySelector("pre.mermaid-lazy"); if (!d.open || !pre || pre.dataset.done) return;
  pre.dataset.done = "1"; pre.classList.add("mermaid");
  try {{ await mermaid.run({{ nodes: [pre] }}); }} catch (e) {{ pre.textContent = "図を描けなかった：" + e; }}
}}));
</script>
<script>
const LIMIT = 300;
function esc(s) {{ return String(s ?? "").replace(/[&<>"]/g, c => ({{"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;"}})[c]); }}
async function load(name) {{ try {{ return JSON.parse(document.getElementById("d-" + name.replace(".json", "")).textContent); }} catch (e) {{ return null; }} }}
function setup(id, data, keyFn, filterFn, rowFn) {{
  const q = document.getElementById("q-" + id), f = document.getElementById("f-" + id), so = document.getElementById("s-" + id);
  const tb = document.querySelector("#t-" + id + " tbody"), cnt = document.getElementById("c-" + id);
  if (!data) {{ cnt.textContent = "データを読めなかった"; return; }}
  const keys = data.map(r => keyFn(r).toLowerCase());
  function draw() {{
    const terms = (q.value || "").toLowerCase().split(/\\s+/).filter(Boolean);
    let order = data.map((_, i) => i);
    if (so && so.value) {{ const c = +so.value; const num = v => (v === "" || v == null) ? Infinity : +v;
      order.sort((a, b) => c === 5 ? num(data[a][c]) - num(data[b][c]) : (+(data[b][c] || 0)) - (+(data[a][c] || 0))); }}
    const fv = f ? f.value : "";
    const out = [];
    let n = 0;
    for (const i of order) {{
      if (fv && !filterFn(data[i], fv)) continue;
      if (terms.length && !terms.every(t => keys[i].includes(t))) continue;
      n++;
      if (out.length < LIMIT) out.push(rowFn(data[i]));
    }}
    tb.innerHTML = out.join("");
    cnt.textContent = n.toLocaleString() + " 件" + (n > LIMIT ? "（先頭 " + LIMIT + " 件を表示）" : "");
  }}
  q.addEventListener("input", draw); if (f) f.addEventListener("change", draw); if (so) so.addEventListener("change", draw); draw();
}}
const isNew = m => m.startsWith("New") || m === "Main" || m === "Statements";
(async () => {{
  const decls = await load("decls.json");
  setup("decls", decls, r => r[0] + " " + r[1] + " " + r[9] + " " + r[10],
    (r, v) => v === "out" ? r[5] === "" : (v === "New" ? isNew(r[1]) : !isNew(r[1])),
    r => `<tr><td><code>${{esc(r[0])}}</code></td><td>${{esc(r[1])}}</td><td>${{esc(r[2])}}</td><td class="r">${{esc(r[3])}}</td><td class="r">${{esc(r[5])}}</td><td class="r">${{esc(r[13])}}</td><td class="r">${{esc(r[14])}}</td><td class="r">${{esc(r[15])}}</td><td class="r">${{esc(r[16])}}</td><td><code>${{esc(r[6])}}</code></td><td class="r">${{esc(r[7])}}</td><td class="r">${{esc(r[8])}}</td><td>${{esc(r[9])}}</td><td>${{esc(r[10])}}</td><td>${{esc(r[11])}}</td><td>${{esc(r[12])}}</td></tr>`);
  const defs = await load("defs.json");
  setup("defs", defs, r => r[0] + " " + r[1] + " " + r[4] + " " + r[5] + " " + r[6] + " " + r[7],
    (r, v) => v === "guess" ? r[8] === "推測" : (v === "New" ? isNew(r[1]) : !isNew(r[1])),
    r => `<tr><td><code>${{esc(r[0])}}</code></td><td>${{esc(r[1])}}</td><td class="t">${{esc(r[5])}}</td><td class="d">${{esc(r[4])}}</td><td>${{esc(r[6])}}</td><td>${{esc(r[7])}}</td><td>${{esc(r[8])}}</td><td>${{esc(r[9])}}</td></tr>`);
  const steps = await load("steps.json");
  if (steps) setup("steps", steps, r => r.join(" "),
    (r, v) => v === "共通" ? r[3] === "共通" : r[3] === v,
    r => `<tr><td><code>${{esc(r[0])}}</code></td><td>${{esc(r[1])}}</td><td>${{esc(r[2])}}</td><td>${{esc(r[3])}}</td><td>${{esc(r[4])}}</td><td>${{esc(r[5])}}</td></tr>`);
  const chs = await load("choose.json");
  if (chs) setup("choose", chs, r => r.join(" "), null,
    r => `<tr><td><code>${{esc(r[0])}}</code></td><td><code>${{esc(r[1])}}</code></td><td class="r">${{esc(r[2])}}</td><td>${{esc(r[3])}}</td><td>${{esc(r[4])}}</td><td class="d">${{esc(r[5])}}</td><td>${{esc(r[6])}}</td></tr>`);
  const mods = await load("modules.json");
  setup("mods", mods, r => r[0], null,
    r => `<tr><td><code>${{esc(r[0])}}</code></td><td>${{esc(r[1])}}</td>` + r.slice(2).map(x => `<td>${{esc(x)}}</td>`).join("") + "</tr>");
  const TD = await load("topdown.json");
  if (TD) {{
    const dinfo = new Map(); if (decls) for (const r of decls) dinfo.set(r[0], r);
    const inst = new Set(); if (decls) for (const r of decls) if (/^inst/.test(r[0].split(".").pop())) inst.add(r[0]);
    const treeEl = document.getElementById("tree");
    const onlyNew = document.getElementById("only-new"), hideInst = document.getElementById("hide-inst");
    let level = "decl";
    let customRoot = null;
    const rootIn = document.getElementById("root-name"), rootList = document.getElementById("root-list");
    const nameIndex = {{ decl: new Map(TD.decl_nodes.map((n, i) => [n[0], i])), mod: new Map(TD.mod_nodes.map((n, i) => [n[0], i])), fol: new Map(TD.fol_nodes.map((n, i) => [n[0], i])) }};
    function fillList() {{ const src = level === "decl" ? TD.decl_nodes.filter(n => isNewName(n[1])) : level === "mod" ? TD.mod_nodes : TD.fol_nodes;
      rootList.innerHTML = src.slice(0, 4000).map(n => `<option value="${{esc(n[0])}}">`).join(""); }}
    const isNewName = m => m.startsWith("New") || m === "Main" || m === "Statements";
    const L = {{
      decl: {{
        roots: () => TD.decl_roots,
        label: i => {{ const n = TD.decl_nodes[i], d = dinfo.get(n[0]) || [];
          return `<span class="k">${{esc(n[2])}}</span><code>${{esc(n[0])}}</code><span class="meta">${{esc(n[1])}}・距離 ${{n[3]}}・使われる ${{n[4]}}・依存される ${{n[5]}}${{d[7] ? "・支配 " + d[7] : ""}}</span>`; }},
        kids: i => TD.decl_succ[i].filter(j => {{ const n = TD.decl_nodes[j];
            return (!onlyNew.checked || isNewName(n[1])) && (!hideInst.checked || !inst.has(n[0])); }})
          .sort((a, b) => (TD.decl_nodes[a][3] - TD.decl_nodes[b][3]) || (TD.decl_nodes[b][5] - TD.decl_nodes[a][5])),
        dist: i => TD.decl_nodes[i][3], weight: () => "" }},
      mod: {{
        roots: () => [TD.mod_root],
        label: i => {{ const n = TD.mod_nodes[i]; return `<code>${{esc(n[0])}}</code><span class="meta">宣言 ${{n[1]}}・距離 ${{n[2]}}</span>`; }},
        kids: i => TD.mod_succ[i].filter(([j]) => !onlyNew.checked || isNewName(TD.mod_nodes[j][0])).map(([j, w]) => j),
        weightOf: (i, j) => (TD.mod_succ[i].find(x => x[0] === j) || [0, 0])[1],
        dist: i => TD.mod_nodes[i][2] }},
      fol: {{
        roots: () => [TD.fol_root],
        label: i => {{ const n = TD.fol_nodes[i]; return `<code>${{esc(n[0])}}</code><span class="meta">宣言 ${{n[1]}}・距離 ${{n[2]}}</span>`; }},
        kids: i => TD.fol_succ[i].filter(([j]) => !onlyNew.checked || isNewName(TD.fol_nodes[j][0])).map(([j, w]) => j),
        weightOf: (i, j) => (TD.fol_succ[i].find(x => x[0] === j) || [0, 0])[1],
        dist: i => TD.fol_nodes[i][2] }},
    }};
    function li(i, parent) {{
      const S = L[level], k = S.kids(i);
      const w = parent != null && S.weightOf ? `<span class="meta">← 宣言の辺 ${{S.weightOf(parent, i)}}</span>` : "";
      const seen = parent != null && S.dist(i) <= S.dist(parent) ? '<span class="seen">上にも出る</span>' : "";
      return `<li data-i="${{i}}"><button class="tg" aria-expanded="false" aria-label="開く" ${{k.length ? "" : "disabled"}}>${{k.length ? "▸" : "・"}}</button>${{S.label(i)}}${{w}}${{seen}}</li>`;
    }}
    function draw() {{
      const S = L[level];
      const roots = customRoot != null ? [customRoot] : S.roots();
      treeEl.innerHTML = "<ul>" + roots.map(i => li(i, null)).join("") + "</ul>";
      // 根は一段開いておく
      treeEl.querySelectorAll(":scope > ul > li > .tg").forEach(b => {{ if (!b.disabled) toggle(b); }});
    }}
    function toggle(btn) {{
      const item = btn.parentElement, i = +item.dataset.i, open = btn.getAttribute("aria-expanded") === "true";
      if (open) {{ item.querySelector(":scope > ul")?.remove(); btn.setAttribute("aria-expanded", "false"); btn.textContent = "▸"; return; }}
      const ks = L[level].kids(i);
      const ul = document.createElement("ul");
      ul.innerHTML = ks.slice(0, 400).map(j => li(j, i)).join("") + (ks.length > 400 ? `<li class="meta">ほか ${{ks.length - 400}}</li>` : "");
      item.appendChild(ul); btn.setAttribute("aria-expanded", "true"); btn.textContent = "▾";
    }}
    treeEl.addEventListener("click", e => {{ const b = e.target.closest(".tg"); if (b && !b.disabled) toggle(b); }});
    document.querySelectorAll(".tab").forEach(t => t.addEventListener("click", () => {{
      document.querySelectorAll(".tab").forEach(x => x.setAttribute("aria-selected", String(x === t)));
      level = t.dataset.level; customRoot = null; rootIn.value = ""; fillList(); draw(); }}));
    onlyNew.addEventListener("change", draw); hideInst.addEventListener("change", draw);
    rootIn.addEventListener("change", () => {{ const i = nameIndex[level].get(rootIn.value.trim());
      if (i != null) {{ customRoot = i; draw(); }} }});
    document.getElementById("root-reset").addEventListener("click", () => {{ customRoot = null; rootIn.value = ""; draw(); }});
    fillList();
    draw();
  }}
  const imps = await load("imports.json");
  setup("imps", imps, r => r.from + " " + r.to, (r, v) => r.kind === v,
    r => `<tr><td><code>${{esc(r.from)}}</code></td><td><code>${{esc(r.to)}}</code></td><td>${{esc(r.kind)}}</td><td>${{esc(r.decl_edges)}}</td></tr>`);
}})();
</script>
"""


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
