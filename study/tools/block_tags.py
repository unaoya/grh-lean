#!/usr/bin/env python3
"""文書（TeX）のブロックに付けたタグを読み、台帳を作り、検査する。

タグは、TeX の注釈の行で書く（PDF にもサイトにも出ない）。ブロックの頭と終わりに置く：

    %% BLOCK id=K3QF kind=interp role=main topic=short-rows-cancel
    %%   lean=chainReciprocalLogBound_add_sum_le uses=A7M2,Q9XD
    %%   basis=lean-statement collated=snap-20261205-1
    \\begin{interpretation}[…]\\label{int:…} … \\end{interpretation}
    %% END K3QF

欄（key=value。値を並べる時はコンマ。空白を入れない）：
  id       変わらない記号（4 文字。番号・置き場所・題が変わっても同じ。`new-id` で作る）
  kind     def / thm（定理・補題・命題・系）/ proof / interp（解釈）/ remark（Lean の事実の補足）/
           prose（地の文のひとまとまり）/ table / figure / box（確かさの箱など）/ link（つなぎ・道案内）
  role     main（その事柄の、詳しい説明の置き場所）/ summary（要約。main を指す）/ pointer（参照だけ）
           kind が def・thm・proof の時は、省いてよい
  topic    事柄（語彙は study/notes/doc-topics.tsv。コンマで複数）
  lean     触れている Lean の宣言（最後の成分の名前でよい。コンマで複数）
  uses     依存するブロックの id（コンマで複数）
  basis    lean-statement（主張を読んだ）/ lean-proof（証明を読んだ）/ lean-run（Lean を動かした）/
           hand-calc（手の計算）/ reading（読み・見立て）/ guess（推測）/
           report（調査・作業の担当の報告による。書き手は Lean を読んでいない）
  collated 最後に Lean と照らした印

使い方：
  block_tags.py index <tex>... [--out 台帳.tsv]         台帳（TSV）を作る
  block_tags.py check <tex>... [--version grh-snapshot] [--topics study/notes/doc-topics.tsv]
                               [--changed <印のフォルダ>/statement-changed.tsv] [--lines 行-行 ...]
      検査：(1) id の重複、頭と終わりの対応 (2) 欄の値 (3) 同じ事柄の role=main が二つ以上
            (4) 語彙に無い事柄 (5) uses の行き先 (6) lean の名前が版に在るか
            (7) 主張が変わった宣言に触れているブロック (8) タグの付いていない環境
            (9) 手で書いた章・節の番号（「3 章」「5.2 節」など。\\ref で引くべきもの）
            (10) どのブロックにも入っていない本文の行（タグを付け始めた文書では、0 でなければならない。
                 見出しの行と空行のほかは、全部、どれか一つのブロックに入る。入れ子は不可）
      --lines を渡すと、(10) は、その行の範囲（両端を含む。いくつでも）の中だけを数える。
      タグを付け終えた範囲だけを確かめる時に使う。
  block_tags.py new-id <tex>... [-n 個数]                まだ使っていない id を出す
  block_tags.py topics <tex>...                         事柄ごとに、ブロックを並べる（重複を見る）
  block_tags.py brefs <tex>...                          ブロックの id で引く参照（\\bref{ID}）の表を作る
      文書ごとに、隣に <文書>.brefs.tex を書く（作られるファイル。手で直さない）。文書の前文が、それを読む。
      渡した文書の全部のブロックが、どの文書からも引ける。出る文字は：
      ID には、見出しのラベル（sec:… など）も書ける（章・節の全体を指す時）。
        同じ文書の中：「定理~\\ref{ラベル}」の形（番号は TeX が付ける）。ラベルの無いブロックは、節の \\ref か、節の題
        別の文書：「『文書の題』の章『…』の定理『題』」の形（番号は書かない。題で指す）
      サイト（tex_to_html.py）は、同じ表を使い、別の文書への参照を、そのブロックの在るページへのリンクにする。
      \\brefs{ID} は、別の文書を指す時の短い形（文書の題を省く。文の中で、文書を先に名指ししてある時に使う）。
      check は、(11) \\bref の行き先が在るか、も見る。ブロックを足した・動かした・題を変えた後は、brefs を回し直す。
"""
import argparse
import collections
import csv
import hashlib
import os
import re
import sys

KINDS = {"def", "thm", "proof", "interp", "remark", "prose", "table", "figure", "box", "link"}
ROLES = {"main", "summary", "pointer", ""}
BASES = {"lean-statement", "lean-proof", "lean-run", "hand-calc", "reading", "guess", "report", ""}
ENV_KIND = {"definition": "def", "theorem": "thm", "lemma": "thm", "proposition": "thm", "corollary": "thm",
            "interpretation": "interp", "remark": "remark", "proof": "proof"}
# 題（[…]）を取らない環境（[…] が、題でなく、組版の選択肢であるもの）
UNTITLED_ENVS = {"enumerate", "itemize", "description", "tabular", "tabularx", "center", "figure", "table",
                 "align", "align*", "equation", "tikzpicture", "minipage", "Verbatim", "BVerbatim", "tcolorbox"}
# 検査 (8) で数える環境（行の頭の \begin{…}）。証明も、ブロックに入っていなければならない
ENV_BEGIN = re.compile(r"\\begin\{(" + "|".join(ENV_KIND) + r")\}")
ALPHABET = "0123456789ABCDEFGHJKLMNPQRSTUVWXYZ"   # I と O は使わない
HEAD = re.compile(r"^%% BLOCK\b(.*)$")
CONT = re.compile(r"^%%\s{2,}(\S.*)$")
END = re.compile(r"^%% END\s+(\S+)\s*$")
SECT = re.compile(r"^\\(section|subsection|subsubsection)\*?\{")
ENV_NAME = {"definition": "定義", "theorem": "定理", "lemma": "補題", "proposition": "命題", "corollary": "系",
            "interpretation": "解釈", "remark": "注意", "example": "例", "question": "問い", "observation": "観察"}
BREF = re.compile(r"\\brefs?\{([^}]*)\}")


def fields(text):
    d = {}
    for m in re.finditer(r"(\w[\w-]*)=(\S*)", text):
        d[m.group(1)] = m.group(2)
    return d


def braced(s, i):
    """s[i] == '{' から、対応する '}' までの中身。"""
    depth, j = 0, i
    while j < len(s):
        if s[j] == "{" and (j == 0 or s[j - 1] != "\\"):
            depth += 1
        elif s[j] == "}" and s[j - 1] != "\\":
            depth -= 1
            if depth == 0:
                return s[i + 1:j]
        j += 1
    return s[i + 1:]


def parse(path):
    """ブロックの一覧と、問題の一覧を返す。"""
    lines = open(path, encoding="utf-8").read().split("\n")
    blocks, problems, sec, cur = [], [], ["", "", ""], None
    seclab, last_label = ["", "", ""], ""
    i = 0
    while i < len(lines):
        ln = lines[i]
        m = SECT.match(ln)
        if m:
            lvl = ["section", "subsection", "subsubsection"].index(m.group(1))
            sec[lvl] = braced(ln, ln.index("{"))
            # 見出しのラベル：同じ行か、次の行に在るもの
            lm = re.search(r"\\label\{([^}]*)\}", ln) or (re.match(r"\s*\\label\{([^}]*)\}", lines[i + 1]) if i + 1 < len(lines) else None)
            seclab[lvl] = lm.group(1) if lm else ""
            for k in range(lvl + 1, 3):
                sec[k] = ""
                seclab[k] = ""
        m = HEAD.match(ln)
        if m:
            text, j = m.group(1), i + 1
            while j < len(lines) and CONT.match(lines[j]):
                text += " " + CONT.match(lines[j]).group(1)
                j += 1
            f = fields(text)
            if cur is not None:
                problems.append(f"{path}:{i + 1}: ブロック {cur['id']} が閉じる前に、次のブロックが始まった（入れ子は不可）")
            cur = {"id": f.get("id", ""), "kind": f.get("kind", ""), "role": f.get("role", ""),
                   "topic": f.get("topic", ""), "lean": f.get("lean", ""), "uses": f.get("uses", ""),
                   "basis": f.get("basis", ""), "collated": f.get("collated", ""),
                   "file": os.path.basename(path), "line": i + 1, "end": 0, "section": " / ".join(x for x in sec if x),
                   "label": "", "title": "", "body": [],
                   "sec_top": sec[0], "sec_in": next((x for x in reversed(sec) if x), ""),
                   "seclabel": next((x for x, t in zip(reversed(seclab), reversed(sec)) if t), ""),
                   "anchor": last_label, "env": ""}
            for k in f:
                if k not in cur:
                    problems.append(f"{path}:{i + 1}: 知らない欄 {k}")
            i = j
            continue
        m = END.match(ln)
        if m:
            if cur is None:
                problems.append(f"{path}:{i + 1}: 頭の無い END {m.group(1)}")
            else:
                if m.group(1) != cur["id"]:
                    problems.append(f"{path}:{i + 1}: END {m.group(1)} が、頭の id {cur['id']} と違う")
                cur["end"] = i + 1
                body = "\n".join(cur.pop("body"))
                lab = re.search(r"\\label\{([^}]*)\}", body)
                cur["label"] = lab.group(1) if lab else ""
                if lab:
                    cur["anchor"] = lab.group(1)
                ev = re.search(r"\\begin\{(" + "|".join(ENV_NAME) + r")\}", body)
                cur["env"] = ev.group(1) if ev else ""
                t = next((x for x in re.finditer(r"\\begin\{([\w*]+)\}\[", body) if x.group(1) not in UNTITLED_ENVS), None)
                if t:
                    cur["title"] = braced("{" + body[t.end():].split("\n")[0].replace("]", "}", 1), 0)[:60]
                cur["leanrefs"] = sorted(set(re.findall(r"\\lean(?:br|h)?\{([^}]*)\}", body)))
                cur["chars"] = len(body)
                blocks.append(cur)
                cur = None
            i += 1
            continue
        if cur is not None:
            cur["body"].append(ln)
        if not ln.startswith("%"):
            for lm in re.finditer(r"\\label\{([^}]*)\}", ln):
                last_label = lm.group(1)
        i += 1
    if cur is not None:
        problems.append(f"{path}:{cur['line']}: ブロック {cur['id']} が閉じていない")
    return blocks, problems, lines


def untagged_envs(lines, blocks):
    """タグの付いていない環境（定義・定理・解釈・注意・証明）の行。"""
    spans = [(b["line"], b["end"]) for b in blocks]
    out = []
    for n, ln in enumerate(lines, 1):
        m = ENV_BEGIN.match(ln)
        if m and not any(a <= n <= e for a, e in spans):
            out.append((n, ln[:70]))
    return out


def outside_lines(lines, blocks):
    """本文（\\begin{document} から \\end{document}）のうち、どのブロックにも入っていない行。
    見出し（\\section など）、\\appendix、\\maketitle、\\tableofcontents、空行、注釈だけの行は、数えない。"""
    spans = [(b["line"], b["end"]) for b in blocks]
    try:
        a = next(i for i, ln in enumerate(lines, 1) if ln.startswith("\\begin{document}"))
        z = next(i for i, ln in enumerate(lines, 1) if ln.startswith("\\end{document}"))
    except StopIteration:
        a, z = 0, len(lines) + 1
    skip = re.compile(r"^\s*$|^\s*%|^\\(section|subsection|subsubsection|appendix|maketitle|tableofcontents|part|newpage|clearpage|linenumbers|nolinenumbers)\b")
    out = []
    for n, ln in enumerate(lines, 1):
        if a < n < z and not skip.match(ln) and not any(x <= n <= e for x, e in spans):
            out.append((n, ln[:60]))
    return out


def lean_names(version):
    names = set()
    src = os.path.join(version, "src")
    pat = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:private |protected |noncomputable |public )*"
                     r"(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque)\s+([^\s:({\[]+)")
    for root, _, files in os.walk(src):
        for fn in files:
            if fn.endswith(".lean"):
                for ln in open(os.path.join(root, fn), encoding="utf-8", errors="replace"):
                    m = pat.match(ln)
                    if m:
                        names.add(m.group(1).split(".")[-1])
    return names


def new_ids(used, n, seed):
    out, k = [], 0
    while len(out) < n:
        h = hashlib.sha256(f"{seed}-{k}".encode()).digest()
        cand = "".join(ALPHABET[b % len(ALPHABET)] for b in h[:4])
        k += 1
        if cand not in used and cand not in out and not cand.isdigit():
            out.append(cand)
    return out


def doc_title(path):
    """文書の題（\\title の、最初の改行より前）。"""
    src = open(path, encoding="utf-8").read()
    m = re.search(r"\\title\{", src)
    if not m:
        return os.path.splitext(os.path.basename(path))[0]
    return re.split(r"\\\\", braced(src, m.end() - 1))[0].strip()


def sections(path):
    """ラベルの付いた見出しの一覧（ブロックと同じ形の辞書。kind は section。id はラベル）。"""
    lines = open(path, encoding="utf-8").read().split("\n")
    sec, out = ["", "", ""], []
    for i, ln in enumerate(lines):
        m = SECT.match(ln)
        if not m:
            continue
        lvl = ["section", "subsection", "subsubsection"].index(m.group(1))
        sec[lvl] = braced(ln, ln.index("{"))
        for k in range(lvl + 1, 3):
            sec[k] = ""
        labs = re.findall(r"\\label\{([^}]*)\}", ln + (lines[i + 1] if i + 1 < len(lines) and lines[i + 1].lstrip().startswith("\\label") else ""))
        for lab in labs:
            out.append({"id": lab, "kind": "section", "label": lab, "anchor": lab, "seclabel": lab, "title": "", "env": "",
                        "sec_top": sec[0], "sec_in": sec[lvl], "file": os.path.basename(path), "line": i + 1})
    return out


def bref_text(b, same, title, short=False):
    """\\bref{ID} の出す文字（TeX）。same：引く側と同じ文書か。title：ブロックの在る文書の題。"""
    name = ENV_NAME.get(b["env"], "") if b["kind"] in ("def", "thm", "interp", "remark") else \
        {"figure": "図", "table": "表"}.get(b["kind"], "")
    if same and b["kind"] == "section":
        return "\\ref{" + b["label"] + "}"
    if same:
        lab = b["label"]
        if lab and b["kind"] != "proof":
            if lab.startswith("eq:"):
                return "式~\\eqref{" + lab + "}"
            if lab.startswith("sec:") or lab.startswith("part:") or lab.startswith("app:"):
                return "\\ref{" + lab + "}"
            if lab.startswith("fig:"):
                name = "図"
            elif lab.startswith("tab:"):
                name = "表"
            return (name + "~" if name else "") + "\\ref{" + lab + "}"
        if b["seclabel"]:
            return "\\ref{" + b["seclabel"] + "}"
        return "節「" + b["sec_in"] + "」" if b["sec_in"] else "（" + b["id"] + "）"
    t = "" if short else "「" + title + "」"
    if b["sec_top"]:
        t += ("の" if t else "") + ("" if b["sec_top"].startswith("付録") or b["sec_top"] == "この文書について" or "前置き" in b["sec_top"] else "章") + "「" + b["sec_top"] + "」"
    if b["title"] and name:
        t += "の" + name + "「" + b["title"] + "」"
    elif b["sec_in"] and b["sec_in"] != b["sec_top"]:
        t += "の節「" + b["sec_in"] + "」"
    return t


def bref_table(paths):
    """{id: (ブロック, 文書のファイル名, 文書の題)}。"""
    tab = {}
    for p in paths:
        title = doc_title(p)
        for b in sections(p) + parse(p)[0]:
            tab[b["id"]] = (b, os.path.basename(p), title)
    return tab


def write_brefs(paths):
    tab = bref_table(paths)
    for p in paths:
        me = os.path.basename(p)
        out = os.path.splitext(p)[0] + ".brefs.tex"
        with open(out, "w", encoding="utf-8") as f:
            f.write("% 作られるファイル（block_tags.py brefs）。手で直さない。\\bref{ID} の出す文字の表\n\\makeatletter\n")
            for i in sorted(tab):
                b, doc, title = tab[i]
                f.write("\\@namedef{bref@" + i + "}{" + bref_text(b, doc == me, title) + "}\n")
                if doc != me:   # \brefs：文書の題を省いた短い形（文の中で、文書を先に名指ししてある時に使う）
                    f.write("\\@namedef{brefs@" + i + "}{" + bref_text(b, False, title, short=True) + "}\n")
            f.write("\\makeatother\n")
        print(f"参照の表：{out}（ブロックと見出し {len(tab)}）")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["index", "check", "new-id", "topics", "brefs"])
    ap.add_argument("tex", nargs="+")
    ap.add_argument("--out")
    ap.add_argument("--version")
    ap.add_argument("--topics", default="study/notes/doc-topics.tsv")
    ap.add_argument("--changed")
    ap.add_argument("-n", type=int, default=10)
    ap.add_argument("--lines", nargs="+", default=[], help="(10) を数える行の範囲（例：79-127 150-1515）")
    a = ap.parse_args()

    allb, probs, per = [], [], {}
    for p in a.tex:
        b, pr, lines = parse(p)
        allb += b
        probs += pr
        per[p] = (b, lines)

    if a.cmd == "brefs":
        write_brefs(a.tex)
        return

    if a.cmd == "new-id":
        used = {b["id"] for b in allb}
        print("\n".join(new_ids(used, a.n, len(used))))
        return

    if a.cmd == "index":
        cols = ["id", "kind", "role", "topic", "label", "title", "lean", "uses", "basis", "collated", "file", "line", "chars", "section"]
        out = open(a.out, "w", encoding="utf-8", newline="") if a.out else sys.stdout
        w = csv.writer(out, delimiter="\t", lineterminator="\n")
        w.writerow(cols)
        for b in allb:
            w.writerow([b.get(c, "") for c in cols])
        if a.out:
            out.close()
            print(f"台帳：{a.out}（ブロック {len(allb)}）")
        return

    if a.cmd == "topics":
        by = collections.defaultdict(list)
        for b in allb:
            for t in filter(None, b["topic"].split(",")):
                by[t].append(b)
        for t in sorted(by):
            mains = [b for b in by[t] if b["role"] == "main"]
            print(f"{t}（main {len(mains)}、ほか {len(by[t]) - len(mains)}）")
            for b in sorted(by[t], key=lambda b: (b["role"] != "main", b["file"], b["line"])):
                print(f"   {b['role'] or '-':8} {b['id']} {b['kind']:7} {b['file']}:{b['line']} {b['chars']:6}字 {b['title'] or b['label']}")
        return

    # check
    ids = collections.Counter(b["id"] for b in allb)
    for i, c in ids.items():
        if c > 1 or not i:
            probs.append(f"id の重複または空：{i!r}（{c} 回）")
    for b in allb:
        w = f"{b['file']}:{b['line']} {b['id']}"
        if b["kind"] not in KINDS:
            probs.append(f"{w}: kind={b['kind']!r} は語彙に無い")
        if b["role"] not in ROLES:
            probs.append(f"{w}: role={b['role']!r} は語彙に無い")
        if b["basis"] not in BASES:
            probs.append(f"{w}: basis={b['basis']!r} は語彙に無い")
        if b["kind"] in ("interp", "prose", "table", "figure") and not b["role"]:
            probs.append(f"{w}: kind={b['kind']} なのに role が無い")
        if b["kind"] in ("interp", "prose", "table", "figure") and b["role"] != "pointer" and not b["topic"]:
            probs.append(f"{w}: topic が無い")
        for u in filter(None, b["uses"].split(",")):
            if u not in ids:
                probs.append(f"{w}: uses={u} の行き先が無い")
    # \bref の行き先は、渡した文書のほか、同じフォルダの、タグの付いた文書の全部から探す（一つの文書だけを検査する時のため）
    sib = set(a.tex)
    for p in a.tex:
        d = os.path.dirname(os.path.abspath(p))
        sib |= {os.path.join(d, f) for f in os.listdir(d) if f.endswith(".tex") and not f.endswith(".brefs.tex")
                and os.path.abspath(os.path.join(d, f)) not in {os.path.abspath(q) for q in a.tex}
                and "\n%% BLOCK " in open(os.path.join(d, f), encoding="utf-8").read()}
    seclabs = {x["id"] for p in sib for x in sections(p)} | {b["id"] for p in sib - set(a.tex) for b in parse(p)[0]}
    for p, (b, lines) in per.items():
        for n, ln in enumerate(lines, 1):
            if ln.startswith("%"):
                continue
            for m in BREF.finditer(ln):
                if "#" not in m.group(1) and m.group(1) not in ids and m.group(1) not in seclabs:
                    probs.append(f"{os.path.basename(p)}:{n}: \\bref{{{m.group(1)}}} の行き先が無い（タグの付いた文書の中に、その id のブロックも見出しも無い）")
    vocab = None
    if os.path.exists(a.topics):
        vocab = {r[0] for r in csv.reader(open(a.topics, encoding="utf-8"), delimiter="\t") if r and not r[0].startswith("#")}
    mains = collections.defaultdict(list)
    for b in allb:
        for t in filter(None, b["topic"].split(",")):
            if vocab is not None and t not in vocab:
                probs.append(f"{b['file']}:{b['line']} {b['id']}: 事柄 {t} が語彙（{a.topics}）に無い")
            if b["role"] == "main":
                mains[t].append(b)
    for t, bs in sorted(mains.items()):
        if len(bs) > 1:
            probs.append(f"事柄 {t} の main が {len(bs)} つ：" + "、".join(f"{b['id']}（{b['file']}:{b['line']}）" for b in bs))
    if a.version:
        names = lean_names(a.version)
        for b in allb:
            for n in filter(None, b["lean"].split(",")):
                if n.split(".")[-1] not in names:
                    probs.append(f"{b['file']}:{b['line']} {b['id']}: lean={n} が {a.version} に無い")
    if a.changed and os.path.exists(a.changed):
        changed = {r[0].split(".")[-1] for r in csv.reader(open(a.changed, encoding="utf-8"), delimiter="\t") if r}
        hit = []
        for b in allb:
            touched = {n.split(".")[-1] for n in filter(None, b["lean"].split(","))} | {n.split(".")[-1] for n in b.get("leanrefs", [])}
            c = sorted(touched & changed)
            if c:
                hit.append(f"   {b['id']} {b['kind']:7} {b['file']}:{b['line']} {b['title'] or b['label']} ← {', '.join(c[:4])}")
        print(f"== 主張が変わった宣言に触れているブロック：{len(hit)}")
        print("\n".join(hit[:200]))
    for p, (b, lines) in per.items():
        un = untagged_envs(lines, b)
        total = sum(1 for ln in lines if ENV_BEGIN.match(ln))
        print(f"== {os.path.basename(p)}：ブロック {len(b)}、環境 {total} のうちタグの無いもの {len(un)}")
        out = outside_lines(lines, b)
        if a.lines:
            rng = [tuple(int(x) for x in r.split("-")) for r in a.lines]
            out = [(n, s) for n, s in out if any(lo <= n <= hi for lo, hi in rng)]
            print(f"   （--lines {' '.join(a.lines)} の中だけを数える）")
        print(f"   どのブロックにも入っていない本文の行：{len(out)}" + ("".join(f"\n      {n}: {t}" for n, t in out[:8]) if b and out else ""))
        if b and out:
            probs.append(f"{os.path.basename(p)}: ブロックの外に、本文の行が {len(out)} 行在る（区切りが読み取れない）")
        hand = []
        for n, ln in enumerate(lines, 1):
            if ln.startswith("%"):
                continue
            for m in re.finditer(r"(?<![\w.}])(\d+(?:\.\d+)*)\s*(章|節)(?!立て)", ln):
                ctx = ln[max(0, m.start() - 22):m.end() + 6]
                if "その文書" in ln[max(0, m.start() - 60):m.start()] or "もう一つの文書" in ln[max(0, m.start() - 80):m.start()] or "主不等式の証明」" in ln[max(0, m.start() - 40):m.start()]:
                    kind = "別の文書"
                else:
                    kind = "この文書"
                hand.append((n, kind, ctx))
        own = [h for h in hand if h[1] == "この文書"]
        print(f"   手で書いた章・節の番号：この文書を指すもの {len(own)}、別の文書を指すもの {len(hand) - len(own)}")
        for n, kind, ctx in own[:12]:
            print(f"      {n}: …{ctx}…")
    print(f"== 問題：{len(probs)}")
    for x in probs[:200]:
        print("  " + x)
    sys.exit(1 if probs else 0)


if __name__ == "__main__":
    main()
