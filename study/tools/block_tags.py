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
    i = 0
    while i < len(lines):
        ln = lines[i]
        m = SECT.match(ln)
        if m:
            lvl = ["section", "subsection", "subsubsection"].index(m.group(1))
            sec[lvl] = braced(ln, ln.index("{"))
            for k in range(lvl + 1, 3):
                sec[k] = ""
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
                   "label": "", "title": "", "body": []}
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


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["index", "check", "new-id", "topics"])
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
