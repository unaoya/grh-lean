"""\\leanhead{名前…}{ファイル:行…} と、\\lean{名前}（\\src{ファイル:行}） の行を、宣言の行に揃える。fill_leanhead.py は docstring の先頭の行を書くので、宣言の行（theorem・lemma・def の行）に揃えたい時に、その後で使う。2026-12-05 から、行は宣言の行を指す決まり。
使い方：python3 -I decl_lines.py <版のsrc> <tex> <開始行> <終了行> [--write]
"""
import re
import sys
import os

src, tex, lo, hi = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
write = "--write" in sys.argv
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial|unsafe|scoped)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque|axiom)\s+([^\s(:\[{]+)")
cache = {}


def decls(path):
    if path not in cache:
        full = os.path.join(src, path)
        d = {}
        if os.path.exists(full):
            for i, ln in enumerate(open(full, encoding="utf-8"), 1):
                m = DECL.match(ln)
                if m:
                    last = m.group(1).split(".")[-1]
                    d.setdefault(last, []).append(i)
        cache[path] = d if os.path.exists(full) else None
    return cache[path]


def best(path, names, line):
    d = decls(path)
    if d is None:
        return None, "no-file"
    cands = []
    for nm in names:
        last = nm.split(".")[-1]
        for k in d.get(last, []):
            cands.append((abs(k - line), k, nm))
    if not cands:
        return None, "no-decl"
    cands.sort()
    return cands[0][1], cands[0][2]


lines = open(tex, encoding="utf-8").read().split("\n")
changed, unresolved, same = [], [], 0
LOC = re.compile(r"([A-Z][\w]*(?:/[\w]+)+\.lean):(\d+)")
for idx in range(lo - 1, hi):
    ln = lines[idx]
    # \leanhead
    def fix_head(m):
        global same
        names = re.findall(r"\\lean\{([^}]*)\}", m.group(1))
        listed = [(a, int(b)) for a, b in LOC.findall(m.group(2))]
        files = []
        for a, _ in listed:
            if a not in files:
                files.append(a)
        locs = []
        for nm in names:
            last = nm.split(".")[-1]
            cands = []
            for f in files:
                d = decls(f) or {}
                near = [b for a, b in listed if a == f]
                for k in d.get(last, []):
                    cands.append((min(abs(k - b) for b in near), f, k))
            if not cands:
                unresolved.append((idx + 1, nm, "not-in-listed-files"))
                return m.group(0)
            cands.sort()
            loc = "%s:%d" % (cands[0][1], cands[0][2])
            if loc not in locs:
                locs.append(loc)
        newarg = "、".join(locs)
        # keep any non-file text? only replace when the old arg is a pure list of file:line
        rest = LOC.sub("", m.group(2)).replace("、", "").strip()
        if rest:
            unresolved.append((idx + 1, m.group(2)[:60], "extra-text"))
            return m.group(0)
        if newarg == m.group(2):
            same += 1
            return m.group(0)
        changed.append((idx + 1, m.group(2), newarg, "head"))
        return "\\leanhead{" + m.group(1) + "}{" + newarg + "}"
    ln = re.sub(r"\\leanhead\{((?:[^{}]|\{[^{}]*\})*)\}\{([^{}]*)\}", fix_head, ln)
    # \lean{X}（\src{F:L}  -- the nearest preceding \lean on the same line
    out, pos = [], 0
    for m in re.finditer(r"\\src\{([^}]*\.lean):(\d+)\}", ln):
        before = ln[:m.start()]
        cand = re.findall(r"\\lean\{([^}]*)\}", before[-400:])
        if not cand:
            unresolved.append((idx + 1, m.group(0), "no-lean-before"))
            continue
        k, nm = best(m.group(1), [cand[-1]], int(m.group(2)))
        if k is None:
            unresolved.append((idx + 1, m.group(0), cand[-1] + ":" + str(nm)))
            continue
        if k == int(m.group(2)):
            same += 1
            continue
        changed.append((idx + 1, m.group(0), k, nm))
        out.append((m.start(1), m.end(2), "%s:%d" % (m.group(1), k)))
    for a, b, rep in reversed(out):
        ln = ln[:a] + rep + ln[b:]
    lines[idx] = ln

for c in changed:
    print("CHANGE", *c)
for u in unresolved:
    print("UNRESOLVED", *u)
print("changed", len(changed), "same", same, "unresolved", len(unresolved))
if write:
    open(tex, "w", encoding="utf-8").write("\n".join(lines))
