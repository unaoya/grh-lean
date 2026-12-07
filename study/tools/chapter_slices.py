"""文書（TeX）を章ごとの切れに分けて、並行に直し、元に戻すための道具。

章は、\\section{…}\\label{ラベル} の行から、次の \\section・\\part・\\appendix の前まで。
章は、その \\section の行に在るラベル（どれか一つ）で指す。

使い方（リポジトリの直下で）：
  python3 study/tools/chapter_slices.py extract  <文書.tex> <作業の場所> <ラベル>…
      章を <作業の場所>/<ラベル>.tex に書き出す（ラベルの : は _ に）。
  python3 study/tools/chapter_slices.py assemble <文書.tex> <作業の場所> <出力.tex> [<ラベル>…]
      切れを、文書の章に戻したものを、<出力.tex> に書く（ラベルを省くと、作業の場所に在る全部）。
  python3 study/tools/chapter_slices.py try      <文書.tex> <作業の場所> <ラベル> [--version <版>] [--topics <語彙の表>]
      その切れだけを戻した文書を、<作業の場所>/build_<ラベル>/ に作って、ビルドし、
      未定義の参照・重なったラベル・ブロックのタグの検査の結果を出す。
  python3 study/tools/chapter_slices.py ids      <文書.tex> <作業の場所> <名前> <個数>
      まだ使っていないブロックの id を <個数> 個、<作業の場所>/ids_<名前>.txt に書く
      （文書と、ほかの ids_*.txt に在るものを避ける）。
"""
import os, random, re, shutil, subprocess, sys

HEAD = re.compile(r"^\\(section|part|appendix)\b", re.M)


def fname(label):
    return label.replace(":", "_") + ".tex"


def chapter_span(s, label):
    hits = [m for m in re.finditer(r"^\\section\{.*$", s, re.M) if "\\label{" + label + "}" in m.group(0)]
    if len(hits) != 1:
        sys.exit("章の行が一つに決まらない：%s（%d 個）" % (label, len(hits)))
    a = hits[0].start()
    m = HEAD.search(s, hits[0].end())
    return a, (m.start() if m else len(s))


def assemble(s, d, labels):
    for lab in labels:
        a, b = chapter_span(s, lab)
        t = open(os.path.join(d, fname(lab)), encoding="utf-8").read()
        if not t.endswith("\n"):
            t += "\n"
        s = s[:a] + t.rstrip("\n") + "\n\n" + s[b:]
    return s


def main():
    cmd, tex, d = sys.argv[1], sys.argv[2], sys.argv[3]
    s = open(tex, encoding="utf-8").read()
    os.makedirs(d, exist_ok=True)
    if cmd == "extract":
        for lab in sys.argv[4:]:
            a, b = chapter_span(s, lab)
            open(os.path.join(d, fname(lab)), "w", encoding="utf-8").write(s[a:b])
            print(lab, s[a:b].count("\n"), "行")
    elif cmd == "assemble":
        out, labels = sys.argv[4], sys.argv[5:]
        if not labels:
            labels = []
            for m in re.finditer(r"^\\section\{.*$", s, re.M):
                for lab in re.findall(r"\\label\{([^}]*)\}", m.group(0)):
                    if os.path.exists(os.path.join(d, fname(lab))):
                        labels.append(lab)
                        break
        open(out, "w", encoding="utf-8").write(assemble(s, d, labels))
        print("戻した章：", " ".join(labels))
    elif cmd == "try":
        lab = sys.argv[4]
        opts = sys.argv[5:]
        version = opts[opts.index("--version") + 1] if "--version" in opts else None
        topics = opts[opts.index("--topics") + 1] if "--topics" in opts else None
        bd = os.path.join(d, "build_" + fname(lab)[:-4])
        os.makedirs(bd, exist_ok=True)
        base = os.path.basename(tex)
        out = os.path.join(bd, base)
        open(out, "w", encoding="utf-8").write(assemble(s, d, [lab]))
        srcdir = os.path.dirname(os.path.abspath(tex))   # 様式のファイルと latexmk の設定を、写す
        for f in os.listdir(srcdir):
            if f.endswith(".sty") or f in ("latexmkrc", ".latexmkrc"):
                shutil.copy(os.path.join(srcdir, f), bd)
        for f in os.listdir(bd):   # 前の回の途中の状態を消す
            if f.endswith((".fdb_latexmk", ".fls", ".aux", ".log", ".pdf", ".toc", ".out")):
                os.remove(os.path.join(bd, f))
        brefs = tex[:-4] + ".brefs.tex"
        if os.path.exists(brefs):
            shutil.copy(brefs, bd)
        env = dict(os.environ)   # 作った文書（いまの場所）を先に、様式のファイルは文書の場所からも探す
        src = os.path.abspath(os.path.dirname(tex))
        for k in ("TEXINPUTS", "LUAINPUTS"):
            env[k] = ".:" + src + ":" + env.get(k, "")
        r = subprocess.run(["latexmk", "-lualatex", "-interaction=nonstopmode", "-halt-on-error", "./" + base],
                           cwd=bd, capture_output=True, text=True, env=env)
        log = os.path.join(bd, base[:-4] + ".log")
        if not os.path.exists(log):   # latexmk の設定が、途中のファイルを .build/ に出す時
            log = os.path.join(bd, ".build", base[:-4] + ".log")
        logtxt = open(log, encoding="utf-8", errors="replace").read() if os.path.exists(log) else r.stdout[-6000:]
        print("ビルド：", "成功" if r.returncode == 0 else "失敗（rc=%d）" % r.returncode)
        if r.returncode != 0:
            for ln in [l for l in (r.stdout + logtxt).split("\n") if l.startswith("!") or l.startswith("l.") or re.search(r"\.tex:\d+: ", l)][:20]:
                print("  ", ln)
        und = sorted(set(re.findall(r"Reference `([^']*)' on page", logtxt)))
        mul = sorted(set(re.findall(r"Label `([^']*)' multiply defined", logtxt)))
        print("未定義の参照：", len(und), und[:30])
        print("重なったラベル：", len(mul), mul[:30])
        pdf = os.path.join(bd, base[:-4] + ".pdf")
        if r.returncode == 0 and os.path.exists(pdf):
            q = subprocess.run(["pdftotext", pdf, "-"], capture_output=True, text=True).stdout.count("??")
            print("PDF の中の ??：", q)
        if version:
            c = ["python3", "study/tools/block_tags.py", "check", out, "--version", version]
            if topics:
                c += ["--topics", topics]
            t = subprocess.run(c, capture_output=True, text=True).stdout.strip().split("\n")
            print("ブロックの検査：", "\n".join(t[-12:]))
    elif cmd == "ids":
        name, n = sys.argv[4], int(sys.argv[5])
        used = set(re.findall(r"%% BLOCK id=(\S+)", s))
        for f in os.listdir(d):
            if f.startswith("ids_"):
                used |= set(open(os.path.join(d, f)).read().split())
        alpha = "0123456789ABCDEFGHJKLMNPQRSTUVWXYZ"
        got = []
        while len(got) < n:
            x = "".join(random.choice(alpha) for _ in range(4))
            if x not in used and not x.isdigit():
                used.add(x)
                got.append(x)
        open(os.path.join(d, "ids_" + name + ".txt"), "w").write("\n".join(got) + "\n")
        print(name, n, "個")
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
