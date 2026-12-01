#!/usr/bin/env python3
"""このプロジェクトについての Claude Code と Codex のセッションログ（生の jsonl）を、
study/private/logs/ に写して残す。元の場所のログは、道具の側の保存期間で消えることがあるため。

  archive_logs.py [--project grh-lean] [--loop 分]

- Claude Code：~/.claude/projects/ の、名前に --project の語を含むフォルダを丸ごと
  （セッションの jsonl、サブエージェントのログ、道具の出力）。→ logs/claude/<フォルダ名>/
- Codex：~/.codex/sessions の rollout-*.jsonl のうち、一行目の cwd に --project の語を含むもの
  （人が始めたセッションも、Codex が自分で起こしたものも）。→ logs/codex/年/月/日/
増えた分・変わった分だけ写す（rsync）。写した先のものは消さない。--loop を付けると、その間隔でくり返す。
出力には利用者の発言がそのまま入るので、study/private/ の下にだけ置く（git に入れない）。
読める形に取り出すのは codex_messages.py。
"""
import argparse, glob, json, os, subprocess, time

HOME = os.path.expanduser("~")
DEST = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "private", "logs")


def once(project):
    n = 0
    for d in glob.glob(os.path.join(HOME, ".claude", "projects", f"*{project}*")):
        out = os.path.join(DEST, "claude", os.path.basename(d))
        os.makedirs(out, exist_ok=True)
        subprocess.run(["rsync", "-a", d + "/", out + "/"], check=True)
        n += len(glob.glob(os.path.join(d, "*.jsonl")))
    root = os.path.join(HOME, ".codex", "sessions")
    files = []
    for f in glob.glob(os.path.join(root, "*", "*", "*", "rollout-*.jsonl")):
        try:
            with open(f) as fh:
                cwd = json.loads(fh.readline()).get("payload", {}).get("cwd", "")
        except (OSError, ValueError):
            continue
        if project in cwd:
            files.append(os.path.relpath(f, root))
    out = os.path.join(DEST, "codex")
    os.makedirs(out, exist_ok=True)
    subprocess.run(["rsync", "-a", "--files-from=-", root + "/", out + "/"], input="\n".join(files), text=True, check=True)
    print(time.strftime("%m-%d %H:%M"), f"Claude のセッション {n}、Codex のセッション {len(files)} を写した → {DEST}", flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--project", default="grh-lean")
    ap.add_argument("--loop", type=int, default=0)
    a = ap.parse_args()
    while True:
        once(a.project)
        if not a.loop:
            break
        time.sleep(a.loop * 60)


if __name__ == "__main__":
    main()
