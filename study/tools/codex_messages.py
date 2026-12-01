#!/usr/bin/env python3
"""Codex のセッションログ（~/.codex/sessions の rollout-*.jsonl）から、人の指示と
Codex の返答を時刻順（日本時間）に取り出す。書き換えの作業の記録
（study/private/。git に入れない）を書くときの材料にする。

  一覧：  codex_messages.py --list [--cwd grh-lean] [--since 2026-11-28]
  本文：  codex_messages.py <rollout.jsonl> [--assistant] [--from "11-28 19:25"] [--max 3000]

--list は、人が始めたセッションだけを出す（Codex が自分で起こす審査用の
セッションは除く）。本文は、既定では人の発言とゴールの設定だけ。--assistant で
Codex の返答も出す。ゴール機能が毎ターン差し込む定型文は省く。
出力には利用者の発言がそのまま入るので、study/private/ の下にだけ置く。
"""
import argparse
import datetime
import glob
import json
import os

ROOT = os.path.expanduser("~/.codex/sessions")


def jst(ts):
    t = datetime.datetime.fromisoformat(ts.replace("Z", "+00:00"))
    return (t + datetime.timedelta(hours=9)).strftime("%m-%d %H:%M")


def list_sessions(cwd, since):
    for f in sorted(glob.glob(os.path.join(ROOT, "*", "*", "*", "rollout-*.jsonl"))):
        day = os.path.basename(f)[8:18]
        if since and day < since:
            continue
        with open(f) as fh:
            p = json.loads(fh.readline()).get("payload", {})
        if p.get("thread_source") != "user":
            continue
        if cwd and cwd not in p.get("cwd", ""):
            continue
        print(f"{os.path.getsize(f) // 1000:>8} kB  {p.get('cwd', '')}\n             {f}")


def dump(path, assistant, start, limit):
    for line in open(path):
        if '"message"' not in line and '"compacted"' not in line and "thread_goal" not in line:
            continue
        d = json.loads(line)
        p = d.get("payload") or {}
        when = jst(d["timestamp"])
        if start and when < start:
            continue
        if d.get("type") == "response_item" and p.get("type") == "message":
            role = p.get("role")
            if role != "user" and not (assistant and role == "assistant"):
                continue
            text = "".join(c.get("text", "") for c in p.get("content", []) if isinstance(c, dict))
            head = text.lstrip()[:200]
            if role == "user" and ("environment_context" in head or 'source="goal"' in head):
                continue
            print(f"##### {when} [{role}] ({len(text)} 字)\n{text[:limit]}\n")
        elif p.get("type") == "thread_goal_updated":
            print(f"##### {when} [goal] {p.get('goal', {}).get('objective', '')}\n")
        elif d.get("type") == "compacted":
            print(f"##### {when} [文脈の圧縮]\n")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("path", nargs="?")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--cwd", default="")
    ap.add_argument("--since", default="")
    ap.add_argument("--assistant", action="store_true")
    ap.add_argument("--from", dest="start", default="")
    ap.add_argument("--max", type=int, default=3000)
    a = ap.parse_args()
    if a.list or not a.path:
        list_sessions(a.cwd, a.since)
    else:
        dump(a.path, a.assistant, a.start, a.max)


if __name__ == "__main__":
    main()
