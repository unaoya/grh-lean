#!/usr/bin/env python3
"""Add Lean module headers to the files under src/ of this working copy."""

import argparse
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "src"
IMPORT = re.compile(r"(?:(public) )?import [\w.]+[ \t]*(?:--[^\n]*)?\n")
MODULE = re.compile(r"module[ \t]*\n")
SECTION = "@[expose] public section"
COMMENT_TOKEN = re.compile(r"/-|-/")
LEXICAL_TOKEN = re.compile(r'/-|--|"(?:\\.|[^"\\])*"|«[^»]*»')
SYNTAX_COMMAND = re.compile(
    r"^[ \t]*(?:@\[[^\n]*?\][ \t]*)*"
    r"(?:(?:public|private|protected|local|meta|scoped(?:\[[^\n]*?\])?)[ \t]+)*"
    r"(?:syntax|macro(?:_rules)?|elab(?:_rules)?|declare_syntax_cat|"
    r"notation[0-9]*|infix[lr]?|prefix|postfix)\b",
    re.MULTILINE,
)


def block_end(source, start):
    depth = 1
    for token in COMMENT_TOKEN.finditer(source, start + 2):
        depth += 1 if token[0] == "/-" else -1
        if depth == 0:
            return token.end()
    raise ValueError("unclosed block comment")


def line_end(source, start):
    newline = source.find("\n", start)
    return len(source) if newline == -1 else newline + 1


def trivia(source, start):
    """Skip whitespace and comments, recording module docstring boundaries."""
    docs = []
    while start < len(source):
        if source[start].isspace():
            start += 1
        elif source.startswith("--", start):
            start = line_end(source, start)
        elif source.startswith("/-", start):
            end = block_end(source, start)
            if source.startswith("/-!", start):
                docs.append(end)
            start = end
        else:
            break
    return start, docs


def syntax_command_line(source):
    """Find a syntax declaration outside comments and string literals."""
    chunks = []
    start = 0
    while match := LEXICAL_TOKEN.search(source, start):
        chunks.append(source[start:match.start()])
        if match[0] == "/-":
            end = block_end(source, match.start())
        elif match[0] == "--":
            end = line_end(source, match.start())
        else:
            end = match.end()
        chunks.append(re.sub(r"[^\n]", " ", source[match.start():end]))
        start = end
    chunks.append(source[start:])
    code = "".join(chunks)
    if match := SYNTAX_COMMAND.search(code):
        return code.count("\n", 0, match.start()) + 1
    return None


def modularize(source):
    start, _ = trivia(source, 0)
    module = MODULE.match(source, start)
    position = trivia(source, module.end())[0] if module else start
    imports = []
    while (match := IMPORT.match(source, position)) is not None:
        imports.append(match)
        position, docs = trivia(source, match.end())
    if not imports:
        raise ValueError("expected a header with at least one import")
    if module:
        if not all(match[1] for match in imports) or not source.startswith(SECTION + "\n", position):
            raise ValueError("found a partial or unexpected module header")
        return source
    if any(match[1] for match in imports) or source.startswith(SECTION, position):
        raise ValueError("found a partial module header")

    # Insert the section after the module docs, before any declaration docs.
    end = imports[-1].end()
    if docs:
        end = docs[-1]
        after = line_end(source, end)
        if source[end:after].strip():
            raise ValueError("expected the module docstring to end on its own line")
        end = after

    if end == 0 or source[end - 1] != "\n":
        raise ValueError("expected a newline before the section")
    gap = re.match(r"[ \t]*\n", source[end:])
    if gap:
        end += gap.end()
    section = ("" if gap else "\n") + SECTION + "\n\n"
    additions = [(match.start(), "public ") for match in imports]
    additions += [(start, "module\n\n"), (end, section)]
    for offset, text in sorted(additions, key=lambda entry: entry[0], reverse=True):
        source = source[:offset] + text + source[offset:]
    return source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="*", type=Path, help="paths relative to the repository")
    parser.add_argument("--check", action="store_true", help="report files that still need conversion")
    args = parser.parse_args()
    paths = sorted(set((ROOT / path).resolve() for path in args.files)) if args.files else sorted(SRC.rglob("*.lean"))
    changes = []
    skipped = []
    for path in paths:
        if path.suffix != ".lean" or not path.is_relative_to(SRC):
            parser.error(f"expected a Lean file under src/: {path}")
        original = path.read_bytes().decode("utf-8")
        if line := syntax_command_line(original):
            skipped.append(f"{path.relative_to(ROOT)}:{line}")
            continue
        try:
            result = modularize(original)
        except ValueError as error:
            parser.error(f"{path.relative_to(ROOT)}: {error}")
        if result != original:
            changes.append((path, result))

    for entry in skipped:
        print(f"Manual syntax review: {entry}", file=sys.stderr)
    if not args.check:
        for path, result in changes:
            path.write_bytes(result.encode("utf-8"))
    action = "pending" if args.check else "converted"
    print(f"{len(paths)} checked, {len(changes)} {action}, {len(skipped)} skipped")
    return int(args.check and bool(changes or skipped))


if __name__ == "__main__":
    sys.exit(main())
