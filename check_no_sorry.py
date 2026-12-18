#!/usr/bin/env python3
"""Exit 1 if any .lean file under the given directory uses the 'sorry' tactic.
Lean comments (-- line comments and nested /- -/ block comments) are stripped first, and .lake/ is skipped."""
import os, re, sys

bad = []
for d, _, fs in os.walk(sys.argv[1]):
    if ".lake" in d.split(os.sep):
        continue
    for f in fs:
        if not f.endswith(".lean"):
            continue
        path = os.path.join(d, f)
        src = open(path, encoding="utf-8").read()
        out, i, depth = [], 0, 0
        while i < len(src):
            if src.startswith("/-", i):
                depth += 1; i += 2; continue
            if depth and src.startswith("-/", i):
                depth -= 1; i += 2; continue
            if depth == 0 and src.startswith("--", i):
                j = src.find("\n", i); i = len(src) if j < 0 else j; continue
            if depth == 0:
                out.append(src[i])
            i += 1
        if re.search(r"(?<![\w.])sorry(?![\w])", "".join(out)):
            bad.append(path)
if bad:
    print("sorry found in:", *sorted(bad))
sys.exit(1 if bad else 0)
