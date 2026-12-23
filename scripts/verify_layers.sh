#!/usr/bin/env bash
set -euo pipefail

# Mechanical 4-layer architecture & hygiene verifier for the Xylem Lean 4 compiler.
# Mirrors SPEC.md Section 5.1:
#   Layer 1 (Xylem/Core):  imports only Xylem.Core.*; no sorry/admit/axiom/partial/unsafe/IO/dbg_trace/panic!/unreachable!/@[extern
#   Layer 2 (Xylem/Pure):  imports only Xylem.Core.* and Xylem.Pure.*; same purity/totality bans
#   Layer 3 (Xylem/Shell): imports Xylem.Core|Pure|Shell|Ffi; no sorry/admit/axiom/unsafe/@[extern
#   Layer 4 (Xylem/Ffi):   strict leaf (imports zero Xylem.* modules); no sorry/admit/axiom

python3 - << 'PY'
import pathlib
import re
import sys

ROOT = pathlib.Path("Xylem")
if not ROOT.is_dir():
    print("FAIL: Xylem/ directory not found", file=sys.stderr)
    sys.exit(1)

def strip_comments_and_strings(src: str) -> str:
    """Strip Lean 4 `--` line comments, nested `/- ... -/` block comments,
    and `"..."` string literals while preserving newlines."""
    out = []
    i = 0
    n = len(src)
    block_depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_str = False
                out.append('""')
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif ch == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif ch == '"':
                in_str = True
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)

LAYER_ALLOWED_PREFIXES = {
    "Core": ("Xylem.Core.",),
    "Pure": ("Xylem.Core.", "Xylem.Pure."),
    "Shell": ("Xylem.Core.", "Xylem.Pure.", "Xylem.Shell.", "Xylem.Ffi."),
    "Ffi": (),
}

FORBIDDEN_BY_LAYER = {
    "Core": [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"\baxiom\b", "axiom"),
        (r"\bpartial\b", "partial"),
        (r"\bunsafe\b", "unsafe"),
        (r"\bIO\b", "IO"),
        (r"\bdbg_trace\b", "dbg_trace"),
        (r"\bpanic!", "panic!"),
        (r"\bunreachable!", "unreachable!"),
        (r"@\[extern\b", "@[extern]"),
    ],
    "Pure": [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"\baxiom\b", "axiom"),
        (r"\bpartial\b", "partial"),
        (r"\bunsafe\b", "unsafe"),
        (r"\bIO\b", "IO"),
        (r"\bdbg_trace\b", "dbg_trace"),
        (r"\bpanic!", "panic!"),
        (r"\bunreachable!", "unreachable!"),
        (r"@\[extern\b", "@[extern]"),
    ],
    "Shell": [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"\baxiom\b", "axiom"),
        (r"\bunsafe\b", "unsafe"),
        (r"@\[extern\b", "@[extern]"),
    ],
    "Ffi": [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"\baxiom\b", "axiom"),
    ],
}

errors = []
checked = 0

for layer_name in ("Core", "Pure", "Shell", "Ffi"):
    layer_dir = ROOT / layer_name
    if not layer_dir.is_dir():
        errors.append(f"Missing layer directory: {layer_dir}")
        continue
    for path in sorted(layer_dir.rglob("*.lean")):
        checked += 1
        raw = path.read_text(encoding="utf-8")
        cleaned = strip_comments_and_strings(raw)

        for lineno, line in enumerate(cleaned.splitlines(), 1):
            m = re.match(r"^\s*(?:public\s+|private\s+)?import\s+([A-Za-z0-9_.]+)", line)
            if m:
                mod = m.group(1)
                if mod == "Xylem" or mod.startswith("Xylem."):
                    allowed = LAYER_ALLOWED_PREFIXES[layer_name]
                    if not any(mod.startswith(pfx) for pfx in allowed):
                        errors.append(
                            f"{path}:{lineno}: forbidden import `{mod}` in layer `{layer_name}`"
                        )

            for pattern, label in FORBIDDEN_BY_LAYER[layer_name]:
                if re.search(pattern, line):
                    errors.append(
                        f"{path}:{lineno}: forbidden construct `{label}` in layer `{layer_name}`"
                    )

# Ensure Main.lean only enters through Xylem.Shell.*
main_path = pathlib.Path("Main.lean")
if main_path.is_file():
    checked += 1
    cleaned = strip_comments_and_strings(main_path.read_text(encoding="utf-8"))
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        m = re.match(r"^\s*import\s+([A-Za-z0-9_.]+)", line)
        if m:
            mod = m.group(1)
            if mod.startswith("Xylem.") and not mod.startswith("Xylem.Shell."):
                errors.append(f"{main_path}:{lineno}: Main.lean should import only Xylem.Shell.*, got `{mod}`")

if errors:
    print("Layer verification FAILED:", file=sys.stderr)
    for err in errors:
        print(f"  - {err}", file=sys.stderr)
    sys.exit(1)

print(f"Layer verification passed ({checked} files checked across Core/Pure/Shell/Ffi + Main.lean).")
PY
