"""AST Zero-Float Audit for src/ and tests/.

Verifies that every Python module in src/ and tests/ uses strictly exact
integer/rational/symbolic arithmetic with ZERO float literals, ZERO float/complex
constructors, ZERO floating-point evaluation calls (.evalf, N), and ZERO
floating-point numerical libraries (math, numpy, scipy, cmath).
"""
from __future__ import annotations

import ast
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
FORBIDDEN_IMPORTS = {"math", "cmath", "numpy", "scipy", "decimal", "mpmath"}
FORBIDDEN_CALLS = {"float", "complex", "evalf", "N"}


def audit_file(path: pathlib.Path) -> list[str]:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    errors: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            errors.append(f"{path.name}:{node.lineno}: forbidden float/complex literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top in FORBIDDEN_IMPORTS:
                    errors.append(f"{path.name}:{node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            top = (node.module or "").split(".")[0]
            if top in FORBIDDEN_IMPORTS:
                errors.append(f"{path.name}:{node.lineno}: forbidden from-import {node.module}")
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id in FORBIDDEN_CALLS:
                errors.append(f"{path.name}:{node.lineno}: forbidden call {fn.id}()")
            elif isinstance(fn, ast.Attribute) and fn.attr in FORBIDDEN_CALLS:
                errors.append(f"{path.name}:{node.lineno}: forbidden method .{fn.attr}()")
    return errors


def run_audit() -> list[str]:
    all_errors: list[str] = []
    targets = sorted((ROOT / "src").glob("*.py")) + sorted((ROOT / "tests").glob("*.py"))
    assert targets, "No target Python files found to audit."
    for path in targets:
        all_errors.extend(audit_file(path))
    return all_errors


def main() -> int:
    errors = run_audit()
    if errors:
        for e in errors:
            print("FAIL:", e)
        return 1
    targets = sorted((ROOT / "src").glob("*.py")) + sorted((ROOT / "tests").glob("*.py"))
    print(f"AST ZERO-FLOAT AUDIT PASSED ({len(targets)} files, 0 violations).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
