#!/usr/bin/env python3
"""Build/import every project mathematics module, then check transitive axioms."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
modules = []
for path in sorted((ROOT / "TriangularGinzburg").rglob("*.lean")):
    parts = path.relative_to(ROOT).with_suffix("").parts
    if not all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", part) for part in parts):
        raise SystemExit(f"Review module-name escaping for {path}")
    modules.append(".".join(parts))
subprocess.run(["lake", "build", "TriangularGinzburg", *modules], cwd=ROOT, check=True)
output = ROOT / ".cache/AllAxioms.lean"
output.parent.mkdir(parents=True, exist_ok=True)
imports = "".join(f"import {module}\n" for module in modules)
output.write_text(imports + (ROOT / "Audit.lean").read_text(encoding="utf-8"), encoding="utf-8")
subprocess.run(["lake", "env", "lean", str(output)], cwd=ROOT, check=True)
