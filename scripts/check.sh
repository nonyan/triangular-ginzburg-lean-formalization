#!/usr/bin/env bash
set -euo pipefail
tgl_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$tgl_root"
source scripts/env.sh
python3 scripts/fetch_source.py --offline
python3 scripts/audit_axioms.py
lake env lean Checks.lean
bash scripts/build_blueprint.sh
python3 scripts/check_blueprint_html.py
printf '%s\n' 'PASS: all modules build, axiom audit clean, blueprint built. Root theorem: TriangularGinzburg.classification (see notes/verification.md for scope).'
