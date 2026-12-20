#!/usr/bin/env bash
set -euo pipefail
tgl_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$tgl_root"
python3 scripts/fetch_source.py --offline
python3 - <<'PY'
import json
import os
from pathlib import Path
import subprocess
import sys

root = Path.cwd()
spec = json.loads((root / 'upstream/manifest.json').read_text())
source = root / '.cache/upstream' / spec['commit']
env = dict(os.environ)
# Upstream uses assertions; do not allow PYTHONOPTIMIZE to disable them.
env.pop('PYTHONOPTIMIZE', None)
for name in ['check_article_inputs.py', 'verify_bridge.py', 'verify_345.py', 'verify_id204.py']:
    subprocess.run([sys.executable, str(source / 'verifier' / name)],
                   cwd=source, env=env, check=True)
print('These are upstream finite checks, not Lean proofs or a proof of the full theorem.')
PY
