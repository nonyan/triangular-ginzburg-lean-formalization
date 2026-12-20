#!/usr/bin/env bash
set -euo pipefail
tgl_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$tgl_root"
source scripts/env.sh

for tgl_command in git curl python3 node npm cc make; do
  if ! command -v "$tgl_command" >/dev/null 2>&1; then
    printf 'Missing prerequisite: %s (see docs/CLOUD_CODEX.md)\n' "$tgl_command" >&2
    exit 1
  fi
done

if ! command -v elan >/dev/null 2>&1; then
  case "$(uname -s):$(uname -m)" in
    Linux:x86_64)
      tgl_arch=x86_64-unknown-linux-gnu
      tgl_sha=797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4 ;;
    Linux:aarch64)
      tgl_arch=aarch64-unknown-linux-gnu
      tgl_sha=bcbd317af7c5b6a14c55cbaa601045f4bd2513ec36ae38cc0764bd894e270695 ;;
    *) printf '%s\n' 'Install elan for this platform first; Cloud setup supports Linux.' >&2; exit 1 ;;
  esac
  tgl_tmp="$(mktemp -d)"
  trap 'rm -rf -- "$tgl_tmp"' EXIT
  curl --fail --show-error --location --retry 2 \
    "https://github.com/leanprover/elan/releases/download/v4.5.0/elan-${tgl_arch}.tar.gz" \
    --output "$tgl_tmp/elan.tar.gz"
  python3 - "$tgl_tmp/elan.tar.gz" "$tgl_sha" <<'PY'
import hashlib
from pathlib import Path
import sys
if hashlib.sha256(Path(sys.argv[1]).read_bytes()).hexdigest() != sys.argv[2]:
    raise SystemExit('elan archive SHA256 mismatch')
PY
  tar -xzf "$tgl_tmp/elan.tar.gz" -C "$tgl_tmp"
  "$tgl_tmp/elan-init" -y --no-modify-path --default-toolchain none
fi

elan toolchain install "$(cat lean-toolchain)"
lean --version
if [[ ! -f lake-manifest.json ]]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
fi
# Fetch the import closure needed by the current mathematics modules. For a future task
# needing the entire library, pass TGL_FULL_MATHLIB_CACHE=1 during environment setup.
if [[ "${TGL_FULL_MATHLIB_CACHE:-0}" == 1 ]]; then
  lake exe cache get
else
  mapfile -t imports < <(grep -rhE '^(public )?import Mathlib[.]' TriangularGinzburg --include='*.lean' |
    awk '{print $NF}' | sort -u)
  lake exe cache get "${imports[@]}"
fi
python3 scripts/fetch_source.py
bash scripts/check_upstream.sh
bash scripts/check.sh
