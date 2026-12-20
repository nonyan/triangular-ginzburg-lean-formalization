#!/usr/bin/env bash
set -euo pipefail
tgl_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$tgl_root"
source scripts/env.sh
lake exe vbp build "$@"
