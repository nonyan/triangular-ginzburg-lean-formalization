#!/usr/bin/env python3
"""Fetch only the pinned public reference inputs, then verify every SHA256.

This downloads source artifacts; it does not execute them or prove mathematics.
The external source is cached, not redistributed as project implementation.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import urllib.request

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="validate existing cache only")
    args = parser.parse_args()
    spec = json.loads((ROOT / "upstream/manifest.json").read_text(encoding="utf-8"))
    dest = ROOT / ".cache/upstream" / spec["commit"]
    for rel, expected in spec["files"].items():
        target = dest / rel
        if target.exists():
            data = target.read_bytes()
        else:
            if args.offline:
                raise RuntimeError(f"Missing {rel}; run python3 scripts/fetch_source.py online")
            url = f'https://raw.githubusercontent.com/{spec["repository"]}/{spec["commit"]}/{rel}'
            with urllib.request.urlopen(url, timeout=60) as response:
                data = response.read()
        digest = hashlib.sha256(data).hexdigest()
        if digest != expected:
            raise RuntimeError(f"SHA256 mismatch for {rel}; do not trust or execute this copy")
        if not target.exists():
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
    print(f'PASS: {len(spec["files"])} pinned source files match SHA256 ({spec["commit"]})')
    print(dest)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        raise SystemExit(1)
