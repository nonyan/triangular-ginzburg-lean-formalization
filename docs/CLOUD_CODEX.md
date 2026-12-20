# Reproducible verification environment

The snapshot uses Lean v4.35.0 and the fixed dependency revisions in `lake-manifest.json`.
Use Linux with git, curl, Python 3, Node.js/npm, a C compiler and make.
Internet access to the pinned public Git repositories, Lean releases, mathlib cache,
and Verso npm dependencies must be permitted. No private repository is required.
The existing setup script installs pinned elan if needed and checks the configured
Lean toolchain, obtains the needed Mathlib cache, validates the fixed upstream
inputs, and runs the finite and Lean checks.

```sh
bash scripts/codex_setup.sh
```

If the full mathlib cache is needed, use:

```sh
TGL_FULL_MATHLIB_CACHE=1 bash scripts/codex_setup.sh
```

Do not change the dependency versions to make a build pass. Report setup failures
separately from Lean proof failures, and preserve the input manifest. A cache of
the pinned paper inputs must exist before running `scripts/check.sh` (online
preparation: `python3 scripts/fetch_source.py`). For the proof build and axiom
audit alone, use `python3 scripts/audit_axioms.py` followed by
`lake env lean Checks.lean` with the configured toolchain in PATH. The full
check also builds the Blueprint and checks its generated HTML.

The dated results and separately reported reproduction run are recorded in
`notes/verification.md`. Re-run the commands above to verify your own environment.
