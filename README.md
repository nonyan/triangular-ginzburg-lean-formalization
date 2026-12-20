# Lean formalization of the triangular Ginzburg existence classification

This repository provides a formal proof in Lean of a theorem corresponding to the main theorem of the [triangular Ginzburg classification paper](https://github.com/nonyan/triangular-ginzburg-classification). Generative AI was used extensively in developing the formalization. The correspondence between the mathematical statements was checked separately; it does not constitute a Lean proof of that equivalence or a formalization of every proof in the paper.

## Root theorem

```lean
TriangularGinzburg.classification.{u} (q : ArrowCounts) (hp : q.Positive)
    (K : Type u) [Field K] :
  List.TFAE [ExistsRegularPotential q K,
             markov q ≤ 0 ∧ markov q ≠ -2,
             UniformWitness.{u} q]
```

See [Classification.lean](TriangularGinzburg/Classification.lean) and the public entry point [TriangularGinzburg.lean](TriangularGinzburg.lean). The uniform existence condition gives a single integral potential, regular after extension to every commutative ring in the specified universe, with finite free zeroth cohomology in every weight. No characteristic, algebraic closure, or finite GK dimension hypothesis is imposed. The integral witness is constructed independently of the universe. Some arguments (including mutation preservation and the universal obstruction) use proof routes different from the current manuscript.

The transitive axioms of the root theorem are `propext`, `Classical.choice`, and `Quot.sound`, according to the build and axiom-audit results in the [verification record](notes/verification.md). The record includes the reported successful December 21, 2026 verification of the same Lean sources and fixed dependencies, and distinguishes formal proof checking from mathematical comparison and independent human peer review. See also the [semantic correspondence](notes/semantic-contract.md) and [Blueprint.lean](Blueprint.lean).

## Reproduce verification

The pinned `lean-toolchain` specifies Lean v4.35.0. `lakefile.lean` and `lake-manifest.json` pin Mathlib, Verso Blueprint, and transitive dependencies. The Lean files, dependency files, and verification scripts are included in the integrity manifest.

On Linux, with permitted Internet access to the public dependencies:

```sh
sha256sum -c SHA256SUMS.txt
bash scripts/codex_setup.sh
```

For an existing, initialized environment:

```sh
source scripts/env.sh
python3 scripts/fetch_source.py
bash scripts/check_upstream.sh
bash scripts/check.sh
```

For the mathematical proof build and axiom audit alone:

```sh
source scripts/env.sh
python3 scripts/audit_axioms.py
lake env lean Checks.lean
```

Use the pinned dependencies without updating them. See [setup details](docs/CLOUD_CODEX.md). The upstream checks are finite checks of the paper's fixed input data, not a substitute for the Lean arguments. The upstream inputs for the finite checks and source references are obtained from the commit pinned in [upstream/manifest.json](upstream/manifest.json) and verified against its SHA256 hashes; they are not vendored here.

## Scope of the distribution

This repository includes the Lean sources, Blueprint, audit files, fixed dependency files, verification scripts, and semantic and verification documentation. No new licensing terms are introduced here; external dependencies retain their respective upstream licenses.

## 日本語

本リポジトリは、分類論文の主定理に対応する定理の Lean 形式証明を提供する。形式化の作成には生成AIが広範に利用されている。主定理との数学的同値性の確認は別途行われたものであり、同値性自体の Lean 形式証明や論文中のすべての証明の形式化を意味しない。

根定理は `TriangularGinzburg.classification` である。2026年12月21日に同一の Lean ソースと固定依存関係に対するビルド・公理監査等の成功が報告されている。検証の範囲と実行記録は [notes/verification.md](notes/verification.md) を参照。有限検算およびソース参照に必要な資料の固定情報は [upstream/manifest.json](upstream/manifest.json) に収録する。
