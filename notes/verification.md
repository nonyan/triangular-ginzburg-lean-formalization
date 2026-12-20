# 検証範囲

## 2026-12-21 の再現検証結果（実行報告）

同一の Lean ソース、固定依存関係、検証スクリプトを用いた WSL 上の再現検証について、Claude Code から次の結果が報告された。ここでは報告内容を記録し、本文書の更新後に再実行したという意味ではない。

- Lean 4.35.0（commit eb6cafb）、固定 manifest の依存関係を維持。
- 固定上流資料8件の SHA256 一致と有限検算の成功。
- 全数学モジュールのビルド成功（2184ジョブ）、エラーなし。
- 公理監査5424宣言、根定理の推移的公理依存性は `propext`、`Classical.choice`、`Quot.sound` のみ。
- `Checks.lean` の検査成功、Blueprint と HTML 検証成功（6章、513 manifest targets）。
- リンターおよび docstring の警告は残る。

生成AIを用いた検証作業の実行報告であり、人間の専門家による独立査読を意味しない。

以下は2026-12-15 の検証・数学的照合の記録（当時の結果と範囲）である。

## 数学と形式化

原典commit `65faa9ecb13960b349714d1c1a82188201e1c10f` の定理1.1を Lean で形式証明した。
根の定理は `TriangularGinzburg.classification`（`TriangularGinzburg/Classification.lean`、
公開入口 `TriangularGinzburg.lean` から import）。型は次の通り。

```
TriangularGinzburg.classification.{u} (q : ArrowCounts) (hp : q.Positive)
    (K : Type u) [Field K] :
  List.TFAE [ExistsRegularPotential q K,
             markov q ≤ 0 ∧ markov q ≠ -2,
             UniformWitness.{u} q]
```

- `ExistsRegularPotential q K` は ∃ W : Potential q K, GinzburgRegular W。
- `GinzburgRegular` は実際の Ginzburg 微分 d について、全端点・全重み m・全負次数 n の
  サイクルが同じ成分の境界であること（DG/Grading.lean）。数値条件ではない。
- `UniformWitness.{u} q` は一つの整数 W が存在し、Type u の全可換環 R について
  specialize R W が正則かつ各重みの H⁰ が有限かつ自由であること。整数 W は R より先に量化。
  証明は universe に依らない整数 W（GoodFibers）から構成している。
- 仮定は a,b,c>0 と体 K のみ。代数閉・標数零・有限 GK 次元・Jacobi-finite は仮定しない。
- `#print axioms TriangularGinzburg.classification` は [propext, Classical.choice, Quot.sound]。
  sorry・admit・新規 axiom・native_decide・Lean.ofReduceBool は使っていない
  （有限証明書は `decide +kernel` によるカーネル検査）。

証明の構成（名前空間 TriangularGinzburg）。
- (1)⇒(2): `ExistsRegularPotential.markov_cond`。C≤0 は `GinzburgRegular.nonpositive`、
  C=−2 は `reach_334_iff` で (3,3,4) へ移り `Bad334.universal_334` で矛盾。
  移動は体上の `ExistsRegularPotential.move/reach`（反転・swapBC・変異）。
- (2)⇒(3): `goodFibers_of_markov`。`numerical_descent` で reduced 型へ降り、
  `reduced_goodFibers`（`reduced_cases` の各場合: `DG.PBW.general_pbw`、
  `Certificate.bridge_family_first..fifth`、`Certificate.seed_345`、
  `Certificate.Seed346.seed346_goodFibers`）で整数例を得て、`goodFibers_reach` で戻す。
  最後に `uniform_of_good`（`DG.dg_base_change`）。
- (3)⇒(1): `UniformWitness.over`。
- 変異保存: `Mutation.mutation_regular`、`Mutation.regular_of_quotientTensor`
  （体上、0<a と W の正則性を仮定）。DWZ・Keller–Yang は使わず、corner 語上の反準同型 Φ
  による J(W)(u,v) と J(U)(v,u) の同型、B を通る成分の完全性（T1, T2, R1, R2, BB1, BB2）、
  B での左複体の次元計算（Dims.lean）、左 socle 不在から
  `DG.regular_iff_dimensions_and_socle` を使う。整数版は `goodFibers_move`。

blueprint で Lean 宣言を持たないノードは三つ: bar_koszul_equivalence（同値全体は未証明。
十分方向に要る転置関係 `Koszul.dInt`・`Koszul.exact_transpose` のみ証明）、standard_complex_criterion
（使わず `DG.regular_iff_dimensions_and_socle` で代えた原典経路）、reuse_adapter（監査方針）。
各ノード本文に「形式化の範囲」として明記。他の99ノードは `lean :=` で宣言に結び、
全宣言の存在を `#check` で確認、`vbp check` 成功（2026-12-15）。

## 主定理文の意味監査（2026-12-15、作業者による自己監査）

原典 `paper/article_ja.md`（SHA256一致を確認）の定理1.1・§2.1定義2.1・補題2.2と、
根の定理の型が展開する定義を一つずつ照合した。

| 原典 | Lean | 判定 |
| --- | --- | --- |
| 任意の体 k、正整数 a,b,c | `K : Type u` `[Field K]`、`q.Positive`（a,b,c>0） | 一致。他の仮定なし |
| Q(a,b,c): 0→1 (a本), 1→2 (b本), 2→0 (c本) | `Vertex.A,B,C`、`Arrow.x : Fin a → A→B`、`y : B→C`、`z : C→A` | 一致 |
| C=a²+b²+c²−abc | `markov q : ℤ`（ℕの切り捨て減算なし） | 一致 |
| 斉次三次ポテンシャル Σ T_ijl x_i y_j z_l | `Potential q R = Fin a → Fin b → Fin c → R` | 一致（巡回類の代表） |
| 生成元の次数 (0,−1,−2)、重み (1,2,3) | `Path.degree = −cost`、`Path.weight = cost+1` の和 | 一致 |
| du=0, du*=∂_uW, dt_i=Σ_{s(u)=i}uu*−Σ_{t(u)=i}u*u | `delta`（x'_i ↦ Σ W_ijk y_j z_k 等、t_A ↦ Σ x_i x'_i − Σ z'_k z_k 等） | 一致（三頂点・三逆矢を個別に照合） |
| Leibniz則 | `dPath (g·p) = delta g p + (−1)^cost • g·dPath p` | 一致 |
| 正則: H^j(Γ_W)=0 (j<0)、非完備 | `GinzburgRegular`: 全端点・全重み・全負次数で成分のサイクルが同成分の境界 | 一致（Γ_W は成分の直和で d は成分を保つ。完備版との同値は原典補題2.2で、定理文の対象外） |
| (1) k上の正則ポテンシャルの存在 | `ExistsRegularPotential q K` | 一致 |
| (2) C≤0 ∧ C≠−2 | `markov q ≤ 0 ∧ markov q ≠ -2` | 一致 |
| (3) ∃ W_ℤ ∀可換環 R: 負コホモロジー消滅、H⁰各重み有限自由 | `UniformWitness.{u}`: ∃ W:Potential q ℤ, ∀ R:Type u CommRing, `GinzburgRegular (specialize R W)` ∧ ∀ m, `Module.Finite`∧`Module.Free` (`H0 R _ m`) | 一致（量化順序 ∃∀、同一整数配列を `Int.cast` で写す） |
| H⁰ の重み m 成分 | `H0 R W m = Π_{u,v} H0corner`、`H0corner` は実際の微分の余核を座標同型で移したもの | 一致（Checks.lean で零判定が実際の境界と同値なことを確認） |
| 三条件の同値 | `List.TFAE [(1),(2),(3)]` | 一致 |

注意点（判定に影響しないが明記する）:
- 宇宙: (3) の環は体 K と同じ宇宙 `Type u` を動く。Lean の一つの命題で全宇宙を量化することはできない。
  証明の整数 W は宇宙に依存せず（`goodFibers_of_markov` の `GoodFibers W`）、
  `DG.dg_base_change` は任意宇宙の環に適用できる。Checks.lean で、同じ W が宇宙0,1,2で
  (3) を満たすことを確認した。
- 原典は H⁰ を Jacobian 代数 A_W とも書くが、定理文は H⁰(Γ_W) なので Lean は余核で定義。
  両者の一致は `DG.boundary_zero_iff`・`Certificate.boundary_iff_mem_jacIdeal` で別に証明済み。
- 定理文に使われない補助定義（`GoodFibers` が `Type` の体のみを量化する等）は結論の意味に入らない。

非空虚性と非自明性の確認（Checks.lean、全て通過）:
- (3,3,3)（C=0）で (2)⇒(1) を ℚ 上、(2)⇒(3) を宇宙0で取り出せる。標数2（ZMod 2）でも
  (2)⇒(1) を取り出せることを別途確認（ZMod の cache が要るので Checks.lean には入れていない）。
- (3,3,4)（C=−2）と (1,1,1)（C=2）では (1) が否定される。
- 零ポテンシャルは正則でない（正則性は自明に真な述語ではない）。
- `#print axioms TriangularGinzburg.classification` = [propext, Classical.choice, Quot.sound]。

結論: 形式化した根の定理の主張は、原典の定理1.1を仮定の追加・弱化なしに表している。
この監査は本作業者によるもので、第三者監査ではない。

未実施: 原稿全体の独立査読、新規性の最終確認、定理文と原典の意味の第三者監査。
上記の意味の点検は本作業者による定義の読み合わせであり、外部監査ではない。

## 有限入力

manifestの8ファイルを固定commitから実際に取得してSHA256を確認した。
次の原典のPython検証器を、assertを有効にして実行した。

| 検証器 | 結果と範囲 |
| --- | --- |
| check_article_inputs.py | 345の15項・346の11項と本文表示が一致。改変2例を拒否。334重み5の次元とEuler数29を確認 |
| verify_bridge.py | 144段、6橋指定を確認 |
| verify_345.py | 31段、99件の全標数階数条件を確認 |
| verify_id204.py | 29規則、47重なり、包含0、36状態・89遷移、45係数×9端点を確認 |

これは原典の検証器による有限データの検算であり、それ自体は正則性を示さない。
一般判定の健全性と実際の負コホモロジー消滅は、上記のLean形式証明
（有限条件は `decide +kernel` で再検査）で別途閉じている。

## Lean・Versoとセットアップ

2026-12-15 の Linux x86_64、Lean4.35.0 の環境で `bash scripts/codex_setup.sh` の終了コード0を確認した。
この実行は取得済みのtoolchain・依存・cacheを使う。新規Cloud環境をゼロから作成した検証、
Linux aarch64での実行、アカウント側の環境Publish・タスク起動は未実施。
elanの導入archiveは版と両対応architectureのSHA256を固定し、実行前に照合する。

| 検査 | 実行結果・範囲 |
| --- | --- |
| 依存 | mathlib・公式VersoBlueprintをcommit固定。Lake生成manifestの16依存すべてが40桁のGit commitで固定 |
| 数学library | 公開入口と全数学moduleのbuild成功（2026-12-15） |
| 数値検算 | C(3,3,3)=0、C(3,3,4)=−2、C(3,4,6)=−11をLeanで確認 |
| 推移的公理 | scripts/audit_axioms.pyが全数学moduleをimportし、所有宣言5424個の依存を検査（2026-12-15）。許可はpropext・Classical.choice・Quot.soundのみ |
| Verso生成 | 公式VersoBlueprintでbuild成功。102 statement node（定義4・定理98）（2026-12-15） |
| 実HTML | 全6章の見出しとmanifestの全496参照先のページ・fragmentを確認 |
| Blueprint問い合わせ | vbp query stats、vbp checkが成功。checkは496/496、errors=[] |
| 統合手順 | 2026-12-15 に check.sh の各段（原典hash、全module build と公理監査、Checks.lean、blueprint build、HTML検査）の成功を確認。blueprint段は文面修正後に個別再実行。codex_setup.sh の再実行は未確認 |

宣言数には構造から自動生成された宣言も含まれ、その数の定理の完成という意味ではない。
公理監査は意味の一致・分類定理の完成度を判定しない。
一時的に未証明axiomとsorryを持つmoduleをそれぞれ追加し、監査が拒否することも確認した。
そのmoduleは削除し、清浄な全数学moduleの監査を再実行して成功した。
一部の宣言に docstring 欠落の警告がある。固定した上流VersoBlueprintにはmodule-system warningが2件あるが、buildは成功した。
再利用候補のmathlib API全体と既存の別形式化はソース確認であり、全候補の移植・再ビルドではない。

## 最終確認

根の定理 `TriangularGinzburg.classification` の型と推移的公理依存を上に記録した
（Checks.lean でも出力）。定義の意味と証明の成立は別々に点検した。
リポジトリへの反映、環境設定、ビルドや数学的照合の実施状況はそれぞれ別の状態とする。
