# 数学的対象と形式化の契約

更新日: 2026-12-14 (JST)。版: 0.1。  
この文書は主定理の意味と依存関係を固定する。形式証明の実装状況は研究方針・blueprint の状態表示を正本とし、以下の設計案を実装済みと読まない。

## 1. 固定する原典と最終目標

原典は [triangular-ginzburg-classification](https://github.com/nonyan/triangular-ginzburg-classification) の commit
[`65faa9ecb13960b349714d1c1a82188201e1c10f`](https://github.com/nonyan/triangular-ginzburg-classification/tree/65faa9ecb13960b349714d1c1a82188201e1c10f)、
[日本語原稿 `paper/article_ja.md`](https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md) の Theorem 1.1。
以下はその内容の定式化であり、原稿の証明を Lean が検証したという意味ではない。

正整数 a,b,c に対し、矢印数 a,b,c を持つ有向三角箙
0→1→2→0 を Q(a,b,c) とする。整数

`C(a,b,c) = a² + b² + c² - abc`

について、任意の体 k 上で次の三条件を同値として証明する。

1. 三次斉次ポテンシャル W が存在し、その Ginzburg dg 代数 Γ(W) はすべての負コホモロジー次数でコホモロジーが零である。
2. `C(a,b,c) ≤ 0 ∧ C(a,b,c) ≠ -2`。
3. 整数係数ポテンシャル W_Z が存在し、その **同じ係数配列**を任意の可換環 R に写したポテンシャルについて負コホモロジーが消え、各補助重みの H⁰ が有限自由 R 加群になる。

(3) の量化順序は `∃ W_Z, ∀ R, ...` である。`∀ R, ∃ W_R, ...` に弱めない。
定理は a≤b≤c、標数零、代数閉性、有限 GK 次元、Jacobi-finite 性を仮定しない。
矢印数が零の型、正則ポテンシャルの全係数空間の分類、同型類の分類は、この主定理の対象ではない。

最終的な成果は (1)⇔(2) だけでなく (3) を含む。作業途中で (1)⇔(2) を先に証明した場合は、それを明示した中間到達点として報告する。

## 2. 数値と数学的正則性を分離する

以下の名前・module 配置は設計上の候補であり、実在する宣言を保証しない。library の root namespace は `TriangularGinzburg` とする。

- 矢印数は自然数で持ち、主定理・降下定理の仮定に positivity を明記する。
- Markov 型不変量 C は整数値とする。自然数の切り捨て減算で C を定義しない。
- `Admissible` のような数値述語は `C ≤ 0 ∧ C ≠ -2` を表す。
- `GinzburgRegular` は実際の複体の exactness を表す。数値述語を別名にしたもの、任意に選んだ opaque な述語、結論と同値になるように構成した inductive predicate にしない。
- `ExistsRegularPotential` は係数配列 W に対する実際の存在量化である。
- 数値変異 `c ↦ ab-c` を自然数で実装する場合は、必要な `c < ab` または `c ≤ ab` を証明した後に整数表示との一致を使う。
- 数値降下の停止は a+b+c の減少による整礎帰納で証明する。有限範囲の全探索を全型の証明と扱わない。

仮定付き接続補題を置く場合は、未証明の数学的入力をすべて明示的引数にし、名称と blueprint に conditional と記す。これは未証明入力を解消した主定理には数えない。`axiom` や `sorry` を使って接続を埋めない。未完成の定理は blueprint に型・証明計画・依存先を書き、証明済み library の既成事実として export しない。

## 3. 三次ポテンシャルと符号

可換環 R 上の三次ポテンシャルは、係数配列

`Fin a → Fin b → Fin c → R`

により表せる。対応する巡回語の代表は x_i y_j z_l とする。道は移動順に **左から右** に書く。この三角箙ではこの表現により各三次巡回類を一度だけ扱える。巡回同値類の一般理論や 1/3 の除算を先に実装する必要はない。

Γ(W) の生成元と二つの次数は次の通り。

| 生成元 | コホモロジー次数 | 補助重み | 向き |
|---|---:|---:|---|
| 通常矢 u | 0 | 1 | 元の箙と同じ |
| 逆矢 u* | −1 | 2 | u と逆 |
| 各頂点の loop t_i | −2 | 3 | i→i |

微分は

- d(u)=0。
- d(u*)=∂_u W。
- d(t_i)=Σ_{source(u)=i} uu* − Σ_{target(u)=i} u*u。
- d(pq)=d(p)q+(-1)^{degree(p)}p d(q)。

とする。微分の weight 保存と d²=0 を証明する。標数2では符号をその環に写すだけであり、別定義にしない。
変異後の通常矢を表す双対記号と、ここでの次数−1の逆矢を型・名前で区別する。

辺の置換に関しては、巡回置換と全矢反転を扱う。Γ の反転には graded opposite の符号と loop の符号変更が必要となる。
一方、有限積表に使う F=E^op は **通常の opposite** である。二つを同一の符号規約とみなさない。

## 4. 小さい意味論モデル

初期実装は重みごとの有限自由な道複体を候補とする。これは一般の完備 dg 代数や導来圏を整備する前に、主定理に必要な exactness を正確に表すための設計である。

weight q、コホモロジー次数 −n、端点 i→j を持つ増大箙の道の有限集合を P(q,n,i,j) とする。これを基底とする R 加群を

`D(q,n,i,j) = P(q,n,i,j) →₀ R`

とし、微分を R 線形写像

`δ(q,n,i,j) : D(q,n+1,i,j) →ₗ[R] D(q,n,i,j)`

として構成する。各生成元の weight は正なので、固定 weight では有限個の道しかない。負次数の大きさも weight により有界となる。

必須の意味論的証明:

1. 生成元上の微分から、符号付き Leibniz 則による道上の微分を定める。
2. 端点・weight・次数が宣言通り保たれることと δ_n ∘ δ_{n+1}=0。
3. 上記基底と線形写像が、通常の非完備 Ginzburg dg 代数の weight 別複体と一致すること。
4. 全 weight を取ることと、Γ(W) の全負コホモロジーの消滅との同値。

この比較が無い間は、有限複体の定義を置いただけで原論文と同じ対象を形式化したとは言わない。
実際の微分から生成しない任意の matrix family を渡し、exactness の形式だけを検査することでも代用しない。

このモデルの正則性は、すべての q,n,i,j に対する

`range (δ(q,n+1,i,j)) = ker (δ(q,n,i,j))`

で表せる。これは D(q,n+1,i,j) の位置、すなわち全負コホモロジー次数の exactness を要求する。
H⁰ は D(q,0,i,j) を δ(q,0,i,j) の像で割ったものとする。

可換環上で H⁰ が有限自由とは、例えば有限集合を基底に持つこと、またはある N に対する `R^N` との線形同型の存在として表す。有限生成だけ、projective だけ、体ごとの次元の一致だけでは足りない。

完備版を必要とする変異定理を再利用する場合は、原論文 Lemma 2.2 の completion 比較を追加する。
「非完備と完備は同じ」と無証明で置かず、weight 別の直和・直積、道長と weight の比較、微分との整合を示す。

## 5. blueprint node と原典の対応

| 原典用略記 | Verso graph の node ID | 原典 | 必須内容 |
|---|---|---|---|
| DEF | weighted_paths; ginzburg_complex; differential_square_zero | §2.1, Definition 2.1 | 上記の実際の複体と正則性 |
| BASE | field_extension_and_symmetry | Lemmas 2.2,2.4 | 体拡大・completion・巡回置換・反転 |
| FLAT | mutation_regular の前提補題 | Lemma 2.3 | 正則性から三 flattening の単射性 |
| EULER | hilbert_identity | Proposition 2.5 | weight 別 Euler 特性、行列 Hilbert 公式 |
| NONPOS | hilbert_nonpositive | Proposition 3.1 | 正則なら C≤0、111/222 の普遍排除 |
| MUT | mutation_regular | Proposition 3.2 | 正則性の変異保存と整数係数例の保存 |
| DESCENT | numerical_descent | Lemma 3.3 | reduced 型への降下、C=−2 の終点 |
| BAD334 | universal_334 | Theorem 4.1 | 全体・全 W に対する334型の障害 |
| BAR | finite_multiplication_table; bar_koszul_equivalence | Proposition 5.1 | 有限積表の dual bar と Γ の比較 |
| FILTER | filtration_soundness | Proposition 5.2 | 部分空間/colon 証明書の健全性 |
| STANDARD | standard_complex_criterion | Proposition 5.3 | 標準ポテンシャル複体による判定 |
| SPLIT | integral_split_base_change | Proposition 5.4 | 全体で exact な整数複体の分裂 |
| PBW | monic_rewriting_soundness; general_pbw | Lemma 6.1, Theorem 6.2 | monic rewriting と一般整数構成 |
| BRIDGE | coordinate_certificate_soundness; bridge_seeds; bridge_extension | Proposition 7.1, Corollary 7.2 | 座標証明書、架橋保存、五開始例 |
| SEED345 | integer_rank_soundness; seed_345 | Theorem 8.1 | 符号付き345型の整数例 |
| SEED346 | finite_automaton_identity; seed_346 | Theorem 8.2 | rewriting による346型の整数例 |
| CASES | reduced_cases | §9 | reduced 領域の算術的分岐・非負反復回数・サイズの一致 |
| COVER | reduced_coverage | §9 | CASES の各分岐を実際の整数正則ポテンシャルで実現 |
| MAIN | necessary_condition; full_classification | Theorem 1.1 | 三条件の同値 |

必要性は EULER→NONPOS と DESCENT+MUT+BAD334。
十分性は DESCENT→COVER→(PBW/BRIDGE/SEED345/SEED346)→整数 MUT→SPLIT。
これ以外の一般化・成長分類を先行させない。

## 6. 主要な証明と未解決部分

### 6.1. MUT: 数値変異と正則性の保存

数値式 C(a,b,ab−c)=C(a,b,c) だけでは正則性は移らない。

原論文は Keller–Yang の *Derived equivalences from mutations of quivers with potential*、
[著者版 PDF](https://webusers.imj-prg.fr/~bernhard.keller/publ/KellerYangDerEqQuivMut.pdf) の Theorem 6.2、Lemmas 2.9,2.10 を使用する。
§6.1 の基礎体は任意の体で、reduced potential と変異頂点の spherical な単純対象（ここでは loop が無い）を使う。§2.4 の条件 c1–c3 も確認する。Jacobian 代数の有限次元性はこの定理の仮定ではない。別の節の標数零仮定を移入しない。

三角の場合、flattening `Z^∨ → X⊗Y` の像を R₀ とし、商 `(X⊗Y)/R₀` から変異後の三次テンソルを作る。商の次元が ab−c となることだけでなく、得た **実際のポテンシャル**の正則性を示す必要がある。

原論文の整数変異は、すべての体での単射性から整数上の像が直和因子であることを導き、同じ整数基底を全体で用いる。各体で別々の補空間を選ぶだけでは W_Z の一様性を証明できない。

現時点ではこの Keller–Yang の証明が形式化されたと扱わない。既存形式化が利用できなければ、三角・斉次三次に特化した明示的複体比較または Koszul 複体による保存を検討する。これは費用削減の候補であり、未証明の代替補題である。

### 6.2. BAD334: 全標数・全ポテンシャルの障害

目標は任意の体 k、任意の `W ∈ k^3⊗k^3⊗k^4` に対して

- weight 5、corner 0→2 の Jacobian 商の次元が少なくとも30。
- 同じ部分の H⁻¹ の次元が少なくとも1。

を示すこと。有限体やランダム W での rank 実験は代用しない。

Lean では Bad334.universal_334 が H⁰ の実微分の余核と H⁻¹ の核を像で割った商について
両次元下界と非正則性を与える。Jacobian 代数との一般の同定は別課題。
Gale の基点を Vandermonde 行列で構成し、六対を一変数形式冪級数環上で持ち上げる。
分数体上で任意五本の独立性、交差縮約の非消滅、非零スライス結合の階数下界を保ち、
30個の双対元を実際の四種の関係に適用する。行列束の階数比較を経て全係数、全体へ戻す。
従って以下の原論文の経路のうち、特に第5段の一般性自体を証明したとは主張しない。

1. 体拡大による rank と有限複体のコホモロジーの保存を示してから代数閉包へ移る。
2. 3×3 行列 M の明示的な25個の非消滅条件が、任意の標数の無限体上で同時に満たせることを示す。
3. `[I|M]` と `[-Mᵀ|I]` から六つの rank-one 行列を作り、唯一の線形関係と5次元の span を示す。
4. 直交空間に非零 rank-one 行列が無いこと、必要な tangent-space 交差が1次元であることを証明する。
5. 27変数から20個の graph-chart 座標への有理写像について、一次写像の全射性と最低非零斉次項の議論から多項式恒等式の判定に十分な一般性を示す。
6. 当該 Jacobian 商の双対に30個の独立元を作る。
7. 295次 minor の消滅が36個の係数全体に広がることを示し、任意の W に戻す。
8. weight 5 の複体の基底計数 (8,163,450,324)、左端の単射、Euler 特性29を用いる。

295次 minor の全列挙や、一般の Grassmannian/scheme 理論の実装を初手にしない。原稿は graph chart と多項式恒等式で議論しており、その範囲の形式化を優先する。標数零の Jacobian criterion に置き換えると対象を失う。

### 6.3. BAR / FILTER / STANDARD: 有限検証の意味

原論文では E の次数0,1,2,3を有限積表で与え、dual bar 複体の固定 weight 部分を Γ と符号まで比較する。
FILTER は colon 等式から短完全列を作り、homological degree と部分空間次元に関する二重帰納で全次数の Koszul 性を得る。
colon 参照のグラフに非巡回性は要求しない。参照が循環しても homological degree が下がる。

STANDARD は、concise、全次数 Hilbert 公式、全出矢による右消滅空間が零、という条件から標準複体の完全性を導き、Koszul 双対性で Γ の正則性へ戻す。
一般の Tor/Ext API を再利用するか、有限積表の bar 複体に特化するかを実装前に比較する。いずれの経路でも、有限 checker から全負コホモロジー消滅への証明を省略しない。

### 6.4. SPLIT: 任意の可換環

採用した証明は三項ごとの分裂である。各素数での持上げから像の飽和と有限生成な可除商の消滅を得る。
Split.splitComplex は分解座標で微分を (x,y) ↦ (y,0) とする。
DG.tensorEquiv、DG.natural は実際の有限道基底でテンソル後の微分を同定する。
DG.H0 は座標同型で移した微分の余核を全端点対で有限直積したもの。正次数は零。
DG.dg_base_change は固定した整数 W の GoodFibers から任意の可換環での結論を導く。
この入力を各許容型で供給する証明がまだ必要である。

Q 上の exactness だけでは不十分。各素数 p の障害を排除する全標数の入力が必要。
一方で完成目標のために一般の普遍係数定理を独立に形式化する必要はなく、上の有限自由複体の分裂で十分である。

## 7. 固定証明書と信用の境界

原典の有限入力は次の三点である。

| 原典ファイル | 内容 | 数学的な出口 |
|---|---|---|
| `certificates/bridge_direct.json` | 五開始例、144非空状態、6橋指定 | FILTER と架橋保存 |
| `certificates/345_signed.json` | 15項の整数テンソル、31段、99 rank 条件 | unit minor の全標数性と FILTER |
| `certificates/id204.json` | 11項、29 monic 規則、47 overlaps、36 DFA states | Diamond lemma、Cayley–Hamilton、STANDARD |

出典を固定し、入力の hash を検査することと、その内容の正しさを証明することを区別する。
外部 Python や JSON converter は探索・変換の補助であり、定理の oracle にしない。

証明済みとするには、次の三層を分けて完了させる。

1. **入力同定**: 原典と同じ係数・支持・規則・部分空間であること。
2. **有限検証**: Lean 内の命題に対して checker の結果が受理されること。
3. **健全性**: checker の条件から、任意の体・全次数で実際の正則性が従うこと。

345 の Q 上の rank 計算には、単位の最大小行列式と整数上の高次 minor の消滅を組み合わせる。
346 の最初の45項の一致には、DFA と Euler 漸化式の直和が45次元であることと Cayley–Hamilton による全次数への延長が必要。
bridge データの巡回順は (X,Z,Y)、345 は (X,Y,Z)。入れ替えを明示する。

原典リポジトリには確認時点で明示的 LICENSE が見当たらない。原典へのリンクと数学的入力の出典を保持し、Python 実装や本文を許諾済みとしてそのまま vendor しない。必要な実装は公開ライブラリの許諾を確認して再利用するか、この契約に従って作成する。
