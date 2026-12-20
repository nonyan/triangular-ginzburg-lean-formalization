import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import TriangularGinzburg

open Verso.Genre
open Verso.Genre.Manual
open Informal

-- Explicit ASCII `file` metadata prevents Japanese title slug collisions in this Verso pin.
#doc (Manual) "三角 Ginzburg 正則性の存在分類：形式化 blueprint" =>

2026-12-14・v0.1。対象は [分類論文の固定版](https://github.com/nonyan/triangular-ginzburg-classification/tree/65faa9ecb13960b349714d1c1a82188201e1c10f)
の定理1.1である。主定理は `TriangularGinzburg.classification` として Lean で証明済み（推移的公理は propext・Classical.choice・Quot.sound のみ）。原論文に証明があることと、
Lean のカーネルが証明を確認したことは別の状態として扱う。

最初に原論文との意味の一致と再利用資産の境界を確認し、その後に小さいノードから実装する。
実際の宣言を import してから `(lean := "完全修飾名")` を対応するノードへ追加する。
予定名だけの宣言や仮定付き分類定理を完成した分類として登録しない。
意味の監査と最終宣言の推移的な公理監査は、blueprint の表示とは独立した完了条件である。

:::source_document "classification"
%%%
title := "三角箙における Ginzburg 正則ポテンシャルの存在分類：65faa9ecb13960b349714d1c1a82188201e1c10f"
kind := .text
%%%
:::

# 到達点と意味の固定
%%%
tag := "section-semantics"
file := "semantics"
%%%

:::group "semantics"
道、二重次数、実際の微分、正則性を固定し、既存実装を接続する。
:::

:::definition "numeric_interface" (parent := "semantics") (lean := "TriangularGinzburg.ArrowCounts, TriangularGinzburg.ArrowCounts.Positive, TriangularGinzburg.markov, TriangularGinzburg.NumericallyAdmissible")
矢印数は自然数の三つ組、主定理の範囲は三成分が正の場合である。
$`C=a^2+b^2+c^2-abc` は整数として計算する。
数値的許容性は正値性と $`C\leq0, C\ne-2` の連言であり、正則性の定義ではない。
:::

:::definition "weighted_paths" (parent := "semantics") (lean := "TriangularGinzburg.Potential, TriangularGinzburg.DG.Arrow, TriangularGinzburg.DG.Path, TriangularGinzburg.DG.Path.weight, TriangularGinzburg.DG.Path.degree, TriangularGinzburg.DG.piece, TriangularGinzburg.DG.finite_bounded, TriangularGinzburg.DG.coordinates") (uses := "numeric_interface") (priority := "high")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 39, endLine := 64 }, citation := "第2.1節・定義2.1" }] }
%%%
頂点は $`0,1,2`、通常矢は $`x_i:0\to1,y_j:1\to2,z_l:2\to0`。
道は移動順に左から右へ読む。任意の可換環 $`R` 上の三次ポテンシャルは
有限配列 $`T_{ijl}\in R` による $`W=\sum T_{ijl}x_i y_j z_l` で表す。
通常矢、逆矢、頂点ループの次数は $`0,-1,-2`、重みは $`1,2,3`。
合成可能な道を基底とする有限支持加群から、固定重み・次数・端点の有限自由部分を作る。
三頂点で添字付けた九種類の拡大矢と、その左付加で生成される端点付き道を用いる。
`Quiver.Path` の末尾付加と異なり、先頭の生成元に沿って再帰する。
重みと整数次数は道に沿って加算し、固定成分は該当基底の張る部分加群とする。
重み上限に関する帰納法で、空の道と各先頭矢に対する有限集合の像の和集合に含める。
`Finsupp.supported_eq_span_single` と `Finsupp.supportedEquivFinsupp` により
固定成分を該当する有限集合上の有限支持関数に同定する。
:::

:::definition "ginzburg_complex" (parent := "semantics") (lean := "TriangularGinzburg.DG.delta, TriangularGinzburg.DG.dPath, TriangularGinzburg.DG.d, TriangularGinzburg.GinzburgRegular") (uses := "weighted_paths") (priority := "high")
微分は $`du=0,du^*=\partial_uW`、
$`dt_i=\sum_{s(u)=i}uu^*-\sum_{t(u)=i}u^*u` を満たす次数1の導分。
Leibniz 符号は左因子のコホモロジー次数で決まる。
正則性はこの微分について全重みと全負次数で $`\ker d=\operatorname{im}d` が成立すること。
各矢 $`g` に対し、左付加作用素 $`L_g` と生成元微分の左作用 $`D_g` を作る。
道に再帰し $`dL_g=D_g+(-1)^{|g|}L_g d` と定め、`Finsupp.linearCombination` で延長する。
逆矢では残る二辺を進む二つの左付加を係数配列で総和し、ループでは上記二和の差を用いる。
正則性は各負次数の斉次サイクルへの斉次原像の存在とする。
数値条件・有限次数の計算・Hilbert 級数の正値性をこの定義の代用にしない。
:::

:::theorem "weighted_d_squared" (parent := "semantics") (lean := "TriangularGinzburg.DG.d_left, TriangularGinzburg.DG.d_delta, TriangularGinzburg.DG.d_mem, TriangularGinzburg.DG.d_squared") (uses := "ginzburg_complex") (priority := "high")
微分は重みと端点を保ち、$`d^2=0`。次数は1上がる。
:::

:::proof "weighted_d_squared"
生成元上で確認する。ループでは巡回項ごとに
$`\sum u\partial_uW-\sum(\partial_uW)u=0`。導分の二乗の混合項は符号で相殺する。
ループの二つの三重和は `Finset.sum_comm` で順序を揃える。
$`dD_g=-(-1)^{|g|}D_g d` を得れば道長帰納で二乗零となる。符号は可換環内で計算し標数2も含める。
:::

:::theorem "component_exactness" (parent := "semantics") (uses := "weighted_d_squared") (lean := "TriangularGinzburg.DG.C, TriangularGinzburg.DG.diff, TriangularGinzburg.DG.diff_sq, TriangularGinzburg.DG.regular_iff_exact, TriangularGinzburg.DG.piece_eq_bot_of_pos, TriangularGinzburg.DG.d_zero_degree")
端点と重みを固定した次数 $`-n` の道加群を $`C_n` と書く。
微分を制限した $`d_n:C_{n+1}\to C_n` は $`d_n d_{n+1}=0` を満たす。
正則性は全端点・全重みで各自然数 $`n` に対し $`C_{n+1}` で完全であることに同値。
正の次数成分は零で、次数0からの微分は零となる。
:::

:::proof "component_exactness"
次数保存の式と二乗零を部分加群に制限し、負整数を $`-(n+1)` と書く。
mathlib の Function.Exact により部分加群の元の等式を元の道加群の等式へ移す。
各生成元の次数が非正なので道の長さについての帰納で正次数の基底がないことを示す。
:::

:::theorem "integral_differential" (parent := "semantics") (lean := "TriangularGinzburg.DG.cast, TriangularGinzburg.DG.cast_basis, TriangularGinzburg.DG.cast_mem, TriangularGinzburg.DG.cast_d") (uses := "weighted_d_squared")
整数係数の道の線形結合を任意の可換環 $`R` に整数線形に写す。
各道の基底、端点、次数と重みを保ち、整数ポテンシャルの微分は
同じ配列の $`R` への像から得た微分と可換である。
:::

:::proof "integral_differential"
`Finsupp.linearCombination` で道基底を送る。左付加と可換であるため、
生成元微分の有限和と符号を整数スカラー倍として移せる。道の長さで帰納してから
整数線形性で延長する。これは写像の可換性であり、任意環での完全性には別途分裂が必要である。
:::

:::theorem "total_negative" (parent := "semantics") (lean := "TriangularGinzburg.DG.graded, TriangularGinzburg.DG.TotalRegular, TriangularGinzburg.DG.regular_iff_total") (uses := "weighted_d_squared")
各端点で重みを固定せず有限支持の次数別複体を取ると、全負次数での完全性は
重み別正則性と同値である。
:::

:::proof "total_negative"
重み射影を基底上の指示関数で定め、微分と可換であることを同次性から示す。
有限支持鎖は十分大きな上限までの射影の和に等しい。各射影の原像を同じ有限範囲で足せばよい。
逆に任意の原像を指定の重みへ射影する。
:::

:::theorem "differential_square_zero" (parent := "semantics") (uses := "weighted_d_squared, total_negative") (lean := "TriangularGinzburg.DG.d_squared, TriangularGinzburg.DG.boundary_zero_iff, TriangularGinzburg.Certificate.boundary_iff_mem_jacIdeal")
この複体の零次コホモロジーは Jacobian 代数である。
:::

:::proof "differential_square_zero"
零次の境界は逆矢一個の道の像であり、両側関係イデアルと一致させる。
:::

:::theorem "reuse_adapter" (parent := "semantics") (uses := "differential_square_zero") (priority := "high")
再利用する既存の複体と上の具体的複体の、重み・端点を保つ鎖同型または定義の一致を示す。
左右の積、通常と符号付きの反対代数、逆矢の次数、ループの符号を照合する。
形式化の範囲: 監査方針のノードであり対応する宣言はない。採用した外部依存は mathlib と公式 Verso Blueprint のみで、既存の個別形式化のコードは取り込んでいない。
:::

:::proof "reuse_adapter"
宣言・依存閉包・公理・ライセンス・公開範囲を監査する。抽象的な `Regular` を仮定する
criterion は、その仮定を実際の複体について証明してから使う。
公開許諾を確認できないコードはこの公開リポジトリに複製しない。
:::

:::theorem "concise" (lean := "TriangularGinzburg.GinzburgRegular.injective_x, TriangularGinzburg.GinzburgRegular.injective_y, TriangularGinzburg.GinzburgRegular.injective_z") (parent := "semantics") (uses := "weighted_d_squared")
任意の可換環上で正則なら三方向の係数行列は単射である。特に第三方向では
行を (i,j)、列を k として成分を T i j k とする。
:::

:::proof "concise"
次数と重みの和が道長なので重み2・次数−2の道は存在しない。
行列の核ベクトルで逆矢の線形結合を作る。有限和を交換すればその微分は零。
正則性で境界となり、入る項が零だから各逆矢の Finsupp 係数も零。
mathlib の Matrix.toLin' と商テンソルの flatten を共用する。
:::

:::theorem "cyclic_rotation" (parent := "semantics") (lean := "TriangularGinzburg.ArrowCounts.rotate, TriangularGinzburg.Potential.rotate, TriangularGinzburg.DG.rotate_d, TriangularGinzburg.DG.rotate_three, TriangularGinzburg.GinzburgRegular.rotate, TriangularGinzburg.ginzburgRegular_rotate_iff") (uses := "weighted_d_squared")
任意の可換環上、型 $`(a,b,c)` の係数 $`W_{ijk}` に対して
型 $`(b,c,a)` の $`W'_{jki}=W_{ijk}` は元のポテンシャルと同値な正則性を持つ。
:::

:::proof "cyclic_rotation"
頂点を $`0,1,2` から $`2,0,1` へ巡回し、通常矢と逆矢の添字は維持する。
ループは頂点に沿って移す。各生成元の微分の二重和または差は同じ順序で移る。
`Finsupp.linearCombination` で延長し、左付加との可換性と道長帰納から微分との可換性を示す。
重みと次数を保ち、三度の適用は道ごとに恒等なので、二度の適用でサイクルを戻して原像を取れる。
:::

:::theorem "graded_reversal" (parent := "semantics") (uses := "weighted_d_squared") (lean := "TriangularGinzburg.DG.Reverse.rev_d, TriangularGinzburg.DG.Reverse.rev_rev, TriangularGinzburg.DG.Reverse.rev_mem, TriangularGinzburg.GinzburgRegular.reverse, TriangularGinzburg.ginzburgRegular_reverse_iff")
任意の可換環上で $`W_{ijk}` と $`W^{op}_{jik}=W_{ijk}` の正則性は同値。
端点は頂点0と2を交換してから逆順にし、次数と重みを保つ。
:::

:::proof "graded_reversal"
通常矢と逆矢の添字を保ちつつ第一辺と第二辺を交換する。ループに負号を付け、
道を逆順にするとき逆矢同士が交差するたびに負号を付ける。
符号付き右付加を道の長さで再帰的に定義し、左付加との符号付き交換、
微分との Leibniz 則を証明する。左付加を右付加へ写す有限支持線形写像を用いる。
生成元の逆矢では有限和の順序を交換し、ループでは出入が交換されて符号が消える。
二重反転で元に戻るのでサイクルの原像も移送できる。
:::

:::theorem "regular_field_extension" (parent := "semantics") (uses := "component_exactness, weighted_paths") (lean := "TriangularGinzburg.DG.extend, TriangularGinzburg.DG.extend_d, TriangularGinzburg.DG.extensionEquiv, TriangularGinzburg.DG.extension_diff, TriangularGinzburg.DG.regular_faithfullyFlat, TriangularGinzburg.DG.regular_field_extension")
任意の可換環の忠実平坦な拡大 $`R\to S` で、三次ポテンシャル $`W` の正則性は係数拡大
$`W_S` の正則性と同値である。特に、任意の体拡大が正則性を保存・反映する。
:::

:::proof "regular_field_extension"
道上の有限支持関数の各係数に構造写像を施す。左付加および生成元の微分と可換なので、
符号付きの Leibniz 則に沿って全微分と可換である。{uses "weighted_paths"}[] の基底に
`Algebra.TensorProduct.basis` を適用し、テンソル後の微分と拡大先の微分を同定する。
{uses "component_exactness"}[] の三項ごとに mathlib の
`Module.FaithfullyFlat.lTensor_exact_iff_exact` を使う。体拡大は非零の自由加群なので忠実平坦である。
:::

:::theorem "field_extension_and_symmetry" (parent := "semantics") (uses := "differential_square_zero, regular_field_extension, concise, cyclic_rotation, graded_reversal") (lean := "TriangularGinzburg.DG.regular_field_extension, TriangularGinzburg.DG.regular_faithfullyFlat, TriangularGinzburg.ginzburgRegular_rotate_iff, TriangularGinzburg.ginzburgRegular_reverse_iff, TriangularGinzburg.GinzburgRegular.injective_z")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 65, endLine := 85 }, citation := "補題2.2–2.4" }] }
%%%
体拡大は正則性を保存・反映する。正則性は三つの flattening の単射性を強制する。
巡回置換と全矢反転は正則性を保つ。完備版と非完備版の正則性は同値である。
:::

:::proof "field_extension_and_symmetry"
固定重みの有限複体の階数を使う。flattening の核は重み2・次数−1のサイクルで入る微分がない。
反転ではループを負号付きで送る。完備化は重み別直積、非完備版は直和として比較する。
:::

# 必要性
%%%
tag := "section-necessity"
file := "necessity"
%%%

:::group "necessity"
Hilbert 級数による非正値条件と、334型の普遍障害・変異による例外排除。
:::

:::theorem "corner_euler" (parent := "necessity") (uses := "component_exactness, weighted_paths") (lean := "TriangularGinzburg.DG.exact_D, TriangularGinzburg.DG.finrank_P, TriangularGinzburg.DG.euler_partial, TriangularGinzburg.DG.euler_eq_finrank, TriangularGinzburg.DG.euler_nonneg")
体 $`K` 上の正則な三次ポテンシャルについて、始点 $`u`・終点 $`v`・重み $`m` を固定する。
次数 $`-n` の道の数を $`p_n` とすると
$`\sum_{n=0}^{m}(-1)^n p_n=\dim_K H^0_{u,v,m}\geq 0`。
ここで $`H^0_{u,v,m}` は道基底で座標表示した次数零への微分の余核である。
:::

:::proof "corner_euler"
座標表示での完全性を {uses "component_exactness"}[] から線形同型で移す。
{uses "weighted_paths"}[] の道基底に `Module.finrank_eq_nat_card_basis` を使い、
次数 $`-n-1` から入る微分の階数を $`r_n` とすれば、階数・退化次数定理により
$`p_{n+1}=r_n+r_{n+1}`。従って途中の和は $`\dim_K H^0_{u,v,m}+(-1)^n r_n`。
重みと次数の和は非負なので $`r_m=0`。
:::

:::theorem "weight_euler" (parent := "necessity") (uses := "corner_euler") (lean := "TriangularGinzburg.DG.WP, TriangularGinzburg.DG.wpFintype, TriangularGinzburg.DG.H, TriangularGinzburg.DG.H_zero, TriangularGinzburg.DG.H_euler, TriangularGinzburg.DG.H_eq_finrank, TriangularGinzburg.DG.H_nonneg")
重み $`m` の道の有限集合 $`WP(q,u,v,m)` 上の符号和
$`H(q,u,v,m)=\sum_p(-1)^{-\deg p}` は重み零で $`\delta_{uv}` となる。
体上の正則なポテンシャルが存在すれば $`H(q,u,v,m)=\dim H^0_{u,v,m}\geq0`。
:::

:::proof "weight_euler"
重み零の道は空の道に限る。符号和を $`-\deg p\in\{0,\dots,m\}` のファイバーに分け、
各ファイバーと次数付きの道の添字集合との全単射を示し {uses "corner_euler"}[] を適用する。
:::

:::theorem "first_arrow" (lean := "TriangularGinzburg.DG.firstA, TriangularGinzburg.DG.firstB, TriangularGinzburg.DG.firstC") (parent := "necessity") (uses := "weighted_paths")
固定重みの全道について次数の符号を足した値を H とする。
始点 A の重み m+1 の値は a 倍の始点 B の重み m の値から c 倍の始点 C の重み m−1 の値を引き、
始点 A の重み m−2 の値を加えたもの。負重みは零。B,C でも巡回的に同様である。
:::

:::proof "first_arrow"
正重みの道を通常矢・逆矢・ループごとに分け、残りの道との全単射を明示する。
`Fintype.sum_equiv` と直和・直積の和の公式で計算する。符号は先頭の cost の偶奇で変わる。
:::

:::theorem "hilbert_identity" (parent := "necessity") (uses := "differential_square_zero, weight_euler") (lean := "TriangularGinzburg.DG.Hmat, TriangularGinzburg.DG.eulerDen, TriangularGinzburg.DG.den_mul_Hmat, TriangularGinzburg.DG.Hmat_eq_of_right")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 87, endLine := 104 }, citation := "命題2.5" }] }
%%%
$`M=\begin{pmatrix}0&a&0\\0&0&b\\c&0&0\end{pmatrix}`、
$`D(t)=I-Mt+M^{\mathsf T}t^2-It^3` とする。正則なら Jacobian 代数の行列 Hilbert 級数は
$`H(t)=D(t)^{-1}`。$`s=t^3` とすると $`\det D(t)=(1-s)(1+(C-2)s+s^2)`。
:::

:::proof "hilbert_identity"
固定重みの有限複体の Euler 特性を計算する。形式級数は係数漸化式に置き換えてもよい。
実際の次元との同定を証明してから、整数行列の計算と係数非負性を利用する。
:::

:::theorem "hilbert_finite_window" (parent := "necessity") (uses := "numeric_interface") (lean := "TriangularGinzburg.hilbert_finite_window")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 112, endLine := 126 }, citation := "命題3.1の有限次数での強化" }] }
%%%
$`C\geq4` とする。各 $`x=a,b,c` について整数列 $`h` が
$`(1+(C-3)s-(C-3)s^2-s^3)\sum h_n s^n=1+(x^2-2)s+s^2\pmod{s^5}` を満たし、
$`h_3,h_4\geq0` なら $`(a,b,c)=(2,2,2)`。これは命題2.5の対角成分に適用する算術補題である。
:::

:::proof "hilbert_finite_window"
$`L=C-2`、$`v=L(L-1)` とおく。係数を順に代入し環の恒等式を使えば
$`h_3=1+(x^2-C)v`、$`h_4=1-(x^2-C)L(v-1)` となる。
$`v,L(v-1)\geq2` なので、整数 $`x^2-C` の正負のどちらも不可能である。
三成分の二乗が等しく、自然数なので共通の値 $`d` を持つ。$`(d-2)d^2=0` と $`d^2=C>0` より結論を得る。
:::

:::theorem "obstruction_111" (lean := "TriangularGinzburg.no111, TriangularGinzburg.regular_gap") (parent := "necessity") (uses := "weighted_d_squared, numerical_descent")
任意の非自明可換環で 111 型は正則にならない。従って正則な正整数型では 0 < C < 4 は不可能。
:::

:::proof "obstruction_111"
原典命題3.1のこの分岐を直接処理する。係数を w とし、
$`z^* y^* - w(t_0 x + x t_1)` は重み4、次数−2のサイクルである。
二逆矢の係数は1。入る微分の始域は重み4、次数−3で道長1を要するが
各生成元の重みは高々3。DG.dPath と Finsupp の単点評価を使う。
:::

:::theorem "scalar222" (parent := "necessity") (uses := "concise") (lean := "TriangularGinzburg.scalar222")
222 型の正則ポテンシャルの二枚の行列を $`W_j=(T_{ijk})_{ik}` とする。
任意の二行列 M,N が両方の j で $`M W_j=W_j N` を満たせば、M と N は同一のスカラー行列である。
:::

:::proof "scalar222"
重み3・頂点0の次数−1の元
$`\sum M_{ih}x_i x_h^*-\sum N_{lk}z_l^*z_k` に実際の微分を適用する。
各三次語の係数は二つの行列積の差で消える。正則性から境界であり、
次数−2の道は頂点ループしかないから、その微分の係数比較で従う。
この補題を行列と余因子行列の積に用いることにより一般テンソルへの特殊化を回避する。
:::

:::theorem "obstruction_222" (lean := "TriangularGinzburg.no222") (parent := "necessity") (uses := "scalar222, concise")
任意の体で 222 型に正則テンソルはない。
:::

:::proof "obstruction_222"
二枚の行列を A,B とする。mathlib の余因子行列を使い M = B adj(A), N = adj(A) B と置く。
両方の行列を絡めるので正則なら同じスカラー行列になる。
非対角成分の零性で四つ、左右の対角成分の比較で残る二つの二次小行列式が消える。
各位置で係数対 (B の成分, −A の成分) が第二方向の核に入り、単射性に矛盾。
原典命題3.1のこの部分には代数閉包も一般点の議論も不要となる。
:::

:::theorem "diagonal_prefix" (parent := "necessity") (uses := "numeric_interface") (lean := "TriangularGinzburg.diagonal_prefix")
終点を固定した整数列の各列について、重み零の値を単位行列とし、
$`H_{Av}(m+1)=aH_{Bv}(m)-cH_{Cv}(m-1)+H_{Av}(m-2)` とその巡回置換を仮定する。
負の重みの項は零とする。このとき $`H_{uu}(3n)` は $`u=A,B,C` の順に
$`x=b,c,a` に対する `DiagonalPrefix` を満たす。
:::

:::proof "diagonal_prefix"
終点 A で $`X_n=H_{AA}(3n),Y_n=H_{BA}(3n+2),Z_n=H_{CA}(3n+1)` とする。
$`X_{n+1}=aY_n-cZ_n+X_n`、$`Y_n=bZ_n-aX_n+Y_{n-1}`、
$`Z_n=cX_n-bY_{n-1}+Z_{n-1}`。初期二段は直接代入する。
以降は三式を左辺に移した残差の線形結合を環の恒等式で計算する。
一段遅らせる作用素を $`s` とし、第一式に $`1+(b^2-2)s+s^2`、
第二式に $`a+(bc-a)s`、第三式に $`ab-c+cs` を掛けて足せば Y と Z が消える。
他の終点は変数を巡回置換する。
:::

:::theorem "hilbert_nonpositive" (lean := "TriangularGinzburg.GinzburgRegular.nonpositive, TriangularGinzburg.ExistsRegularPotential.nonpositive") (parent := "necessity") (uses := "obstruction_111, obstruction_222, first_arrow, weight_euler, diagonal_prefix, hilbert_finite_window")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 108, endLine := 130 }, citation := "命題3.1" }] }
%%%
任意の体上で正則ポテンシャルが存在すれば $`C\leq0`。
:::

:::proof "hilbert_nonpositive"
$`C\geq4` では {uses "hilbert_finite_window"}[] に重み9・12の次元の非負性を適用する。
残る222型は {uses "obstruction_222"}[] の明示サイクルと単射性で除く。
$`0<C<4` は正則性の変異保存を使わない数値降下で111型に帰着し、
重み4の明示サイクルによって除く。
:::

:::theorem "numerical_descent" (lean := "TriangularGinzburg.Move.invariant, TriangularGinzburg.Move.symm, TriangularGinzburg.legal_last, TriangularGinzburg.all_lower_bounds, TriangularGinzburg.numerical_descent, TriangularGinzburg.reach_334_iff, TriangularGinzburg.small_positive") (parent := "necessity") (uses := "numeric_interface") (priority := "high")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 150, endLine := 160 }, citation := "補題3.3" }] }
%%%
$`C` は置換と $`(a,b,c)\mapsto(a,b,ab-c)` で不変。
$`C\leq0` なら、正整数を保つ変異と置換で
$`3\leq a\leq b\leq c, 2c\leq ab` を満たす reduced 型に有限回で到達する。
$`C=-2` の reduced 型は $`(3,3,4)` だけである。
:::

:::proof "numerical_descent"
整数上で不変式を確認する。自然数の切捨て減算を使うなら $`c<ab` を先に証明する。
整列後 $`2c>ab` なら新成分は正で、三成分の和が真に減るので整礎帰納法を使う。
正値な三つ組の隣接交換と合法な末尾変異の反射推移閉包を使う。Reduced は上記四不等式の連言とする。
降下は C < 4 に拡張する。変異で通常の和も減るが、重み付き和 3a+2b+c を使えば隣接逆転でも真に減る。
最小成分が 1 なら整列後に 111 だけが残り、ここへ入る合法変異はない。2 なら C ≥ 4。
関係の合成には mathlib の Relation.ReflTransGen.head、整数恒等式には ring を使う。
例外の同定には C(a,b,c) ≥ −2 と C(a,b,c) ≤ C(a,b,b) を組み合わせ、a=3, b=3 に絞る。
reduced 型の一意性は不要。独立に先行実装できるが、正則性の分類そのものではない。
:::

:::theorem "mutation_coordinates" (parent := "necessity") (uses := "weighted_paths") (lean := "TriangularGinzburg.Mutation.exists_coordinates, TriangularGinzburg.Mutation.exists_quotientTensor_of_injective, TriangularGinzburg.Mutation.QuotientTensor.exact, TriangularGinzburg.Mutation.QuotientTensor.symm, TriangularGinzburg.Mutation.QuotientTensor.map")
合成矢の添字を $`I=\{(i,j)\}`、旧矢の添字を $`J` とする。
体または整数環上で $`M_{(i,j),l}=T_{ijl}` の左逆行列 $`P` があれば、
$`d=|I|-|J|` として $`d` 行の $`Q` と $`d` 列の $`S` が存在し、
$`PM=1,PS=0,QM=0,QS=1,MP+SQ=1`。従って $`Q` は像を割る商の座標である。
反転・並べ替え後の新テンソルの flattening は $`Q^{\mathsf T}` で、
逆向きには $`M^{\mathsf T}` が商写像となる。この五式は任意の可換環への係数変更で保たれる。
:::

:::proof "mutation_coordinates"
mathlib の PID 上の自由加群と行列表示を使う。
$`v\mapsto(Pv,v-MPv)` で直和分解し、$`\ker P` の基底を選ぶ。
逆写像は $`(x,w)\mapsto Mx+w`。転置と環準同型は五式に直接適用できる。
:::

:::theorem "mutation_integral_coordinates" (parent := "necessity") (uses := "mutation_coordinates, integral_local_split") (lean := "TriangularGinzburg.Mutation.exists_integral_quotientTensor")
整数テンソルの第三辺 flattening が全ての体への係数変更で単射なら、
一つの整数商テンソルが存在し、全ての可換環への係数変更後も商テンソルの五式を満たす。
:::

:::proof "mutation_integral_coordinates"
標準基底の係数拡大における線形写像の行列は元の行列を成分ごとに写したものになる。
よって分裂補題を零写像と flattening の二段に適用して整数左逆を得る。
PID 上の座標構成とその係数変更を適用する。
:::

:::theorem "mutation_regular" (parent := "necessity") (uses := "field_extension_and_symmetry, reuse_adapter, mutation_integral_coordinates, outgoing_presentation, degree_zero_relations") (priority := "high") (lean := "TriangularGinzburg.Mutation.Phi, TriangularGinzburg.Mutation.corner_finrank, TriangularGinzburg.Mutation.T1, TriangularGinzburg.Mutation.T2, TriangularGinzburg.Mutation.R1, TriangularGinzburg.Mutation.R2, TriangularGinzburg.Mutation.BB1, TriangularGinzburg.Mutation.BB2, TriangularGinzburg.Mutation.correctDimensions_U, TriangularGinzburg.Mutation.nls_U, TriangularGinzburg.Mutation.mutation_regular, TriangularGinzburg.Mutation.regular_of_quotientTensor, TriangularGinzburg.goodFibers_move")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 132, endLine := 148 }, citation := "命題3.2" }] }
%%%
正整数を保つ変異は Ginzburg 正則ポテンシャルの存在を保存する。
全ての体で正則になる一つの整数ポテンシャルを持つ性質も保存する。
:::

:::proof "mutation_regular"
形式化した証明は DWZ・Keller–Yang を使わず、三角三次の場合の直接の議論による。
体 $`K` 上で $`W` の flattening $`M` と変異 $`U` の転置 $`Q` が座標
$`PM=1, PS=0, QM=0, QS=1, MP+SQ=1` を満たすとする（任意の体で単射性から構成でき、
整数版は整数左逆から得る）。語代数の反準同型 $`\Phi` を
$`z_k \mapsto \sum P_{k,ij} x_i y_j`、$`x_i y_j \mapsto v^U_{ij}` で、頂点 A, C の間の
語（corner 語）に限って定義する。$`\Phi` はヤコビ・イデアルを保ち、逆向きの $`\Psi` と合わせて
$`J(W)(u,v)_m` と $`J(U)(v,u)_{m'}` を同型にする（`corner_finrank`）。
次に $`J(U)` の B を通る成分を、$`W` の正則性（左右の socle 不在と B での左右完全性）から
$`\Phi, \Psi` を往復して示す：B から corner への単射と完全性（`T1`, `T2`）、
その反対対（`R1`, `R2`）、B から B（`BB1`, `BB2`）。これで B での左複体
$`0\to J(B,w)\to J(A,w)^a\to J(C,w)^b\to J(B,w)\to 0`
が完全になり、第一矢の漸化式と組み合わせて全成分の次元が $`H(Q(a,b,ab-c))` と一致する
（`correctDimensions_U`）。左 socle の不在（`nls_U`）と合わせ、
`regular_iff_dimensions_and_socle` から $`U` の正則性を得る。
仮定は $`0<a` と $`W` の正則性だけで、Jacobi-finite・代数閉性・標数を仮定しない。
整数版は任意の体での座標の特殊化に適用する（`goodFibers_move`）。
:::

:::theorem "gale_334" (parent := "necessity") (lean := "TriangularGinzburg.Bad334.gale_ker, TriangularGinzburg.Bad334.gale_finrank, TriangularGinzburg.Bad334.chart_bijective")
任意の体上で全成分非零の3次正方行列 $`M` に対し、
$`(u,v)\mapsto(m_{ij}(v_j-u_i))` の核は両組が同じ定数のものに限り、像は5次元。
第一行・第一列の5成分への射影はこの像からの全単射である。
:::

:::proof "gale_334"
原典第4.2、4.4節。各成分で消去し、係数の差を第一行・第一列の差で復元する。
mathlib の有限次元線形写像の階数・退化次数公式を適用する。
:::

:::theorem "tangent_row_334" (parent := "necessity") (uses := "gale_334") (lean := "TriangularGinzburg.Bad334.tangent_row")
原典補題4.3の行の場合。相異なる行 $`i,k,l` を取る。
全成分非零で、定数1と第 $`i` 行を第 $`k,l` 行でそれぞれ成分ごとに割った
2本の比ベクトルが合わせて独立とする。Gale 像の元の第 $`k,l` 行が
第 $`i` 行の元の行ベクトルに比例すれば、この元は第 $`i` 行だけを残した元の行列の倍数。
:::

:::proof "tangent_row_334"
二つの比例式を各成分で割って差を取り独立性を適用する。両比例係数は零で
列パラメータは定数となる。転置行列にも同じ補題を適用できる。
:::

:::theorem "middle_factor_334" (parent := "necessity") (lean := "TriangularGinzburg.Bad334.middle_factor")
3次元から4次元への二つの線形写像がそれぞれ非零の核を持ち、両像に共通な
非零ベクトルがあれば、両像を消す非零の線形汎関数が存在する。
:::

:::proof "middle_factor_334"
原典第4.5節。各階数は2以下、共通部分は1次元以上なので和は3次元以下。
mathlib の双対零化空間の次元公式を適用する。
:::

:::theorem "middle_coordinates_334" (parent := "necessity") (uses := "middle_factor_334, weighted_paths") (lean := "TriangularGinzburg.Bad334.tau, TriangularGinzburg.Bad334.contraction, TriangularGinzburg.Bad334.contraction_mulVec, TriangularGinzburg.Bad334.middle_coordinates")
334 型テンソルの縮約を $`\tau(x,y)_k=\sum_{i,j} W_{ijk}x_i y_j`、
$`M(z)_{ij}=\sum_k W_{ijk}z_k` とする。
$`x,v\ne0`、$`\tau(x,y)=\tau(u,v)=0`、$`\tau(u,y)\ne0` なら、
$`\sum_{j,k}W_{ijk}y_j z_k=0` と $`\sum_{k,i}W_{ijk}u_i z_k=0` が
全ての $`i,j` で成立する非零の $`z` が存在する。第一条件は $`M(z)y=0` を意味する。
:::

:::proof "middle_coordinates_334"
{uses "middle_factor_334"}[] を $`\tau(-,y),\tau(u,-)` に適用する。
共通値は $`\tau(u,y)` で、非零の核ベクトルはそれぞれ $`x,v` である。
得た汎関数の標準基底での値を $`z_k` とし、両写像に標準基底を代入して和の順序を交換する。
:::

:::theorem "dual_coordinates_334" (parent := "necessity") (lean := "TriangularGinzburg.Bad334.card_edge, TriangularGinzburg.Bad334.dual_independent, TriangularGinzburg.Bad334.finrank_ge_thirty")
体上で5本を標準基底、第6ベクトルをその和の負とする。
第6添字を含む逆向きの対ごとに二つの中間因子が線形独立で、
残りの異なる添字対の中間因子が非零なら、両端にこの基底系を置いた
30個の三重テンソルは座標表示で線形独立。有限次元空間の双対の30元が
線形写像でこの座標族へ写れば、元の空間は30次元以上。
:::

:::proof "dual_coordinates_334"
原典第4.5節末尾。両端の係数を評価する。対角で第6添字のある項を消去してから
非対角で残る各係数を取り出す。有限和の独立性判定を使う。
この座標表示への同定、関係を消すこと、中間因子の存在補題の適用と独立性は別途必要。
:::

:::theorem "euler_obstruction_334" (parent := "necessity") (lean := "TriangularGinzburg.Bad334.euler_obstruction")
体上の次元8,163,450,324の有限複体で左端が単射、右端の余核が30次元以上なら、
右から2番目の核の次元は入射する微分の階数を真に上回る。
:::

:::proof "euler_obstruction_334"
原典第4.7節。mathlib の階数・退化次数公式と部分空間の次元の単調性から、
第2微分の階数は155以下、最後の微分の核次元は156以上。
実際の微分での左端の単射性と右端余核下界はこの補題の入力である。
:::

:::theorem "weighted_orthogonal_334" (parent := "necessity") (uses := "gale_334") (lean := "TriangularGinzburg.Bad334.galeOrthogonal_iff")
任意の体、3次正方行列 $`M,B` に対し、
$`B` が成分ごとの積の総和による対で Gale 像に直交することと、
$`(m_{ij}B_{ij})` の全行和・全列和が零になることは同値である。
:::

:::proof "weighted_orthogonal_334"
原典第4.2節。有限和の順序を入れ替え、二つのパラメータのそれぞれを
単位ベクトルに取って各行和・列和を読む。
:::

:::theorem "rank_one_exclusion_334" (parent := "necessity") (uses := "weighted_orthogonal_334") (lean := "TriangularGinzburg.Bad334.rank_ge_two_of_sums, TriangularGinzburg.Bad334.rank_one_exclusion")
原典補題4.2。任意の体、正方小行列式が全て非零の3次正方行列 $`M` に対し、
Gale 像に直交する非零行列は階数2以上である。小行列は同じ有限順序数からの
行添字と列添字への二つの単射で指定する。
:::

:::proof "rank_one_exclusion_334"
mathlib の列空間の次元公式を使い、階数1の行列を外積に分解する。
両因子の台を比較し、列側の台の方が小さいか等しければ、行側の台から
同じ個数を選ぶ。重み付き行和の零条件をこの正方部分行列に制限し、
`Matrix.mulVec_injective_of_det_ne_zero` で列側因子が零と分かる。
逆の場合は転置して列和から同様に従う。小行列式の非零条件を実現する
パラメータの存在は別途必要。
:::

:::theorem "rank_one_change_334" (parent := "necessity") (uses := "rank_one_exclusion_334") (lean := "TriangularGinzburg.Bad334.rank_one_change")
原典第4.4節。正方小行列式が全て非零の $`M` と可逆な $`A,C` に対し、
$`AP(M)C^{\mathsf T}` に直交する非零行列の階数は2以上である。
:::

:::proof "rank_one_change_334"
成分対をトレースで書き、直交条件を $`A^{\mathsf T}BC` の条件に戻す。
mathlib の可逆行列の積による階数不変性から従う。
:::

:::theorem "opposite_pair_334" (parent := "necessity") (lean := "TriangularGinzburg.Bad334.opposite_pair")
原典第4.5節。体上のベクトル空間から3次正方行列への線形写像が
非零元を常に階数2以上に写すとする。二つの非零元の像がそれぞれ
独立な二つのベクトルの一方と他方を零に写せば、この二つの非零元は独立。
:::

:::proof "opposite_pair_334"
一次関係から得る二つの等しいスカラー倍の像は両方のベクトルを消す。
核の次元は2以上なので階数は1以下となり、スカラー倍は零に限る。
:::

:::theorem "reciprocal_334" (parent := "necessity") (lean := "TriangularGinzburg.Bad334.ratio_independence, TriangularGinzburg.Bad334.reciprocal_transpose")
原典第4.3節の六つの比ベクトル条件は、全成分非零で成分ごとの逆数行列
$`N=(1/m_{ij})` の行列式が非零なら全て従う。これは通常の逆行列とは異なる。
従って、19個の小行列式に加え一つの非消滅条件で足りる。
:::

:::proof "reciprocal_334"
各行 $`i` に関する三つの比ベクトルは、逆数行列の三行の各成分に
$`m_{ij}` を掛けたもの。線形関係を各成分で割り、転置行列の単射性を適用する。
転置の場合も同じ行列式が使える。パラメータの実現は別に示す。
:::

:::theorem "good_vandermonde_334" (parent := "necessity") (uses := "reciprocal_334") (lean := "TriangularGinzburg.Bad334.good_vandermonde")
任意の無限体上で、全ての正方小行列式と成分ごとの逆数行列の行列式が
非零な3次正方行列が存在する。これで原典第4.3節の25条件を同時に満たす。
:::

:::proof "good_vandermonde_334"
二乗が互いに異なる三つの非零元を、既選択の元とその負を避けて順に選ぶ。
これらを $`x_i` とし、行が $`(1,x_i,x_i^2)` の Vandermonde 行列を使う。
2次小行列式は符号を除いて二乗の差、元の差、または差と二元の積である。
行列自体と成分ごとの逆数行列には mathlib の Vandermonde 行列式の非零判定を使う。
この一例は一般性の証明の基点を与える。全ポテンシャルへの拡張は原典第4.4、4.6節を要する。
:::

:::theorem "regular_334_dimension" (lean := "TriangularGinzburg.Bad334.signed_paths, TriangularGinzburg.Bad334.regular_dimension, TriangularGinzburg.Bad334.irregular_of_dimension") (parent := "necessity") (uses := "first_arrow, weight_euler")
正則な 334 型で重み5、端点 A から C の零次群の次元は29となる。
:::

:::proof "regular_334_dimension"
符号付き道数の漸化式を 5 回使い計算し、正則性から得た零次群との次元等式を使う。
主定理には普遍的な下界30からこの等式と矛盾すれば十分で、左端単射は不要。
:::

:::theorem "words_334" (parent := "necessity") (lean := "TriangularGinzburg.Bad334.wordEquiv, TriangularGinzburg.Bad334.relation_cases, TriangularGinzburg.Bad334.d_rel₁, TriangularGinzburg.Bad334.d_rel₂, TriangularGinzburg.Bad334.d_rel₃, TriangularGinzburg.Bad334.d_rel₄, TriangularGinzburg.Bad334.kills_boundaries") (uses := "weighted_paths, weighted_d_squared, component_exactness")
334 型の A から C への重み5の次数0の道は $`x_i y_j z_k x_r y_s` と一意に表せる。
次数 $`-1` では $`z^*zxy,xx^*xy,xyy^*y,xyzz^*` の四型に限る。
各微分は逆矢の位置のみに巡回微分を代入する。符号はすべて正である。
従って四種の二重和を消す道空間上の線形形式はこの成分の全境界で零となる。
:::

:::proof "words_334"
先頭矢の重みと次数を引く。残りの次数は非正なのでループは出現できず、
逆矢を一つ選んだ後には通常矢しか残らない。重み零では端点の一致する空の道を得る。
道の構成子の単射性と `Equiv.ofBijective` を使い、`DG.dPath` の定義から四つの二重和を計算する。最後に `DG.on_piece` で線形に延長する。
:::

:::theorem "independence_334" (parent := "necessity") (uses := "dual_coordinates_334") (lean := "TriangularGinzburg.Bad334.edge_independent")
第4.5節。3行3列行列 p の最初の5本が独立で第6行列はその和の負とする。
{uses "dual_coordinates_334"}[] の中間因子の仮定の下で、324個の XYZXY 語に
$`(x,y,z,x',y')\mapsto p_i(x,y)\zeta_{ij}(z)p_j(x',y')` を対応させる30個の関数は
任意の体上で独立である。この結論に両端の階数1条件は不要である。
:::

:::proof "independence_334"
最初の5本を列とする線形写像の左逆を
`LinearMap.exists_leftInverse_of_injective` で得る。これを両端の XY 座標に順に適用し、
第6行列が全成分 −1 に移ることから既証の座標族に帰着する。
関係空間を消すことと商の双対への移送は別途必要。
:::

:::theorem "lift_334" (parent := "necessity") (lean := "TriangularGinzburg.Bad334.lift_334")
第4.4節の一般性に対する別経路。任意体 K の二つの 334 テンソル $`W_0,W` に対し、
$`F_T(x,y)_k=\sum_{i,j}T_{ijk}x_i y_j` と書く。
$`F_{W_0}(x,y)=0` で、$`(u,v)\mapsto F_{W_0}(u,y)+F_{W_0}(x,v)` が
$`K^4` への全射なら、定数項が $`x,y` の形式冪級数ベクトル $`p,q` で
$`F_{W_0+tW}(p,q)=0` となるものがある。
:::

:::proof "lift_334"
次数 n までの係数を残し、高次は零とした近似解を使う。次数 n+1 での残差の負に
接写像の右逆を適用して次の係数を決める。mathlib の `PowerSeries.coeff_mul` により
次数 n+1 の積係数の変化は畳み込みの両端だけから生じ、tW の項は変わらない。
したがって係数ごとに方程式が成立する。標数による除算はない。
この補題には六点の接写像全射性、独立性の保存や元の W への特殊化は含まれない。
:::

:::theorem "rank_pencil" (lean := "TriangularGinzburg.Bad334.compress, TriangularGinzburg.Bad334.rank_pencil") (parent := "necessity") (uses := "weighted_paths")
体 K 上の同型の有限行列 A,B と単射環準同型 `K[t]` → L（体）に対し、
L 上で B + t A の階数は K 上の A の階数以上である。
:::

:::proof "rank_pencil"
r を A の階数とし、像の基底、右逆と左逆を使い P A Q = I となる矩形行列を取る。
P (B+t A) Q の行列式は −P B Q の特性多項式の像なので零でない。
mathlib の `charpoly_monic` と積の階数不等式を使う。原典第4.4、4.6節の代替として
良い基点 W₀ のまわりで W₀+tW に六つの対を持ち上げ、形式冪級数の分数体上で
重み5の微分の階数上界を示せば、任意の W へ戻せる。持上げと双対元の条件は別に証明する。
:::

:::theorem "rank_transfer_334" (parent := "necessity") (lean := "TriangularGinzburg.Bad334.pencil_entry, TriangularGinzburg.Bad334.rank_transfer, TriangularGinzburg.Bad334.thirty_transfer") (uses := "words_334, rank_pencil, component_exactness")
任意の体 K の 334 型ポテンシャル $`W_0,W` と単射環準同型 $`\varphi:K[t]\to L`（体）に対し、
$`T=\varphi(W_0+tW)` とする。A から C の重み 5 の零次コホモロジーの K 上の W に対する次元は
L 上の T に対する次元以上である。
:::

:::proof "rank_transfer_334"
`DG.D` の次数 −1 から 0 への行列成分を、道の基底ベクトルを微分して係数を読む形に戻す。
次数 −1 の四型の二重和で各成分がポテンシャルに線形である。ループは含まれない。
`LinearMap.toMatrix'` と `rank_pencil` で像の次元を比較し、
`Submodule.finrank_quotient_add_finrank` と零次道の個数の体非依存性で商の次元に移す。
:::

:::theorem "base_slices_334" (parent := "necessity") (uses := "weighted_orthogonal_334") (lean := "TriangularGinzburg.Bad334.testSlices_zero_iff, TriangularGinzburg.Bad334.mix_injective, TriangularGinzburg.Bad334.mix_range")
原典第4.2節の行列 $`M` の成分は全て非零とする。基準行・列を0として、
$`i,j=1,2` に対し $`W^0_{ab,ij}=(\delta_{ai}-\delta_{a0})(\delta_{bj}-\delta_{b0})/M_{ab}`
とする。この四つのスライスは Gale 像に直交する行列の基底となり、各行列との
成分対を四つ並べた写像の核は Gale 像である。
:::

:::proof "base_slices_334"
有限和を展開すると成分対は各成分を対応する行列成分で割った後の四点差分である。
差分零なら第0行と第0列で行・列パラメータを復元できる。スライスの線形結合は
右下2次正方部分の成分で一意に決まり、直交行列の残りの成分は行和・列和で決まる。
:::

:::theorem "base_tangent_334" (parent := "necessity") (uses := "base_slices_334, tangent_row_334, good_vandermonde_334") (lean := "TriangularGinzburg.Bad334.tau_base_zero, TriangularGinzburg.Bad334.pairDerivative_surjective, TriangularGinzburg.Bad334.base_lift_input")
任意の無限体で上記の良い行列と $`W^0` を取れる。二つの行列
$`[I\mid M],[-M^{\mathsf T}\mid I]` の六つの列対を $`(\xi_s,\eta_s)` とし、
$`\tau(x,y)_k=\sum_{a,b}W^0_{abk}x_a y_b` とする。全ての列対で
$`\tau(\xi_s,\eta_s)=0`、かつ
$`(u,v)\mapsto\tau(u,\eta_s)+\tau(\xi_s,v)` は4次元空間に全射。
:::

:::proof "base_tangent_334"
外積は Gale 像に属する。微分の核に入るなら外積の変化も Gale 像に属し、
補題4.3の行の場合とその転置から各変化ベクトルは元の因子の倍数となる。
従って核の次元は高々2で、mathlib の階数・退化次数公式より全射。
:::

:::theorem "base_distinct_334" (parent := "necessity") (uses := "base_tangent_334, gale_334") (lean := "TriangularGinzburg.Bad334.point_independent, TriangularGinzburg.Bad334.base_cross_ne")
上記の六つの外積のうち任意の5本は線形独立である。相異なる二つの添字
$`s,t` に対し $`\tau(\xi_s,\eta_t)\ne 0`。
:::

:::proof "base_distinct_334"
全ての一次関係の係数が一定であることを Gale 写像の核で確認する。
交差収縮が零なら、両点における微分の核を使って、第一因子同士と第二因子同士が
それぞれ比例すると分かる。外積2本だけの非自明な関係が生じ、矛盾する。
:::

:::theorem "specialization_334" (parent := "necessity") (uses := "rank_one_change_334") (lean := "TriangularGinzburg.Bad334.primitive_vector, TriangularGinzburg.Bad334.rank_lt_two_iff_minors, TriangularGinzburg.Bad334.pencil_generic, TriangularGinzburg.Bad334.rank_two_powerSeries, TriangularGinzburg.Bad334.independent_generic, TriangularGinzburg.Bad334.independent_forms_generic")
体 $`K` 上の一変数形式冪級数環 $`A=K[![X]!]` と分数体 $`L` を取る。
$`A` 係数の有限行列族 $`W_k` の定数項の、係数ベクトルが零でない線形結合がすべて
階数2以上なら、$`L` に移した族でも同様である。有限ベクトル族の一次独立性も
定数項から分数体へ移る。これは第4.4節の議論で良い特殊点から変形する際の補題である。
:::

:::proof "specialization_334"
有限個の係数で付値の絶対値が最大の非零成分を取り、全成分をそれで割る。
mathlib の `ValuationRing.mem_integer_iff` で全てが環に戻り、一成分が1なので定数項は非零。
分数体上で階数1以下なら二次小行列式が全て零で、単射な係数写像に沿って元の環でも零、
従って定数項でも零になる。非零成分を支点に外積表示を得て矛盾する。
一次独立性では正規化後の線形関係を同様に定数項へ送る。
:::

:::theorem "formal_line_334" (parent := "necessity") (uses := "base_distinct_334, lift_334, specialization_334, rank_one_exclusion_334, opposite_pair_334, middle_factor_334, dual_coordinates_334") (lean := "TriangularGinzburg.Bad334.lower_infinite, TriangularGinzburg.Bad334.deform_334, TriangularGinzburg.Bad334.thirty_transfer, TriangularGinzburg.Bad334.corner_lower")
原典第4.4、4.6節の代替経路。任意の $`W` に対し形式的直線
$`W^0+tW` の重み5関係行列は Laurent 級数体上で階数294以下となることを示す。
:::

:::proof "formal_line_334"
六つの列対を別々に逐次持ち上げる。次数 $`n>0` での未知項は基点の全射な微分だけに現れる。
持ち上げた外積の任意5本の独立性は定数項で検出でき、スライス階数4から
六つの間の関係は一意で全係数が非零。非零スライス結合の最低次係数で
階数1を排除する。交差収縮が非零であることも定数項で確かめ、30個の独立元の
議論を適用する。元の $`W` への移行には行列束の階数比較を使う。
:::

:::theorem "deform_334" (parent := "necessity") (uses := "lift_334, specialization_334, middle_coordinates_334") (lean := "TriangularGinzburg.Bad334.seriesEmbedding, TriangularGinzburg.Bad334.seriesEmbedding_injective, TriangularGinzburg.Bad334.series_entry, TriangularGinzburg.Bad334.deform_rank, TriangularGinzburg.Bad334.deform_334")
体 $`K` 上の334型の基点 $`W_0` が六対の零点を持ち、各対で接写像が全射、
異なる対の交差縮約が非零、外積の任意の五つが一次独立であるとする。
また非零スライス結合が全て階数2以上とする。任意の $`W` について
$`W_0+XW` を形式冪級数の分数体に移すと、零点・交差非零・任意五つの独立性を満たす六対が存在し、
同じ階数下界が成立する。多項式環からこの分数体への自然な写像は単射である。
:::

:::proof "deform_334"
{uses "lift_334"}[] により各対を持ち上げる。多項式から形式冪級数への係数埋め込みと
分数体への単射を合成する。交差縮約の非零性は定数項に戻して確認する。
{uses "specialization_334"}[] を各五つの外積族とスライス結合に適用し、
{uses "middle_coordinates_334"}[] の縮約行列表示に直す。
:::

:::theorem "quotient_334" (parent := "necessity") (uses := "words_334, independence_334, regular_334_dimension") (lean := "TriangularGinzburg.Bad334.Relations, TriangularGinzburg.Bad334.toCorner_wordClass, TriangularGinzburg.Bad334.independent_on_corner, TriangularGinzburg.Bad334.corner_ge_thirty, TriangularGinzburg.Bad334.irregular_of_edges, TriangularGinzburg.Bad334.corner_ge_iff_rank")
XYZXY の語上の関数 f に対し、隣接する4箇所 XY,YZ,ZX,XY のそれぞれで
巡回微分を代入した和が、全ての周囲の矢と添字について消えれば、f は
実際の重み5・始点0終点2の零次コホモロジーの線形汎関数を定める。
体上でそのような関数が30個独立ならば、この成分は30次元以上で正則性に反する。
語の個数は324なのでこの次元下界は、最後の微分の階数が294以下であることと同値である。
:::

:::proof "quotient_334"
f を他の道で零に延長して `Finsupp.linearCombination` を適用する。
{uses "words_334"}[] から全境界が核に入るので、座標同型の逆を合成し
`Submodule.liftQ` により商へ降ろす。各語の類で評価すれば f に戻り、独立性が従う。
{uses "independence_334"}[] の各関数が四条件を満たすことは別に示す。
:::

:::theorem "edge_relations_334" (lean := "TriangularGinzburg.Bad334.product_relations, TriangularGinzburg.Bad334.lower_of_pairs") (parent := "necessity") (uses := "quotient_334, middle_factor_334, opposite_pair_334")
六つの外積がスライスを消し、全係数非零の関係で和を零に正規化できるとする。
各有向対の中間ベクトルが左右の部分縮約を消せば、対応する五文字の汎関数は
実際の四種類の境界を消す。最初の五つの独立性、逆向きの対の独立性、中間ベクトルの
非零性の下で零次群の次元は30以上となる。
:::

:::proof "edge_relations_334"
六番目を none、他を some で添字付ける。外積に関係の係数を掛ける。
一つ目と四つ目の関係には外積とスライスの直交を、二つ目と三つ目には
中間ベクトルの消滅条件を使う。有限和の外へ定数を出し `corner_ge_thirty` に渡す。
:::

:::theorem "normalize_334" (parent := "necessity") (uses := "numeric_interface") (lean := "TriangularGinzburg.Bad334.span_le_five, TriangularGinzburg.Bad334.normalize_six, TriangularGinzburg.Bad334.independent_normalized")
任意体 K で $`W` を 334 テンソルとする。第三方向の平坦化が単射なら、
全ての k に対して $`\sum_{i,j} W_{ijk}p_{ij}=0` を満たす行列の族の張る空間は次元5以下。
次元5以下の空間を張り任意の五本が独立な六本の行列に対し、各行列に非零係数を掛けて
第六を最初の五本の和の負にでき、最初の五本の独立性は保たれる。
:::

:::proof "normalize_334"
平坦化の階数4は転置しても不変なので九次元からの写像の核は五次元である。
mathlib の `Matrix.rank_transpose` と階数・退化次数定理を使う。
`Fintype.not_linearIndependent_iff` から六本の非自明な関係を選ぶ。
係数が零ならその添字を除いた五本の関係になり矛盾する。非零係数は単元である。
:::

:::theorem "six_pairs" (lean := "TriangularGinzburg.Bad334.six_pairs") (parent := "necessity") (uses := "normalize_334, edge_relations_334, middle_coordinates_334, opposite_pair_334")
六対の外積の任意五つが独立で、同じ番号での縮約だけが零、任意の非零スライス結合が
階数2以上なら、重み5、端点 A から C の実際の零次群の次元は30以上である。
:::

:::proof "six_pairs"
階数条件からスライス写像は単射であり、外積を正規化できる。
異なる番号での非消滅から左右のベクトルは非零で、異なる二つの右ベクトルは独立。
各対に共通の中間因子を選び、逆向きの対の独立性を適用する。
:::

:::theorem "top_injective_334" (parent := "necessity") (lean := "TriangularGinzburg.Bad334.top_cases, TriangularGinzburg.Bad334.top_coeff, TriangularGinzburg.Bad334.top_injective, TriangularGinzburg.Bad334.empty_above_top, TriangularGinzburg.Bad334.above_top") (uses := "component_exactness, weighted_paths")
原典第4.7節。334型、重み5、AからCの成分で次数 $`-4` 以下は零、
次数 $`-3` から $`-2` への微分は任意の係数配列に対して単射である。
:::

:::proof "top_injective_334"
重みと次数の和は道長なので、次数 $`-3` の語は $`t_Az_j^*,z_j^*t_C` のみ。
各像で $`x_0x_0^*z_j^*,z_j^*y_0^*y_0` の係数を読むと順に元の二つの係数を得る。
後者では導分の負号とループの負号が相殺する。道の張る部分加群で線形に延長し
`DG.coord` で `DG.D` の単射性へ移す。重み5の一文字の語は存在しない。
:::

:::theorem "negative_334" (parent := "necessity") (uses := "regular_334_dimension, component_exactness") (lean := "TriangularGinzburg.DG.HnegCorner, TriangularGinzburg.DG.HnegCorner_finrank, TriangularGinzburg.Bad334.four_terms, TriangularGinzburg.Bad334.negative_334")
任意の体上で334型の重み5、端点 0 から 2 の成分を取る。
実際の零次コホモロジーが30次元以上で、次数−3から出る微分が単射なら、
次数−1のコホモロジーは1次元以上である。
:::

:::proof "negative_334"
各生成元の負次数の絶対値の3倍は重みの2倍以下であり、道でも加法性により同じである。
従って次数−4以下は空で、符号付き道数29は4項の次元の交代和である。
座標表示の微分を D と書き、次数−1における核の部分加群として前の像を取り、
商の次元公式を適用する。他の項に次元定理と像の核への包含、左端単射性を使うと、
零次の次元と29の差が次数−1の次元の下界となる。正則性を仮定しない。
:::

:::theorem "corner_lower_334" (lean := "TriangularGinzburg.Bad334.corner_lower, TriangularGinzburg.Bad334.no334") (parent := "necessity") (uses := "base_distinct_334, good_vandermonde_334, deform_334, six_pairs, rank_transfer_334, regular_334_dimension")
任意の体で 334 型の全係数配列について実際の零次群の重み5、端点 A から C の次元は30以上。
従ってこの型に正則例はない。
:::

:::proof "corner_lower_334"
無限体で良い Vandermonde 行列から六対を得て、W₀+tW の形式的直線で持ち上げる。
分数体上の六対の下界を `rank_transfer_334` によって W に移す。
有限体を含む一般の場合は W₀=0 とし、多項式環の分数体で tW に対する下界を得て、
同じ移送定理をもう一度使う。ランダム検査や一般点の仮定は要らない。
:::

:::theorem "universal_334" (parent := "necessity") (uses := "corner_lower_334, top_injective_334, negative_334") (lean := "TriangularGinzburg.Bad334.universal_334")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 162, endLine := 254 }, citation := "定理4.1・第4.1–4.7節" }] }
%%%
任意の体と任意の $`W\in k^3\otimes k^3\otimes k^4` に対し、重み5・端点 $`0\to2` で
$`\dim(A_W)\geq30,\dim H^{-1}(\Gamma_W)\geq1`。334型には正則例がない。
:::

:::proof "universal_334"
{uses "corner_lower_334"}[] の形式冪級数による全係数への移送で零次群の下界を得る。
{uses "top_injective_334"}[] による左端単射と {uses "negative_334"}[] の Euler 計算で
次数−1の商の次元下界を得る。零次群は実微分の余核として扱う。
:::

:::theorem "necessary_condition" (parent := "necessity") (uses := "hilbert_nonpositive, numerical_descent, mutation_regular, universal_334") (lean := "TriangularGinzburg.ExistsRegularPotential.move, TriangularGinzburg.ExistsRegularPotential.reach, TriangularGinzburg.ExistsRegularPotential.markov_cond")
正則ポテンシャルが存在すれば $`C\leq0` かつ $`C\ne-2`。
:::

# 正則性への共通接続
%%%
tag := "section-criteria"
file := "criteria"
%%%

:::group "criteria"
有限積表・書換えの証明書を全重みの正則性へ接続する。
:::

:::definition "finite_multiplication_table" (parent := "criteria") (uses := "weighted_paths") (lean := "TriangularGinzburg.Koszul.mulArrow")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 262, endLine := 268 }, citation := "第5.1節" }] }
%%%
次数0,1,2,3に $`S,V^\vee,V,S` を置く有限代数 $`E_W` を縮約と評価積から定義する。
証明書で使う $`F_W=E_W^{\mathrm{op}}` は通常の反対代数であり符号付きではない。
345型の巡回順は $`(X,Y,Z)`、架橋では $`(X,Z,Y)` である。
:::

:::theorem "bar_koszul_equivalence" (parent := "criteria") (uses := "finite_multiplication_table, differential_square_zero")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 270, endLine := 292 }, citation := "命題5.1" }] }
%%%
固定重みで Ginzburg 複体と有限代数の双対 reduced bar 複体を同定する。
$`W` の正則性と $`E_W` および $`F_W` の Koszul 性は同値である。
形式化の範囲: 同値の全体は証明していない。十分方向で使う内部 bar 微分と実際の微分の転置関係（`Koszul.dInt`、`Koszul.exact_transpose`）だけを証明し、`filtration_soundness` の中で用いた。
:::

:::proof "bar_koszul_equivalence"
$`H^{p-q}(\Gamma_W)_q\cong\operatorname{Ext}^{p,q}_{E_W}(S,S)` の証明に従う。
通常の反対代数 $`F` の語を使うと反転の二項係数符号は相殺する。
非空の真の接頭辞 $`P` ごとに重み和を $`w(P)` として、語に
$`(-1)^{\sum_P (w(P)-1)}` を掛ける。重み $`r+s` の文字を $`r,s` に分裂するとき、
新しい切れ目は一つ。前の部分を $`L` とするとこの因子を bar 符号 $`(-1)^{|L|}` に
掛けた結果は $`(-1)^{|L|+w(L)+r-1}` であり、これは Leibniz 符号と
生成元の分裂符号の積である。可換環での符号恒等式をリスト帰納法で示し、
次に各分裂の係数・端点と微分の和を比較する。
実際の端点付き道では語末切れ目も含める。同じ総重みなら余分な符号は共通である。
既読重み i から始める符号写像を T(i)、全ての評価積を正に取る分裂と
交代和からなる双対 bar 微分を b とする。
生成元を先頭で分裂する場合と後続語内で分裂する場合に分け、
$`T(i)d=(-1)^i bT(i)` を証明する。
最小実装では有限語の複体同型と対角外完全性だけを証明し、一般の Yoneda 積や
$`A_\infty` 圏を先に作らない。双対語の反転、符号、右単純の端点を原論文と照合する。
:::

:::theorem "filtration_soundness" (parent := "criteria") (uses := "bar_koszul_equivalence") (priority := "high") (lean := "TriangularGinzburg.Koszul.KoszulFiltration, TriangularGinzburg.Koszul.KoszulFiltration.bar_exact, TriangularGinzburg.Koszul.KoszulFiltration.regular")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 294, endLine := 316 }, citation := "命題5.2" }] }
%%%
各頂点の部分空間族が零と全空間を含み、非零 $`U` に対する $`U=J\oplus ka`、
一次 colon の核と次元、二次積像の条件を満たせば $`W` は正則である。
:::

:::proof "filtration_soundness"
一次 colon では、線形写像 f を v ↦ T(a,v,−) とする。
積像 B(U) は B(J) と f の像の和である。B(J) による商写像と f の合成、
および商写像の B(U) への制限は像が等しい。後者の核は B(J) と同型なので、
両方に次元定理を使い条件2の部分空間 C が前者の核全体と一致することを示す。
全次数の colon 等式と短完全列を示す。Tor 次数と $`\dim U` の辞書順で帰納する。
colon 参照グラフに非巡回性を要求しない。colon を使うと Tor 次数が減ることが肝要である。
固定内部次数の加群付き bar 複体を使えば、一般の導来関手を経ずに元で追える。
U のサイクルを J に持ち上げ、その境界を C のサイクルとして引き戻す。
C の完全性で得る原像を引けば J のサイクルとなり、J の完全性で終わる。
この追跡と辞書順帰納を分離し、各重みの短完全列を具体的に構成する必要を明示する。
:::

:::theorem "first_exact_euler" (parent := "criteria") (uses := "component_exactness, weight_euler") (lean := "TriangularGinzburg.DG.exact_diff_iff_D, TriangularGinzburg.DG.D_squared, TriangularGinzburg.DG.exact_first_of_euler, TriangularGinzburg.DG.regular_iff_euler_and_higher")
体上で端点 $`u,v` と重み $`m` を固定する。実際の Ginzburg 複体が次数 $`-2` 以下で完全なら、
$`\dim H^0_{u,v,m}=H(q,u,v,m)` から次数 $`-1` の完全性が従う。
従って全重み・両端点でこの次元等式と次数 $`-2` 以下の完全性を示すことは正則性と同値である。
:::

:::proof "first_exact_euler"
{uses "component_exactness"}[] の座標表示で微分 $`D_n:C_{n+1}\to C_n` の階数を $`r_n` と書く。
次数 $`-1` の核次元を $`k` と置く。$`t\ge1` で $`C_t` までの交代和は
$`\dim H^0_{u,v,m}-k+r_1+(-1)^t r_t`。重みと次数の和が非負なので
$`t=m+1` では最終項は零、交代和は {uses "weight_euler"}[] の符号和になる。
よって $`k=r_1` であり、微分の二乗零による像から核への包含は等号である。
次数 $`-2` 以下の完全性はこの議論で仮定しており、別の証明を必要とする。
:::

:::theorem "strip_first_arrow" (parent := "criteria") (lean := "TriangularGinzburg.DG.strip, TriangularGinzburg.DG.strip_left, TriangularGinzburg.DG.strip_other, TriangularGinzburg.DG.strip_mem, TriangularGinzburg.DG.strip_zero_of_lt, TriangularGinzburg.DG.reconstruct, TriangularGinzburg.DG.strip_ext") (uses := "weighted_paths")
拡大矢 $`g:u\to v` から始まる道の先頭を取り除く線形写像を $`S_g` とする。
左付加 $`L_g` に対して $`S_gL_g=1`、異なる先頭矢 $`f` では $`S_gL_f=0`。
$`c=-|g|` とし重み m、次数 n の成分で考えると、像の重みは $`m-(c+1)`、
次数は $`n+c` であり、$`m<c+1` なら像は零。
$`m>0` の各鎖は $`a=\sum_v\sum_{g:u\to v}L_g S_g a` と一意に復元できる。
:::

:::proof "strip_first_arrow"
`Path.cons.inj` で先頭矢と残りの道の一意性を得る。
`Finsupp.lcomapDomain` で基底添字の単射に沿って係数を制限する。
正の重みでは空の道がないため、基底上で二重和のただ一つの項が残る。
`Submodule.span_induction` で復元式を全斉次鎖に延長する。
:::

:::theorem "strip_differential" (parent := "criteria") (uses := "weighted_d_squared, strip_first_arrow") (lean := "TriangularGinzburg.DG.strip_t_d, TriangularGinzburg.DG.strip_reverse_d, TriangularGinzburg.DG.strip_d_of_higher_zero")
先頭矢 $`g` を取り除く線形写像を $`S_g`、その左付加を $`L_g` とする。
$`S_{t_u}d=d S_{t_u}`。逆矢 $`g` の双対の通常矢を $`g^*` とすると
$`S_g d=-L_{g^*} S_{t_u}-d S_g`。一般に $`|f|>|g|` なる全ての先頭矢の成分
$`S_f a` が零なら $`S_g d a=(-1)^{|g|}d S_g a`。ここで $`|g|` は次数の絶対値。
:::

:::proof "strip_differential"
各先頭矢での Leibniz 則に $`S_g` を作用させる。符号付きの末尾微分以外は
$`\sum_f S_g L_{d f} S_f` に等しい。先頭矢の直和と mathlib の `Finset.sum_eq_single`
を用いて道の基底上で確かめ、有限支持線形性で延長する。
$`d f` の各項の先頭矢は必ず $`|f|` より小さい。
逆矢への寄与はループ微分の出入の差のうち入射項だけで、負号が付く。
:::

:::theorem "strip_criterion" (parent := "criteria") (uses := "strip_differential, first_exact_euler, weight_euler") (lean := "TriangularGinzburg.DG.strip_criterion")
任意体で全重み・全端点の零次群の次元が符号付き道数に一致し、
全ての入射通常矢の左付加によって境界となる次数零の元はすでに境界とする。
このとき実際の Ginzburg 微分は負次数で完全である。
:::

:::proof "strip_criterion"
原典命題5.3の十分条件の左右を交換した形を、重み帰納で直接示す。
次数が −2 以下のサイクルで、先頭の cost を 2,1,0 の順に消す。
残る最大 cost の先頭を取った係数はサイクルであり、負次数なら小さい重みの完全性で境界になる。
次数零となるのは元の次数 −2 のループ成分だけ。このとき逆矢成分の微分方程式が
全入射矢による左付加を境界にするため、仮定が使える。原像に先頭を付け直し
符号を補って微分を引くと、より低い cost の項だけが残る。
最後に Euler 等式から次数 −1 でも完全性を回収する。mathlib の有限和と部分加群、
既存の DG.diff と DG.H0corner を使用し、一般の Koszul 双対性は要さない。
:::

:::theorem "socle_necessary" (lean := "TriangularGinzburg.DG.noLeftSocle_of_regular") (parent := "criteria") (uses := "strip_first_arrow, strip_differential, component_exactness")
任意の体で正則なら、各端点・各重みの零次コホモロジー上で全入射通常矢の
左付加の共通核は零である。
:::

:::proof "socle_necessary"
次数0・重み $`m` の $`x` に対し全入射矢による左付加が境界とする。
まず $`t_u x` に、各入射矢の逆矢を原像の先頭に付けたものを負号で足す。
この次数 −2・重み $`m+3` の鎖の微分にはループ・逆矢の先頭成分がない。
微分の二乗零により残った通常矢の末尾は次数 −1 のサイクルで、正則性から原像が取れる。
この原像に通常矢を付けて引けば元の鎖はサイクルとなる。次数 −2 で再び正則性を使って
原像を取り、先頭ループを外せば $`x` の原像を得る。
有限個の補正は mathlib の有限和と先頭射影の直交性を使って同時に構成する。
:::

:::theorem "outgoing_presentation" (lean := "TriangularGinzburg.DG.Presentation.relate, TriangularGinzburg.DG.Presentation.attach, TriangularGinzburg.DG.Presentation.attach_surjective, TriangularGinzburg.DG.Presentation.outgoing_exact") (parent := "criteria") (uses := "strip_first_arrow, strip_differential, component_exactness")
体 K 上で頂点 u,w、自然数 m を固定する。各重みの実際の零次商を $`A_j(v,w)` とする。
u から出る通常矢 g および逆矢 f を用いて次の列は中央で完全、右端で全射となる。
$`\bigoplus_f A_m(t(f),w) \to \bigoplus_g A_{m+1}(t(g),w) \to A_{m+2}(u,w)`。
第一写像の g,f 成分は $`S_g D_f`、第二写像は通常矢の左付加の和である。
ここで $`D_f` は逆矢の巡回微分を左に掛ける作用素。この完全性に正則性を仮定しない。
:::

:::proof "outgoing_presentation"
次数 0 と −1 の鎖からそれぞれ通常矢と逆矢の先頭係数を取り、
各係数を零次商に送る。これは任意の代表元に先頭を付けて足し合わせれば全射である。
次数 0 の全先頭係数が境界なら、原像に通常矢を付けて和を取れば元も境界となる。
次数 −1 の逆矢係数がすべて境界なら、原像に逆矢を付けた和の微分を足して
逆矢係数を消す。ループ係数は正次数なので零であり、残りの微分の通常矢係数は境界である。
第二写像はこの核包含と `LinearMap.liftOfSurjective` で定める。第一写像は逆矢係数の写像の
線形切断を経由して定め、核包含から切断の選び方に依らないことを示す。
右端で零になる代表元は実際の微分の像だから、次数 −1 の原像の逆矢係数が求める原像となる。
:::

:::theorem "degree_zero_relations" (parent := "criteria") (uses := "component_exactness, weighted_paths") (lean := "TriangularGinzburg.DG.Path.append, TriangularGinzburg.DG.lmul, TriangularGinzburg.DG.dPath_insertion, TriangularGinzburg.DG.Path.split_of_degree_neg_one, TriangularGinzburg.DG.insertions, TriangularGinzburg.DG.map_d_piece_neg_one, TriangularGinzburg.DG.boundary_zero_iff, TriangularGinzburg.DG.Presentation.cls_zero_iff_insertions")
任意の可換環上で、端点 u,w と重み m を固定する。次数 0 の境界全体は、
通常の道 p,r と逆矢 f についての挿入 $`p\,\partial_f W\,r`（総重み m）の線形包に一致する。
従って実際の零次商は、通常の道の空間を二次関係の全挿入の張る部分空間で割ったものである。
正則性は仮定しない。
:::

:::proof "degree_zero_relations"
道の次数は非正なので、次数 −1 の道はちょうど一本の逆矢 f を含み、他は通常矢である。
従って $`p\cdot f\cdot r`（p,r は通常の道）と一意に書ける。通常矢の微分は零、
通常の道は輪体なので、この道の微分は $`p\,\partial_f W\,r` に等しい。
次数 −1 の部分空間はこれらの道で張られるから、微分の像は挿入の線形包となる。
:::

:::theorem "strip_equivalence" (parent := "criteria") (uses := "weight_euler, strip_criterion, socle_necessary") (lean := "TriangularGinzburg.DG.regular_iff_dimensions_and_socle")
任意の体上で正則性は全端点・全重みでの零次コホモロジーの次元公式と全入射矢の左付加の共通核消滅の連言に同値。
:::

:::proof "strip_equivalence"
必要性には重み別 Euler 公式と共通核の消滅を用い、十分性には先頭矢による判定法を用いる。
:::

:::theorem "standard_complex_criterion" (parent := "criteria") (uses := "outgoing_presentation, strip_first_arrow, bar_koszul_equivalence, field_extension_and_symmetry, reuse_adapter, strip_differential")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 318, endLine := 354 }, citation := "命題5.3" }] }
%%%
concise なポテンシャルの片側標準複体が完全なら正則である。
$`H(t)D(t)=I` と右消滅空間 $`\{a:aV=0\}=0` は十分条件である。
形式化の範囲: 原典経路の説明であり形式化していない。形式証明ではこの判定を使わず、{uses "strip_equivalence"}[] を反対ポテンシャルに適用して代えた。
:::

:::proof "standard_complex_criterion"
二次関係から右側の完全性を示し、残りを Euler 等式と左端単射性で埋める。
固定重み・両端点で項を順に
$`X_3,X_2,X_1,X_0,S` とする。有限次元で
$`\dim X_3+\dim X_1+\dim S=\dim X_2+\dim X_0` なら、
左端単射・右端全射・位置1,0の完全性から次元定理により位置2で像と核の次元が一致する。
mathlib の `LinearMap.finrank_range_add_finrank_ker` を使う。
二次 Koszul 複体との同定、$`L_4=0`、固定重みの双対化を経て
{uses "bar_koszul_equivalence"}[] に接続する。Hilbert 恒等式だけでは十分ではない。
:::

:::theorem "triangular_elimination" (parent := "criteria") (uses := "weighted_d_squared, weighted_paths") (lean := "TriangularGinzburg.PBW.Cover, TriangularGinzburg.PBW.eliminate, TriangularGinzburg.PBW.regular_of_elimination")
任意の体と三次ポテンシャルを固定し、道の集合 U と自然数値の関数 r を取る。
各負次数の道 p が U に属するか、同じ端点・重みで次数が一つ低い U の道 b の微分で
p の係数が非零かつ他の全ての出現項 t が $`r(t)<r(p)` を満たすとする。
各端点・重み・負次数で U の張る部分空間上に微分を制限して単射なら、
実際の Ginzburg 負コホモロジーは消滅する。
:::

:::proof "triangular_elimination"
第6節の構成に向けた直接の十分条件。mathlib の有限支持加群と部分加群の和を用いる。
微分から p の項を除いた残りに r の整礎帰納法を適用し、非零係数で割れば、各基底道は
U の張る部分空間と一つ低い次数の U の微分像の和に入る。サイクルに対して
微分の二乗が零なので、前者の成分もサイクルとなり、単射性がこれを零にする。
:::

:::theorem "triangular_pivots" (parent := "criteria") (uses := "triangular_elimination") (lean := "TriangularGinzburg.PBW.Leading, TriangularGinzburg.PBW.Distinct, TriangularGinzburg.PBW.injOn_of_pivots, TriangularGinzburg.PBW.regular_of_pivots")
同じ消去条件の下で、U の各負次数の道 b の微分に非零係数の項を一つ選び、
同じ端点・重み・次数内で選択した道は対ごとに異なるとする。自然数値関数 s に関し
選んだ項の値が同じ微分の他の項すべての値より大きければ、上記単射性と正則性が従う。
s と r は異なってもよい。
:::

:::proof "triangular_pivots"
非零な有限線形結合から、選んだ項の s が最大のものを取る。その項に他の道の
微分は寄与できず、係数は非零である。各具体例での U、順序と選択の構成は別途必要。
:::

:::theorem "leading_dpath" (parent := "criteria") (uses := "weighted_d_squared, strip_first_arrow") (lean := "TriangularGinzburg.DG.PBW.Leads, TriangularGinzburg.DG.PBW.Leads.dPath_cons, TriangularGinzburg.DG.PBW.Leads.dPath_ordinary")
道に自然数値 r を与える。鎖の非零係数を持つ道のうち他の全てより r が真に大きいものを
先頭項と呼ぶ。道 gp の先頭の矢 g を微分した部分の先頭項が abp で、
後続道 p の微分の各項 t で $`r(gt)<r(abp)` なら、実際の微分 d(gp) の先頭項は abp である。
また同重みで r の厳密不等号を保つ通常矢を前置すると、微分の先頭項にもその矢が前置される。
:::

:::proof "leading_dpath"
`strip_left` から前置後の係数を読み、像の外では係数が零であることを確認する。
`dPath_mem` と `Finsupp.mem_supported` で微分の支持の重みを固定する。
Leibniz の後続項は上記不等式により先頭項の係数を変えない。通常矢の微分は零。
具体的な順位の構成と不等式の検証は別途必要である。
:::

:::theorem "pbw_order" (parent := "criteria") (uses := "weighted_d_squared, weighted_paths") (lean := "TriangularGinzburg.DG.PBW.value, TriangularGinzburg.DG.PBW.prefixLen, TriangularGinzburg.DG.PBW.rank, TriangularGinzburg.DG.PBW.DeltaBound, TriangularGinzburg.DG.PBW.rank_cons_lt, TriangularGinzburg.DG.PBW.dPath_value_le, TriangularGinzburg.DG.PBW.rank_tail_lt")
自然数 $`B` と各拡大矢の自然数符号 $`c(g)` を取り、空の道の値を零、
$`V(gp)=c(g)B^{w(p)}+V(p)` とする。通常矢からなる最長接頭辞の長さを $`l(p)` とし、
$`r(p)=V(p)(w(p)+1)+l(p)` と置く。等重みの道での $`r` の狭義不等式は通常矢の左付加で保存される。
各 $`(dg)p` の支持で $`V\le V(gp)` なら、$`dp` の支持でも $`V\le V(p)`。
さらに $`g` が非通常矢、$`a` が通常矢で、$`gp` と $`abp` が同じ重みと値を持てば、
$`dp` の支持に属する全ての $`t` に対し $`r(gt)<r(abp)` である。
:::

:::proof "pbw_order"
{uses "weighted_paths"}[] の同次成分を `Finsupp.supported_eq_span_single` で書き直し、
{uses "weighted_d_squared"}[] の重み保存を個々の支持に適用する。
左付加の支持は有限和の非零項から取得し、Leibniz 則で道に沿って帰納する。
$`l(p)\le w(p)` なので値の差は接頭辞長で逆転しない。最後の比較で値が等しければ
$`l(gt)=0<l(abp)` が狭義不等式を与える。
:::

:::theorem "triangular_pairs" (parent := "criteria") (uses := "triangular_pivots") (lean := "TriangularGinzburg.PBW.regular_of_pairs")
同端点の道の対を取る関係 R が、全ての負次数の道を左または右に含むとする。
各対は重みを保ち右の次数が左より1高く、右から左が一意に定まる。
各対の右が左の微分で自然数値関数 r に関する唯一の最大項なら正則である。
:::

:::proof "triangular_pairs"
左側に現れる道を U とし、右側を一つ選んで主項とする。右から左が一意なので
この選択は単射。選ばれなかった対を含む全ての対に主項条件があるので消去条件も従う。
:::

:::theorem "pbw_loop" (parent := "criteria") (uses := "pbw_order, leading_dpath") (lean := "TriangularGinzburg.DG.PBW.loopA, TriangularGinzburg.DG.PBW.loopB, TriangularGinzburg.DG.PBW.loopC")
非自明な可換環上で各頂点のループ微分を考える。出る矢 $`a` の値
$`c(a)B^2+c(a^*)` が他の出る矢の対応する値より真に大きく、入る矢 $`b` の
$`c(b^*)B+c(b)` 以上なら、空の末尾での最大項は $`aa^*` である。
:::

:::proof "pbw_loop"
{uses "pbw_order"}[] の重み3での比較を使う。同じ値なら通常矢から始まる語の接頭辞長1は、
逆矢から始まる語の接頭辞長0に勝る。指定した項の係数は1で、残りの和に同じ語はない。
{uses "leading_dpath"}[] の低順位項の加法に関する補題を使い負号付きの入る矢の和を足す。
:::

:::theorem "pbw_suffix" (parent := "criteria") (uses := "pbw_order, leading_dpath") (lean := "TriangularGinzburg.DG.PBW.rank_append_lt, TriangularGinzburg.DG.PBW.Leads.delta_suffix, TriangularGinzburg.DG.PBW.deltaBound_of_nil")
$`B>0` のとき等重みの道の順位の狭義不等式は任意の共通末尾の右付加で保存される。
従って生成元微分の最大項 $`ab` は任意の末尾 $`p` の右付加後も最大項 $`abp` となる。
値の上界条件 DeltaBound も空の末尾だけで検証できる。
:::

:::proof "pbw_suffix"
末尾 $`p` の右付加で値は $`V(t)B^{w(p)}+V(p)` に変わる。
値が同じなら、通常矢の接頭辞が短い方は重み未満なので非通常矢を含み、接頭辞長が変わらない。
他方の接頭辞長は減らない。右付加は重みと先頭の分解から単射であり、
mathlib の Finsupp.lmapDomain と `mapDomain_apply_of_injective` によって係数を保つ。
生成元微分の各項は左付加の合成なので右付加と可換である。
:::

:::theorem "monic_rewriting_soundness" (parent := "criteria") (uses := "weighted_paths") (lean := "TriangularGinzburg.Certificate.regular_of_rewriting")
整列した両側適合順序を厳密に下げるモニックな道の書換え系で、全重なりと包含の
臨界対が解消すれば、任意の係数環で正常語基底を得る。
:::

:::proof "monic_rewriting_soundness"
意味と係数環が一致する既存の Diamond lemma を調べる。なければ有限モニックな道版を証明し、
PBW と346に共用する。非可換 Gröbner 基底の探索器や一般の可換 Gröbner 理論は不要である。
:::

:::theorem "integer_rank_soundness" (parent := "criteria") (lean := "TriangularGinzburg.Certificate.rank_le_rational, TriangularGinzburg.Certificate.integer_rank_soundness, TriangularGinzburg.Certificate.rank_zero_of_rational, TriangularGinzburg.Certificate.rowSpace_le_of_rational, TriangularGinzburg.Certificate.rowSpace_le_of_unit_minor")
原典第8.1節。任意の有限添字集合（空集合を含む）上の整数行列 A の任意の体 K での
階数は有理数での階数以下。有理数で階数が $`r` 以下、整数で $`r\times r`
小行列式が単元なら、全ての K で階数は $`r` に等しい。$`r=0` では下界条件は不要。
同じ列添字を持つ整数行列 B の有理行空間が A の有理行空間に含まれ、
A の階数が K でも保たれるなら、K 上でも同じ包含が成立する。
:::

:::proof "integer_rank_soundness"
mathlib の `Submodule.finrank_span_eq_finrank_span` を有理列ベクトルに適用し、
整数列空間と有理列空間の階数を一致させる。整数列空間は PID 上の自由加群の
部分加群なので自由。有限基底による座標分解で A を整数上で階数の大きさの
自由加群を経由する二行列の積に書き、任意の体に写して上界を得る。体上の
圧縮写像の係数を別標数に移す必要はない。下界は行列式の環準同型に関する
自然性と部分行列の階数の単調性。包含は A と B を縦に連結した行列への
上界と部分空間の次元比較による。個々の整数データの検証は別途行う。
:::

:::theorem "integer_product_witness" (parent := "criteria") (uses := "integer_rank_soundness") (lean := "TriangularGinzburg.Certificate.rank_of_products, TriangularGinzburg.Certificate.rowSpace_le_of_products")
整数行列 A が $`r` 列と $`r` 行の二行列の積であり、ある $`r` 次小行列の
右逆行列も整数なら、任意の体で階数は $`r`。縦連結行列に同じ大きさの
積分解があり上段の $`r` 次小行列に整数右逆があれば、下段の行空間は上段に含まれる。
:::

:::proof "integer_product_witness"
証明書の確認を整数の積と等式に還元する。有理数へ係数を移した積の階数は
中間次元以下であり、右逆の存在から行列式の積は1となる。
小行列を指定する行と列を I, J、右逆を V とすると、上界の検査には
$`P=A_{*,J}V` と $`Q=A_{I,*}` を使える。縦連結時には P の方だけ行を増やす。
原典の99件への適用には各入力との同定と等式の検証が必要である。
:::

# 明示構成と有限証明書
%%%
tag := "section-constructions"
file := "constructions"
%%%

:::group "constructions"
十分性に必要な有限開始例と無限族を用意する。
:::

:::theorem "pbw_matching" (parent := "constructions") (lean := "TriangularGinzburg.DG.PBW.Rules, TriangularGinzburg.DG.PBW.Pair.left_unique, TriangularGinzburg.DG.PBW.pair_cover")
逆矢とループの各々に通常矢から始まる先頭二文字を割り当てる。
割当ては全域かつ二文字から元が一意で、逆矢は通常矢二本に、ループは通常矢と逆矢に展開する。
展開後の第一文字と直前の通常矢が先頭二文字になるなら、展開前にもその位置に規則があると仮定する。
このとき負次数の各道は最初の非通常矢を展開する対の上側または下側になり、下側から上側が一意に決まる。
:::

:::proof "pbw_matching"
道の帰納法による。先頭二文字に規則があれば直ちに縮約し、そうでなければ通常矢を飛ばす。
接頭辞を付け直したとき、展開後だけに新しい規則が生じる可能性は仮定で除く。
原典補題6.1の唯一の重なりと四文字の禁止条件に対応する。実際の DG.Path 上の構成で、
係数や標数には依存しない。
:::

:::theorem "quadratic_leads" (parent := "criteria") (uses := "pbw_order, leading_dpath") (lean := "TriangularGinzburg.DG.PBW.double_leads, TriangularGinzburg.DG.PBW.delta_x_leads, TriangularGinzburg.DG.PBW.delta_y_leads, TriangularGinzburg.DG.PBW.delta_z_leads")
逆矢に対応する巡回微分の二次項のうち、係数が非零で
$`B\,\mathrm{code}(a)+\mathrm{code}(b)` が他の全ての非零項より大きい
二次語 ab は空の後続語での先頭項である。三方向すべてに適用する。
:::

:::proof "quadratic_leads"
二重和の各添字対が別々の基底道を与えるので、指定対での係数はそのまま残る。
有限和が非零なら非零の項が存在するため、他の支持道は指定対と異なる対である。
重み2の通常道では桁値の厳密な大小から順位の厳密な大小が従う。
:::

:::theorem "pbw_direct" (parent := "constructions") (uses := "pbw_matching, leading_dpath, pbw_order, triangular_pairs") (lean := "TriangularGinzburg.DG.PBW.regular")
規則に従う展開の前後で符号化した値が等しく、任意の接尾道を付けた生成元微分の
最大項が指定した二文字の展開であるならば、任意体で実際の正則性が従う。
:::

:::proof "pbw_direct"
規則がある全生成元で、順位の最大性と同じ重みから値の非増加を得る。
最初の非通常矢を展開すると通常矢の接頭辞が真に延びるので、
接尾道の微分はこれに寄与しない。対の上側の道の微分の最大項は下側となる。
最大項が二つあれば順位が互いに真に小さいという矛盾を得る。
対の一意性と被覆を使って三角消去を適用する。
:::

:::theorem "general_pbw" (parent := "constructions") (uses := "pbw_direct, pbw_loop, pbw_suffix, quadratic_leads, reduced_cases") (lean := "TriangularGinzburg.DG.PBW.PBWSystem, TriangularGinzburg.DG.PBW.PBWSystem.goodFibers, TriangularGinzburg.DG.PBW.PBWSystem.extendN, TriangularGinzburg.DG.PBW.general_pbw")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 364, endLine := 438 }, citation := "補題6.1・定理6.2" }] }
%%%
$`3\leq a\leq b\leq c\leq(a-2)(b-2)+2` の型に全ての体で正則な一つの整数例が存在する。
:::

:::proof "general_pbw"
原典は書換え系と標準複体判定を用いるが、形式化では実際の Ginzburg 複体上の直接三角消去
{uses "pbw_direct"}[] を用いる。これにより PBW 族では書換え系や標準複体を経由せず全標数・全重みの
正則性を短く証明できる。組み合わせデータ `PBWSystem` に先頭二文字の単射性、最大通常矢、未使用末尾矢、
一意な長さ3重なりをまとめ、{uses "pbw_loop"}[]・{uses "pbw_suffix"}[]・{uses "quadratic_leads"}[]
から `DG.PBW.regular` の仮定を満たして `GoodFibers` を得る。同時拡大 `extendN` と
三矢種・矩形充填を構成し、{uses "reduced_cases"}[] の `pbw_seed_cases` で全範囲を覆う。
:::

:::theorem "coordinate_colon" (parent := "constructions") (uses := "finite_multiplication_table") (lean := "TriangularGinzburg.Certificate.products_space, TriangularGinzburg.Certificate.products_full, TriangularGinzburg.Certificate.coordinate_step")
第7.1節の巡回順の一箇所を X,Y,Z と書き、有限集合上の係数 $`T(x,y,z)` が非零である
三つ組の集合を S とする。部分 Latin 支持のとき、各 U の座標空間と全 Y の積像は
$`B(U)=\{z:\exists x\in U,\exists y,(x,y,z)\in S\}` の座標空間。
$`x\notin J` の段階で、$`D=\{y:\forall z,(x,y,z)\in S\Rightarrow z\in B(J)\}`
の座標空間が一次 colon に等しい。次の頂点での D の積像条件は、J が空のときは
x 座標が零の超平面、他は全空間という二次 colon 条件を与える。
:::

:::proof "coordinate_colon"
座標空間は集合の外で零の関数とし、積写像を T の二重和による縮約として定義する。
固定した x,y に対応する z は一意なので、非零係数で割れば出力基底が積像に入る。
固定した x,z に対する y の一意性から、出力の z 座標が零なら対応する y 座標も零。
これで核を厳密に得る。次の頂点では同じ積像計算を巡回置換に適用する。
一元追加では対応する単位ベクトルの直線が直和因子となり、
非空 D から評価積の値 1 が作れる。全空間の積像は全添字使用から従う。
一次 colon の等式から、商への線形写像に次元定理を適用して命題5.2の次元等式も得る。
:::

:::theorem "coordinate_certificate_soundness" (parent := "constructions") (uses := "filtration_soundness, coordinate_colon") (priority := "high") (lean := "TriangularGinzburg.Certificate.CoordCert, TriangularGinzburg.Certificate.CoordCert.koszulFiltration, TriangularGinzburg.Certificate.CoordCert.regular_over, TriangularGinzburg.Certificate.CoordCert.goodFibers")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 442, endLine := 456 }, citation := "第7.1節" }] }
%%%
部分 Latin 支持の座標証明書の有限集合条件は、部分空間判定の仮定を導く。
全添字使用、二因子射影の単射性、各指定段階、colon の所属・非空性・積像を検査する。
:::

:::proof "coordinate_certificate_soundness"
検査関数と健全性定理を分ける。集合を座標部分空間に移し、支持の単射性から積像と colon を計算する。
真偽値が真であることはカーネルが再検査できる計算で証明する。探索器の完全性は不要。
:::

:::theorem "bridge_seeds" (parent := "constructions") (uses := "coordinate_certificate_soundness") (lean := "TriangularGinzburg.Certificate.bridge_family_first, TriangularGinzburg.Certificate.bridge_family_second, TriangularGinzburg.Certificate.bridge_family_third, TriangularGinzburg.Certificate.bridge_family_fourth, TriangularGinzburg.Certificate.bridge_family_fifth")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 519, endLine := 535 }, citation := "第7.3節・系7.2" }] }
%%%
固定版 `certificates/bridge_direct.json` の五開始例は座標証明書と橋の四条件を満たす。
巡回順 $`(X,Z,Y)` は $`(3,6,5),(3,7,5),(4,8,4),(4,7,4),(5,9,4)`。
非空状態は計144、橋指定は6である。
:::

:::proof "bridge_seeds"
JSON の出典とハッシュを固定し、Lean の有限データとの一致を検査する。
{uses "coordinate_certificate_soundness"}[] の検査器で全行を確認する。
巡回順と昇順の型を取り違えない。
:::

:::theorem "bridge_extension" (parent := "constructions") (uses := "coordinate_certificate_soundness") (lean := "TriangularGinzburg.Certificate.BridgeCert.goodFibers_of_bridge, TriangularGinzburg.Certificate.BridgeCert.bridge_family_one, TriangularGinzburg.Certificate.BridgeCert.bridge_family_two")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 458, endLine := 517 }, citation := "命題7.1" }] }
%%%
橋の四条件の下で新しい $`y^*` と許容集合 $`L` の各元に対する $`z_\beta` を追加する操作は、
座標証明書と同じ許容リストに対する橋の四条件を保存する。
:::

:::proof "bridge_extension"
第7.2節の五行の状態表を一般の有限集合で形式化する。
重複状態に複数の前段候補があっても全候補が条件を満たすことを示してから選択する。
任意回の拡大はこの保存定理への帰納法によって得る。
:::

:::theorem "seed_345" (parent := "constructions") (uses := "filtration_soundness, integer_rank_soundness, integer_product_witness") (lean := "TriangularGinzburg.Certificate.seed_345")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 539, endLine := 562 }, citation := "定理8.1" }] }
%%%
定理8.1の15項整数ポテンシャルは任意の体で正則である。
`certificates/345_signed.json` は31段・99行列の階数と包含の有限入力を与える。
:::

:::proof "seed_345"
符号付き部分空間を有理線形代数で検査し、単位小行列式と整数の直交等式で全標数へ移す。
零階数も扱う。Lean に格納したテンソルが論文の15項と一致することも証明する。
この有限入力のためだけに Smith 標準形アルゴリズムを新設しない。
:::

:::theorem "finite_automaton_identity" (parent := "constructions") (lean := "TriangularGinzburg.Certificate.zero_output, TriangularGinzburg.Certificate.finite_automaton_identity, TriangularGinzburg.Certificate.automaton_346")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 583, endLine := 583 }, citation := "定理8.2・検査4" }] }
%%%
整数上の有限自由加群二つに線形遷移と共通の加群への線形出力を与える。
初期状態からの出力列が両状態空間の階数の和 N に対して $`0\leq n<N` で一致すれば、全次数で一致する。
具体的に36状態の遷移 T、開始行列 S、終点選択 B と三頂点行列 M に対し、
$`H_{n+1}=H_n M-H_{n-1}M^{\mathsf T}+H_{n-2}`（負添字は零）を満たす行列列 H と
$`ST^nB` を比較するときは $`N=45` で足りる。初期行列 H₀ は任意で、原典では単位行列である。
:::

:::proof "finite_automaton_identity"
遷移を直和し、出力の差を取る。mathlib の `LinearMap.pow_eq_aeval_mod_charpoly` により、
この遷移の任意の冪は特性多項式で割った剰余の評価に等しい。台の各指数は N 未満なので、
初期状態への作用に線形出力を適用した和の全項が零になる。
346型では始点ごとに DFA 側の行ベクトルと H 側の当該行の直近三項を状態に取る。
後者の遷移は $`(u,v,w)\mapsto(uM-vM^{\mathsf T}+w,u,v)` で9次元となる。
DFA と正常語の一致や実際の45係数の検査は別に必要である。
:::

:::theorem "seed_346" (parent := "constructions") (uses := "monic_rewriting_soundness, finite_automaton_identity, standard_complex_criterion") (lean := "TriangularGinzburg.Certificate.Seed346.seed346_regular, TriangularGinzburg.Certificate.Seed346.seed346_goodFibers")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 564, endLine := 587 }, citation := "定理8.2" }] }
%%%
定理8.2の11項整数ポテンシャルは任意の体で正則である。
`certificates/id204.json` の29規則は Jacobian イデアルを生成し、全臨界対を解消する。
:::

:::proof "seed_346"
最初の13規則と巡回微分の一致、残る16規則の既存規則からの整数表示を検査する。
項順序は長さ優先・右辞書式であり、一般 PBW 節の左辞書式と区別する。
全47重なり、包含の不存在、36到達状態、全9端点の45係数を検査する。
DFA が正常語を正確に認識する証明と {uses "finite_automaton_identity"}[] を使う。
全状態の右延長可能性から右消滅空間が零であることを示し、
{uses "standard_complex_criterion"}[] に渡す。
:::

# 無限族の被覆と主定理
%%%
tag := "section-assembly"
file := "assembly"
%%%

:::group "assembly"
reduced 型の被覆、整数変異、任意の可換環への係数拡大を組み立てる。
:::

:::theorem "reduced_cases" (parent := "assembly") (uses := "numeric_interface") (priority := "high") (lean := "TriangularGinzburg.reduced_cases, TriangularGinzburg.pbw_seed_cases")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 589, endLine := 607 }, citation := "第9節の被覆表" }] }
%%%
$`3\leq a\leq b\leq c,2c\leq ab,C\ne-2` を満たす全型を、下の有限個の算術的分岐へ割り当てられる。
選択関数 `coverPlan` は PBW 域 $`c\leq(a-2)(b-2)+2`、五種の架橋、345、346 のいずれかを返す。
架橋種は第7.3節の $`(X,Z,Y)` を $`(X,Y,Z)` に直した 356・357・448・447・549 である。
色数 $`r` の $`n` 回反復を $`(a,b+n,c+rn)` とする。各種に許される色数は順に
1、2 と 1、2、2、3 である。健全性 `CoverPlan.Fits` は PBW なら定理6.2の全不等式、
それ以外なら選択した種に指定回数の反復を施した型が入力に一致することをいう。
さらに PBW 域の全型は第6.3節の $`(3,n,n)`（$`n` は3以上）または第6.4節の
$`4\leq a\leq b, a+b-3\leq c\leq(a-2)(b-2)+2` から同時拡大で得られる。
ここではポテンシャルの存在や正則性を主張しない。
:::

:::proof "reduced_cases"
$`a\geq6` は PBW。$`a=5` の PBW 域外は $`(5,5,12),(5,6,15)` の二つ。
$`a=4` の域外は $`c=2b-1,2b` で二種類の架橋種から $`b-4` 回拡大する。
$`a=3,c=b` は PBW。$`a=3,b\geq5,c>b` は $`d=c-b` とおき、
$`d=1` に第一種、$`d\geq2` に第二種を用いる。
二色を $`d-2` 回、一色を $`b-d-3` 回使い、回数が非負であることを先に示す。
$`b=4` の残りは345・346、$`a=b=3,c=4` は $`C=-2` なので除く。
第五種の回数は $`b-4`、第一種は $`b-5`。自然数上で $`a=6+x,b=6+y` とおけば
PBW 上界の二倍と $`ab` の差は $`xy+2x+2y` となる。分配法則と `omega` を用いる。
第6.5節の PBW 域では $`c=b` なら $`a-3` 回、$`c>b` なら $`\max(0,a+b-c-3)` 回だけ
全成分から1を引く。後者で回数が正なら到達した型は矩形の下限を満たす等号の場合で、
最初の二成分が4以上なら矩形の上限は分配法則から従う。
:::

:::theorem "reduced_coverage" (parent := "assembly") (uses := "reduced_cases, general_pbw, bridge_seeds, bridge_extension, seed_345, seed_346") (lean := "TriangularGinzburg.reduced_goodFibers")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 589, endLine := 607 }, citation := "第9節の構成による被覆" }] }
%%%
$`3\leq a\leq b\leq c,2c\leq ab,C\ne-2` を満たす全型に、全ての体で正則な一つの整数例が存在する。
:::

:::proof "reduced_coverage"
{uses "reduced_cases"}[] の分岐に従って PBW 構成、架橋開始例と反復保存、345・346の整数例を選ぶ。
出力サイズの証明を利用して元の箙へ運び、各構成の全体での正則性を接続する。
これは算術的な分岐定理とは別の、実際のポテンシャルについての存在定理である。
:::

:::theorem "integral_local_split" (parent := "assembly") (lean := "TriangularGinzburg.Split.exact, TriangularGinzburg.Split.freeCoker, TriangularGinzburg.Split.contraction, TriangularGinzburg.Split.exactBaseChange, TriangularGinzburg.Split.finiteFreeCokerBaseChange, TriangularGinzburg.Split.retraction")
有限自由整数加群の三項 $`U\xrightarrow{f} V\xrightarrow{g} W` で $`gf=0` とする。
任意の体へのテンソル後に中央で完全なら、整数上でも完全で $`W/g(V)` は自由である。
整数線形写像 $`a:V\to U, b:W\to V` が存在して $`fa+bg=1_V`。
特に、全ての体で単射となる $`g` は整数上で左逆を持つ。
任意の可換環へのテンソル後も中央で完全で、最後の写像の余核は有限自由である。
:::

:::proof "integral_local_split"
原典の Smith 標準形による帰納の代わりに、隣接する三項 $`U\xrightarrow{f} V\xrightarrow{g} W`
ごとに分裂する。有限自由整数加群と $`gf=0` の下で全ての体上での完全性を仮定する。
各素数 $`p` に対し $`g(v)\in pW` なら $`v\in f(U)+pV`
（mathlib のテンソル積の商への全射性と `LinearMap.ker_tensorProductMk`）。
従って $`W/g(V)` は素数 torsion を持たず、PID 上の有限生成 torsion-free 加群なので自由。
また $`\ker g/f(U)` は全ての素数で割り切れる有限生成加群なので零。
後者には `Module.exists_surjective_quotient_of_finite` を使う。
自由な像と余核への全射に section を取り、各項を入射像と次の像の直和に分解する。
これで負次数での収縮恒等式と零次の自由な余核が得られ、任意環上へ移せる。
体拡大の平坦性を任意環への非平坦な係数拡大に使い回さない。
:::

:::theorem "integral_transport" (parent := "assembly") (uses := "integral_local_split") (lean := "TriangularGinzburg.Split.exactBaseChange_iff, TriangularGinzburg.Split.cokerBaseChangeEquiv, TriangularGinzburg.Split.finiteFreeCokerTransport, TriangularGinzburg.Split.exactTransport")
整数線形写像 $`U\xrightarrow{f}V\xrightarrow{g}W` の可換環 $`R` へのテンソルと
$`U'\xrightarrow{f'}V'\xrightarrow{g'}W'` の各項の間に線形同型があり、両方の四角形が可換とする。
二つの列の中央での完全性は同値で、最後の写像の余核は同型である。
特に $`V,W` が有限自由で $`gf=0` かつ全ての体へのテンソル後に完全なら、
$`f',g'` は中央で完全で $`W'/g'(V')` は有限自由である。
:::

:::proof "integral_transport"
mathlib の `LinearMap.exact_iff_of_surjective_of_bijective_of_injective` を用いる。
右の四角形と中央の同型の全射性から、右の同型が二つの像を対応させるので
`Submodule.Quotient.equiv` で商へ降りる。{uses "integral_local_split"}[] の結論を移す。
実際の微分に適用するには各重み・次数でこの二つの可換性を証明する。
:::

:::theorem "integral_split_base_change" (parent := "assembly") (uses := "integral_local_split") (lean := "TriangularGinzburg.Split.splitComplex")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 356, endLine := 362 }, citation := "命題5.4" }] }
%%%
非正次数の有限自由整数複体を $`d_n:C_{n+1}\to C_n` と書く（$`C_n` の次数は $`-n`）。
全ての体への係数拡大で負コホモロジーが消えるとする。$`B_n=\operatorname{im}d_n` とおくと、
$`C_{n+1}\simeq B_{n+1}\oplus B_n` および
$`C_0\simeq B_0\oplus (C_0/B_0)` の座標で各微分は $`(x,y)\mapsto(y,0)` となり、
$`C_0/B_0` は有限自由。これは有界な場合、命題5.4の可縮二項と次数0の有限直和分解を与える。
任意の可換環への係数拡大後も負コホモロジーは零、零次は有限自由となる。
:::

:::proof "integral_split_base_change"
{uses "integral_local_split"}[] を各負次数で適用する。
各微分からその像への全射に切断を取り、負次数の各項を入る微分の像と出る微分の像の直和で表す。
零次では入る微分の像と余核を使う。この座標では隣接項への写像が $`(x,y)\mapsto(y,0)` となる。
実際の Ginzburg 複体への適用には固定重みでテンソルした微分と係数拡大したポテンシャルの微分の一致も必要である。
:::

:::theorem "dg_base_change" (lean := "TriangularGinzburg.DG.tensorEquiv, TriangularGinzburg.DG.natural, TriangularGinzburg.DG.H0, TriangularGinzburg.DG.dg_base_change") (parent := "assembly") (uses := "component_exactness, integral_differential, integral_transport, integral_split_base_change, weighted_paths, total_negative")
整数ポテンシャル W を固定する。全ての小さい体でその像が正則なら、任意の宇宙の可換環 R 上で
同じ W の像が正則で、全重みの零次コホモロジーが有限自由になる。
重み m での零次群は全端点対について次数 −1 から 0 への微分の余核の有限直積とする。
:::

:::proof "dg_base_change"
mathlib の Algebra.TensorProduct.basis を有限道基底に適用する。
単純テンソル上で係数の整数写像と一致するので微分と可換。
係数環側では coordinates により有限道添字の関数加群へ移し、その共役微分の余核を使う。
三項の完全性を各体から整数複体のテンソルに戻し、分裂定理を使い、
任意環で道複体へ移す。次数 1 は零なので零次では余核を取ればよい。
:::

:::theorem "uniform_witness" (lean := "TriangularGinzburg.uniform_of_good, TriangularGinzburg.UniformWitness.over, TriangularGinzburg.integral_mutation_input") (parent := "assembly") (uses := "dg_base_change, concise, mutation_integral_coordinates")
小さい全体で正則な整数例があれば条件 (3) が成立し、(3) から同じ宇宙の各体で (1) が従う。
またこの整数例には一つの整数商テンソルがあり、座標恒等式を任意環へ移せる。
:::

:::proof "uniform_witness"
同じ整数配列を選び `dg_base_change` を各環に適用する。逆の特殊化では環として体を選ぶ。
商テンソルは各体での重み2の単射性から作る。商テンソル自体の正則性は別途変異比較を要する。
:::

:::theorem "full_classification" (parent := "assembly") (uses := "ginzburg_complex, necessary_condition, numerical_descent, reduced_coverage, mutation_regular, uniform_witness") (priority := "high") (lean := "TriangularGinzburg.goodFibers_reach, TriangularGinzburg.goodFibers_of_markov, TriangularGinzburg.classification")
%%%
source := { document := "classification", spans := #[{ text := some { path := "https://github.com/nonyan/triangular-ginzburg-classification/blob/65faa9ecb13960b349714d1c1a82188201e1c10f/paper/article_ja.md", startLine := 17, endLine := 23 }, citation := "定理1.1" }] }
%%%
任意の体 $`k` と正整数 $`a,b,c` に対し、次の三条件は同値である。

1. $`Q(a,b,c)` に Ginzburg 正則な斉次三次ポテンシャルが存在する。
2. $`a^2+b^2+c^2-abc\leq0` かつ $`a^2+b^2+c^2-abc\ne-2`。
3. 一つの整数ポテンシャルが存在し、任意の可換環への係数拡大で負 Ginzburg コホモロジーが消え、
   零次コホモロジーが各重み有限自由となる。

整数ポテンシャルは体や係数環に依存しない。有限 GK 次元・代数閉性・標数0を仮定しない。
定理は存在分類であり、全ポテンシャルの正則 locus の分類ではない。
:::

:::proof "full_classification"
(1)から(2)は {uses "necessary_condition"}[]。
(2)から(3)は {uses "numerical_descent"}[] で reduced 型に移り、
{uses "reduced_coverage"}[] の整数例を作る。
{uses "mutation_regular"}[] の整数版で元の型へ戻し、各重みに
{uses "uniform_witness"}[] を適用する。(3)から(1)は係数環を $`k` とする。

完了条件は実際の複体についてこの三条件の同値を証明する宣言が存在し、
推移的な公理が許容された基礎公理だけであり、原論文との意味の監査が済むことである。
数値部、有限証明書の検算、blueprint ビルドはそれぞれ別の到達点として報告する。
:::

# 作業順序
%%%
tag := "section-work-order"
file := "work-order"
%%%

初回は固定依存でライブラリと文書をビルドし、出典・主定理・宣言の意味・公開境界を確認する。
次に数値降下と有限集合の証明書検査を並行し、再利用 adapter と実際の微分の接続を優先する。
変異保存・Koszul 接続・334型普遍障害の最小定式化を早期に検討する。
有限計算だけで分類が終わるという見積りは置かない。

固定版の照会は `lake exe vbp query work-queue`、`lake exe vbp query node full_classification`、
`lake exe vbp query uses full_classification`。宣言を結び付けたら未形式化表示も更新する。

{blueprint_graph}
{blueprint_summary}
