# P5 三角三次に特化した変異保存の案

2026-12-14。固定版 §3.2 の代替証明案。以下は紙上の議論で、Lean で
変異保存を検証したものではない。体は任意。道は左から右へ読む。
狙いは `Mutation.QuotientTensor W U` と `GinzburgRegular W` から
`GinzburgRegular U` を得ること。完備化や一般の導来同値を経由しない。

## 共通の二頂点部分

旧 Jacobian 代数を A とし、矢を $x_i:0→1,y_j:1→2,z_k:2→0$ と書く。
新代数 B は頂点名を変えず、矢を $u_l:0→2,η_j:2→1,ξ_i:1→0$ とする。
係数は $T_{ijk}=W_{ijk}$ と $Q_{lij}=U_{ijl}$。新ポテンシャルは
$∑ Q_{lij}u_lη_jξ_i$。新通常矢 η,ξ は負次数の逆矢とは別物。
$e=e_0+e_2$、$u_{ij}=∑_l Q_{lij}u_l$、$v_{ji}=∑_k T_{ijk}z_k$ とおく。

$eAe$ と $eBe$ は、生成矢 u,z と次の関係を持つ同じ代数 C になる。

$$
∑_j u_{ij}v_{ji'}=0,\qquad ∑_i v_{ji}u_{ij'}=0.
$$

実際、旧自由道の両端が e なら xy を一意に組にできる。∂z で割ると
$x_i y_j=u_{ij}$ で、余分な一次関係が無いことは
`QuotientTensor.exact` と座標の右逆から従う。∂x の直前には必ず x、
∂y の直後には必ず y があるため、残りの関係が上の二族になる。
新側では ηξ を組にし、∂u で割ると $η_jξ_i=v_{ji}$ となる
（`QuotientTensor.symm.exact`）。∂ξ の直後に ξ、∂η の直前に η を
付けると同じ二族になる。逆写像は各 u または z の持上げを選び語に延長する。
持上げの差はそれぞれ ∂z または ∂u の張る空間に入る。
これは単なる生成元対応だけでなく、両側関係の全ての挿入位置を尽くす。

C の語中の u,z の個数を r,s とし、$ε_0=0,ε_2=1$ とする。
$i→j$ なら $r-s=ε_j-ε_i$。旧長さ $2r+s$、新長さ $r+2s$ なので
新 Hilbert 成分は旧成分の $t^{ε_i-ε_j}$ 倍。以下の図式はまず直和で扱い、
次数の異なる成分を比較するときだけこのずれを用いる。

## 1 を始点とする二周期の図式

左 C 加群 N に対して $P(N)=N_0^a,Q(N)=N_2^b$ と置く。ここだけ Q は
加群の記号にも用いる。次の写像の両合成は C の二族の関係で零。

$$
α:P→Q,\quad (αp)_j=∑_i v_{ji}p_i,
\qquad β:Q→P,\quad (βq)_i=∑_j u_{ij}q_j.
$$

任意の終点 w について $N=eAe_w$ とすれば、$Q/αP=A_{1w,+}$（正長部分）。
写像は $q↦∑ y_j q_j$。関係が先頭でなければ尾部の商で消え、先頭なら
∂x なので核が αP になる。β はこの商の後に $h↦(x_i h)_i$ を施したもの。
`DG.noLeftSocle_of_regular` から $\ker β=αP$。さらに

$$
\ker α=\{(x_i h)_i:h∈A_{1w}\}.
$$

包含は ∂y による。等号は次数別次元で足りる。P の尾部長 m での核の次元は
$a\dim A_{0w,m}-b\dim A_{2w,m+1}+\dim A_{1w,m+2}$ で、
`H_eq_finrank` と `firstB` により $\dim A_{1w,m-1}$（負添字は零）。
右辺は同じ次元の単射像である。従って P でのホモロジーは w=1 のときだけ
$(x_i)_i$ の類が張る一次元で、Q では常に零。

同じ議論を左右反転して使う（`GinzburgRegular.reverse`）。
右 C 加群列の成分を行ベクトルで書くと
$δ:(eCe_2)^b→(eCe_0)^a$ は $δ(r)_i=∑_j r_j v_{ji}$、
$γ:(eCe_0)^a→(eCe_2)^b$ は $γ(s)_j=∑_i s_i u_{ij}$。
始点が e なのでどちらの項でも完全。最後の矢を取る表示から
$eAe_1=\mathrm{coker}\,δ$、$eBe_1=\mathrm{coker}\,γ$。従って左 C 加群の短完全列

$$
0→L_B=eBe_1\xrightarrow{ι}E=(Ce_0)^a\xrightarrow{π}L_A=eAe_1→0,
\quad ι(h)=(hξ_i)_i,\quad π(s)=∑_i s_i x_i
$$

が得られる。実際 ι は δ の商写像で、$ι(η_j)=(v_{ji})_i$。

## 欠けた終点と始点がともに 1 の場合

上の二周期図式に E を入れると $Ce_0$ の a 個の直和なので完全。
P,Q は成分を取るだけだから短完全列を保つ。従って $N=L_B$ では P で完全、
Q のホモロジーは $(η_j)_j$ の類の張る一次元となる。具体的には次の図式追跡でよい。

- $p∈P(L_B)$ が $αp=0$ なら $ιp=βq$ と E で書く。
  $βπq=0$ より $πq=αr$。r を E に持ち上げてその α 像を q から引くと、
  q が ι の像に入り $p∈βQ(L_B)$ が従う。
- $q∈Q(L_B)$ が $βq=0$ なら $ιq=αp$ と E で書く。
  $πp∈\ker α$ なので $πp=βr+λ(x_i)_i$。
  r の持上げの β 像と λ 倍の単位行列（$P(E)$ にある）を p から引く。
  単位行列の α 像は $ι((η_j)_j)$ なので $q∈αP(L_B)+K(η_j)_j$。
  $β(η_j)_j=0$ は ∂ξ。η の長さは1、α は新長さを2増やすので
  $b>0$ の下でこの類は非零。任意の加群とのテンソル積の完全性は仮定しない。

新側で $N=eBe_w$ とすると、w が 0,2 のときは共通部分の完全性、
w が 1 のときは上の追跡が使える。先頭の関係 ∂η より $P/βQ=B_{1w,+}$。
α はこの商を経て $h↦(η_j h)_j$ として作用する。
P で完全なのでこの写像は正長部分で単射。単位元も η が零でないため単射。
従って頂点 1 で左 socle が無い。頂点 0,2 では、w が 0,2 ならば
ξ 全てに消される元は全ての $ηξ=v$、従って全 z に消される。
u 全てに消される元は全 xy に消され、まず全 y に消される。
いずれも旧側の左 socle 消滅から零。w が 1 なら ι で E に埋め込んで同じ
z または u の議論を行う。これで新側の `NoLeftSocle` が得られる。

## 全成分の Hilbert 等式

新側の次元級数を B とも書き、$d=1-t^3$ とする。
$\ker β=\{(η_j h)_j:h∈B_{1w}\}$ は上の Q での計算から従う。
発生元 ξ、関係 ∂η、関係間の核 η を順に数えれば

$$
dB_{1w}=δ_{1w}+a t B_{0w}-b t^2 B_{2w}.
$$

右側の完全性から同様に $dB_{i1}=b t B_{i2}-a t^2 B_{i0}$（i=0,2）。
Euler 分母を $D=I-Mt+M^{\mathsf T}t^2-It^3$ とし、
頂点1を消去した行列を $F=dD_{ee}-D_{e1}D_{1e}$ と置く。
$u=ab-c$ とすると直計算で

$$
F_A=\begin{pmatrix}d^2+a^2t^3&-u t^2-c t^5\\-c t-u t^4&d^2+b^2t^3\end{pmatrix},
\qquad (F_B)_{ij}=t^{ε_i-ε_j}(F_A)_{ij}.
$$

$F_A A_{ee}=dI$ と共通部分の次数ずれにより $F_B B_{ee}=dI$。
上の行・列の式で残りの成分が一意に決まり、$B=D_B^{-1}$ となる。
Lean では負冪を使わず成分別のシフトと d の定数項1による帰納でよい。
`DG.strip_criterion` で実際の新 dg の正則性が従う。最後に全矢を反転すると
$ξ_i,η_j,u_l$ の順で型 $(a,b,ab-c)$ の U になる。

## Lean で次に必要な補題

1. （済）`H0corner` の次数零の境界を、普通の語の二次関係の全挿入の線形包と同定する。
   `DG.boundary_zero_iff`・`Presentation.cls_zero_iff_insertions`（DG/Relations）。
   先頭の余核表示は `Presentation.outgoing_exact`。末尾側は未実装（`GinzburgRegular.reverse` 経由の予定）。
2. e 間の語での xy、ηξ の組分けと座標変換の両逆を証明する。ここが
   変異固有の最初の未形式化部分。消去後の関係族の張る空間の一致まで必要。
3. ι,π と α,β の図式追跡は加群一般論を導入せず固定された終点のベクトル空間と
   線形写像だけで実装できる。上記の次元計算、次数移動、頂点の付替えを検証する。

この経路は体ごとに同じ座標恒等式だけを使う。整数版には
`exists_integral_quotientTensor` と `QuotientTensor.map` を使い、分裂と基底拡大は
別途接続する。原典の Keller–Yang 引用に欠落を見つけたという主張はしない。

## Lean 実装計画（2026-12-15）

向きは標準のまま扱う。J=J(W)、J'=J(U)（型 (a,b,ab−c)、矢 X,Y,Z）。
$v_{ji}=∑_kW_{ijk}z_k$、$w_{ij}=∑_lU_{ijl}Z_l$。角の反同型
$φ:eJe→eJ'e$ は $z_k↦∑P_{k,ij}X_iY_j$、$x_iy_j↦w_{ij}$、逆 ψ は
$Z_l↦∑S_{ij,l}x_iy_j$、$X_iY_j↦v_{ji}$。判定は
`regular_iff_dimensions_and_socle`（CorrectDimensions U ∧ NoLeftSocle U）。

1. `Mutation/Jac.lean`：語の自由代数 `MonoidAlgebra K (FreeMonoid (OrdArrow q))`、
   `jacIdeal` の引き戻し、成分 `Vw u v m`、`H0corner` との同型、B での左右表示。
2. `Mutation/Corner.lean`：記号 P(i,j)（長さ2, A→C）と z(k)（長さ1, C→A）の
   自由代数、型パターンによる構文解析、`ι`・その部分逆、関係イデアル
   R1,R2,R3、反準同型 Φ,Ψ と ΨΦ≡id、角成分の次元一致。
3. J 側の事実：NoLeftSocle(B)、NoRightSocle(A,B,C)、B での左右複体の中央完全性
   （次元数え：firstB と CorrectDimensions）。
4. J' 側：Θ_u(h)=(ψ(hY_j))_j で J'(u,B) ≅ ker(y·: J(C,u)^b→J(B,u))。
   w 角なら T1（X に消される J'(B,w) の元は零）と T2（ker α'=X·J'(B,w)）は角の転送のみ。
   w=B は短完全列 0→ker(y·)→J(C,e)^b→J(B,e)→0 上の二周期複体の追跡。
   NoLeftSocle U の A,C は ψ と J の右 socle 消滅。
5. 次元：角は `Mutation/Hilbert.lean` の H 恒等式、J'(u,B) は Θ、
   J'(B,·) は行 B の Euler 漸化式で一意に決まる。
