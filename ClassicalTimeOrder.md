# 古典多テープ・チューリング機による楕円曲線離散対数の条件付き時間上界

**原論文の総時間評価から群位数表示への変換と Lean 4 による検証**  
2026年12月8日

## 要旨

素数体上の楕円曲線の全有理点群が素数位数 $n$ をもつとする。Liu・Zhang・Ren の定理 1.1 は、Cauchy–Hermite 型 Boolean テンソル縮約構成を仮定し、離散対数を求める決定的な古典多テープ・チューリング機の最悪時総時間を与える。本稿では、この公表上界を入力として、群位数表示

$$
T(n)\ \le\ 2^{O\!\left(\log_2 n/\sqrt{\log_2\log_2\log_2 n}\right)}
$$

を導く。したがって任意の固定した $\varepsilon>0$ に対し、十分大きな $n$ で $T(n)\le n^\varepsilon$ となり、$T(n)/\sqrt n\to0$ である。Lean で検査した内容は、この含意の整数版と、定数を残した有限の十分条件である。$T(n)$ はこのアルゴリズムの上界を論じるための最悪時ステップ数であり、最適計算量を表す量ではない。

## 1. 問題と計算モデル

$p>3$ を素数、$E/\mathbb F_p$ を楕円曲線、$n=\#E(\mathbb F_p)$ を素数とする。生成点 $P$ と点 $Q$ に対し、$Q=[k]P$ を満たす $0\le k<n$ を返す問題を扱う。漸近評価は $n$ が増大する曲線族について述べる。

計算の単位は、固定された有限アルファベットと有限本のテープをもつ**決定的チューリング機の1遷移**である。各ヘッドは現在のセルを読んで書き、一つ左、一つ右、または同じ位置へ移る。入力は二進符号化し、他のテープは空白から始める。大きな整数の乗算や楕円曲線上の加算が1ステップで済むという仮定は用いない。以下の評価は最悪時の総時間であり、乱択の平均時間ではない。[原論文・定理1.1](https://eprint.iacr.org/2026/3020)

## 2. 引用する上界と定数

$b=\lceil\log_2 p\rceil$ とする。対数はすべて底2とする。原論文の総時間評価を、ある一様な定数 $K\ge1$、$C_0>0$、閾値 $b_0\ge4$ について次のように書く。

$$
T\le K\,2^{C_0 b/\sqrt{\log_2\log_2 b}}
\qquad (b\ge b_0). \tag{1}
$$

ここで使うのは定理1.1の縮約・回路記述・反復を計上した**総時間**である。原論文の定理表示は大きな $O$ を用いており、そこから機械に固有の数値 $K,C_0,b_0$ を読み取ることはできない。本稿で以下に与える係数は、これらを変数として保持した厳密な値である。[Liu–Zhang–Ren, 定理1.1およびその証明](https://eprint.iacr.org/2026/3020)

丸め誤差を除くため、$\ell(x)=\lfloor\log_2 x\rfloor$（$\ell(0)=0$）とし、

$$
D(b)=\max\{1,\lfloor\sqrt{\ell(\ell(b))}\rfloor\},\quad
A=1+\lceil\log_2 K\rceil,\quad C=\max\{1,\lceil C_0\rceil\}
$$

と置く。$b\ge4$ なら $D(b)\le\sqrt{\log_2\log_2 b}$。指数に床を取って失う分は前置係数の2倍で覆える。したがって (1) から

$$
T\le 2^{A+\lfloor Cb/D(b)\rfloor} \tag{2}
$$

を得る。Lean の実行時間仮定はこの整数不等式である。$2^A$ が前置係数、$C$ が指数の係数という区別は、有限サイズでの数値を議論するときに効く。

## 3. 群位数だけで書いた上界

Hasse の定理から $|n-(p+1)|\le2\sqrt p$ である。Lean には、$s=\lfloor\sqrt p\rfloor$ として $p+1\le n+2(s+1)$ および $n\le p+1+2(s+1)$ を渡す。ここから $p\ge36$ なら $2^{b-2}\le n$ が従う。また $n\le4p\le 2^{b+2}$ が成り立つ。[Hasse の定理、MIT 18.783 講義資料](https://math.mit.edu/classes/18.783/2023/LectureSlides7.pdf)

$g=\ell(n)$ とすると $g-2\le b\le g+2$。$D$ は単調なので、(2) から有限の整数上界

$$
\boxed{T\le 2^{A+\left\lfloor C(g+2)/D(\max(0,g-2))\right\rfloor}} \tag{3}
$$

が得られる。これが Lean の定理 `order_envelope` である。$g\sim\log_2 n$ および $D(g-2)\sim\sqrt{\log_2\log_2 g}$ により、要旨の上界が従う。ビット長 $b$ で表すと分母の対数は二重、群位数 $n$ で表すと三重になる。

## 4. 巨大な定数を許したとき、いつ指数を下げられるか

**定理.** $k\ge1$ と $r\ge0$ を整数とする。(2) のもとで、$p\ge36$ かつ

$$
b\ge B_{k,r}:=\max\left\{b_0,\ 2(kA+r+2),\ 2^{\,2^{(2kC)^2}}\right\}
\tag{4}
$$

なら $2^r T^k\le n$。群位数だけの十分条件としては、$p>3$ かつ $n\ge 4\cdot2^{\max(6,B_{k,r})}+1$ でよい。

**証明.** (4) より $D(b)\ge2kC$。$e=\lfloor Cb/D(b)\rfloor$ と置けば $2ke\le b$ である。また $2(kA+r+2)\le b$。二式を足して2で割ると $r+k(A+e)\le b-2$ となる。よって

$$
2^rT^k\le2^{r+k(A+e)}\le2^{b-2}\le n.
$$

群位数だけの条件からは、$n\le4p$ により $p>2^{\max(6,B_{k,r})}$ が従い、先の十分条件が成立する。■

具体的に $k=3,\ r=0$ とすると

$$
b\ge\max\{b_0,\,6A+4,\,2^{2^{36C^2}}\}
\quad\Longrightarrow\quad
T\le n^{1/3},\qquad \frac{T}{\sqrt n}\le n^{-1/6}
\quad (p\ge36).
$$

この $36$、$6$、$4$ は本証明で選んだ十分条件の定数である。切替点が最小であるとの主張はしない。

任意の $\varepsilon>0$ に対しては $k\ge1/\varepsilon$ を選ぶと $T\le n^{1/k}\le n^\varepsilon$。また任意の整数 $d\ge1$ に対し、充分大きな $n$ で $(dT)^2\le n$ となる。これらは、整数と冪だけで表せる $n^{o(1)}$ 上界および $T=o(\sqrt n)$ の条件である。原論文の上界から導けるのはこの一方向の評価で、$\Theta$ を与える一致した下界は扱わない。

## 5. 機械検証の範囲と再現

対応するソースは [ClassicalTimeOrder.lean](ClassicalTimeOrder.lean)。Lean 4.36.0 の標準ライブラリだけを使う。

| Lean の宣言 | 検証したこと |
|---|---|
| `order_envelope` | ビット長表示 (2) から群位数だけの表示 (3) への変換 |
| `bit_comparison`, `finite_comparison` | 明示的な閾値を超えると $2^r T^k\le n$ |
| `classical_order` | 曲線と入力に一様な定数のもとでの、二つの漸近上界の整数版 |
| `multitape_order` | 固定決定的多テープ機の二進入力から停止までの遷移回数に同じ結果を適用 |

`multitape_order` の仮定は、指定した機械が全入力で停止し、そのステップ数が (2) を満たすことである。楕円曲線演算を実装した機械の構成、出力の正しさ、テンソル縮約から (1) を得るまでの帰着は、本ファイルが形式化した範囲の外にある。原論文に対応する公開形式化プロジェクトも、縮約インターフェース・境界を保つ縮約・DLP への帰着を形式化上の課題として区別している。[公開プロジェクトの Formalization status](https://prove2.me/missions/A_Deterministic_Subexponential-time_Algorithm_for_the_Discrete_Logarithm_Problem)

Lean 4.36.0 の `lean` と `leanchecker` を PATH に置き、ソースと同じディレクトリで実行する。

```sh
lean -DwarningAsError=true -o ClassicalTimeOrder.olean ClassicalTimeOrder.lean
LEAN_PATH=. leanchecker -v ClassicalTimeOrder
```

両コマンドは終了コード0で完了した。`#print axioms` で監査した主要定理の依存公理は `propext`、`Classical.choice`、`Quot.sound` の3つである。縮約・時間上界・Hasse の前提は定理の引数に現れる。

## 結論

引用した縮約構成の仮定のもとで、決定的な古典計算の最悪時総時間は $n^{o(1)}$ に抑えられ、$\sqrt n$ に対する比はゼロに収束する。前置係数と指数の係数を残したまま、この改善が成立する十分条件を (4) に与えた。固定した256ビットでの性能は別の有限計算量の問題であり、後続研究では原著のパラメータのままでは広い有限範囲で全探索を上回る負担が生じると報告されている。[Saroha, IACR ePrint 2026/3145](https://eprint.iacr.org/2026/3145)
