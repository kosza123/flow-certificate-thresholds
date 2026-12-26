---
title: "An additive term of 0.308 for finite Sidon sets"
author: "Filip Majchrzak (Sapio Morpheus)"
date: "Preprint v1.0 · 26 December 2026"
---

We apply the energy inequality of Marlon Moenius [1] with a parameter that varies with the size of the set. We also evaluate a signed renewal error more closely for moderate sizes. Together these changes give a smaller additive term in the upper bound for every interval length. This AI-assisted argument uses exact arithmetic. It is separate from the Lean formalization of *A finite correction for Sidon sets*. The proof, scope and priority still need external review.

A finite subset of the integers is *Sidon* if its positive differences are pairwise distinct. Let $h(N)$ be the largest size of a Sidon subset of $\{1,\ldots,N\}$. Write $a=2\sqrt{2}/3$.

**Claim.** For every integer $N\ge1$,
$$
 \boxed{h(N)\le\sqrt N+aN^{1/4}+\frac{77}{250}.}
 \tag{1}
$$
Every Sidon set with $k\ge8193$ elements has diameter $\Delta$ satisfying
$$
 \Delta>(k-a\sqrt{k-1})^2+\frac{5k}{18}.
 \tag{2}
$$

Moenius [1, Theorems 1.1–1.2] gives $2k/9$ for the last term of (2) when $k\ge483$ and $1/3$ for the last term of (1). Thus (2) gains $k/18$ on the common range, and (1) lowers the real upper bound by $19/750$ before rounding. For example, at $N=64$ the right side in [1] is exactly $11$, while (1) gives at most $10$ after rounding. The coefficient $a$ of $N^{1/4}$ is unchanged. This leaves problem 5a open.

For $k=1000$, the size and diameter results in [1] together require $N\ge941\,513$. Formula (1) requires $N\ge941\,528$. Comparing the integer bounds for $1\le N\le10^6$ gives $9530$ lengths with a strict improvement over the combination of those two formulas. See `compare_formulas.py`. This compares necessary lengths only.

The proof below includes the energy and renewal estimates for ease of checking. The main combinatorial argument is Moenius's. The renewal calculation uses the variance identity from Voskresenskii [2]. The choices for the finite range and the large range are different.

## 1. The energy inequality used here

This is [1, Proposition 4.1]. Sections 4–5 below include the proof and the numerical inputs. For $r=21/50$, define
$$
 \epsilon(x)=
 \begin{cases}
  3/10,&0\le x<1,\\
  r^{\lfloor x\rfloor-1}/20,&x\ge1.
 \end{cases}
$$
Put $U(x)=0$ for $x<0$ and, for $x\ge0$, put
$$
 U(x)=\sum_{j=0}^{\lfloor x\rfloor}
       \frac{(-1)^j(x-j)^j}{j!}e^{x-j},
 \qquad E(x)=U(x)-2x-\frac23.
$$
The zeroth power in this definition is one. For $L\ge1$, write $P_L=E(L+1)$. In particular
$$
 P_L\le\epsilon(L-1)/3.
 \tag{3}
$$

Suppose a translate of a Sidon set of size $k$ lies in $[0,B]$ with $B>k$. Take $S>0$, $k\le T\le B$ and $\alpha>0$. Write $z_+=\max(z,0)$ and set
$$
 \beta=\frac{2S}{T},\qquad L=\frac BT,\qquad
 \theta=\left(1-\epsilon\!\left(\frac{B-k/2}{T}\right)
              -\frac{(1+\alpha)\beta}{2}\right)_+,\qquad
 C=1+\frac{13k}{4T}.
$$
If $\beta^2 k\ge2$ and $\theta^2/\beta^2\le k/2$, then
$$
 \Omega\ \ge\ \Gamma+\Lambda_1+\Lambda_2,
 \tag{4}
$$
where
$$
\begin{aligned}
 \Omega&=S^2\left(1+\frac{4(k-1)}{3T}+\frac1{T^2}\right)
                  -2Sk+B+\frac{2T}{3}+2TP_L,\\
 \frac{\Gamma}k&=\beta^2 k
       \left[2\alpha\left(\frac1{12}-\frac{k}{48T}\right)
                         -\frac{\alpha^2}{12}\right]
                      -\frac{9\alpha\beta}{16},\\
 \Lambda_1&=\left(\frac{\theta^4}{6\beta^2}-\frac14\right)_+,\qquad
 \Lambda_2=\frac23\left(\frac{\theta^4}{6\beta^2 C^2}-\frac14\right)_+ .
\end{aligned}
$$

## 2. Large sets

Take $k\ge8193$. Set
$$
 \tau=\sqrt{2(k-1)},\quad S=k-\frac23\tau,\quad T=\tau S,\quad
 B=S^2+\frac{5k}{18},\quad \alpha=1.
$$
Suppose $\Delta\le B$ and translate the set into $[0,B]$. We have $\tau\ge128$, $S>0$ and $\beta=2/\tau\le1/64$. Since $k\ge\tau^2/2$,
$$
 \frac{T}{k}\ge \tau-\frac43,\qquad
 \frac{k}{T}\le\frac{1}{128-4/3}<\frac{1}{125}=0.008.
$$
Moreover
$$
 L>\frac{S}{\tau}=\frac{k}{\tau}-\frac23>\frac{\tau}{2}-\frac23,
 \qquad L-\frac{k}{2T}>31.
$$
Thus $B>T>k$. Also $\beta^2k=2k/(k-1)$ and
$\theta^2/\beta^2\le\tau^2/4=(k-1)/2$. All hypotheses of (4) hold.

**Upper estimate.** As $4(k-1)S^2/(3T)=2T/3$ and $k=S+2\tau/3$,
$$
 \Omega=\frac{5k}{18}+\frac1{\tau^2}+2TP_L .
$$
Let $m=\lfloor L-1\rfloor\ge30$. The inequality $L<m+2$ gives $\tau<2(m+3)$. By (3) and $T\le k\tau$,
$$
 \frac{2TP_L}{k}\le\frac{2\tau}{3}\epsilon(m)
   \le \frac43(m+3)\epsilon(m)
   \le 44\epsilon(30)<10^{-4}.
$$
The last comparison over all $m$ follows from the ratio bound $(34/33)r<1$. Consequently
$$
 \frac{\Omega}{k}<\frac5{18}+\frac{1}{8193\cdot128^2}+10^{-4}<0.278 .
$$

**Lower estimate.** Set $b=1/64$, $d=1/125$, $t_*=1-10^{-4}-b$ and $C_*=1+13d/4$. We have $\theta\ge t_*>0$ by $\epsilon(31)<10^{-4}$, and $C\le C_*$. The bracket in $\Gamma/k$ remains positive when $k/T$ is replaced by $d$. Using $1/(\beta^2 k)=(k-1)/(2k)$ gives the rational bounds
$$
\begin{aligned}
 \frac{\Gamma}{k}&\ge
  2\left[2\alpha\left(\frac1{12}-\frac{d}{48}\right)
                   -\frac{\alpha^2}{12}\right]-\frac{9\alpha b}{16}>0.157,\\
 \frac{\Lambda_1}{k}&\ge
   \frac{8192\,t_*^4}{12\cdot8193}-\frac{1}{4\cdot8193}>0.078,\\
 \frac{\Lambda_2}{k}&\ge
   \frac23\left(\frac{8192\,t_*^4}{12\cdot8193 C_*^2}
                   -\frac{1}{4\cdot8193}\right)>0.049.
\end{aligned}
$$
The sum exceeds $0.284$, contradicting (4). This proves (2).

**Conversion to cardinality.** Since $N\ge\Delta+1$ and $S\le k$,
$$
 N>S^2+5k/18+1>(S+5/36)^2.
$$
Write $y=\sqrt{k-1}$. Then $S=y^2+1-ay$, so
$$
 (y-a/2)^2<\sqrt N-1-\tfrac5{36}+a^2/4
          =\sqrt N-\tfrac{11}{12}<\sqrt N.
$$
Hence $y<N^{1/4}+a/2$ and
$$
 k=S+ay<\sqrt N-\tfrac5{36}+aN^{1/4}+\tfrac{a^2}{2}
       =\sqrt N+aN^{1/4}+\tfrac{11}{36}<\sqrt N+aN^{1/4}+\tfrac{77}{250}.
$$

## 3. Finite cases and exact verification

Fix $1\le k\le8192$. The right side in (1) is increasing. Its equality with $k$ occurs at the real argument
$$
 n_*=\left(k+\frac{307}{2250}-a\sqrt{k-\frac{193}{2250}}\right)^2
    =\frac{(p-\sqrt q)^2}{2250^2},
 \qquad p=2250k+307,\quad q=2000(2250k-193) .
$$
This follows by solving a quadratic in $N^{1/4}$. The largest nonnegative integer $n$ strictly violating the proposed inequality for size $k$ is
$$
 n_0=\lceil n_*\rceil-1
 =\left\lfloor\frac{p^2+q-\lfloor\sqrt{4p^2q}\rfloor-1}{2250^2}\right\rfloor.
$$
The subtraction of one also handles integer equality. The checker verifies the cutoff independently at $n_0,n_0+1$ by testing whether $n<v^2$ and $(v^2+n)^2>(2v+8/9)^2n$, with $v=k-77/250$. These are the two conditions obtained by squaring twice with the correct signs.

A counterexample would have $\Delta\le B=n_0-1$. For $1\le k\le7$ the inequality $B<k(k-1)/2$ precludes this by counting positive differences. For every remaining $k$, choose
$$
 \tau=2^{-20}\lfloor\sqrt{2^{40}\cdot2(k-1)}\rfloor,\qquad
 S=k-2\tau/3,\quad T=\tau S,\quad \alpha=\max\{1/4,1-9/(2\tau)\}.
$$
The size-dependent correction to $\alpha$ balances the term $-\alpha^2$ in $\Gamma$ with the reduction of $\theta$ as $\alpha$ increases. We use this choice only as an explicit witness. The script checks all hypotheses of (4) directly. It evaluates $\Omega$ with the unsimplified formula in §1 since now $\tau^2$ may differ from $2(k-1)$. For $L\ge12$ use (3). For $1\le L<12$ the script bounds $E(L+1)$ directly, using a lower bound for each exponential carrying a negative sign and an upper bound for each one carrying a positive sign.

For $0\le x\le M<d+2$, the degree-$d$ exponential Taylor polynomial is a lower bound, and the error is at most
$$
 \frac{M^{d+1}}{(d+1)!}\,\frac{d+2}{d+2-M}
$$
by a geometric series. The script takes $(M,d)=(13,72)$ here and $(1,15)$ in §4. With $\Omega^+$ the resulting upper estimate, the $8185$ exact rational values of $\Gamma+\Lambda_1+\Lambda_2-\Omega^+$ are all positive. Their minimum is in $[0.010725,0.010726)$ at $k=135$, $B=15421$. This contradicts (4) for all remaining sizes, proving (1).

Run the following command in this directory with Python 3.10 or later.

~~~sh
python3 -I -B verify_308.py
~~~

The file `verification.txt` contains the expected output.

The second script `verify_independent.py` repeats the finite calculation with a different rational grid. Its minimum margin is between $0.010724$ and $0.010725$ at the same $k$. Both scripts use Python's standard library. The main script also verifies the numerical inputs of Section 4. The integral arguments and the deductions from the estimates are mathematical proofs requiring human review.

## 4. Renewal estimates

The following proof uses the scalar variance identity from [2] to obtain the energy bound needed in [1]. Let $w(t)=2(1-t)\mathbf 1_{[0,1]}(t)$ and define $f(s)=U'_+(s+1)-1$ for $s\ge-1$, extended by zero to the left. From the finite sum defining $U$,
$$
 U'_+(x)=U(x)-U(x-1),\qquad
 U(x)=1+\int_{x-1}^x U(t)\,dt\qquad (x\ge0).
$$
Indeed the two sides in the second identity agree at zero and have equal derivatives almost everywhere on the positive half-line, where they are locally absolutely continuous. For $s\ge0$ integration by parts gives
$$
 \int_0^1 w(t) f(s-t)\,dt
   =2\int_0^1 u\,U'_+(s+u)\,du-1=1.
$$
Also $f(s)=\int_{s-1}^s f$ for $s\ge0$, by integrating $U'$ on $[s,s+1]$.

**Pointwise and variation bounds.** For $0\le x<1$ the three quantities $f(x-1)+1,f(x)+1,f(x+1)+1$ are $e^x$ times, respectively,
$$
 1,\qquad e-1-x,\qquad e(e-2)-(e-1)x+x^2/2 .
$$
The value at zero is the right limit $e-2$ and the left limit is $e-1$. There are no further jumps on $[-1,\infty)$. On $[0,\infty)$ the function is locally absolutely continuous with $f'(s)=f(s)-f(s-1)$ almost everywhere.

On each of $1024$ equal cells in $[0,1]$ the three factors above are positive, nonincreasing in $x$ and nondecreasing in the parameter $e$ for $2.7<e<2.75$. Combining their endpoint bounds with those for $e^x$ gives upper bounds on $|f-1|$ on all three ranges, using the indicated one-sided limits at endpoints. The exact calculations yield $|f-1|\le3/10$ on $[0,1)$ and $|f-1|\le1/20$ on $[1,2)$. With $I_j=\int_j^{j+1}|f(s)-1|\,ds$ the sum of the cell bounds times cell width yields
$$
 I_{-1}<1/2,\qquad I_0<81/1000,\qquad I_1<14/1000.
$$
For $s\ge1$ the two integral identities for $f$ give
$$
 f(s)-1=\int_0^1 (1-7w(t)/10)(f(s-t)-1)\,dt.
$$
The integral of the absolute kernel is $29/70<r$. The supremum of $|f-1|$ on each unit interval $[j,j+1)$ for $j\ge2$ is thus at most $r$ times the larger of that supremum and the previous one, hence at most $r$ times the previous one. It follows that $|f(s)-1|\le\epsilon(s)$ for $s\ge0$, and $f\ge0$ everywhere.

On $[-1,0)$ the increase is $e-1$, followed by a downward jump. On $[0,\infty)$ the net increase is $3-e$ and the total variation is at most $I_{-1}+2\sum_{j\ge0} I_j$ by the derivative formula. The positive variation on the whole line is therefore at most
$$
 e-1+\frac{3-e+I_{-1}}2+I_0+I_1+\frac{r}{20(1-r)}<\frac94.
$$
Finally, for $0<u\le1/2$ we have $f(-2u)\ge e-1-2eu$ and $f(u)\le e-2+(e-2)u$, since the derivative $(e-2-u)e^u$ is decreasing on $(0,1)$. Thus
$$
 f(-2u)-f(u)\ge1-13u/2.
 \tag{5}
$$

**Variance identity and tail.** Write $x=L+1$. On $[x-1,x]$, the mean of $U$ is $U(x)-1$. Also
$$
 \int_0^1 u\,U(x-1+u)\,du=x \quad(x\ge1)
$$
since the derivative is $U(x)-\int_{x-1}^x U=1$ and the value at $x=1$ is $\int_0^1ue^u\,du=1$. Subtraction of the affine part of $U$ gives
$$
 \int_0^1 E(x-1+u)\,du=E(x),\qquad
 \int_0^1 u E(x-1+u)\,du=0 .
$$
Since $E'(t)=f(t-1)-1$ almost everywhere, for $L\ge1$ we have
$$
 |E(x)|\le 2\int_0^1 u\,|E(x)-E(x-1+u)|\,du
          \le 2\int_0^1u(1-u)\epsilon(L-1)\,du.
$$
This proves (3). For the energy, integrate $U'^2=2UU'-U^2+U(\cdot-1)^2$ from zero to $x$ and use $U(0)=1$. Denoting variance with respect to uniform measure on $[x-1,x]$ by $\operatorname{Var}$ gives
$$
\begin{aligned}
 \int_{-1}^L f^2
  &=\int_0^x(U'-1)^2
    =x+(U(x)-1)^2-\int_{x-1}^{x}U^2\\
  &=x-\operatorname{Var}(U)
    =L+\frac23+2E(x)-\operatorname{Var}(E)
    \le L+\frac23+2P_L .
\end{aligned}
$$
In the last expansion the linear part has variance $1/3$ and the cross term is $4\int_0^1(u-1/2)E(x-1+u)\,du=-2E(x)$. This calculation retains the signed $P_L$ used by the finite test.

## 5. Proof of the energy inequality

We give Moenius's argument [1, §4] in the notation of §1. Write $A$ for the translated set, $I=[0,B+T]$ and
$$
 F(x)=\frac{S}{T}\sum_{a'\in A}w((x-a')/T),\quad
 g(x)=f((B-x)/T),\quad V=\int_I(F-g)^2 .
$$

**Upper bound.** The covering identity in §4 implies $\int_I Fg=Sk$. The variance identity gives $\int_Ig^2\le B+2T/3+2TP_L$. The autocorrelation $J(y)=\int w(u)w(u+y)\,du$ on $y\ge0$ equals $4/3-2y+2y^3/3$ for $y\le1$, and is zero for $y>1$. Distinct positive integer differences imply
$$
 \int_I F^2\le\frac{S^2}{T}\left(\frac43 k+2\sum_{d\ge1}J(d/T)\right).
$$
Here $J$ is convex, $2\int_0^\infty J=1$ and $\int_0^\infty J''=2$. On each cell $[l,h]$ of length $1/T$ the trapezoid excess over the integral is $\tfrac12\int_l^h(u-l)(h-u)J''(u)\,du$, by integration by parts. Summing gives an excess at most $1/(4T^2)$ and hence
$2\sum_{d\ge1}J(d/T)\le T-4/3+1/(2T)$. Combining and enlarging $1/(2T^2)$ to $1/T^2$ yields $V\le\Omega$.

**Correction between marks.** Define
$$
 \phi(x)=\frac{k^2}{8}-\frac12(k/2-\operatorname{dist}(x,A))_+^2,
 \quad Y=F-g-\frac{\alpha\beta}{k}\phi'.
$$
The Lipschitz function $\phi$ vanishes at the marks and lies between $0$ and $k^2/8$. We have $|\phi'|\le k/2$ almost everywhere and
$\int_I\phi'^2\le\sum_{a'\in A}\int_{\mathbb R}(k/2-|x-a'|)_+^2dx=k^4/12$.
Writing $H(x)=\sum_{a'\in A}\mathbf 1_{[a',a'+T]}(x)$, the distributional derivative of $F$ is $\beta\sum_{a'\in A}\delta_{a'}-(\beta/T)H$. Therefore
$$
 \int_I F\phi'=(\beta/T)\int_I\phi H .
$$
Let $v(s)=\tfrac12(k/2-|s|)_+^2$ have integral $M=k^3/24$. Since $k^2/8-\phi(x)\le\sum_{a'\in A}v(x-a')$, its integral against $H$ is bounded above by a sum over ordered pairs of marks. The diagonal contributes $kM/2$. Grouping the two orientations of each distinct pair at distance $d$ gives $\psi(d)=\int_{d-T}^{d+T}v$. This is nonincreasing on $d\ge0$ since $v$ is even and nonincreasing in $|s|$. The off-diagonal contribution is at most $\sum_{d\ge1}\psi(d)\le\int_0^\infty\psi(t)\,dt=TM$, by distinctness and symmetry. It follows that
$$
 \int_I F\phi'\ge\beta(k^3/12-k^4/(48T)).
$$
The boundary term in integrating $\int_Ig\phi'$ by parts is nonpositive since $g(B+T)=0$ and $g(0)\ge0$. The negative variation of $g$ is bounded by the positive variation of $f$. Consequently $\int_I g\phi'\le(k^2/8)(9/4)$. Expanding the square of $Y$ with these estimates gives $V\ge\Gamma+\int_I Y^2$.

**Both ends.** Repeat the argument on $B-A$ and denote its function $Y$ by $\widehat Y$. Thus
$$
 \Omega-\Gamma\ge\tfrac12\int_I(Y^2+\widehat Y^2).
$$
If $\theta=0$ this proves (4). Otherwise set $X=\theta^2/\beta^2\le k/2$. Since $2X\le k\le T$ and $2X<B$, the intervals $[0,X]$ and $[B-X,B+2X]$ are disjoint subsets of $I$.

Let $l(x)$ and $r(x)$ count marks within distance $x$ of the left and right ends of $[0,B]$ for $0\le x\le X$. Their internal positive differences are distinct integers at most $x$. Convexity, with $m=(l(x)+r(x))/2$, gives
$$
 m(m-1)\le\binom{l(x)}2+\binom{r(x)}2\le x,
 \qquad m-1/2\le\sqrt{x+1/4}.
$$
At the left, $F(x)\le\beta l(x)$ and $g(x)\ge1-\epsilon((B-k/2)/T)$, so $-Y(x)\ge\theta-\beta(l(x)-1/2)$. Reflection exchanges $l,r$. Convexity of the squared positive part now bounds the average of $Y^2,\widehat Y^2$ from below by $(\theta-\beta\sqrt{x+1/4})_+^2$. Its integral is at least $\Lambda_1$, since for $b'\ge\beta$,
$$
 \int_0^X(\theta-b'\sqrt{x+1/4})_+^2\,dx
 \ge \int_0^{\theta^2/(b')^2}(\theta-b'\sqrt y)^2\,dy-\tfrac14
 =\frac{\theta^4}{6(b')^2}-\tfrac14,
$$
using $\theta\le1$ and nonnegativity.

At the right compare $B-x$ and $B+2x$ with $0<x\le X$. Between the two points $F$ can increase only by jumps at marks, of size $\beta$ each. The derivative satisfies $\phi'(B+2x)\ge0$ and $|\phi'(B-x)|\le k/2$ almost everywhere. Combining these facts with (5) gives
$$
 Y(B-x)-Y(B+2x)
 \ge \theta-\beta(r(x)-1/2)-13x/(2T).
$$
As $x\le k/2$ and $\beta^2 k\ge2$, $\sqrt x\le k\beta/2$. Thus the last penalty is at most $(C-1)\beta\sqrt{x+1/4}$. The change of variables on the two subintervals yields
$$
 \int_{B-X}^{B+2X} Y^2
    \ge\frac23\int_0^X\big(Y(B-x)-Y(B+2x)\big)^2\,dx
$$
because $u^2+2v^2\ge 2(u-v)^2/3$. Averaging with the reflection and applying the same convexity argument gives at least $\Lambda_2$, using $b'=C\beta$. The two disjoint contributions prove (4).

## Sources and scope

1. Marlon Moenius, [*Explicit lower-order terms in the diameter and size bounds for Sidon sets*](https://doi.org/10.5281/zenodo.25231692), 15 December 2026. Pinned source for the [original claims](https://github.com/doubleMcyber/sidon-lower-order/blob/eb4a147c445a7a82b9fc7718cd9d7bcdf27bbf2c/paper/paper.tex#L99-L109), [renewal bounds](https://github.com/doubleMcyber/sidon-lower-order/blob/eb4a147c445a7a82b9fc7718cd9d7bcdf27bbf2c/paper/paper.tex#L155-L213), [energy proposition and proof](https://github.com/doubleMcyber/sidon-lower-order/blob/eb4a147c445a7a82b9fc7718cd9d7bcdf27bbf2c/paper/paper.tex#L215-L306), [parameter choices and conversion](https://github.com/doubleMcyber/sidon-lower-order/blob/eb4a147c445a7a82b9fc7718cd9d7bcdf27bbf2c/paper/paper.tex#L312-L362), [Appendix A](https://github.com/doubleMcyber/sidon-lower-order/blob/eb4a147c445a7a82b9fc7718cd9d7bcdf27bbf2c/paper/paper.tex#L380-L397) and [original arithmetic checker](https://github.com/doubleMcyber/sidon-lower-order/blob/eb4a147c445a7a82b9fc7718cd9d7bcdf27bbf2c/verify/finite.py). The paper is licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The exposition above adapts its proof, with a different variance calculation, bounds, cutoff and implementation. The original code was consulted and replayed. The accompanying checker was separately written and uses a closed-form integer cutoff, a dyadic scale and different exponential enclosures.
2. Aleksei Voskresenskii, [*An Unconditional All-$N$ Closed-Form Upper Bound for Finite Sidon Sets, Quantitative Modular Equidistribution, and Symmetric Window-and-Table Barriers*](https://arxiv.org/abs/2612.41028v1), §2.1, Lemma 1, identity (6), and [corresponding Lean calculation](https://github.com/patators-commits/erdos-30-sidon-5a-all-n/blob/ed78ad7005ea20604655b1de0acbea874f965ca6/SidonAllN5a/Renewal.lean#L728-L811). We use the signed identity before the final relaxation.
3. Patrizio Cintioli, [*On the Distribution of Dense Golomb Rulers*](https://arxiv.org/abs/2612.00687v3), §§3–4, for the triangular window and renewal construction.
4. Related context includes [Tao's table, problem 5a](https://github.com/teorth/optimizationproblems/blob/main/constants/5a.md) and [Carter, O'Bryant and Tao](https://arxiv.org/abs/2610.36207v2). The correction in (1) vanishes after division by $N^{1/4}$, leaving the known upper bound for the limit superior unchanged.
