---
title: "Unconditional Dirichlet Tensor-Power Pólya Inequalities and the Asymptotic Spectrum of Spectral Measures"
description: "Every bounded smooth domain of dimension at least two has high Cartesian powers that satisfy the Dirichlet Pólya inequality at every energy. The asymptotic spectrum of the semiring of spectral measures consists of heat traces, and heat traces alone do not decide the inequality."
author: "Michaël Perreault"
date: "2026-12-26"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
header_title: "Dirichlet tensor-power Pólya inequalities"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Let $\Omega\subset\mathbb R^d$, $d\ge2$, be a bounded Lipschitz open set whose Dirichlet counting function exceeds the Weyl term by at most $C\tau^{(d-1)/2}$ for all $\tau\ge0$. We prove that there is an $n_0(\Omega)$ such that, for every $n\ge n_0$, the Cartesian power $\Omega^n\subset\mathbb R^{nd}$ satisfies the Dirichlet Pólya inequality at every energy. The hypothesis is a theorem of Seeley, Ivrii and Pham The Lai for bounded $C^\infty$ domains, so for these the result is unconditional; it covers for instance every ellipsoid in $\mathbb R^3$. By Laptev's product argument, $\Omega^{n}\times U$ then satisfies the inequality for every bounded open set $U$. The proof combines the first-order Riesz mean deficit of Melas and of Frank and Larson, propagated through the factors, with a coherent-state lower bound that is uniform in the number of factors. The integer $n_0$ is obtained by an existence argument and is not computed. In a first part we determine the asymptotic spectrum, in the sense of Strassen, of the semiring of positive measures of polynomial growth on $[0,\infty)$ with the counting order: it consists of the heat traces and the mass at zero. Two explicit measures show that, in this semiring, strict heat trace inequalities do not decide the Pólya inequality, neither for one factor nor for any power. The algebraic parts of the argument are formalised in Lean 4, with the analytic inputs as hypotheses.

**Keywords.** Pólya's conjecture, Dirichlet Laplacian, Weyl law, Riesz means, product domains, asymptotic spectrum, preordered semirings.

**MSC 2020.** 35P15 (primary); 35P20, 47A75, 06F25 (secondary).

*Version 1.0.1, 2026-12-26. DOI: [10.5281/zenodo.25662464](https://doi.org/10.5281/zenodo.25662464). Research paper. The text is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

```{=latex}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
```

# Introduction {#sec.intro}

## The question {#sec.question}

For a bounded nonempty open set $\Omega\subset\mathbb R^d$ let $0<\lambda_1\le\lambda_2\le\dots$ be the eigenvalues of the Dirichlet Laplacian $-\Delta$ on $\Omega$, repeated with multiplicity, and let
$$N(\Omega;\Lambda)=\#\{j:\lambda_j\le\Lambda\},\qquad W(\Omega;\Lambda)=\frac{|\Omega|\,\Lambda^{d/2}}{(4\pi)^{d/2}\,\Gamma(1+d/2)}.$$
Weyl's law says that $N(\Omega;\Lambda)\sim W(\Omega;\Lambda)$ as $\Lambda\to\infty$. Pólya conjectured the inequality
$$N(\Omega;\Lambda)\le W(\Omega;\Lambda)\qquad\text{for all }\Lambda\ge0 \tag{1}$$
and proved it for domains that tile space [Pol61]. It is known for balls in every dimension $d\ge2$ [FLPS23], for planar annuli [FLPS26], and for products of a domain of dimension at least two that satisfies (1) with any bounded open set [Lap97]. For general domains it is open. What is known in general is the averaged inequality of Berezin [Ber72] and of Li and Yau [LY83].

This paper studies (1) for the powers $\Omega^n=\Omega\times\dots\times\Omega\subset\mathbb R^{nd}$. If $\Omega$ satisfies (1), so do its powers, by [Lap97]. We ask what happens when (1) is not known for $\Omega$.

The question has an algebraic form. Let $\mu_\Omega=\sum_j\delta_{\lambda_j}$ be the spectral measure. The eigenvalues of a product are the sums of eigenvalues of the factors, so $\mu_{A\times B}=\mu_A*\mu_B$, and the Weyl measures $dw_\Omega=dW(\Omega;\cdot)$ obey the same rule. Inequality (1) is an inequality $\mu_\Omega\preceq w_\Omega$ in a preordered semiring of measures, and the inequality for $\Omega^n$ is the same inequality for the $n$-th powers. Comparing large powers in a preordered semiring is the subject of Strassen's theory of the asymptotic spectrum [Str88; WZ26], in which the comparison is decided by the monotone homomorphisms to the nonnegative reals. We compute these homomorphisms here. They are the heat traces, and they do not decide the question. The boundary of $\Omega$ does.

## Main results {#sec.results}

Let $\mathcal M_{\rm poly}$ be the set of positive Borel measures $\mu$ on $[0,\infty)$ with $\mu([0,\Lambda])\le C(1+\Lambda)^p$ for some $C,p$. It is a semiring under addition and convolution, with unit $\delta_0$, and we order it by
$$\mu\preceq\nu\iff\mu([0,\Lambda])\le\nu([0,\Lambda])\ \text{ for all }\Lambda\ge0. \tag{2}$$

```{=latex}
\begin{theorem}[Asymptotic spectrum]\label{thm:spectrum}
```

The maps $\varphi:\mathcal M_{\rm poly}\to[0,\infty)$ that are additive, multiplicative, monotone for $\preceq$ and satisfy $\varphi(\delta_0)=1$ are exactly
$$\varphi_t(\mu)=\int e^{-t\lambda}\,d\mu(\lambda)\quad(0<t<\infty)\qquad\text{and}\qquad\varphi_\infty(\mu)=\mu(\{0\}).$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.spectrum
label: PROVED
-->

For a domain the heat trace inequality $\varphi_t(\mu_\Omega)<\varphi_t(w_\Omega)$ holds for every $t\in(0,\infty)$, so these functionals never obstruct (1). Section \ref{sec.examples} gives two measures, built from the integers, which show that in $\mathcal M_{\rm poly}$ they do not imply it either: one satisfies all strict heat trace inequalities and fails the analogue of (1) for every power, the other fails it for one factor and satisfies it for every $n\ge2$.

For domains we use the following hypothesis.

> **(H)** $\Omega\subset\mathbb R^d$, $d\ge2$, is a bounded nonempty open set with Lipschitz boundary, and there is a constant $C\ge0$ with $N(\Omega;\tau)\le W(\Omega;\tau)+C\,\tau^{(d-1)/2}$ for all $\tau\ge0$.

This is a one-sided form of the sharp remainder estimate in Weyl's law.

```{=latex}
\begin{theorem}[Tensor powers]\label{thm:main}
```

Let $\Omega$ satisfy (H). Then there is an integer $n_0=n_0(\Omega)$ such that for every $n\ge n_0$
$$N(\Omega^n;\Lambda)\le W(\Omega^n;\Lambda)\qquad\text{for all }\Lambda\ge0.$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.main
label: PROVED
-->

Bounded open sets with $C^\infty$ boundary satisfy (H).

```{=latex}
\begin{corollary}[Smooth domains]\label{cor:smooth}
```

Let $d\ge2$ and let $\Omega\subset\mathbb R^d$ be a bounded nonempty open set with $C^\infty$ boundary. Then $\Omega^n$ satisfies Pólya's inequality (1) for all $n\ge n_0(\Omega)$. In particular this holds for every ellipsoid $E(1,b,c)=\{x^2+y^2/b^2+z^2/c^2<1\}\subset\mathbb R^3$ with $b,c>0$.

```{=latex}
\end{corollary}
```

<!-- statement
id: cor.smooth
label: PROVED
-->

*Proof of Corollary \ref{cor:smooth}.* The estimate $N(\Omega;\tau)=W(\Omega;\tau)+O(\tau^{(d-1)/2})$ as $\tau\to\infty$ was proved for smooth boundary by Seeley [See78; See80], Ivrii [Ivr80] and Pham The Lai [Pha81]. No condition on billiard trajectories is needed for this one-term statement. For $\tau<\lambda_1$ the left side of (H) is zero, and on a compact interval $[\lambda_1,\tau_0]$ the function $N$ is bounded and $\tau^{(d-1)/2}$ is bounded below, so (H) holds for all $\tau\ge0$ after enlarging $C$. An ellipsoid is bounded with $C^\infty$ boundary. $\square$

Smoothness enters only through (H). Any piecewise smooth Lipschitz domain that satisfies (H) is covered, and so is any Lipschitz domain that satisfies (1) for all large energies. We make no claim for general Lipschitz domains, for which we know no proof of (H).

```{=latex}
\begin{corollary}[An arbitrary extra factor]\label{cor:factor}
```

Let $\Omega$ satisfy (H), let $n\ge n_0(\Omega)$, and let $U\subset\mathbb R^m$, $m\ge1$, be any bounded nonempty open set. Then $\Omega^{n}\times U$ satisfies Pólya's inequality (1).

```{=latex}
\end{corollary}
```

<!-- statement
id: cor.factor
label: PROVED
-->

The proof is Laptev's, and is given in Section \ref{sec.conclusion}. In every case $n_0(\Omega)$ is obtained by an existence argument; Remark \ref{rem:constants} says what would be needed to compute it.

## Relation to earlier work {#sec.related}

The closest precursor is the paper of He and Wang on thin products [HW26]. They prove that $(a\Omega_1)\times\Omega_2$ satisfies (1) when $a$ is small enough, for $\Omega_1$ Lipschitz and $\Omega_2$ piecewise smooth, both of dimension at least two. Their proof combines Seeley's remainder estimate on one factor with the Frank and Larson two-term asymptotics on the other, and we use the same two inputs. There the small parameter $a$ provides room; here all factors have the same size, no parameter is available, and the room has to come from adding up the boundary deficits of many equal factors. This requires estimates that are uniform in the number of factors.

Jiang and Lin [JL25] prove (1) up to an arbitrarily small loss with quantitative remainders, and refine it for products in which one factor already satisfies (1). Gan, Jiang and Lin [GJL25] improve the Berezin-Li-Yau inequality; earlier geometric improvements are in [Mel03; GLW11]. Vergleichsstellensätze for general preordered semirings are in [Fri23]. To the best of our knowledge, no prior proof of isotropic tensor-power Pólya appears in the literature.

## Notation {#sec.notation}

For $\gamma\ge0$ and integers $m\ge0$ put
$$L_{\gamma,m}=\frac{\Gamma(\gamma+1)}{(4\pi)^{m/2}\,\Gamma(\gamma+1+m/2)}. \tag{3}$$
The Riesz means of a measure $\mu$ on $[0,\infty)$ are $R_\gamma(\mu;\Lambda)=\int(\Lambda-\lambda)_+^\gamma\,d\mu(\lambda)$ for $\gamma>0$, and $R_0(\mu;\Lambda)=\mu([0,\Lambda])$. We write $R_\gamma(\Omega;\Lambda)=R_\gamma(\mu_\Omega;\Lambda)$ and
$$R^{\rm cl}_\gamma(\Omega;\Lambda)=R_\gamma(w_\Omega;\Lambda)=L_{\gamma,d}|\Omega|\Lambda^{\gamma+d/2},\qquad (2\pi)^{-m}\int_{\mathbb R^m}(\Lambda-|\xi|^2)_+^\gamma\,d\xi=L_{\gamma,m}\Lambda^{\gamma+m/2}. \tag{4}$$
Thus $W=R_0^{\rm cl}$. Three elementary facts are used throughout. First, the Gamma factors telescope:
$$L_{\gamma,m}\,L_{\gamma+m/2,\,l}=L_{\gamma,m+l}. \tag{5}$$
Second, since the eigenvalues of a product are sums,
$$R_\gamma(A\times B;\Lambda)=\sum_{\nu\in\mathrm{spec}\,B,\ \nu\le\Lambda}R_\gamma(A;\Lambda-\nu). \tag{6}$$
Third, the Berezin-Li-Yau inequality [Ber72; LY83], extended from $\gamma=1$ to larger $\gamma$ by Aizenman and Lieb [AL78], says that for every bounded open $U\subset\mathbb R^m$
$$R_\gamma(U;\Lambda)\le R_\gamma^{\rm cl}(U;\Lambda)\qquad(\gamma\ge1,\ \Lambda\ge0). \tag{7}$$
We write $\Omega^0$ for a point, with spectrum $\{0\}$ and volume one, so that $R_\gamma(\Omega^0;\Lambda)=\Lambda^\gamma$ for $\Lambda\ge0$.

# The asymptotic spectrum {#sec.spectrum}

## The semiring {#sec.semiring}

If $\mu,\nu\in\mathcal M_{\rm poly}$ then $(\mu*\nu)([0,\Lambda])\le\mu([0,\Lambda])\,\nu([0,\Lambda])$, so $\mathcal M_{\rm poly}$ is closed under convolution. The order (2) is compatible with addition, and with multiplication because
$$(\mu*\rho)([0,\Lambda])=\int_{[0,\Lambda]}\mu([0,\Lambda-s])\,d\rho(s) \tag{8}$$
is monotone in the function $\mu([0,\cdot])$, the measure $\rho$ being positive. For $0\le a\le b$ we have $\delta_b\preceq\delta_a$: moving mass to the left increases the measure.

## Proof of Theorem \ref{thm:spectrum} {#sec.proof1}

*The maps $\varphi_t$ are monotone homomorphisms.* Additivity and multiplicativity are clear, and $\mu*\nu(\{0\})=\mu(\{0\})\nu(\{0\})$. Polynomial growth makes $\varphi_t$ finite. Monotonicity follows from $\varphi_t(\mu)=\int_0^\infty te^{-t\Lambda}\mu([0,\Lambda])\,d\Lambda$, and for $\varphi_\infty$ from (2) at $\Lambda=0$.

*Homogeneity.* Conversely let $\varphi$ be as in the theorem. The function $c\mapsto\varphi(c\delta_0)$ on $[0,\infty)$ is additive and nondecreasing with value $1$ at $1$, hence equal to $c$. Since $c\mu=(c\delta_0)*\mu$, we get $\varphi(c\mu)=c\varphi(\mu)$ for all real $c\ge0$.

*Point masses.* Put $f(a)=\varphi(\delta_a)$. Then $f(a+b)=f(a)f(b)$, $f(0)=1$, and $f$ is nonincreasing, so $0\le f\le1$. If $f(a_0)=0$ for some $a_0>0$, then $f(a_0/m)^m=f(a_0)=0$ for every $m$, and by monotonicity $f=0$ on $(0,\infty)$. Otherwise $\log f$ is additive and monotone, so $f(a)=e^{-ta}$ for some $t\ge0$. We write $t=\infty$ in the first case.

*The value $t=0$ is impossible.* For $p\ge1$ let $\nu_p$ be the measure with $\nu_p([0,\Lambda])=\Lambda^p$. For every $M>0$ we have $\nu_1\succeq M\delta_M$, because $\Lambda\ge M$ whenever $\Lambda\ge M$ and the right side has no mass below $M$. If $f\equiv1$ this gives $\varphi(\nu_1)\ge M$ for all $M$, contradicting $\varphi(\nu_1)<\infty$.

*Tails.* Let $\mu([0,\Lambda])\le C(1+\Lambda)^p$ with an integer $p\ge1$, and let $\mu_I$ denote the restriction of $\mu$ to a set $I$. For $R>0$ and $\Lambda\ge R$,
$$\mu_{(R,\infty)}([0,\Lambda])\le C\big((1+R)+(\Lambda-R)\big)^p\le2^pC(1+R)^p+2^pC(\Lambda-R)^p,$$
and the left side vanishes for $\Lambda<R$. Hence $\mu_{(R,\infty)}\preceq\delta_R*\big(2^pC(1+R)^p\delta_0+2^pC\nu_p\big)$ and
$$\varphi(\mu_{(R,\infty)})\le2^pC\,f(R)\,\big((1+R)^p+\varphi(\nu_p)\big). \tag{9}$$

*The case $0<t<\infty$.* The right side of (9) tends to $0$ as $R\to\infty$. For fixed $R$ take a partition $0=a_0<a_1<\dots<a_m=R$ and put $I_0=[a_0,a_1]$, $I_j=(a_j,a_{j+1}]$ for $1\le j<m$. Moving the mass of each $I_j$ to its left or right end gives
$$\sum_j\mu(I_j)\delta_{a_{j+1}}\preceq\mu_{[0,R]}\preceq\sum_j\mu(I_j)\delta_{a_j}.$$
Apply $\varphi$, which is additive and homogeneous. Then $\varphi(\mu_{[0,R]})$ lies between $\sum_j\mu(I_j)e^{-ta_{j+1}}$ and $\sum_j\mu(I_j)e^{-ta_j}$, and both converge to $\int_{[0,R]}e^{-t\lambda}d\mu$ as the mesh tends to zero. Letting $R\to\infty$ gives $\varphi=\varphi_t$.

*The case $t=\infty$.* Now $f(\varepsilon)=0$ for every $\varepsilon>0$, so (9) with $R=\varepsilon$ gives $\varphi(\mu_{(\varepsilon,\infty)})=0$. Also $\mu_{(0,\varepsilon]}\preceq\mu((0,\varepsilon])\delta_0$, so $\varphi(\mu_{(0,\varepsilon]})\le\mu((0,\varepsilon])$, which tends to $0$ with $\varepsilon$. What remains is $\varphi(\mu(\{0\})\delta_0)=\mu(\{0\})$. $\square$

```{=latex}
\begin{remark}\label{rem:strassen}
```

Strassen's duality theorem and its extensions need a power-universal element: some $u$ such that every nonzero $x$ satisfies $x\preceq u^k$ and $1\preceq u^kx$ for some $k$. Here the second condition fails for every $u$ when $x$ has no mass at zero, since $\delta_0\preceq u^k*x$ evaluated at $\Lambda=0$ would require $x(\{0\})>0$. The spectral measure of a Dirichlet Laplacian is of this kind, because its spectrum starts at $\lambda_1>0$. So the theorem describes the asymptotic spectrum, but the usual conclusion "strict inequality on the spectrum implies inequality for large powers" is not available. Proposition \ref{prop:half} shows that it is false.

```{=latex}
\end{remark}
```

The remark concerns the order (2); other orders on measures may behave differently.

# Two measures on the half line {#sec.examples}

For $0\le a<1$ let $\mu_a=\sum_{k\ge1}\delta_{k-a}$, and let $w$ be Lebesgue measure on $[0,\infty)$. These play the parts of $\mu_\Omega$ and $w_\Omega$. Counting integer vectors $k\in\mathbb Z_{\ge1}^n$ with $\sum_ik_i\le\Lambda+na$ gives
$$\mu_a^{*n}([0,\Lambda])=\binom{\lfloor\Lambda+na\rfloor}{n},\qquad w^{*n}([0,\Lambda])=\frac{\Lambda^n}{n!}. \tag{10}$$

```{=latex}
\begin{lemma}\label{lem:heatriesz}
```

(i) If $0\le a\le\frac12$, then $\int e^{-t\lambda}d\mu_a<\int e^{-t\lambda}dw$ for all $t>0$. (ii) If $M\ge0$ is an integer and $\Lambda\ge0$ lies in $[M-a,M+1-a]$, then
$$\tfrac12\Lambda^2-R_1(\mu_a;\Lambda)=\tfrac12(\Lambda-M)^2+M\big(\tfrac12-a\big).$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.heatriesz
label: PROVED
certificate: results/check_measures.txt
-->

*Proof of Lemma \ref{lem:heatriesz}.* (i) The two sides are $e^{at}/(e^t-1)$ and $1/t$. Since $\sinh(t/2)>t/2$, we have $te^{at}\le te^{t/2}<2\sinh(t/2)\,e^{t/2}=e^t-1$. (ii) Here $R_1(\mu_a;\Lambda)=\sum_{k=1}^M(\Lambda-k+a)=M\Lambda-\frac12M(M+1)+aM$. Subtract this from $\frac12\Lambda^2$. $\square$

The first measure repairs itself after one multiplication.

```{=latex}
\begin{proposition}[The measure $\mu_{1/4}$]\label{prop:quarter}
```

The measure $\mu_{1/4}$ satisfies the strict heat trace inequality for every $t>0$ and the strict inequality $R_1(\mu_{1/4};\Lambda)<R_1(w;\Lambda)$ for every $\Lambda>0$. It fails $\mu_{1/4}\preceq w$, but $\mu_{1/4}^{*n}\preceq w^{*n}$ for every $n\ge2$.

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.quarter
label: PROVED
certificate: results/check_measures.txt
-->

*Proof of Proposition \ref{prop:quarter}.* The heat statement is Lemma \ref{lem:heatriesz}(i). In part (ii) with $a=\frac14$ the right side is $\frac12(\Lambda-M)^2+\frac14M$, which is positive if $M\ge1$ and equals $\frac12\Lambda^2>0$ if $M=0$. For $n=1$ and $\Lambda=\frac34$ the count is $1>\frac34$. Let $n\ge2$ and $M=\lfloor\Lambda+n/4\rfloor$. If $M<n$ the count (10) is zero. If $M\ge n$, the inequality between arithmetic and geometric means, then $\frac{n-1}2\ge\frac n4$, and then $M-\frac n4\le\Lambda$ give
$$n!\,\mu_{1/4}^{*n}([0,\Lambda])=\prod_{i=0}^{n-1}(M-i)\le\Big(M-\frac{n-1}2\Big)^n\le\Big(M-\frac n4\Big)^n\le\Lambda^n.\qquad\square$$

The second measure is the spectral measure of the harmonic oscillator $-\frac12\frac{d^2}{dx^2}+\frac12x^2$ on the line, whose eigenvalues are $k-\frac12$ and whose Weyl term is $\Lambda$.

```{=latex}
\begin{proposition}[The measure $\mu_{1/2}$]\label{prop:half}
```

The measure $\mu_{1/2}$ satisfies the strict heat trace inequality for every $t>0$, and $R_1(\mu_{1/2};\Lambda)\le R_1(w;\Lambda)$ for every $\Lambda\ge0$, with equality exactly when $\Lambda$ is an integer. Nevertheless $\mu_{1/2}^{*n}\preceq w^{*n}$ fails for every $n\ge1$.

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.half
label: PROVED
certificate: results/check_measures.txt
-->

*Proof of Proposition \ref{prop:half}.* The first two statements are Lemma \ref{lem:heatriesz}: for $a=\frac12$ the difference in (ii) is $\frac12(\Lambda-M)^2$. For the last one fix $n$, let $M=n^2+n$ and $\Lambda=M-\frac n2=n^2+\frac n2$. By (10) we must show $P:=\prod_{i=0}^{n-1}(M-i)>\Lambda^n$. Pair the factor $i$ with the factor $n-1-i$ and put $s=\frac n2-i$. Then
$$(M-i)(M-n+1+i)=(\Lambda+s)(\Lambda+1-s)=\Lambda^2+\Lambda-s(s-1).$$
For $0\le i\le n-1$ we have $1-\frac n2\le s\le\frac n2$, so $s(s-1)\le\frac n2(\frac n2-1)<\Lambda$ if $n\ge2$, and $s(s-1)=-\frac14<\Lambda$ if $n=1$. Every paired product therefore exceeds $\Lambda^2$. Multiplying over all $i$ gives $P^2>\Lambda^{2n}$. $\square$

Figure \ref{fig:measures} displays the counts divided by the volume term for both $a=1/4$ and $a=1/2$ across one, two, and five factors.

![Counts divided by the volume term for the powers $\mu_a^{*n}$, with $n=1,2,5$. Left, $a=1/4$: one factor exceeds the level $1$, two and five factors stay below it. Right, $a=1/2$: every power exceeds it.\label{fig:measures}](figures/fig1_measures.png){width=96%}

<!-- audio-description
Figure 1 shows two side-by-side line plots of the ratio mu_a^{*n}([0, Lambda]) / (Lambda^n / n!) against energy Lambda from 0 to 14, with a horizontal dotted threshold line at height 1.0. Left panel (a = 1/4): the n = 1 curve (orange) jumps above 1.0 at Lambda = 0.75 (peak about 1.33) and repeatedly crosses above 1.0 at later integers minus 1/4; the n = 2 curve (blue) and n = 5 curve (dashed green) stay strictly below 1.0 across the entire interval, approaching 1.0 from below as Lambda grows. Right panel (a = 1/2): all three curves n = 1 (orange), n = 2 (blue), and n = 5 (dashed green) spike above the dotted line at 1.0 repeatedly, with n = 1 starting at height 2.0 at Lambda = 0.5, n = 2 starting at height 2.0 at Lambda = 1.0, and n = 5 reaching above 1.35 around Lambda = 3.5 to 4.5.
-->

Within the semiring $\mathcal M_{\rm poly}$ these examples show that strict heat trace inequalities for all $t$, even with the first Riesz mean inequality, do not imply the counting inequality for any power, and that the counting inequality for all powers $n\ge2$ does not imply it for $n=1$. Neither measure is the spectral measure of a Dirichlet Laplacian on a bounded domain, and we claim no non-implication for domains.

The examples also point to the missing ingredient. For $\mu_{1/2}$ the ratio of heat traces is $\frac{t/2}{\sinh(t/2)}=1-\frac{t^2}{24}+O(t^4)$. For a domain it is $1-c\sqrt t+o(\sqrt t)$, with $c>0$ proportional to $|\partial\Omega|/|\Omega|$. The boundary term is far larger as $t\to0$, and this is what the next section uses.

# Tensor powers of a domain {#sec.powers}

In this section $\Omega$ satisfies (H), and $n\ge2$. The proof has four steps. Step 1 finds a relative deficit in the first Riesz mean of a single factor. Step 2 lifts it to Riesz means of all orders $\gamma\ge1$. Step 3 treats energies $\Lambda\le An^3$ (Regime A), and Step 4 treats $\Lambda\ge An^3$ (Regime B). Figure \ref{fig:regimes} (left) shows the two regimes.

![Left: the two regimes of the proof, drawn schematically with $A=1$ on logarithmic axes. Right: the constant $q(D)$ of Lemma \ref{lem:half} for $D=2(n-1)$ and the bound $\sqrt{2e/\pi}$ (horizontal line).\label{fig:regimes}](figures/fig2_regimes.png){width=96%}

<!-- audio-description
Figure 2 has two panels. Left panel: a log-log plot with number of factors n from 1 to 10^3 on the horizontal axis and energy Lambda from 10^-1 to 10^11 on the vertical axis. A solid diagonal line representing Lambda = A n^3 (drawn with A = 1) divides the plane into a light-blue lower-right region labelled Regime A Riesz induction and a light-peach upper-left region labelled Regime B boundary deficits. Right panel: a semi-log plot with dimension D from 2 to about 400 on a logarithmic horizontal axis and half-order constant on the vertical axis from about 1.19 to 1.33. Blue dots show q(D) at even dimensions D = 2(n-1), rising monotonically from about 1.193 at D = 2 and approaching a horizontal orange line at sqrt(2e/pi) = 1.31549 from below.
-->

Regime A uses only the Riesz-mean deficit of the first three steps; Regime B brings in the boundary remainder of hypothesis (H).

## Step 1: the deficit of one factor {#sec.step1}

The first lemma is the only place where compactness is used.

```{=latex}
\begin{lemma}\label{lem:deficit}
```

There is a constant $c_1=c_1(\Omega)$ with $0<c_1\le1$ such that
$$R_1(\Omega;u)\le R_1^{\rm cl}(\Omega;u)\Big(1-\frac{c_1}{1+\sqrt u}\Big)\qquad\text{for all }u>0. \tag{11}$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.deficit
label: PROVED
-->

*Proof of Lemma \ref{lem:deficit}.* Melas [Mel03] proved that for all $k\ge1$
$$\sum_{j\le k}\lambda_j\ge K_\Omega\,k^{1+2/d}+M_d\frac{|\Omega|}{I(\Omega)}\,k,$$
where $K_\Omega k^{1+2/d}$ is the Li-Yau bound, $M_d>0$ depends only on $d$, and $I(\Omega)=\min_{a}\int_\Omega|x-a|^2dx$. Since $R_1(\Omega;u)=\max_{k\ge0}\big(ku-\sum_{j\le k}\lambda_j\big)$, and since $R_1^{\rm cl}(\Omega;v)=\sup_{s\ge0}(sv-K_\Omega s^{1+2/d})$ for $v\ge0$, this gives
$$R_1(\Omega;u)\le R_1^{\rm cl}\big(\Omega;(u-\eta)_+\big),\qquad\eta=M_d|\Omega|/I(\Omega)>0,$$
so $R_1(\Omega;u)<R_1^{\rm cl}(\Omega;u)$ for every $u>0$. Put
$$D(u)=(1+\sqrt u)\Big(1-\frac{R_1(\Omega;u)}{R_1^{\rm cl}(\Omega;u)}\Big),\qquad u>0.$$
The function $D$ is continuous and positive. For $u\le\lambda_1$ we have $R_1(\Omega;u)=0$ and $D(u)=1+\sqrt u\ge1$. For large $u$, Theorem 1.1 of Frank and Larson [FL20], valid for bounded open sets with Lipschitz boundary in dimension $d\ge2$, says
$$R_1(\Omega;u)=R_1^{\rm cl}(\Omega;u)-\tfrac14L_{1,d-1}|\partial\Omega|\,u^{1+(d-1)/2}+o\big(u^{1+(d-1)/2}\big),\qquad u\to\infty. \tag{12}$$
Therefore $D(u)\to\frac{L_{1,d-1}|\partial\Omega|}{4L_{1,d}|\Omega|}>0$. It follows that $\inf_{u>0}D(u)>0$, and $c_1=\min\{1,\inf D\}$ has the stated properties. $\square$

The normalisation $c_1\le1$ keeps the bracket in (11) nonnegative.

```{=latex}
\begin{remark}\label{rem:constants}
```

The remainder in (12) is qualitative, so $c_1(\Omega)$, and with it $n_0(\Omega)$, is an existence constant. We do not give a value of $n_0$ for any domain. For convex $\Omega$, Theorem 1.2 of [FL20] replaces the $o(\cdot)$ by a bound valid at all energies, with a constant depending only on $d$ and with the geometry entering through $|\partial\Omega|$ and the inradius. With that constant, the constant $M_d$ of Melas and the constant $C$ of (H) made explicit, the argument below would give a computable $n_0$.

```{=latex}
\end{remark}
```

## Step 2: lifting to higher Riesz means {#sec.step2}

For $\gamma\ge1$ and $\tau\ge0$ put
$$\theta_\gamma(\tau)=\frac1{1+\sqrt{\beta_\gamma\tau}},\qquad\beta_\gamma=\frac{2+d/2}{\gamma+1+d/2}=\frac{d+4}{2\gamma+d+2}\le1. \tag{13}$$

```{=latex}
\begin{lemma}\label{lem:lift}
```

For all $\gamma\ge1$ and $\tau\ge0$ we have $R_\gamma(\Omega;\tau)\le R_\gamma^{\rm cl}(\Omega;\tau)\big(1-c_1\theta_\gamma(\tau)\big)$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.lift
label: PROVED
-->

*Proof of Lemma \ref{lem:lift}.* For $\gamma=1$ this is (11), since $\beta_1=1$. Let $\gamma>1$ and $\tau>0$. Following Aizenman and Lieb [AL78],
$$(\tau-\lambda)_+^\gamma=\gamma(\gamma-1)\int_0^\tau(\tau-u)^{\gamma-2}(u-\lambda)_+\,du\qquad(\lambda\ge0). \tag{14}$$
Integrating against $\mu_\Omega$ and against $w_\Omega$ gives $R_\gamma(\Omega;\tau)=\gamma(\gamma-1)\int_0^\tau(\tau-u)^{\gamma-2}R_1(\Omega;u)du$ and the same identity for the classical quantities. Hence
$$\frac{\gamma(\gamma-1)(\tau-u)^{\gamma-2}R_1^{\rm cl}(\Omega;u)}{R_\gamma^{\rm cl}(\Omega;\tau)}\,du$$
is a probability measure on $(0,\tau)$. As $R_1^{\rm cl}(\Omega;u)$ is a multiple of $u^{1+d/2}$, it is the law of $\tau S$, where $S$ has the Beta distribution with parameters $2+\frac d2$ and $\gamma-1$, whose mean is $\beta_\gamma$. The function $h(u)=1/(1+\sqrt u)$ is convex on $[0,\infty)$, being a convex decreasing function of a concave function. By (11) and Jensen's inequality
$$\frac{R_\gamma(\Omega;\tau)}{R^{\rm cl}_\gamma(\Omega;\tau)}\le1-c_1\mathbb E\,h(\tau S)\le1-c_1h(\beta_\gamma\tau)=1-c_1\theta_\gamma(\tau).\qquad\square$$

The gain over (11) is that $\beta_\gamma$ is of order $1/\gamma$: at high order the Riesz mean feels lower energies, where the relative boundary effect is larger.

## Step 3: Regime A {#sec.step3}

We peel off one factor at a time.

```{=latex}
\begin{lemma}\label{lem:induction}
```

For all $T>0$
$$R_1(\Omega^n;T)\le R_1^{\rm cl}(\Omega^n;T)\prod_{k=1}^n\Big(1-c_1\theta_{\gamma_k}(T)\Big),\qquad\gamma_k=1+\frac{(k-1)d}2,\qquad\beta_{\gamma_k}=\frac{d+4}{kd+4}.$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.induction
label: PROVED
-->

*Proof of Lemma \ref{lem:induction}.* Let $1\le k\le n$. The function $\theta_\gamma$ is decreasing, so for $0\le\nu\le T$ Lemma \ref{lem:lift} gives $R_{\gamma_k}(\Omega;T-\nu)\le L_{\gamma_k,d}|\Omega|(T-\nu)^{\gamma_k+d/2}(1-c_1\theta_{\gamma_k}(T))$. Sum over $\nu\in\mathrm{spec}\,\Omega^{n-k}$ and use (6), with $\gamma_k+\frac d2=\gamma_{k+1}$:
$$R_{\gamma_k}(\Omega^{n-k+1};T)\le\big(1-c_1\theta_{\gamma_k}(T)\big)\,L_{\gamma_k,d}|\Omega|\,R_{\gamma_{k+1}}(\Omega^{n-k};T).$$
All factors are nonnegative because $c_1\theta\le1$. Chain these inequalities for $k=1,\dots,n$; the last one ends with $R_{\gamma_{n+1}}(\Omega^0;T)=T^{\gamma_{n+1}}$. By (5), $\prod_{k=1}^nL_{\gamma_k,d}=L_{1,nd}$. $\square$

To return to the counting function we use Markov's inequality in the form $N(U;\Lambda)\le R_1(U;T)/(T-\Lambda)$ for $T>\Lambda$, with $T=(1+\frac2D)\Lambda$ and $D=nd$. Since $L_{1,D}=L_{0,D}/(1+\frac D2)$, the classical part is exactly
$$\frac{R_1^{\rm cl}(\Omega^n;T)}{T-\Lambda}=\frac{D}{2}\cdot\frac{(1+\frac2D)^{1+D/2}}{1+\frac D2}\,W(\Omega^n;\Lambda)=\Big(1+\frac2D\Big)^{D/2}W(\Omega^n;\Lambda)<e\,W(\Omega^n;\Lambda). \tag{15}$$
With Lemma \ref{lem:induction} and $1-x\le e^{-x}$ we obtain, for $\Lambda>0$,
$$N(\Omega^n;\Lambda)\le W(\Omega^n;\Lambda)\,\exp\big(1-c_1S_n\big),\qquad S_n=\sum_{k=1}^n\theta_{\gamma_k}(T). \tag{16}$$

```{=latex}
\begin{lemma}\label{lem:sum}
```

With the numerical constant $c_d=\frac1{4\sqrt{12}}$ (the same for all $d\ge2$),
$$S_n\ge c_d\,\min\Big\{n,\frac{n^{3/2}}{\sqrt\Lambda}\Big\}.$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.sum
label: PROVED
certificate: results/check_constants.txt
-->

*Proof of Lemma \ref{lem:sum}.* As $D\ge2$ we have $T\le2\Lambda$. For $k\ge n/2$ and $d\ge2$,
$$\beta_{\gamma_k}=\frac{d+4}{kd+4}\le\frac{d+4}{kd}\le\frac3k\le\frac6n,\qquad\text{so}\qquad\theta_{\gamma_k}(T)\ge\frac1{1+\sqrt{12\Lambda/n}}\ge\frac1{2\max\{1,\sqrt{12\Lambda/n}\}}.$$
At least $n/2$ integers $k\le n$ satisfy $k\ge n/2$. Hence $S_n\ge\frac14\min\{n,\,n^{3/2}/\sqrt{12\Lambda}\}$, which is at least the stated bound. In `lean/TensorPolya/Lifting.lean`, `deficit_sum_lower` proves the direct lower bound $\frac{n}{2}(1+\sqrt{12\Lambda/n})^{-1}\le S_n$ used in `regime_A`, with `theta` standing for $\beta_\gamma$. $\square$

We now fix
$$A=\frac{c_1^2c_d^2}2. \tag{17}$$
Let $0<\Lambda\le An^3$ and $n\ge\frac1{c_1c_d}$. Then $c_1c_dn\ge1$ and $c_1c_dn^{3/2}\Lambda^{-1/2}\ge c_1c_dA^{-1/2}=\sqrt2$. So $c_1S_n\ge1$, and (16) gives $N(\Omega^n;\Lambda)\le W(\Omega^n;\Lambda)$. This settles Regime A.

## Step 4: Regime B {#sec.step4}

Let now $\Lambda\ge An^3$. By (6) with $\gamma=0$ and (H),
$$N(\Omega^n;\Lambda)=\sum_{\nu\in\mathrm{spec}\,\Omega^{n-1},\,\nu\le\Lambda}N(\Omega;\Lambda-\nu)\le L_{0,d}|\Omega|\,R_{d/2}(\Omega^{n-1};\Lambda)+C\,R_{(d-1)/2}(\Omega^{n-1};\Lambda). \tag{18}$$
We compare both terms with
$$B_n(\Lambda)=L_{0,nd-1}\,|\Omega|^{n-1}\,\Lambda^{(nd-1)/2}. \tag{19}$$
The remainder term is at most a fixed multiple of $B_n$. The main term falls short of $W(\Omega^n;\Lambda)$ by a multiple of $B_n$ that grows linearly in $n$.

### The remainder term {#sec.remainder}

For $d\ge3$ the order $\frac{d-1}2$ is at least one and (7) applies. For $d=2$ the order is $\frac12$, below the range of (7), and we need a substitute.

```{=latex}
\begin{lemma}\label{lem:half}
```

Let $U\subset\mathbb R^D$ be a bounded open set, $D\ge2$. Then for all $\Lambda\ge0$
$$R_{1/2}(U;\Lambda)\le\sqrt{\frac{2e}\pi}\;R_{1/2}^{\rm cl}(U;\Lambda),\qquad\sqrt{\frac{2e}\pi}=1.31548\ldots<1.316 .$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.half
label: PROVED
certificate: results/check_constants.txt
-->

*Proof of Lemma \ref{lem:half}.* Let $\Lambda>0$ and $s=\frac1D$. For $x\ge0$ we have $(1-x)_+^{1/2}\le\frac{(1+s-x)_+}{2\sqrt s}$: for $x\le1$ this is $2\sqrt{s(1-x)}\le s+(1-x)$, and for $x>1$ the left side is zero. Put $x=\lambda_j/\Lambda$, sum over the eigenvalues of $U$, and use (7) with $\gamma=1$ at energy $(1+s)\Lambda$:
$$R_{1/2}(U;\Lambda)\le\frac{\sqrt D}{2\sqrt\Lambda}\,R_1\big(U;(1+\tfrac1D)\Lambda\big)\le\frac{\sqrt D}2\,L_{1,D}\Big(1+\frac1D\Big)^{1+D/2}|U|\Lambda^{(D+1)/2}=q(D)\,R_{1/2}^{\rm cl}(U;\Lambda),$$
$$q(D)=\frac{\sqrt D}2\,\frac{L_{1,D}}{L_{1/2,D}}\Big(1+\frac1D\Big)^{1+D/2}=\sqrt{\frac D\pi}\;\frac{\Gamma(\frac D2+\frac32)}{\Gamma(\frac D2+2)}\Big(1+\frac1D\Big)^{1+D/2}.$$
Logarithmic convexity of $\Gamma$ gives $\Gamma(x+\frac12)^2\le\Gamma(x)\Gamma(x+1)=\Gamma(x+1)^2/x$; with $x=\frac D2+1$ the ratio of Gamma functions is at most $\sqrt{2/(D+2)}$. Hence
$$q(D)^2\le\frac2\pi\Big(1+\frac1D\Big)^D\,\frac{(D+1)^2}{D(D+2)}.$$
Now $D\ln(1+\frac1D)<1-\frac1{2D}+\frac1{3D^2}$ and $\ln\frac{(D+1)^2}{D(D+2)}=\ln\big(1+\frac1{D(D+2)}\big)<\frac1{D(D+2)}$. The sum of the two bounds is at most $1$ exactly when $\frac1{D+2}+\frac1{3D}\le\frac12$, which holds at $D=2$, where the left side is $\frac5{12}$, and hence for all $D\ge2$. So $q(D)^2<\frac{2e}\pi$. $\square$

The constant is the limit of $q(D)$ as $D\to\infty$, so the method gives nothing smaller for all $D$ (Figure \ref{fig:regimes}, right).

Apply (7) if $d\ge3$ and Lemma \ref{lem:half} if $d=2$, with $U=\Omega^{n-1}$ and $D=(n-1)d\ge2$. By (5), $L_{0,d-1}L_{(d-1)/2,(n-1)d}=L_{0,nd-1}$, so in all cases
$$C\,R_{(d-1)/2}(\Omega^{n-1};\Lambda)\le C'B_n(\Lambda),\qquad C'=\sqrt{\frac{2e}\pi}\,\frac C{L_{0,d-1}}=\sqrt{\frac{2e}\pi}\,(4\pi)^{(d-1)/2}\,\Gamma\Big(\frac{d+1}2\Big)\,C, \tag{20}$$
and $C'$ does not depend on $n$ or $\Lambda$.

### The deficit of one replacement {#sec.replacement}

For the main term we replace the factors $\Omega$ by their Weyl terms one after the other. The next lemma bounds the loss in one replacement from below.

```{=latex}
\begin{lemma}\label{lem:step}
```

Let $c_2=\dfrac{c_1|\Omega|}{4\sqrt{\pi(2+d/2)}}$. For every integer $k\ge1$ and every $\tau\ge0$
$$R^{\rm cl}_{kd/2}(\Omega;\tau)-R_{kd/2}(\Omega;\tau)\ge c_2\,L_{kd/2,\,d-1}\,(\tau-kd)_+^{kd/2+(d-1)/2}.$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.step
label: PROVED
-->

*Proof of Lemma \ref{lem:step}.* Put $\gamma=\frac{kd}2\ge1$. The left side is nonnegative by (7), which settles $\tau\le kd$. Let $\tau>kd$. By (13), $\beta_\gamma=\frac{d+4}{(k+1)d+2}$, and $(k+1)d+2\le3kd\le(d+4)kd$, so $\beta_\gamma\tau\ge1$ and $1+\sqrt{\beta_\gamma\tau}\le2\sqrt{\beta_\gamma\tau}$. Lemma \ref{lem:lift} gives
$$R_\gamma^{\rm cl}(\Omega;\tau)-R_\gamma(\Omega;\tau)\ge\frac{c_1|\Omega|}2\,\frac{L_{\gamma,d}}{\sqrt{\beta_\gamma}}\,\tau^{\gamma+(d-1)/2}=\frac{c_1|\Omega|}{2\sqrt{2+d/2}}\;L_{\gamma,d}\sqrt{\gamma+1+\tfrac d2}\;\tau^{\gamma+(d-1)/2}.$$
With $x=\gamma+\frac{d+1}2$,
$$\frac{L_{\gamma,d}}{L_{\gamma,d-1}}\sqrt{\gamma+1+\tfrac d2}=\frac1{\sqrt{4\pi}}\,\frac{\Gamma(x)}{\Gamma(x+\frac12)}\sqrt{x+\tfrac12}\ge\frac1{\sqrt{4\pi}}, \tag{21}$$
because $\Gamma(x+\frac12)^2\le\Gamma(x)\Gamma(x+1)=x\,\Gamma(x)^2$, a case of Gautschi's inequality [Gau59]. Finally $\tau\ge\tau-kd$. $\square$

### Telescoping {#sec.telescoping}

For $1\le k\le n$ let
$$T_k=\Big(\prod_{j=0}^{k-1}L_{jd/2,d}\Big)|\Omega|^k\,R_{kd/2}(\Omega^{n-k};\Lambda).$$
Then $T_1$ is the main term in (18), and $T_n=L_{0,nd}|\Omega|^n\Lambda^{nd/2}=W(\Omega^n;\Lambda)$ by (5). For $1\le k\le n-1$, identity (6) applied to $\Omega^{n-k}=\Omega\times\Omega^{n-1-k}$ gives
$$T_{k+1}-T_k=\Big(\prod_{j<k}L_{jd/2,d}\Big)|\Omega|^k\sum_{\nu\in\mathrm{spec}\,\Omega^{n-1-k},\,\nu\le\Lambda}\Big(R_{kd/2}^{\rm cl}(\Omega;\Lambda-\nu)-R_{kd/2}(\Omega;\Lambda-\nu)\Big).$$
By Lemma \ref{lem:step}, with $m=n-1-k$ and $p_k=\frac{(k+1)d-1}2$,
$$T_{k+1}-T_k\ge c_2\Big(\prod_{j<k}L_{jd/2,d}\Big)L_{kd/2,d-1}\,|\Omega|^k\,R_{p_k}(\Omega^m;\Lambda-kd), \tag{22}$$
where the last factor is zero if $\Lambda<kd$. We need a lower bound for this Riesz mean that loses only a constant factor, uniformly in $m<n$.

### A coherent-state lower bound {#sec.coherent}

The bound below is of the type introduced by Berezin [Ber72]. We include the proof, since uniformity in the dimension is essential here.

```{=latex}
\begin{lemma}\label{lem:coherent}
```

Let $U\subset\mathbb R^D$ be a bounded nonempty open set, let $\Phi\in H^1_0(U)$ be real with $0\le\Phi\le1$ and $\Phi\ne0$, and let $p\ge1$. Then for all $\tau\ge0$
$$R_p(U;\tau)\ge\|\Phi\|^2\,L_{p,D}\Big(\tau-\frac{\|\nabla\Phi\|^2}{\|\Phi\|^2}\Big)_+^{p+D/2}.$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.coherent
label: PROVED
-->

*Proof of Lemma \ref{lem:coherent}.* Let $H$ be the Dirichlet Laplacian on $U$, with orthonormal eigenfunctions $u_j$ and eigenvalues $\lambda_j$, and let $g(\lambda)=(\tau-\lambda)_+^p$, which is convex because $p\ge1$. For $\xi\in\mathbb R^D$ put $\psi_\xi(x)=e^{ix\cdot\xi}\Phi(x)$. Then $\psi_\xi\in H_0^1(U)$ and $\|\psi_\xi\|=\|\Phi\|$. Since $0\le\Phi\le1$ we have $\|\Phi u_j\|\le1$, and by Plancherel's theorem $(2\pi)^{-D}\int|\langle\psi_\xi,u_j\rangle|^2d\xi=\|\Phi u_j\|^2$. Therefore
$$\sum_jg(\lambda_j)\ge\sum_jg(\lambda_j)\|\Phi u_j\|^2=(2\pi)^{-D}\int_{\mathbb R^D}\sum_jg(\lambda_j)|\langle\psi_\xi,u_j\rangle|^2\,d\xi.$$
For fixed $\xi$ the numbers $|\langle\psi_\xi,u_j\rangle|^2/\|\Phi\|^2$ are nonnegative and sum to one. Jensen's inequality bounds the inner sum below by $\|\Phi\|^2g(E_\xi)$, where
$$E_\xi=\frac{1}{\|\Phi\|^2}\sum_j\lambda_j|\langle\psi_\xi,u_j\rangle|^2=\frac{\|\nabla\psi_\xi\|^2}{\|\Phi\|^2}=|\xi|^2+\frac{\|\nabla\Phi\|^2}{\|\Phi\|^2}.$$
The middle equality holds because $\psi_\xi$ is in the form domain $H^1_0(U)$. The last one holds because $|\nabla\psi_\xi|^2=|i\xi\Phi+\nabla\Phi|^2=|\xi|^2\Phi^2+|\nabla\Phi|^2$ for real $\Phi$. Integrate over $\xi$ and use (4). $\square$

We apply this to $U=\Omega^m$, $1\le m\le n-2$, with a product of cutoffs. For $\delta>0$ let $\chi_\delta(x)=\min\{1,\mathrm{dist}(x,\partial\Omega)/\delta\}$ on $\Omega$. This function is Lipschitz and vanishes on $\partial\Omega$, so $\chi_\delta\in H_0^1(\Omega)$. Because $\partial\Omega$ is Lipschitz and $|\Omega|<\infty$, there is a constant $C_\partial>0$ with $|\{x\in\Omega:\mathrm{dist}(x,\partial\Omega)<\delta\}|\le C_\partial\delta$ for all $\delta>0$. Hence
$$\|\chi_\delta\|^2\ge|\Omega|-C_\partial\delta,\qquad\|\nabla\chi_\delta\|^2\le\delta^{-2}\cdot C_\partial\delta=C_\partial/\delta.$$
Choose $\delta=\delta_1/n$ with $\delta_1=|\Omega|/(2C_\partial)$, and $\Phi(x_1,\dots,x_m)=\prod_{i=1}^m\chi_\delta(x_i)$. Then $\Phi\in H^1_0(\Omega^m)$ and $0\le\Phi\le1$. By Bernoulli's inequality and $m\le n$,
$$\|\Phi\|^2=\|\chi_\delta\|^{2m}\ge|\Omega|^m\Big(1-\frac1{2n}\Big)^m\ge\kappa_a|\Omega|^m,\qquad\kappa_a=\tfrac12, \tag{23}$$
and since $\|\chi_\delta\|^2\ge|\Omega|/2$,
$$\frac{\|\nabla\Phi\|^2}{\|\Phi\|^2}=m\,\frac{\|\nabla\chi_\delta\|^2}{\|\chi_\delta\|^2}\le n\cdot\frac{C_\partial n}{\delta_1}\cdot\frac2{|\Omega|}=C''n^2,\qquad C''=\frac{4C_\partial^2}{|\Omega|^2}. \tag{24}$$

Here $p_k=\frac{(k+1)d-1}2\ge\frac32$, and $p_k+\frac{md}2=\frac{nd-1}2$. Lemma \ref{lem:coherent} at energy $\Lambda-kd$ gives
$$R_{p_k}(\Omega^m;\Lambda-kd)\ge\kappa_a|\Omega|^mL_{p_k,md}\big(\Lambda-kd-C''n^2\big)_+^{(nd-1)/2}. \tag{25}$$
For $m=0$ this is trivially true, since the left side is $(\Lambda-kd)_+^{p_k}$. For $\Lambda\ge An^3$ and $k<n$,
$$\frac{kd+C''n^2}\Lambda\le\frac{d+C''}{An}\le\frac12\qquad\text{as soon as }n\ge\frac{2(d+C'')}A.$$
Since $1-x\ge e^{-2x}$ for $0\le x\le\frac12$,
$$\Big(1-\frac{kd+C''n^2}\Lambda\Big)^{(nd-1)/2}\ge\exp\Big(-\frac{2(d+C'')}{An}\cdot\frac{nd}2\Big)=\kappa_b,\qquad\kappa_b=\exp\Big(-\frac{d(d+C'')}A\Big). \tag{26}$$
The constants $\kappa_a$ and $\kappa_b$ do not depend on $n$, $k$ or $\Lambda$.

### Conclusion of the proof {#sec.end}

Insert (25) and (26) in (22). By (5), used three times,
$$\Big(\prod_{j<k}L_{jd/2,d}\Big)\,L_{kd/2,\,d-1}\,L_{((k+1)d-1)/2,\,(n-1-k)d}=L_{0,kd}\,L_{kd/2,\,(n-k)d-1}=L_{0,nd-1}, \tag{27}$$
and the volumes combine to $|\Omega|^k|\Omega|^{n-1-k}=|\Omega|^{n-1}$. Thus $T_{k+1}-T_k\ge c_2\kappa_a\kappa_b\,B_n(\Lambda)$ for each $k=1,\dots,n-1$. Summing over $k$,
$$L_{0,d}|\Omega|R_{d/2}(\Omega^{n-1};\Lambda)=T_1\le W(\Omega^n;\Lambda)-c_2\kappa_a\kappa_b\,(n-1)\,B_n(\Lambda). \tag{28}$$
With (18) and (20) this yields
$$N(\Omega^n;\Lambda)\le W(\Omega^n;\Lambda)-\big(c_2\kappa_a\kappa_b(n-1)-C'\big)B_n(\Lambda)\le W(\Omega^n;\Lambda)$$
as soon as $n-1\ge C'/(c_2\kappa_a\kappa_b)$. Regimes A and B meet at $\Lambda=An^3$, and at $\Lambda=0$ both sides of (1) vanish. Theorem \ref{thm:main} holds with any integer
$$n_0\ge\max\Big\{2,\ \frac1{c_1c_d},\ \frac{2(d+C'')}A,\ 1+\frac{C'}{c_2\kappa_a\kappa_b}\Big\}.\qquad\square \tag{29}$$

The scale $n^3$ is where the two arguments meet: at $\Lambda$ of order $n^3$ the $n$ relative deficits of Step 3 add up to a constant, which is what is needed to absorb the factor $e$ in (15), and the kinetic cost $n^2$ of the cutoffs is just small enough for (26).

# Scope and consequences {#sec.conclusion}

## An arbitrary extra factor {#sec.extra}

*Proof of Corollary \ref{cor:factor}.* This is the argument of Laptev [Lap97]. By (6) with $\gamma=0$, Theorem \ref{thm:main}, and (7) for $U$ at the order $\frac{nd}2\ge1$,
$$N(\Omega^n\times U;\Lambda)=\sum_{\nu\in\mathrm{spec}\,U,\,\nu\le\Lambda}N(\Omega^n;\Lambda-\nu)\le L_{0,nd}|\Omega|^nR_{nd/2}(U;\Lambda)\le L_{0,nd}L_{nd/2,m}|\Omega|^n|U|\Lambda^{(nd+m)/2},$$
and the right side is $W(\Omega^n\times U;\Lambda)$ by (5). $\square$

No regularity of $U$ is needed, and $n_0$ does not depend on $U$.

## A synthetic illustration {#sec.synthetic}

Figure \ref{fig:healing} illustrates how a violation for one factor can disappear for powers when a boundary deficit is present. The "spectrum" is not that of a domain. It is the list $s_k=k+0.6\sqrt k$ with the first three values replaced by $2.4$, normalised as a planar spectrum with Weyl term $\Lambda$. One factor exceeds the Weyl term by the ratio $1.25$ at $\Lambda=2.4$. In our computation the ratio stays below $0.943$ for two factors up to $\Lambda=800$, and below $0.740$ for three factors up to $\Lambda=120$.

![Count divided by the Weyl term $\Lambda^n/n!$ for the synthetic planar spectrum of Section \ref{sec.synthetic} and its powers $n=1,2,3$. One factor violates the inequality near $\Lambda=2.4$; the powers do not.\label{fig:healing}](figures/fig3_healing.png){width=78%}

<!-- audio-description
Figure 3 plots count divided by Lambda^n / n! against energy Lambda from 0 to 40, with a horizontal dotted threshold line at height 1.0. For n = 1 (orange solid curve), the curve jumps at Lambda = 2.4 to a peak labelled with a leader line: ratio 1.25 at Lambda = 2.4, exceeding the dotted line at 1.0, and then oscillates below 1.0 between 0.58 and 0.92. For n = 2 (blue solid curve) and n = 3 (dashed green curve), the curves start near Lambda = 4.8 and 7.2 respectively and remain strictly below 1.0 everywhere, peaking around 0.78 for n = 2 and 0.44 for n = 3.
-->

This is an illustration on a finite range, and nothing in the proof depends on it.

## Scope {#sec.scope}

Theorem \ref{thm:main} addresses Dirichlet eigenvalues under hypothesis (H) and establishes existence of $n_0(\Omega)$ without computing a numerical threshold for any specific domain. Neumann boundary conditions, domains whose Weyl remainder exceeds $O(\tau^{(d-1)/2})$, and quantitative values of $n_0(\Omega)$ lie outside the scope of this work. Theorem \ref{thm:spectrum} and Section \ref{sec.examples} describe the asymptotic spectrum of the abstract measure semiring $\mathcal M_{\rm poly}$ rather than the subclass of Euclidean Dirichlet spectra.

# Formal verification and numerical checks {#sec.checks}

## What the Lean project contains {#sec.lean}

The directory `lean/` is a Lean 4 project on Mathlib v4.36.0. It builds without `sorry` and without custom axioms: the printed axioms of all 17 listed theorems are `propext`, `Classical.choice` and `Quot.sound`. It covers the following.

- The functional equations behind Theorem \ref{thm:spectrum}: additive monotone maps are linear, and a multiplicative nonincreasing $f$ is $0$ on $(0,\infty)$ or $e^{-ta}$ with $t\ge0$. The measure-theoretic part of the proof is not formalised.
- The combinatorial core of Propositions \ref{prop:quarter} and \ref{prop:half}: the inequalities for falling factorials and binomial coefficients, the strict heat inequality and the Riesz mean identity.
- The telescoping identities (5) and (27), and the constant in (15).
- The assembly of Theorem \ref{thm:main} (`tensor_power_polya`), for abstract functions in place of the Riesz means and counting functions.

In that last theorem the slicing identity in the form needed, Markov's inequality, the single-factor deficit (Lemma \ref{lem:deficit}), its lifting (Lemma \ref{lem:lift}) and the conclusion of Regime B are hypotheses, collected in the structure `TensorData`. Lean checks that they imply the result, including the induction of Lemma \ref{lem:induction} (writing `theta` in `Lifting.lean` for $\beta_\gamma$), the direct lower bound `deficit_sum_lower` behind Lemma \ref{lem:sum} and `regime_A`, Regime A, and the choice of $n_0$. Lean does not check the spectral theory. The proofs of the hypotheses are those in Section \ref{sec.powers}.

## Numerical checks {#sec.numerics}

The scripts in `code/` test the inequalities of the paper on finite ranges. They found no discrepancy. They are checks, not proofs, and no proof in this paper relies on them. Table \ref{tab:checks} lists the main ones.

| Statement | Range tested | Result |
|:---------------------------|:----------------------------------|:-------------------------------|
| Prop. \ref{prop:quarter}, powers | $2\le n\le60$, $M<n+400$ | largest ratio $0.999998$ |
| Prop. \ref{prop:half}, powers | $1\le n\le120$, $M=n^2+n$ | fails for every $n$, as stated |
| Identity (27) | $2\le d\le8$, $n\le25$, 2100 cases | exact in rational arithmetic |
| Constant in (15) | $D$ up to $10^7$ | increasing, below $e$ |
| Lemma \ref{lem:half} | $D$ up to $10^7$ | $q$ rises from $1.1932$ to $1.3155$ |
| Lemma \ref{lem:sum} | grid in $n$, $d$, $\Lambda$ | smallest quotient $0.2109$, bound $0.0722$ |
| Lemma \ref{lem:lift} | unit square, 8 orders, 500 energies | largest quotient $0.9887$ |
| Lemma \ref{lem:coherent} | square and its product, 4720 cases | largest quotient $0.9715$ |

: Numerical checks. A quotient below $1$ means that the inequality holds with room at every tested point; for Lemma \ref{lem:sum} the quotient has to stay above the bound.\label{tab:checks}

For the square the constant $c_1$ was fitted on a grid of energies up to $4000$, so that row tests the lifting argument and does not certify $c_1$.

# Code and data {#sec.code}

This archive contains the Lean project in `lean/`, the scripts in `code/`, their outputs in `results/`, the figures in `figures/`, and an introduction for non-specialists in `intro/`. The scripts need Python 3 with NumPy, SciPy, mpmath and Matplotlib. `make check` runs all checks, `make figures` redraws the figures, and `make lean` builds the Lean project. The code and data are archived at https://github.com/mik-tf/dirichlet-tensor-power-polya (DOI: 10.5281/zenodo.25662464).

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.refs .unnumbered}

- **[AL78]** M. Aizenman, E. H. Lieb, *On semi-classical bounds for eigenvalues of Schrödinger operators*, Phys. Lett. A **66** (1978), no. 6, 427-429, doi:10.1016/0375-9601(78)90385-7.
- **[Ber72]** F. A. Berezin, *Covariant and contravariant symbols of operators*, Math. USSR Izv. **6** (1972), no. 5, 1117-1151, doi:10.1070/IM1972v006n05ABEH001913.
- **[FL20]** R. L. Frank, S. Larson, *Two-term spectral asymptotics for the Dirichlet Laplacian in a Lipschitz domain*, J. Reine Angew. Math. **766** (2020), 195-228, doi:10.1515/crelle-2019-0019, arXiv:1901.09771.
- **[FLPS23]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for Euclidean balls*, Invent. Math. **234** (2023), no. 1, 129-169, doi:10.1007/s00222-023-01198-1, arXiv:2203.07696.
- **[FLPS26]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for Dirichlet eigenvalues of annuli*, J. London Math. Soc. **113** (2026), no. 2, e70425, doi:10.1112/jlms.70425.
- **[Fri23]** T. Fritz, *Abstract Vergleichsstellensätze for preordered semifields and semirings I*, SIAM J. Appl. Algebra Geom. **7** (2023), no. 2, 505-547, doi:10.1137/22M1498413, arXiv:2003.13835.
- **[Gau59]** W. Gautschi, *Some elementary inequalities relating to the gamma and incomplete gamma function*, J. Math. and Phys. **38** (1959), 77-81, doi:10.1002/sapm195938177.
- **[GJL25]** Z. Gan, R. Jiang, F. Lin, *Improved Berezin-Li-Yau inequality and Kröger inequality and consequences*, arXiv:2507.20330 (2025).
- **[GLW11]** L. Geisinger, A. Laptev, T. Weidl, *Geometrical versions of improved Berezin-Li-Yau inequalities*, J. Spectr. Theory **1** (2011), no. 1, 87-109, doi:10.4171/JST/4.
- **[HW26]** X. He, Z. Wang, *Pólya's conjecture for thin products*, Int. Math. Res. Not. IMRN **2026**, no. 16, rnag182, doi:10.1093/imrn/rnag182, arXiv:2402.12093.
- **[Ivr80]** V. Ya. Ivrii, *Second term of the spectral asymptotic expansion of the Laplace-Beltrami operator on manifolds with boundary*, Funct. Anal. Appl. **14** (1980), no. 2, 98-106, doi:10.1007/BF01086550.
- **[JL25]** R. Jiang, F. Lin, *Pólya's conjecture up to $\varepsilon$-loss and quantitative estimates for the remainder of Weyl's law*, arXiv:2507.04307 (2025).
- **[Lap97]** A. Laptev, *Dirichlet and Neumann eigenvalue problems on domains in Euclidean spaces*, J. Funct. Anal. **151** (1997), no. 2, 531-545, doi:10.1006/jfan.1997.3155.
- **[LY83]** P. Li, S.-T. Yau, *On the Schrödinger equation and the eigenvalue problem*, Comm. Math. Phys. **88** (1983), no. 3, 309-318, doi:10.1007/BF01213210.
- **[Mel03]** A. D. Melas, *A lower bound for sums of eigenvalues of the Laplacian*, Proc. Amer. Math. Soc. **131** (2003), no. 2, 631-636, doi:10.1090/S0002-9939-02-06834-X.
- **[Pha81]** Pham The Lai, *Meilleures estimations asymptotiques des restes de la fonction spectrale et des valeurs propres relatifs au laplacien*, Math. Scand. **48** (1981), 5-38, doi:10.7146/math.scand.a-11895.
- **[Pol61]** G. Pólya, *On the eigenvalues of vibrating membranes*, Proc. London Math. Soc. (3) **11** (1961), 419-433, doi:10.1112/plms/s3-11.1.419.
- **[See78]** R. Seeley, *A sharp asymptotic remainder estimate for the eigenvalues of the Laplacian in a domain of $\mathbb R^3$*, Adv. Math. **29** (1978), no. 2, 244-269, doi:10.1016/0001-8708(78)90013-0.
- **[See80]** R. Seeley, *An estimate near the boundary for the spectral function of the Laplace operator*, Amer. J. Math. **102** (1980), no. 5, 869-902, doi:10.2307/2374196.
- **[Str88]** V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. **384** (1988), 102-152.
- **[WZ26]** A. Wigderson, J. Zuiddam, *Asymptotic spectra: theory, applications, and extensions*, Bull. Amer. Math. Soc. **63** (2026), no. 2, 199-331, doi:10.1090/bull/1880.
