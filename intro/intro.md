---
title: "Can many copies repair a shape? An introduction to Pólya's inequality for powers of a domain"
description: "A plain-language introduction to the paper: a drum of any smooth shape may or may not obey Pólya's counting rule, but the product of enough copies of it always does."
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
header_title: "Can many copies repair a shape?"
---

**Abstract.** A drum has a list of pure tones. In 1954 George Pólya guessed a simple rule: the number of tones up to a given pitch is never more than a number read off from the area of the drum. The rule is known for some shapes and open for most. This text explains a result about products. Multiply a smooth shape by itself often enough, and the rule holds for the product at every pitch, even if nobody knows whether it holds for the shape. The explanation uses simple arithmetic and pictures only. It accompanies a research paper that contains the proofs.

**Keywords.** Pólya's conjecture; vibrating drums; counting eigenvalues; Weyl's law; product shapes.

*Version 1.0.1, 2026-12-26. DOI: [10.5281/zenodo.25662464](https://doi.org/10.5281/zenodo.25662464). This text is licensed under CC BY 4.0.*

# Counting the tones of a drum {#sec.drum}

Strike a drum and you hear a mixture of pure tones. The shape of the drum decides which ones. Mathematicians attach to every pure tone a number, its *energy*, which is the square of its frequency in suitable units. The energies form a list that goes up without end.

For a square drum the list can be written down. If the side has length $\pi$, the energies are the numbers $j^2+k^2$, where $j$ and $k$ run through $1,2,3,\dots$. The smallest is $1+1=2$, then $1+4=5$ occurs twice, then $4+4=8$, then $1+9=10$ twice. So up to energy $10$ there are six tones.

Is there a way to guess the number six without making the list? In 1911 Hermann Weyl found one. For a flat drum the number of tones up to energy $\Lambda$ is roughly
$$\frac{\text{area}}{4\pi}\times\Lambda.$$
For our square the area is $\pi^2$, so the guess is about $0.785\,\Lambda$. At $\Lambda=10$ this gives $7.85$. The true number, six, is a little smaller. Weyl proved that in the long run the guess is right in proportion: the ratio of the two numbers comes as close to one as you like when $\Lambda$ grows.

# Pólya's guess {#sec.guess}

For the square the true number is not only close to Weyl's number, it is never larger. This has a short proof by picture. Draw each pair $(j,k)$ as the unit tile whose upper right corner is the point $(j,k)$. The pairs with $j^2+k^2\le\Lambda$ give tiles that lie inside a quarter disc of radius $\sqrt\Lambda$, without overlapping. So their number is at most the area of the quarter disc, which is $\frac{\pi}{4}\Lambda$. That is exactly Weyl's number.

Pólya conjectured that the same is true for every shape: *the number of tones never exceeds Weyl's number, at any energy*. He proved it for shapes that tile the plane, like the square [Pol61]. For the round disc it was proved only in 2023 [FLPS23]. For most shapes, an ellipse that is not a circle among them, we know of no proof.

What makes the question hard is the phrase "at any energy". Weyl's law describes very high energies. At low and middle energies the list of tones goes up in jumps, and a jump could carry it over the line for a moment. To exclude this one has to control every single jump.

# Multiplying shapes {#sec.multiply}

Shapes can be multiplied. A square is a segment times a segment, and a cylinder is a disc times a segment. If we multiply a flat shape by itself we get a shape in four dimensions. It is hard to picture, but its tones are easy to describe. Each energy of the product is the sum of an energy of the first factor and an energy of the second. With three factors one adds three energies, and so on. Weyl's law and Pólya's guess also make sense in higher dimensions, with volume in place of area.

If a shape obeys Pólya's rule, all its products with itself obey it too. This follows from an argument of Laptev from 1997 [Lap97]. The new question is what happens when we do *not* know the rule for the shape we start from. Suppose it even failed there. Could the products still obey it?

# Two lists of numbers {#sec.lists}

Let us forget drums for a moment and play with two simple lists. Each has one number per unit of length, so the line to compare with is "count at most $\Lambda$".

The first list is $\frac34,\ 1\frac34,\ 2\frac34,\dots$. It breaks the rule at once. Up to $\Lambda=\frac34$ the count is one, but only three quarters are allowed.

Now take two copies and add in all possible ways. The sums are $1\frac12$ (once), $2\frac12$ (twice), $3\frac12$ (three times) and so on. The allowed number is now the area of a triangle, $\frac12\Lambda^2$. The table compares the two at the first jumps.

| $\Lambda$ | Count for two copies | Allowed, $\frac12\Lambda^2$ |
|:--------------|:---------------------|:------------------------|
| $1.5$ | $1$ | $1.125$ |
| $2.5$ | $3$ | $3.125$ |
| $3.5$ | $6$ | $6.125$ |

: Two copies of the list $\frac34,1\frac34,\dots$. The count stays just below the allowed number.

The violation has gone, and the paper shows that it never returns, for two copies or for more.

The second list is $\frac12,\ 1\frac12,\ 2\frac12,\dots$. It looks almost the same, but it cannot be repaired. Two copies have the sums $1$ (once), $2$ (twice), $3$ (three times). Up to $\Lambda=1$ we count one where $\frac12$ is allowed, and up to $\Lambda=2$ we count three where $2$ is allowed. However many copies we take, there is always some $\Lambda$ at which the count is too large.

![Count divided by the allowed number for one, two and five copies. The dotted line at height one is the limit. Left: the list that starts at $3/4$. One copy crosses the line, two and five copies stay below it. Right: the list that starts at $1/2$. All of them cross it.](../figures/fig1_measures.png){width=96%}

<!-- audio-description
Figure 1 shows two side-by-side line plots of count divided by the allowed number against energy Lambda from 0 to 14, with a dotted line at height 1.0. Left panel (a = 1/4): one copy (orange) spikes above 1.0 at Lambda = 0.75 and at later steps, while two copies (blue) and five copies (dashed green) remain strictly below 1.0. Right panel (a = 1/2): one, two, and five copies all cross above 1.0 repeatedly.
-->

What is the difference? Look at averages in place of single jumps. For the first list the count is too low on average, by a fixed amount of $\frac14$. For the second list the excesses and the shortfalls cancel exactly. With each new copy the first list gains a bit more room, and the second list gains nothing.

# The edge of the drum makes room {#sec.edge}

For a real drum the average shortfall is always there, and it has a cause that one can point to. The skin is held fixed along the edge, so it cannot vibrate freely there. A strip along the edge is partly lost to the vibration, and tones are missing. The effect is larger the longer the edge. For the square it can be seen in the picture with the tiles: the tiles do not fill the quarter disc, and besides the ragged round side there is a systematic loss along the two straight sides.

For averages of the count, this loss has been proved for very general shapes. Melas [Mel03] gave a bound for all shapes, and Frank and Larson [FL20] found the exact size of the loss at high energy. An average, however, does not control single jumps, and Pólya's guess is about single jumps.

This is where multiplication helps. The count for the product of $n$ copies is a sum over all combinations of tones. Such a sum behaves like an average for $n-1$ of the factors. Each of them brings its shortfall, and the shortfalls add up. Only one factor is counted jump by jump, and the size of its jumps does not depend on $n$. So the room grows with the number of copies, while the danger stays the same. When $n$ is large enough, the room wins.

# The result {#sec.result}

The main theorem of the paper makes this precise.

> *Take any bounded shape with a smooth edge, in two or more dimensions. Then there is a number $n_0$, depending on the shape, such that the product of $n$ copies obeys Pólya's rule at every energy, as soon as $n$ is at least $n_0$.*

For example, take an egg-shaped body with three different axes, a triaxial ellipsoid. We know of no proof of Pólya's rule for such a body. For the product of sufficiently many copies of it, the rule is now a theorem.

Smoothness is used for one purpose, to bound the size of the jumps of a single factor. The bound is a classical theorem of Seeley [See78] and others. Shapes with corners are included if they satisfy the same bound.

There is also a bonus. Once a product obeys the rule, one can multiply it by any further bounded shape, however rough, and the rule still holds.

The proof has to treat two ranges of energy separately. When the energy is low compared with the number of copies, a cruder argument is enough, because the shortfalls of the many factors multiply to a very small number. When the energy is high, the adding of shortfalls described above takes over. The delicate point is that all estimates have to hold for every $n$ at once. An error that grows with the number of copies would spoil the argument.

# Why a general theory does not decide it {#sec.spectrum}

There is a general theory for questions of the form "does $A$ to a high power beat $B$ to a high power?". It goes back to Volker Strassen, who invented it to study how fast one can multiply tables of numbers [Str88]. The theory says that one should look for *tests*: ways of giving each object a number that respect sums, products and the order.

The paper finds all the tests for lists of energies. They are the "heat tests", which describe how fast heat leaves the shape. Every drum passes all of them. But both lists of Section \ref{sec.lists} pass them too, and one of the two never obeys the rule. So the tests alone cannot answer the question. The missing piece of information is the shortfall caused by the edge.

# Scope {#sec.scope}

The theorem says that a number $n_0$ exists. It does not say how large it is, and the paper does not compute it for any shape. It also says nothing new about a single copy: Pólya's guess itself remains open for general shapes.

The result applies to drums with a clamped edge (Dirichlet boundary conditions) and a smooth boundary. Drums whose edge is free to move (Neumann boundary conditions) and rougher shapes without the single-copy edge bound lie outside the scope of this work.

# How the proof is checked {#sec.check}

The proofs are written out in full in the paper. A part of them has also been checked by computer in the proof language Lean: the arithmetic about the two lists, and the way in which the separate estimates combine to give the theorem. The estimates about the drums themselves are assumptions in the Lean text, so for these the reader has to rely on the written proofs and on the results they cite. The inequalities have also been tested numerically on examples.

# Concluding remarks {#sec.conclusion}

One copy of a shape may be hard to understand, because every jump in its list of tones matters. Many copies are easier, because the jumps are averaged out and the losses along the edge add up. The paper turns this into a proof. The second list, in which nothing is lost on average, shows that copies alone are not enough: without a loss to add up, the rule can fail for every number of copies.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

*Unconditional Dirichlet Tensor-Power Pólya Inequalities and the Asymptotic Spectrum of Spectral Measures*, Michaël Perreault. Research paper, version 1.0, 2026-12-26 (in the same archive as this text). It contains the exact statements, the proofs, the Lean project and the scripts.

# References {#sec.refs .unnumbered}

- **[FL20]** R. L. Frank, S. Larson, *Two-term spectral asymptotics for the Dirichlet Laplacian in a Lipschitz domain*, J. Reine Angew. Math. **766** (2020), 195-228, doi:10.1515/crelle-2019-0019, arXiv:1901.09771.
- **[FLPS23]** N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *Pólya's conjecture for Euclidean balls*, Invent. Math. **234** (2023), no. 1, 129-169, doi:10.1007/s00222-023-01198-1, arXiv:2203.07696.
- **[Lap97]** A. Laptev, *Dirichlet and Neumann eigenvalue problems on domains in Euclidean spaces*, J. Funct. Anal. **151** (1997), no. 2, 531-545, doi:10.1006/jfan.1997.3155.
- **[Mel03]** A. D. Melas, *A lower bound for sums of eigenvalues of the Laplacian*, Proc. Amer. Math. Soc. **131** (2003), no. 2, 631-636, doi:10.1090/S0002-9939-02-06834-X.
- **[Pol61]** G. Pólya, *On the eigenvalues of vibrating membranes*, Proc. London Math. Soc. (3) **11** (1961), 419-433, doi:10.1112/plms/s3-11.1.419.
- **[See78]** R. Seeley, *A sharp asymptotic remainder estimate for the eigenvalues of the Laplacian in a domain of $\mathbb R^3$*, Adv. Math. **29** (1978), no. 2, 244-269, doi:10.1016/0001-8708(78)90013-0.
- **[Str88]** V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. **384** (1988), 102-152.
