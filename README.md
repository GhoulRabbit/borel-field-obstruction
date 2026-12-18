# Borel fields with no Borel algebraically closed extension

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2.0 · 18 December 2026

[Paper · 27 pages](paper.pdf) · [TeX](paper.tex) · [Lean proofs](https://github.com/GhoulRabbit/borel-field-obstruction/tree/v2.0/lean) · [Finite tests](verify.py) · [Citation](CITATION.cff) · [Paper page](https://ghoulrabbit.github.io/borel-field-obstruction/)

## Does every Borel field have a Borel algebraically closed extension?

No. Even over the complex numbers there is a standard Borel field F such that in every Borel extension over F some element of F lacks a square root. Yet every countable subset of F lies in a Borel rational function field over the complex numbers.

For every sequence s in F, the field ℂ(s) admits an embedding into one fixed algebraically closed standard Borel field, chosen Borelly in s. Given a group of reorderings, an invariant assignment exists exactly when every orbit on positions is finite. A single bilateral shift already obstructs invariance, even for embeddings of ℚ(s) on injective sequences.

Over any prescribed standard Borel base in any characteristic one can build a perfect F such that for every field K with a Borel presentation over F the topological abelianization of the absolute Galois group of K is a product of continuum many copies of the profinite completion of the integers. This allows quotient names, with constants from F named uniformly. For each K the product quotient can be chosen over F to stay surjective upon restriction to K.

[Countable lists and reordering](paper.pdf#page=2) · [Relative and Galois statements](paper.pdf#page=3) · [Torsion and the lift](paper.pdf#page=8) · [The orbit criterion](paper.pdf#page=21) · [Independent extensions](paper.pdf#page=23)

## 每个 Borel 域都有 Borel 代数闭包吗？

每个 Borel 域都有 Borel 代数闭扩域吗？两个问题的答案都是否定的。即使允许给同一个元素取多个名字，且允许目标域含超越元，反例仍然成立。在复数域上构造的反例中，任取可数多个元素，都能一起放进一个以复数为系数的有理函数域。

给定一列元素，可以用统一的 Borel 规则把它们生成的域嵌入同一个代数闭域。若还要求在一组允许的换序下保持嵌入不变，充要条件是每个位置的轨道都有限。把一列按整数编号，仅要求平移后得到同样的嵌入，就已经做不到。

## Original question

Does each Borel field have a Borel algebraic closure? Antonio Montalbán and André Nies ask this for Borel models of a field diagram. Jialiang He lists the standard Borel problem in the Tianyuan collection. The obstruction also gives a complete Borel theory without a Borel model.

[Montalbán–Nies, Question 2.8](https://www.cs.auckland.ac.nz/~nies/papersnew/BorelEMU.pdf#page=6) · [He, Tianyuan Problem 5.2](https://arxiv.org/pdf/2608.26628v2#page=8) · [Hjorth–Nies](https://doi.org/10.2178/jsl/1305810759) · [Hahn fields](https://ghoulrabbit.github.io/borel-hahn-closures/) · [Richter](https://arxiv.org/abs/2505.07216)

## Versions

The first version used moving singularities of Sobolev maps and established the negative answer and the Galois result. Version 2 uses a single contractible group of pairs of measurable functions for all primes different from the characteristic. It adds the relative construction, rational subfields and the orbit criterion.

[First release · 12 December 2026](https://github.com/GhoulRabbit/borel-field-obstruction/tree/07a8e28d3f58b70c9749661b27c5dcf2513751e8) · [First version · typeset PDF](https://raw.githubusercontent.com/GhoulRabbit/borel-field-obstruction/fcf285b56dade2af7bdd28cebe0849d3b5d844bb/paper.pdf) · [Version 2.0](https://github.com/GhoulRabbit/borel-field-obstruction/tree/v2.0)

## Verification

The 19 Lean theorems include local correction, abstract descent under strip hypotheses, a torsion calculation and strictification of a generic homomorphism. The Borel field construction, the reordering argument up to equation (8), and the Galois arguments are proved in the text.

[Scope and rebuild instructions](lean/README.md) · [Lean audit](lean/verification.txt) · [Finite test output](verification.txt)

Run `python -B verify.py` with Python 3.10 or newer and the standard library. The finite tests cover integer lifts, partial strip sums, fraction reduction, changes of variables, twisted multiplication, finite difference spaces, intersections and cyclic lifts. Compile `paper.tex` twice with XeLaTeX using Times New Roman and TeX Gyre Termes Math.

Astra, a GPT-6-family assistant in OpenAI Codex, developed the constructions and proofs, wrote the paper and prepared the verification material. The Acknowledgment describes the division of work. This is a preprint.

PDF SHA-256 `863ed5da6caf91f21d5d20c6b26675826e33b251bdf8bf08e4ee8b9c1b347d20`.

## Citation

Zirun Nie. Borel fields with no Borel algebraically closed extension. Preprint, version 2.0, 18 December 2026. https://github.com/GhoulRabbit/borel-field-obstruction/tree/v2.0
