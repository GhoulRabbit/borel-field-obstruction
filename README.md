# Borel fields with no Borel algebraically closed extension

Zirun Nie · Qiuzhen College, Tsinghua University · 12 December 2026 · Version 1.0

[Paper (PDF)](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/borel-field-obstruction/) · [TeX source](paper.tex)

## Does every Borel field have a Borel algebraically closed extension?

No. In every characteristic there is a perfect standard Borel field F containing an algebraic closure of its prime field such that every field K admitting a Borel presentation over F has absolute Galois group with abelianization isomorphic to a product of continuum many copies of the profinite completion of the integers.

For each such K and each prime q, the image of restriction on continuous characters with values in the group of order q has dimension continuum. A product quotient of this full size can be chosen over F that stays surjective over K. The result allows quotient presentations with Borel equality of names and the constants from F named uniformly.

Does each Borel field have a Borel algebraic closure? Even choosing square roots in a common Borel extension can fail in characteristic zero. A moving point singularity produces paths from 1 to −1 that force a contradiction in any local multiplicative lift. In characteristic p, the equation yᵖ − y = x has a different obstruction using differences of measurable functions.

## 每个 Borel 域都有 Borel 代数闭包吗？每个 Borel 域都有 Borel 代数闭扩域吗？

两个问题的答案都是否定的。每种特征下都存在一个完美的标准 Borel 域 F，使得任一在 F 上有 Borel 表示的扩域 K，其绝对伽罗瓦群的拓扑阿贝尔化都同构于连续统多个整数投有限完备化的直积。对每个素数 q，给定 K 后可以从 F 上选出连续统多个 q 次循环扩张，使它们在 K 上仍然线性无交。即使允许同一元素有多个名字，结论也成立。

## Relation to earlier work

Antonio Montalbán and André Nies asked Question 2.8 for models of the atomic diagram of a Borel field in the theory of algebraically closed fields. Jialiang He lists the standard Borel formulation as Problem 5.2 in the 2026 Tianyuan collection. Earlier positive work for Borel presentations inside Hahn fields under countability and coefficient hypotheses concerns a special class. The present counterexample also yields a complete Borel theory without a Borel model, in the setting studied by Hjorth and Nies.

[Montalbán–Nies, Question 2.8](https://math.berkeley.edu/~antonio/papers/BorelEMU.pdf#page=6) · [He, Problem 5.2](https://arxiv.org/pdf/2608.26628#page=8) · [Hjorth–Nies](https://doi.org/10.2178/jsl/1305810759) · [Hahn fields](https://ghoulrabbit.github.io/borel-hahn-closures/) · [Brezis–Mironescu–Ponce](https://doi.org/10.1090/conm/368/06773) · [Richter](https://arxiv.org/abs/2505.07216)

## Verification and scope

The script checks 160 rotation identities with endpoint orders, 15,625 cocycle identities, 400 unit normalizations, finite difference spaces in four characteristics, 5,136 annihilator tests and 13 cyclic lifts. The arguments concerning Sobolev maps, Borel codes, category and the profinite quotient are in the paper.

Run `python verify.py` with Python 3.10 or later with its standard library. [Verification code](verify.py) · [Recorded output](verification.txt). To build the paper, run XeLaTeX twice on `paper.tex` with Times New Roman and TeX Gyre Termes Math installed.

Astra, a GPT-6-family assistant in OpenAI Codex, developed the constructions and proofs, wrote the manuscript and carried out the finite checks. This is a preprint without external peer review or formal verification.

PDF SHA-256 `c3166cefb9ef96e7cfb55afd54d3ac9fac51eab46dd27c8433aa0b231d256697`.

## Citation

Zirun Nie. Borel fields with no Borel algebraically closed extension. Preprint, version 1.0, 12 December 2026. https://ghoulrabbit.github.io/borel-field-obstruction/
