# Lean verification

The [paper](../paper.pdf) is version 2.0. Six proof modules and one aggregate import use Lean 4.19.0 and a fixed Mathlib revision. The compilation audit lists the 19 named theorems and the axioms used by each one.

## Reproduction

With Python 3.11 or later, Lean and Lake, run the following commands in this directory.

```sh
lake update
lake exe cache get
lake build
lake env python -B verify.py --report rerun.txt
```

[verify.py](verify.py) takes Mathlib and its dependencies from the search path, copies the proof files to a fresh source directory, rebuilds them into a fresh object directory with warnings treated as errors, and runs an axiom audit. Compare [the recorded result](verification.txt). The compiler header varies by platform. Source hashes use LF line endings.

## Statements proved

* [Generic](BorelObstruction/Generic.lean) expresses the Baire property for countable-valued functions using open representatives modulo meager sets. It proves the existence of a generic value on a rectangle under the indicated hypotheses.
* [Correction](BorelObstruction/Correction.lean) proves the local coboundary identity of Lemma 2.1 assuming the joint and fixed-section Baire hypotheses. The exceptional sets can vary with the increments.
* [Strips](BorelObstruction/Strips.lean) proves finite partial-sum additivity, descent of the lift through the kernel given the two decompositions in Proposition 3.2, and the torsion contradiction.
* [Torsion](BorelObstruction/Torsion.lean) proves the almost-everywhere constant conclusion for zero differences on a probability square and applies it to torsion in compatible pairs with torsion-free second coordinate.
* [Obstruction](BorelObstruction/Obstruction.lean) combines local correction and descent. In additive notation, `NoRoots.no_roots` rules out a map with the prescribed regular defect lifting a homomorphism along multiplication by q when a q-torsion element has nonzero image.
* [GenericHom](BorelObstruction/GenericHom.lean) proves the comeager-section implication of Kuratowski–Ulam with second countable second factor. It turns the two generic assertions in (8) into an exact additive homomorphism, retaining the chosen nonzero increment, and proves generic agreement with the original map.

## Scope

The concrete support estimates producing the two strip decompositions, regularity of the corrections and the homomorphism, the passage from names to defects, the field presentations, the reordering construction up to (8), and the Galois arguments remain mathematical proofs in the text. The full main theorems are outside this formalization.
