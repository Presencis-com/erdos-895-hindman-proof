# Proof of Erdős Problem 895 (Hindman Variant, Hajnal 1995): Independent finite-sum sets in triangle-free graphs

A complete, self-contained Lean 4 proof of Hajnal's Hindman finite-sums variant of Erdős Problem 895 (FormalConjectures/ErdosProblems/895.lean, erdos_895.variants.hindman). For every natural number k and all sufficiently large n, every triangle-free simple graph on {1, ..., n} contains an independent set equal to the nonempty finite sums of k strictly increasing positive integers. The proof constructs a maximal shift-idempotent filter via Zorn's lemma, averages the edge relation along the idempotent, rules out triangles in the averaged relation via a three-coordinate word lift, and passes to finite intervals by compactness.

## Verification Details

- **Main declaration:** `Erdos895.erdos_895.variants.hindman`
- **Challenge module:** `ChallengeErdos895Hindman.lean`
- **Solution module:** `SolutionErdos895Hindman.lean` (implementation in `PresencisProofs/Erdos895Hindman.lean`)
- **Comparator config:** `comparator.json`
- **Lean / Mathlib toolchain:** `leanprover/lean4:v4.36.0` / Mathlib `v4.36.0`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` only (`0` `sorry`, `0` `native_decide`)
- **License:** Apache-2.0 — Scott Brown (Presencis Ltd)

## Building Locally

```bash
lake exe cache get
lake build
```
