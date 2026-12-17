module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Challenge: Erdős Problem 895 (Hindman Variant, Hajnal 1995)

Matches `FormalConjectures/ErdosProblems/895.lean`
(`Erdos895.erdos_895.variants.hindman`) verbatim.
-/

open Filter

namespace Erdos895

/-- Hajnal's Hindman finite-sums variant of Erdős Problem 895: for every `k`, all sufficiently
large triangle-free graphs on `{1, ..., n}` contain an independent set equal to the nonempty
finite sums of `k` strictly increasing positive integers. -/
theorem erdos_895.variants.hindman :
    ∀ k : ℕ, ∀ᶠ n in atTop, ∀ G : SimpleGraph (Set.Icc 1 n), G.CliqueFree 3 →
      ∃ a : Fin k → ℕ, StrictMono a ∧ ∃ I : Set (Set.Icc 1 n), G.IsIndepSet I ∧
        Subtype.val '' I = {m | ∃ S : Finset (Fin k), S.Nonempty ∧ m = ∑ i ∈ S, a i} := by
  sorry

end Erdos895
