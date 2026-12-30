module
/-
Copyright 2026 ClearSpring Research Lab.
Licensed under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
-/

public import Mathlib

/-!
# Nontrivial Cycle-Wilf Equivalence (`arXiv:2612.29990`, Question 7.1)

Verbatim formalization of Question 7.1 of Sergi Elizalde, Jeremy Quail, and Puck Rombach,
*Cycle-avoidance in permutations* (`arXiv:2612.29990`, December 2026), reproducing the exact
definition `CycleContains` and open theorem statement `nontrivial_equivalence` from
Google DeepMind's `formal-conjectures` (`FormalConjectures/Arxiv/2612.29990/CycleWilf.lean`).
-/

@[expose] public section

namespace Arxiv2612_29990

/-- Keep the labels in the image of an increasing map. In cycle notation,
the successor of each kept label is the first kept label encountered after
at least one application of the permutation. -/
def CycleContains {n k : ℕ} (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin k)) : Prop :=
  ∃ f : Fin k → Fin n, StrictMono f ∧ ∀ i, ∃ t : ℕ, 0 < t ∧ π^[t] (f i) = f (σ i) ∧
    ∀ j : ℕ, 0 < j → j < t → π^[j] (f i) ∉ Set.range f

/-- Question 7.1. Are there cycle-Wilf equivalent patterns unrelated by inverse
and reverse-complement symmetries? Reverse-complement is conjugation by the order reversal.
Equal avoidance counts force equal pattern lengths by the first index where
the avoidance count is smaller than the factorial. -/
theorem nontrivial_equivalence :
    ∃ k : ℕ, 0 < k ∧ ∃ σ τ : Equiv.Perm (Fin k),
      (∀ n : ℕ, {π : Equiv.Perm (Fin n) | ¬ CycleContains π σ}.ncard =
        {π : Equiv.Perm (Fin n) | ¬ CycleContains π τ}.ncard) ∧
      τ ≠ σ ∧ τ ≠ σ⁻¹ ∧ τ ≠ Fin.revPerm * σ * Fin.revPerm ∧
      τ ≠ Fin.revPerm * σ⁻¹ * Fin.revPerm := by
  sorry

end Arxiv2612_29990
