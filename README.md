# Nontrivial Cycle-Wilf Equivalence in Lean 4 (`arXiv:2612.29990`, Question 7.1)

Formal Lean 4 (`v4.36.0`) affirmative resolution of **Question 7.1** of Sergi Elizalde, Jeremy Quail, and Puck Rombach, *Cycle-avoidance in permutations* ([arXiv:2612.29990](https://arxiv.org/abs/2612.29990), December 2026), proving the exact open theorem `nontrivial_equivalence` from Google DeepMind's `formal-conjectures` ([`FormalConjectures/Arxiv/2612.29990/CycleWilf.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2612.29990/CycleWilf.lean)).

## Mathematical Result

Question 7.1 asks whether there exist two cycle-Wilf equivalent permutation patterns $\sigma, \tau \in S_k$ that are not related by the four trivial symmetries (inverse $\sigma^{-1}$, reverse-complement $\sigma^{\mathrm{rc}} = r \sigma r$, and inverse reverse-complement $r \sigma^{-1} r$).

We resolve Question 7.1 in the affirmative via a general **cycle-support-preserving involution** $\Phi_n : S_n \to S_n$:

* **General Theorem (`CycleWilfEquivalence.cycleWilf_one_oplus_singleCycle`):** For every $m \ge 1$ and every single-cycle permutation $\alpha \in S_m$, the direct-sum patterns $(1) \oplus \alpha$ and $(1) \oplus \alpha^{\mathrm{rc}}$ are cycle-Wilf equivalent for all $n \in \mathbb{N}$. For any $\pi \in S_n$ with at least two cycles, let $C_0$ be the cycle containing $0$ and $m^* = \min([n] \setminus C_0)$; conjugating $\pi$ by the involution $g_\pi$ that fixes $C_0^{< m^*}$, reverses the linear order on $C_0^{> m^*}$, and reverses the linear order on every cycle $C \ne C_0$ preserves all cycle supports and maps $(1) \oplus \alpha$-avoiders bijectively onto $(1) \oplus \alpha^{\mathrm{rc}}$-avoiders.
* **Minimal Witness (`Arxiv2612_29990.nontrivial_equivalence`):** At $k = 6$, the pair $\sigma = (1)(2\ 3\ 4\ 6\ 5)$ and $\tau = (1)(2\ 3\ 6\ 5\ 4)$ satisfies
  $$|\{\pi \in S_n : \pi \text{ cycle-avoids } \sigma\}| = |\{\pi \in S_n : \pi \text{ cycle-avoids } \tau\}| \quad \forall n \in \mathbb{N}$$
  while $\tau \notin \{\sigma, \sigma^{-1}, \sigma^{\mathrm{rc}}, (\sigma^{-1})^{\mathrm{rc}}\}$.
* **Sharp Threshold & Infinite Family (`CycleWilf/Core.lean`):** We also formally prove that nontrivial cycle-Wilf equivalent pairs exist for **every** $k \ge 6$ (`nontrivial_equivalence_for_all_k_ge_6`), alongside all four minimal $k = 6$ nontrivial pairs (`all_four_minimal_k6_pairs`).

## Repository Layout

* [`Challenge.lean`](Challenge.lean) — Audited Palomar challenge statement (`Arxiv2612_29990.CycleContains` and `Arxiv2612_29990.nontrivial_equivalence`), reproducing the upstream `formal-conjectures` statement verbatim over Mathlib `v4.36.0`.
* [`CycleWilf/Core.lean`](CycleWilf/Core.lean) — Self-contained `Init`-only Lean `v4.36.0` proof of the cycle-support-preserving involution $\Phi_n$, the general $(1) \oplus \alpha \sim (1) \oplus \alpha^{\mathrm{rc}}$ theorem, the $k = 6$ minimal witnesses, and the infinite family for all $k \ge 6$.
* [`CycleWilf.lean`](CycleWilf.lean) & [`Solution.lean`](Solution.lean) — Mathlib bridge certifying `Arxiv2612_29990.nontrivial_equivalence` with zero `sorry`, zero `native_decide`, and exclusively the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
* [`comparator.json`](comparator.json) & [`formalization.yaml`](formalization.yaml) — Palomar Comparator configuration and formalization metadata.
