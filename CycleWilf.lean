module
/-
Copyright 2026 ClearSpring Research Lab.
Licensed under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
-/

public import Mathlib
import CycleWilf.Core

@[expose] public section

namespace Arxiv2612_29990

/-- Keep the labels in the image of an increasing map. In cycle notation,
the successor of each kept label is the first kept label encountered after
at least one application of the permutation. -/
def CycleContains {n k : ℕ} (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin k)) : Prop :=
  ∃ f : Fin k → Fin n, StrictMono f ∧ ∀ i, ∃ t : ℕ, 0 < t ∧ π^[t] (f i) = f (σ i) ∧
    ∀ j : ℕ, 0 < j → j < t → π^[j] (f i) ∉ Set.range f

private def toCorePerm {n : ℕ} (π : Equiv.Perm (Fin n)) : CycleWilfEquivalence.Perm n where
  toFun := π.toFun
  invFun := π.invFun
  left_inv := π.left_inv
  right_inv := π.right_inv

private def ofCorePerm {n : ℕ} (p : CycleWilfEquivalence.Perm n) : Equiv.Perm (Fin n) where
  toFun := p.toFun
  invFun := p.invFun
  left_inv := p.left_inv
  right_inv := p.right_inv

private theorem toCore_ofCore {n : ℕ} (p : CycleWilfEquivalence.Perm n) :
    toCorePerm (ofCorePerm p) = p :=
  CycleWilfEquivalence.Perm.ext fun _ => rfl

private theorem ofCore_toCore {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ofCorePerm (toCorePerm π) = π :=
  Equiv.ext fun _ => rfl

private theorem iter_eq_iterate {α : Type} (f : α → α) (t : ℕ) (x : α) :
    CycleWilfEquivalence.iter f t x = f^[t] x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [CycleWilfEquivalence.iter_succ, ih, Function.iterate_succ_apply']

private theorem strictMono_iff_core {k n : ℕ} (f : Fin k → Fin n) :
    StrictMono f ↔ CycleWilfEquivalence.StrictMonoFin f := by
  constructor
  · intro hf i j hij
    exact hf (Fin.lt_def.mpr hij)
  · intro hf i j hij
    exact Fin.lt_def.mpr (hf i j (Fin.lt_def.mp hij))

private theorem cycleContains_iff_core {n k : ℕ}
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin k)) :
    CycleContains π σ ↔ CycleWilfEquivalence.CycleContains (toCorePerm π) (toCorePerm σ) := by
  constructor
  · rintro ⟨f, hf, hret⟩
    refine ⟨f, (strictMono_iff_core f).mp hf, fun i => ?_⟩
    obtain ⟨t, htpos, hteq, hmin⟩ := hret i
    refine ⟨t, htpos, ?_, ?_⟩
    · rw [iter_eq_iterate]; exact hteq
    · intro j hj hlt hmem
      rw [iter_eq_iterate] at hmem
      exact hmin j hj hlt hmem
  · rintro ⟨f, hf, hret⟩
    refine ⟨f, (strictMono_iff_core f).mpr hf, fun i => ?_⟩
    obtain ⟨t, htpos, hteq, hmin⟩ := hret i
    refine ⟨t, htpos, ?_, ?_⟩
    · rw [← iter_eq_iterate]; exact hteq
    · intro j hj hlt hmem
      rw [← iter_eq_iterate] at hmem
      exact hmin j hj hlt hmem

/-- Lifting our cycle-support-preserving involution `Phi n` to `Equiv.Perm (Fin n)`. -/
private def phiPerm (n : ℕ) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  ofCorePerm (CycleWilfEquivalence.Phi n (toCorePerm π))

private theorem phiPerm_involutive (n : ℕ) (π : Equiv.Perm (Fin n)) :
    phiPerm n (phiPerm n π) = π := by
  simp only [phiPerm, toCore_ofCore, CycleWilfEquivalence.Phi_involutive, ofCore_toCore]

private theorem phiPerm_injective (n : ℕ) : Function.Injective (phiPerm n) := by
  intro π₁ π₂ h
  have h' := congrArg (phiPerm n) h
  rw [phiPerm_involutive, phiPerm_involutive] at h'
  exact h'

/-- Affirmative resolution of Question 7.1 of Elizalde, Quail, and Rombach (`arXiv:2612.29990`):
The minimal witness pair at `k = 6`, `σ = (1)(2 3 4 6 5)` and `τ = (1)(2 3 6 5 4)`, are
cycle-Wilf equivalent for all `n : ℕ` via the cycle-support-preserving involution `phiPerm n`,
while lying in distinct inverse / reverse-complement symmetry classes. -/
theorem nontrivial_equivalence :
    ∃ k : ℕ, 0 < k ∧ ∃ σ τ : Equiv.Perm (Fin k),
      (∀ n : ℕ, {π : Equiv.Perm (Fin n) | ¬ CycleContains π σ}.ncard =
        {π : Equiv.Perm (Fin n) | ¬ CycleContains π τ}.ncard) ∧
      τ ≠ σ ∧ τ ≠ σ⁻¹ ∧ τ ≠ Fin.revPerm * σ * Fin.revPerm ∧
      τ ≠ Fin.revPerm * σ⁻¹ * Fin.revPerm := by
  let σ : Equiv.Perm (Fin 6) := ofCorePerm CycleWilfEquivalence.sigma1
  let τ : Equiv.Perm (Fin 6) := ofCorePerm CycleWilfEquivalence.tau1
  refine ⟨6, by omega, σ, τ, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have himg : phiPerm n '' {π : Equiv.Perm (Fin n) | ¬ CycleContains π σ} =
        {π : Equiv.Perm (Fin n) | ¬ CycleContains π τ} := by
      ext π'
      constructor
      · rintro ⟨π, hπ, rfl⟩
        change ¬ CycleContains (phiPerm n π) τ
        rw [cycleContains_iff_core]
        have hπc : ¬ CycleWilfEquivalence.CycleContains (toCorePerm π) CycleWilfEquivalence.sigma1 := by
          have := (cycleContains_iff_core π σ).not.mp hπ
          simpa only [σ, toCore_ofCore] using this
        have heq := CycleWilfEquivalence.avoids_one_oplus_singleCycle
          CycleWilfEquivalence.alpha1 CycleWilfEquivalence.alpha1_isSingleCycle n (toCorePerm π)
        have hres := heq.mp hπc
        simpa only [phiPerm, τ, toCore_ofCore, CycleWilfEquivalence.tau1] using hres
      · intro hπ'
        refine ⟨phiPerm n π', ?_, phiPerm_involutive n π'⟩
        change ¬ CycleContains (phiPerm n π') σ
        rw [cycleContains_iff_core]
        have hπ'c : ¬ CycleWilfEquivalence.CycleContains (toCorePerm π') CycleWilfEquivalence.tau1 := by
          have := (cycleContains_iff_core π' τ).not.mp hπ'
          simpa only [τ, toCore_ofCore] using this
        have heq := CycleWilfEquivalence.avoids_one_oplus_singleCycle
          CycleWilfEquivalence.alpha1 CycleWilfEquivalence.alpha1_isSingleCycle n
          (CycleWilfEquivalence.Phi n (toCorePerm π'))
        rw [CycleWilfEquivalence.Phi_involutive] at heq
        have hres := heq.mpr hπ'c
        simpa only [phiPerm, σ, toCore_ofCore, CycleWilfEquivalence.sigma1] using hres
    rw [← himg, Set.ncard_image_of_injective _ (phiPerm_injective n)]
  · intro h
    have h4 := congrArg (fun p : Equiv.Perm (Fin 6) => (p ⟨4, by omega⟩).val) h
    exact (by decide : (3 : ℕ) ≠ 1) h4
  · intro h
    have h1 := congrArg (fun p : Equiv.Perm (Fin 6) => (p ⟨1, by omega⟩).val) h
    exact (by decide : (2 : ℕ) ≠ 4) h1
  · intro h
    have h0 := congrArg (fun p : Equiv.Perm (Fin 6) => (p ⟨0, by omega⟩).val) h
    have hlhs : (τ ⟨0, by omega⟩).val = 0 := rfl
    have hrhs : (((Fin.revPerm * σ * Fin.revPerm : Equiv.Perm (Fin 6)) ⟨0, by omega⟩).val) = 1 := by
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply]
      rfl
    rw [hlhs, hrhs] at h0
    omega
  · intro h
    have h0 := congrArg (fun p : Equiv.Perm (Fin 6) => (p ⟨0, by omega⟩).val) h
    have hlhs : (τ ⟨0, by omega⟩).val = 0 := rfl
    have hrhs : (((Fin.revPerm * σ⁻¹ * Fin.revPerm : Equiv.Perm (Fin 6)) ⟨0, by omega⟩).val) = 2 := by
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Equiv.Perm.inv_def]
      rfl
    rw [hlhs, hrhs] at h0
    omega

end Arxiv2612_29990
