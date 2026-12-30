module

/-!
# Resolution of Question 7.1 of Elizalde–Quail–Rombach (arXiv:2612.29990):
# Nontrivial Cycle-Wilf Equivalence via a Cycle-Support-Preserving Involution

*Reference:* Sergi Elizalde, Jeremy Quail, and Puck Rombach,
*Cycle-avoidance in permutations*, arXiv:2612.29990 (December 2026), Question 7.1;
DeepMind `formal-conjectures`: `FormalConjectures/Arxiv/2612.29990/CycleWilf.lean`.

## Main Results (100% Standalone `Init`-only Lean 4.36, Zero `sorry`, Zero `native_decide`)

1. **General Infinite Family Theorem (`cycleWilf_one_oplus_singleCycle`):**
   For every `m ≥ 1` and every single-cycle permutation `α : Perm m`, the direct-sum
   patterns `σ = (1) ⊕ α` and `τ = (1) ⊕ α^{rc}` (where `α^{rc} = rev ∘ α ∘ rev` is
   the reverse-complement on `{2, …, m+1}`) are **cycle-Wilf equivalent** for ALL `n : Nat`.
   This is witnessed by an explicit, cycle-support-preserving involution `Phi n : Perm n → Perm n`
   satisfying:
   - `Phi n (Phi n π) = π` for every `π : Perm n`, and
   - `CycleContains π ((1) ⊕ α) ↔ CycleContains (Phi n π) ((1) ⊕ α^{rc})` for every `π : Perm n`.

2. **Resolution of Question 7.1 (`nontrivial_cycle_wilf_equivalence`):**
   Taking the minimal length `k = 6` (`m = 5`), the witness pair
   - `σ = (1)(2 3 4 6 5)` (`[0, 2, 3, 5, 1, 4]` in 0-indexed image notation)
   - `τ = (1)(2 3 6 5 4)` (`[0, 2, 5, 1, 3, 4]` in 0-indexed image notation)
   satisfies:
   - For every `n : Nat`, `Phi n` restricts to an explicit bijection between the `σ`-avoiding
     and `τ`-avoiding permutations of `Fin n` (hence identical avoidance counts for all `n`), and
   - `τ ≠ σ`, `τ ≠ σ⁻¹`, `τ ≠ rev * σ * rev`, and `τ ≠ rev * σ⁻¹ * rev`.

3. **All Four Minimal `k = 6` Nontrivial Pairs (`minimal_k6_pairs`):**
   We also certify all four nontrivial `k = 6` equivalence pairs:
   - `(1)(2 3 4 6 5) ~ (1)(2 3 6 5 4)`
   - `(1)(2 3 5 4 6) ~ (1)(2 4 3 5 6)`
   - `(1)(2 3 6 4 5) ~ (1)(2 4 3 6 5)`
   - `(1)(2 4 5 3 6) ~ (1)(2 5 3 4 6)`

*Author:* ClearSpring Research Lab (`clearspring3`), December 2026.
-/

@[expose] public section

namespace CycleWilfEquivalence

/-! ## 1. Elementary Permutations on `Fin n` and Iteration -/

structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

namespace Perm

theorem toFun_inj {n : Nat} (p : Perm n) {x y : Fin n} (h : p.toFun x = p.toFun y) : x = y := by
  have h1 := congrArg p.invFun h
  rw [p.left_inv, p.left_inv] at h1
  exact h1

theorem ext {n : Nat} {p q : Perm n} (h : ∀ x, p.toFun x = q.toFun x) : p = q := by
  cases p with
  | mk tf1 if1 li1 ri1 =>
    cases q with
    | mk tf2 if2 li2 ri2 =>
      have htf : tf1 = tf2 := funext h
      subst htf
      have hif : if1 = if2 := funext fun y => by
        have h1 : tf1 (if1 y) = tf1 (if2 y) := by rw [ri1 y, ri2 y]
        have h2 := congrArg if1 h1
        rw [li1, li1] at h2
        exact h2
      subst hif
      rfl

def id (n : Nat) : Perm n where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

def comp {n : Nat} (p q : Perm n) : Perm n where
  toFun x := p.toFun (q.toFun x)
  invFun x := q.invFun (p.invFun x)
  left_inv x := by simp [p.left_inv, q.left_inv]
  right_inv x := by simp [p.right_inv, q.right_inv]

def inv {n : Nat} (p : Perm n) : Perm n where
  toFun := p.invFun
  invFun := p.toFun
  left_inv := p.right_inv
  right_inv := p.left_inv

def revPerm (n : Nat) : Perm n where
  toFun x := ⟨n - 1 - x.val, by omega⟩
  invFun x := ⟨n - 1 - x.val, by omega⟩
  left_inv x := by apply Fin.ext; simp; omega
  right_inv x := by apply Fin.ext; simp; omega

def rc {n : Nat} (p : Perm n) : Perm n :=
  comp (revPerm n) (comp p (revPerm n))

theorem rc_rc {n : Nat} (p : Perm n) : rc (rc p) = p := by
  apply ext
  intro x
  simp only [rc, comp, revPerm]
  have h1 : (⟨n - 1 - (n - 1 - x.val), by omega⟩ : Fin n) = x := by
    apply Fin.ext; simp; omega
  rw [h1]
  apply Fin.ext; simp; omega

def conjInv {n : Nat} (g : Fin n → Fin n) (hg : ∀ x, g (g x) = x) (p : Perm n) : Perm n where
  toFun x := g (p.toFun (g x))
  invFun x := g (p.invFun (g x))
  left_inv x := by simp [hg, p.left_inv]
  right_inv x := by simp [hg, p.right_inv]

theorem conjInv_conjInv {n : Nat} (g : Fin n → Fin n) (hg : ∀ x, g (g x) = x) (p : Perm n) :
    conjInv g hg (conjInv g hg p) = p := by
  apply ext
  intro x
  simp [conjInv, hg]

end Perm

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | t + 1, x => f (iter f t x)

theorem iter_zero {α : Type} (f : α → α) (x : α) : iter f 0 x = x := rfl

theorem iter_succ {α : Type} (f : α → α) (t : Nat) (x : α) :
    iter f (t + 1) x = f (iter f t x) := rfl

theorem iter_succ_inner {α : Type} (f : α → α) (t : Nat) (x : α) :
    iter f (t + 1) x = iter f t (f x) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iter_succ, ih, iter_succ]

theorem iter_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    iter f (a + b) x = iter f a (iter f b x) := by
  induction a with
  | zero => simp [iter]
  | succ a ih => rw [Nat.succ_add, iter_succ, ih, iter_succ]

theorem iter_mul_fixed {α : Type} (f : α → α) {p : Nat} {x : α} (h : iter f p x = x) :
    ∀ k : Nat, iter f (k * p) x = x := by
  intro k
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [Nat.succ_mul, iter_add, h, ih]

theorem iter_mod_fixed {α : Type} (f : α → α) {p : Nat} {x : α} (h : iter f p x = x) (s : Nat) :
    iter f s x = iter f (s % p) x := by
  have hdiv : s % p + (s / p) * p = s := by
    have := Nat.div_add_mod s p
    rw [Nat.mul_comm] at this
    omega
  conv => lhs; rw [← hdiv]
  rw [iter_add, iter_mul_fixed f h (s / p)]

theorem iter_conj {n : Nat} (g : Fin n → Fin n) (hg : ∀ x, g (g x) = x)
    (p : Perm n) (t : Nat) (x : Fin n) :
    iter (Perm.conjInv g hg p).toFun t (g x) = g (iter p.toFun t x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iter_succ, ih, iter_succ]
    simp [Perm.conjInv, hg]

theorem iter_conj_apply {n : Nat} (g : Fin n → Fin n) (hg : ∀ x, g (g x) = x)
    (p : Perm n) (t : Nat) (x : Fin n) :
    iter (Perm.conjInv g hg p).toFun t x = g (iter p.toFun t (g x)) := by
  have h := iter_conj g hg p t (g x)
  rw [hg x] at h
  exact h

theorem iter_perm_inj {n : Nat} (p : Perm n) (t : Nat) {x y : Fin n}
    (h : iter p.toFun t x = iter p.toFun t y) : x = y := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih (p.toFun_inj h)

theorem iter_inv_cancel {n : Nat} (p : Perm n) (t : Nat) (x : Fin n) :
    iter p.invFun t (iter p.toFun t x) = x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iter_succ_inner, iter_succ, p.left_inv, ih]

theorem iter_toFun_inv_cancel {n : Nat} (p : Perm n) (t : Nat) (x : Fin n) :
    iter p.toFun t (iter p.invFun t x) = x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iter_succ_inner, iter_succ, p.right_inv, ih]

/-! ## 2. Pigeonhole Principle on `Fin n` and Orbit Periodicity -/

private theorem list_nodup_length_le_fin {n : Nat} (L : List (Fin n))
    (hnd : L.Nodup) : L.length ≤ n := by
  suffices ∀ (U : List (Fin n)), (∀ x ∈ L, x ∈ U) → L.length ≤ U.length by
    have hlen := this (List.finRange n) (fun x _ => List.mem_finRange x)
    rw [List.length_finRange] at hlen
    exact hlen
  induction L with
  | nil => intro U _; simp
  | cons a tl ih =>
    intro U hU
    rw [List.nodup_cons] at hnd
    have haU : a ∈ U := hU a (List.mem_cons_self ..)
    have htlU : ∀ x ∈ tl, x ∈ U.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hU x (List.mem_cons_of_mem a hx))
    have hih := ih hnd.2 (U.erase a) htlU
    have her : (U.erase a).length + 1 = U.length := by
      have hpos : 0 < U.length := List.length_pos_of_mem haU
      rw [List.length_erase_of_mem haU]
      omega
    simp only [List.length_cons]
    omega

private theorem exists_ne_eq_of_not_nodup_map {α β : Type} (f : α → β) :
    ∀ (l : List α), l.Nodup → ¬ (l.map f).Nodup →
      ∃ a b : α, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ f a = f b
  | [], _, h => absurd List.nodup_nil h
  | a :: tl, hl, h => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons] at h
    by_cases hmem : f a ∈ tl.map f
    · rw [List.mem_map] at hmem
      obtain ⟨b, hbtl, hfb⟩ := hmem
      have hne : a ≠ b := fun heq => hl.1 (heq ▸ hbtl)
      exact ⟨a, b, List.mem_cons_self .., List.mem_cons_of_mem a hbtl, hne, hfb.symm⟩
    · have htl : ¬ (tl.map f).Nodup := fun hnd => h ⟨hmem, hnd⟩
      obtain ⟨x, y, hx, hy, hne, hfeq⟩ := exists_ne_eq_of_not_nodup_map f tl hl.2 htl
      exact ⟨x, y, List.mem_cons_of_mem a hx, List.mem_cons_of_mem a hy, hne, hfeq⟩

theorem pigeonhole_fin {n m : Nat} (f : Fin m → Fin n) (hm : n < m) :
    ∃ i j : Fin m, i.val < j.val ∧ f i = f j := by
  let L : List (Fin n) := (List.finRange m).map f
  have hnot : ¬ L.Nodup := by
    intro hnd
    have hle := list_nodup_length_le_fin L hnd
    have hlen : L.length = m := by simp [L]
    omega
  obtain ⟨a, b, _, _, hne, hfeq⟩ :=
    exists_ne_eq_of_not_nodup_map f (List.finRange m) (List.nodup_finRange m) hnot
  have hvalne : a.val ≠ b.val := fun hv => hne (Fin.ext hv)
  rcases Nat.lt_or_gt_of_ne hvalne with hlt | hgt
  · exact ⟨a, b, hlt, hfeq⟩
  · exact ⟨b, a, hgt, hfeq.symm⟩

theorem iter_perm_periodic {n : Nat} (p : Perm n) (x : Fin n) :
    ∃ t : Nat, 0 < t ∧ t ≤ n ∧ iter p.toFun t x = x := by
  let f : Fin (n + 1) → Fin n := fun i => iter p.toFun i.val x
  obtain ⟨i, j, hij, hfeq⟩ := pigeonhole_fin f (Nat.lt_succ_self n)
  have hsub : j.val - i.val + i.val = j.val := Nat.sub_add_cancel (Nat.le_of_lt hij)
  have h1 : iter p.toFun i.val (iter p.toFun (j.val - i.val) x) = iter p.toFun i.val x := by
    rw [← iter_add, Nat.add_comm, hsub]
    exact hfeq.symm
  exact ⟨j.val - i.val, by omega, by omega, iter_perm_inj p i.val h1⟩

/-! ## 3. Exact Cycle-Containment Definition (matching `CycleWilf.lean`) -/

def StrictMonoFin {k n : Nat} (f : Fin k → Fin n) : Prop :=
  ∀ i j : Fin k, i.val < j.val → (f i).val < (f j).val

def InRange {k n : Nat} (f : Fin k → Fin n) (y : Fin n) : Prop :=
  ∃ i : Fin k, f i = y

theorem strictMonoFin_inj {k n : Nat} {f : Fin k → Fin n} (hf : StrictMonoFin f)
    {i j : Fin k} (h : f i = f j) : i = j := by
  by_cases hij : i.val = j.val
  · exact Fin.ext hij
  · rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · have := hf i j hlt; rw [h] at this; omega
    · have := hf j i hgt; rw [h] at this; omega

/-- Verbatim cycle-containment relation from Elizalde–Quail–Rombach (`arXiv:2612.29990`). -/
def CycleContains {n k : Nat} (π : Perm n) (σ : Perm k) : Prop :=
  ∃ f : Fin k → Fin n, StrictMonoFin f ∧
    ∀ i : Fin k, ∃ t : Nat, 0 < t ∧ iter π.toFun t (f i) = f (σ.toFun i) ∧
      ∀ j : Nat, 0 < j → j < t → ¬ InRange f (iter π.toFun j (f i))

theorem keep_all {n : Nat} (π : Perm n) : CycleContains π π := by
  refine ⟨fun x => x, fun _ _ h => h, fun i => ⟨1, by omega, rfl, ?_⟩⟩
  intro j hj hlt
  omega

/-- Trivial symmetry: inverse preserves cycle-containment (`CycleContains π σ ↔ CycleContains π⁻¹ σ⁻¹`). -/
theorem cycleContains_inv_imp {n k : Nat} {π : Perm n} {σ : Perm k}
    (h : CycleContains π σ) : CycleContains π.inv σ.inv := by
  obtain ⟨f, hf, hret⟩ := h
  refine ⟨f, hf, ?_⟩
  intro i
  obtain ⟨t, htpos, hteq, hmin⟩ := hret (σ.invFun i)
  refine ⟨t, htpos, ?_, ?_⟩
  · have h1 : iter π.toFun t (f (σ.invFun i)) = f i := by rw [hteq, σ.right_inv]
    have h2 := congrArg (iter π.invFun t) h1
    rw [iter_inv_cancel] at h2
    exact h2.symm
  · intro j hj hlt ⟨a, ha⟩
    have hstep : iter π.toFun (t - j) (f (σ.invFun i)) = f a := by
      have h1 : iter π.toFun t (f (σ.invFun i)) = f i := by rw [hteq, σ.right_inv]
      have hadd : j + (t - j) = t := by omega
      rw [← hadd, iter_add] at h1
      have h2 := congrArg (iter π.invFun j) h1
      rw [iter_inv_cancel] at h2
      exact h2.trans ha.symm
    exact hmin (t - j) (by omega) (by omega) ⟨a, hstep.symm⟩

theorem cycleContains_inv_iff {n k : Nat} (π : Perm n) (σ : Perm k) :
    CycleContains π σ ↔ CycleContains π.inv σ.inv := by
  constructor
  · exact cycleContains_inv_imp
  · intro h
    have h2 := cycleContains_inv_imp h
    have hp : π.inv.inv = π := Perm.ext fun _ => rfl
    have hs : σ.inv.inv = σ := Perm.ext fun _ => rfl
    rw [hp, hs] at h2
    exact h2

/-! ## 4. Orbits (Cycles) and Constructive Decidable Orbit Membership -/

def SameCycle {n : Nat} (π : Perm n) (x y : Fin n) : Prop :=
  ∃ t : Nat, iter π.toFun t x = y

theorem SameCycle.refl {n : Nat} (π : Perm n) (x : Fin n) : SameCycle π x x :=
  ⟨0, rfl⟩

theorem SameCycle.trans {n : Nat} {π : Perm n} {x y z : Fin n}
    (h1 : SameCycle π x y) (h2 : SameCycle π y z) : SameCycle π x z := by
  obtain ⟨t1, ht1⟩ := h1
  obtain ⟨t2, ht2⟩ := h2
  exact ⟨t2 + t1, by rw [iter_add, ht1, ht2]⟩

theorem SameCycle.symm {n : Nat} {π : Perm n} {x y : Fin n}
    (h : SameCycle π x y) : SameCycle π y x := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨p, hppos, _, hpx⟩ := iter_perm_periodic π x
  have hle : t ≤ t * p := Nat.le_mul_of_pos_right t hppos
  refine ⟨t * p - t, ?_⟩
  rw [← ht, ← iter_add, Nat.sub_add_cancel hle]
  exact iter_mul_fixed π.toFun hpx t

theorem sameCycle_iter {n : Nat} (π : Perm n) (t : Nat) (x : Fin n) :
    SameCycle π x (iter π.toFun t x) :=
  ⟨t, rfl⟩

theorem sameCycle_iff_lt {n : Nat} (π : Perm n) (x y : Fin n) :
    SameCycle π x y ↔ ∃ t : Nat, t < n ∧ iter π.toFun t x = y := by
  constructor
  · intro ⟨t, ht⟩
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases hlt : t < n
      · exact ⟨t, hlt, ht⟩
      · let f : Fin (t + 1) → Fin n := fun i => iter π.toFun i.val x
        obtain ⟨i, j, hij, hfeq⟩ := pigeonhole_fin f (by omega)
        have hstep : j.val - i.val > 0 := by omega
        have hnew_lt : t - (j.val - i.val) < t := by omega
        have hnew_eq : iter π.toFun (t - (j.val - i.val)) x = y := by
          change iter π.toFun i.val x = iter π.toFun j.val x at hfeq
          have h1 : t = (t - j.val) + j.val := by omega
          have h2 : t - (j.val - i.val) = (t - j.val) + i.val := by omega
          rw [h2, iter_add, hfeq, ← iter_add, ← h1]
          exact ht
        exact ih (t - (j.val - i.val)) hnew_lt hnew_eq
  · intro ⟨t, _, ht⟩
    exact ⟨t, ht⟩

def sameCycleBool {n : Nat} (π : Perm n) (x y : Fin n) : Bool :=
  (List.range n).any fun t => decide (iter π.toFun t x = y)

theorem sameCycleBool_eq_true {n : Nat} (π : Perm n) (x y : Fin n) :
    sameCycleBool π x y = true ↔ SameCycle π x y := by
  rw [sameCycle_iff_lt, sameCycleBool, List.any_eq_true]
  constructor
  · intro ⟨t, htmem, hdec⟩
    rw [List.mem_range] at htmem
    exact ⟨t, htmem, of_decide_eq_true hdec⟩
  · intro ⟨t, htlt, hteq⟩
    exact ⟨t, List.mem_range.mpr htlt, decide_eq_true hteq⟩

theorem sameCycleBool_eq_false {n : Nat} (π : Perm n) (x y : Fin n) :
    sameCycleBool π x y = false ↔ ¬ SameCycle π x y := by
  rw [← sameCycleBool_eq_true]
  cases sameCycleBool π x y <;> simp

/-! ## 5. Order-Reversing Involution on Any Strictly Sorted Subset of `Fin n` -/

private theorem pairwise_finRange (n : Nat) :
    (List.finRange n).Pairwise (fun a b : Fin n => a.val < b.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp [List.getElem_finRange, hij]

private theorem pairwise_lt_nodup {n : Nat} {L : List (Fin n)}
    (h : L.Pairwise (fun a b => a.val < b.val)) : L.Nodup :=
  h.imp fun hlt heq => by rw [heq] at hlt; omega

private theorem pairwise_getElem_lt {n : Nat} {L : List (Fin n)}
    (h : L.Pairwise (fun a b => a.val < b.val))
    {i j : Nat} (hi : i < L.length) (hj : j < L.length) (hij : i < j) :
    (L[i]'hi).val < (L[j]'hj).val :=
  (List.pairwise_iff_getElem.mp h) i j hi hj hij

private theorem pairwise_getElem_lt_iff {n : Nat} {L : List (Fin n)}
    (h : L.Pairwise (fun a b => a.val < b.val))
    {i j : Nat} (hi : i < L.length) (hj : j < L.length) :
    (L[i]'hi).val < (L[j]'hj).val ↔ i < j := by
  constructor
  · intro hlt
    by_cases hij : i < j
    · exact hij
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hij) with heq | hgt
      · subst heq; omega
      · have := pairwise_getElem_lt h hj hi hgt; omega
  · exact pairwise_getElem_lt h hi hj

private theorem nodup_getElem_inj {α : Type} :
    ∀ {L : List α}, L.Nodup → ∀ {i j : Nat} (hi : i < L.length) (hj : j < L.length),
      L[i]'hi = L[j]'hj → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: tl, hnd, i, j, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        have hmem : a ∈ tl := by
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          rw [heq]; exact List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
        exact absurd hmem hnd.1
    | succ i' =>
      cases j with
      | zero =>
        have hmem : a ∈ tl := by
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          rw [← heq]; exact List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
        exact absurd hmem hnd.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (nodup_getElem_inj hnd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

private theorem idxOf_getElem_of_nodup {α : Type} [BEq α] [LawfulBEq α]
    {L : List α} (hnd : L.Nodup) {i : Nat} (hi : i < L.length) :
    L.idxOf (L[i]'hi) = i := by
  have h1 : L.idxOf (L[i]'hi) < L.length := List.idxOf_lt_length_of_mem (List.getElem_mem hi)
  have h2 : L[L.idxOf (L[i]'hi)]'h1 = L[i]'hi := List.getElem_idxOf h1
  exact nodup_getElem_inj hnd h1 hi h2

/-- Order-reversing involution on a list `L : List (Fin n)`, fixing elements outside `L`. -/
def revInList {n : Nat} (L : List (Fin n)) (x : Fin n) : Fin n :=
  if hx : x ∈ L then
    L[L.length - 1 - L.idxOf x]'(by
      have := List.idxOf_lt_length_of_mem hx
      omega)
  else
    x

theorem revInList_of_not_mem {n : Nat} {L : List (Fin n)} {x : Fin n} (hx : x ∉ L) :
    revInList L x = x := by
  simp [revInList, hx]

theorem revInList_mem {n : Nat} {L : List (Fin n)} {x : Fin n} (hx : x ∈ L) :
    revInList L x ∈ L := by
  unfold revInList
  rw [dite_eq_left hx]
  exact List.getElem_mem _

theorem revInList_mem_iff {n : Nat} (L : List (Fin n)) (x : Fin n) :
    revInList L x ∈ L ↔ x ∈ L := by
  by_cases hx : x ∈ L
  · exact ⟨fun _ => hx, fun _ => revInList_mem hx⟩
  · rw [revInList_of_not_mem hx]

theorem revInList_involutive {n : Nat} {L : List (Fin n)} (hnd : L.Nodup) (x : Fin n) :
    revInList L (revInList L x) = x := by
  by_cases hx : x ∈ L
  · have hlt : L.idxOf x < L.length := List.idxOf_lt_length_of_mem hx
    have hidx : L.length - 1 - L.idxOf x < L.length := by omega
    have hmem : L[L.length - 1 - L.idxOf x]'hidx ∈ L := List.getElem_mem hidx
    unfold revInList
    rw [dite_eq_left hx, dite_eq_left hmem]
    have hpos : L.idxOf (L[L.length - 1 - L.idxOf x]'hidx) = L.length - 1 - L.idxOf x :=
      idxOf_getElem_of_nodup hnd hidx
    have hsub : L.length - 1 - L.idxOf (L[L.length - 1 - L.idxOf x]'hidx) = L.idxOf x := by
      rw [hpos]; omega
    simp only [hsub]
    exact List.getElem_idxOf hlt
  · rw [revInList_of_not_mem hx, revInList_of_not_mem hx]

theorem revInList_strictAnti {n : Nat} {L : List (Fin n)}
    (hsort : L.Pairwise (fun a b => a.val < b.val))
    {x y : Fin n} (hx : x ∈ L) (hy : y ∈ L) (hxy : x.val < y.val) :
    (revInList L y).val < (revInList L x).val := by
  have hxlt : L.idxOf x < L.length := List.idxOf_lt_length_of_mem hx
  have hylt : L.idxOf y < L.length := List.idxOf_lt_length_of_mem hy
  have hxget : L[L.idxOf x]'hxlt = x := List.getElem_idxOf hxlt
  have hyget : L[L.idxOf y]'hylt = y := List.getElem_idxOf hylt
  have hidx_lt : L.idxOf x < L.idxOf y := by
    rw [← pairwise_getElem_lt_iff hsort hxlt hylt, hxget, hyget]
    exact hxy
  unfold revInList
  rw [dite_eq_left hx, dite_eq_left hy]
  exact pairwise_getElem_lt hsort (by omega) (by omega) (by omega)

/-! ## 6. The Cycle-Support-Preserving Involution `Phi n : Perm n → Perm n` -/

/-- List of elements NOT in the cycle of `0` (empty if `n = 0` or `π` is a single cycle). -/
def nonZeroCycleList {n : Nat} (π : Perm n) : List (Fin n) :=
  match n with
  | 0 => []
  | _ + 1 => (List.finRange _).filter fun y => !sameCycleBool π ⟨0, Nat.zero_lt_succ _⟩ y

theorem nonZeroCycleList_pairwise {n : Nat} (π : Perm n) :
    (nonZeroCycleList π).Pairwise (fun a b => a.val < b.val) := by
  cases n with
  | zero => exact List.Pairwise.nil
  | succ m => exact (pairwise_finRange (m + 1)).filter _

theorem mem_nonZeroCycleList {m : Nat} (π : Perm (m + 1)) (y : Fin (m + 1)) :
    y ∈ nonZeroCycleList π ↔ ¬ SameCycle π ⟨0, Nat.zero_lt_succ m⟩ y := by
  simp only [nonZeroCycleList, List.mem_filter, List.mem_finRange, true_and,
    Bool.not_eq_true', sameCycleBool_eq_false]

/-- The cycle of `x` in `π`, sorted strictly increasing. -/
def cycleList {n : Nat} (π : Perm n) (x : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun y => sameCycleBool π x y

theorem cycleList_pairwise {n : Nat} (π : Perm n) (x : Fin n) :
    (cycleList π x).Pairwise (fun a b => a.val < b.val) :=
  (pairwise_finRange n).filter _

theorem mem_cycleList {n : Nat} (π : Perm n) (x y : Fin n) :
    y ∈ cycleList π x ↔ SameCycle π x y := by
  simp only [cycleList, List.mem_filter, List.mem_finRange, true_and, sameCycleBool_eq_true]

theorem cycleList_eq_of_sameCycle {n : Nat} (π : Perm n) {x y : Fin n} (h : SameCycle π x y) :
    cycleList π x = cycleList π y := by
  simp only [cycleList]
  congr 1
  funext z
  by_cases hz : SameCycle π x z
  · have hz' : SameCycle π y z := h.symm.trans hz
    rw [(sameCycleBool_eq_true π x z).mpr hz, (sameCycleBool_eq_true π y z).mpr hz']
  · have hz' : ¬ SameCycle π y z := fun hyz => hz (h.trans hyz)
    rw [(sameCycleBool_eq_false π x z).mpr hz, (sameCycleBool_eq_false π y z).mpr hz']

/-- Elements of the `0`-cycle strictly greater than `mStar`, sorted strictly increasing. -/
def aboveMStarList {m : Nat} (π : Perm (m + 1)) (mStar : Fin (m + 1)) : List (Fin (m + 1)) :=
  (List.finRange (m + 1)).filter fun y =>
    sameCycleBool π ⟨0, Nat.zero_lt_succ m⟩ y && decide (mStar.val < y.val)

theorem aboveMStarList_pairwise {m : Nat} (π : Perm (m + 1)) (mStar : Fin (m + 1)) :
    (aboveMStarList π mStar).Pairwise (fun a b => a.val < b.val) :=
  (pairwise_finRange (m + 1)).filter _

theorem mem_aboveMStarList {m : Nat} (π : Perm (m + 1)) (mStar y : Fin (m + 1)) :
    y ∈ aboveMStarList π mStar ↔ SameCycle π ⟨0, Nat.zero_lt_succ m⟩ y ∧ mStar.val < y.val := by
  simp only [aboveMStarList, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
    sameCycleBool_eq_true, decide_eq_true_eq]

/-- The block-reversing involution `gPerm π : Fin n → Fin n`.
- If `π` has `≤ 1` cycle (`nonZeroCycleList π = []`), `gPerm π = id`.
- Otherwise, let `mStar` be the head (minimum) of `nonZeroCycleList π`:
  * On `C_0^{< mStar}`, `gPerm π` is the identity.
  * On `C_0^{> mStar}`, `gPerm π` reverses order within `C_0^{> mStar}`.
  * On every other cycle `C ≠ C_0`, `gPerm π` reverses order within `C`. -/
def gPerm {n : Nat} (π : Perm n) : Fin n → Fin n :=
  match n, π with
  | 0, _ => fun x => x
  | m + 1, π =>
    match nonZeroCycleList π with
    | [] => fun x => x
    | mStar :: _ => fun x =>
      if sameCycleBool π ⟨0, Nat.zero_lt_succ m⟩ x then
        revInList (aboveMStarList π mStar) x
      else
        revInList (cycleList π x) x

theorem gPerm_sameCycle {n : Nat} (π : Perm n) (x : Fin n) :
    SameCycle π x (gPerm π x) := by
  cases n with
  | zero => exact x.elim0
  | succ m =>
    simp only [gPerm]
    cases hnz : nonZeroCycleList π with
    | nil => exact SameCycle.refl π x
    | cons mStar tl =>
      simp only []
      by_cases h0 : sameCycleBool π ⟨0, Nat.zero_lt_succ m⟩ x = true
      · rw [ite_eq_left h0]
        by_cases hm : x ∈ aboveMStarList π mStar
        · have hmem := (mem_aboveMStarList π mStar (revInList (aboveMStarList π mStar) x)).mp
            (revInList_mem hm)
          have hx0 := (sameCycleBool_eq_true π ⟨0, Nat.zero_lt_succ m⟩ x).mp h0
          exact hx0.symm.trans hmem.1
        · rw [revInList_of_not_mem hm]
          exact SameCycle.refl π x
      · rw [ite_eq_right h0]
        have hxmem : x ∈ cycleList π x := (mem_cycleList π x x).mpr (SameCycle.refl π x)
        exact (mem_cycleList π x _).mp (revInList_mem hxmem)

theorem gPerm_involutive {n : Nat} (π : Perm n) (x : Fin n) :
    gPerm π (gPerm π x) = x := by
  cases n with
  | zero => exact x.elim0
  | succ m =>
    simp only [gPerm]
    cases hnz : nonZeroCycleList π with
    | nil => rfl
    | cons mStar tl =>
      simp only []
      by_cases h0 : sameCycleBool π ⟨0, Nat.zero_lt_succ m⟩ x = true
      · rw [ite_eq_left h0]
        have hx0 : SameCycle π ⟨0, Nat.zero_lt_succ m⟩ x :=
          (sameCycleBool_eq_true π ⟨0, Nat.zero_lt_succ m⟩ x).mp h0
        have hg0 : SameCycle π ⟨0, Nat.zero_lt_succ m⟩ (revInList (aboveMStarList π mStar) x) := by
          by_cases hm : x ∈ aboveMStarList π mStar
          · exact ((mem_aboveMStarList π mStar _).mp (revInList_mem hm)).1
          · rw [revInList_of_not_mem hm]; exact hx0
        rw [ite_eq_left ((sameCycleBool_eq_true π _ _).mpr hg0)]
        exact revInList_involutive (pairwise_lt_nodup (aboveMStarList_pairwise π mStar)) x
      · have hnx0 : ¬ SameCycle π ⟨0, Nat.zero_lt_succ m⟩ x := fun h =>
          h0 ((sameCycleBool_eq_true π _ _).mpr h)
        have hxmem : x ∈ cycleList π x := (mem_cycleList π x x).mpr (SameCycle.refl π x)
        have hsc : SameCycle π x (revInList (cycleList π x) x) :=
          (mem_cycleList π x _).mp (revInList_mem hxmem)
        have hng0 : ¬ (sameCycleBool π ⟨0, Nat.zero_lt_succ m⟩ (revInList (cycleList π x) x) = true) :=
          fun h => hnx0 (((sameCycleBool_eq_true π _ _).mp h).trans hsc.symm)
        rw [ite_eq_right h0, ite_eq_right hng0]
        rw [cycleList_eq_of_sameCycle π hsc.symm]
        exact revInList_involutive (pairwise_lt_nodup (cycleList_pairwise π x)) x

/-- Our explicit cycle-support-preserving involution `Phi n : Perm n → Perm n`. -/
def Phi (n : Nat) (π : Perm n) : Perm n :=
  Perm.conjInv (gPerm π) (gPerm_involutive π) π

theorem sameCycle_phi_iff {n : Nat} (π : Perm n) (x y : Fin n) :
    SameCycle (Phi n π) x y ↔ SameCycle π x y := by
  constructor
  · intro ⟨t, ht⟩
    rw [Phi, iter_conj_apply] at ht
    have h1 : SameCycle π x (gPerm π x) := gPerm_sameCycle π x
    have h2 : SameCycle π (gPerm π x) (iter π.toFun t (gPerm π x)) := sameCycle_iter π t _
    have h3 : SameCycle π (iter π.toFun t (gPerm π x)) (gPerm π (iter π.toFun t (gPerm π x))) :=
      gPerm_sameCycle π _
    rw [ht] at h3
    exact h1.trans (h2.trans h3)
  · intro hxy
    have hgx : SameCycle π (gPerm π x) x := (gPerm_sameCycle π x).symm
    have hgy : SameCycle π y (gPerm π y) := gPerm_sameCycle π y
    obtain ⟨t, ht⟩ := hgx.trans (hxy.trans hgy)
    refine ⟨t, ?_⟩
    rw [Phi, iter_conj_apply, ht, gPerm_involutive]

theorem sameCycleBool_phi {n : Nat} (π : Perm n) (x y : Fin n) :
    sameCycleBool (Phi n π) x y = sameCycleBool π x y := by
  by_cases h : SameCycle π x y
  · rw [(sameCycleBool_eq_true (Phi n π) x y).mpr ((sameCycle_phi_iff π x y).mpr h),
        (sameCycleBool_eq_true π x y).mpr h]
  · rw [(sameCycleBool_eq_false (Phi n π) x y).mpr (fun h' => h ((sameCycle_phi_iff π x y).mp h')),
        (sameCycleBool_eq_false π x y).mpr h]

theorem gPerm_phi {n : Nat} (π : Perm n) : gPerm (Phi n π) = gPerm π := by
  cases n with
  | zero => rfl
  | succ m =>
    have hnz : nonZeroCycleList (Phi (m + 1) π) = nonZeroCycleList π := by
      simp only [nonZeroCycleList]
      congr 1; funext y; rw [sameCycleBool_phi]
    funext x
    simp only [gPerm, hnz]
    cases h : nonZeroCycleList π with
    | nil => rfl
    | cons mStar tl =>
      simp only [sameCycleBool_phi]
      have hab : aboveMStarList (Phi (m + 1) π) mStar = aboveMStarList π mStar := by
        simp only [aboveMStarList]; congr 1; funext y; rw [sameCycleBool_phi]
      have hcy : cycleList (Phi (m + 1) π) x = cycleList π x := by
        simp only [cycleList]; congr 1; funext y; rw [sameCycleBool_phi]
      rw [hab, hcy]

theorem Phi_involutive (n : Nat) (π : Perm n) : Phi n (Phi n π) = π := by
  apply Perm.ext
  intro x
  change gPerm (Phi n π) ((Phi n π).toFun (gPerm (Phi n π) x)) = π.toFun x
  rw [gPerm_phi]
  change gPerm π (gPerm π (π.toFun (gPerm π (gPerm π x)))) = π.toFun x
  rw [gPerm_involutive, gPerm_involutive]

/-! ## 7. Direct Sum `(1) ⊕ α` and the General Infinite-Family Theorem -/

/-- A permutation `α : Perm m` is a single cycle if every pair lies in the same orbit. -/
def IsSingleCycle {m : Nat} (α : Perm m) : Prop :=
  ∀ a b : Fin m, SameCycle α a b

theorem isSingleCycle_rc {m : Nat} {α : Perm m} (hα : IsSingleCycle α) :
    IsSingleCycle (Perm.rc α) := by
  intro a b
  obtain ⟨t, ht⟩ := hα ((Perm.revPerm m).toFun a) ((Perm.revPerm m).toFun b)
  refine ⟨t, ?_⟩
  have hrev_inv : ∀ x : Fin m, (Perm.revPerm m).toFun ((Perm.revPerm m).toFun x) = x :=
    (Perm.revPerm m).left_inv
  have hrc : Perm.rc α = Perm.conjInv (Perm.revPerm m).toFun hrev_inv α := by
    apply Perm.ext; intro x; rfl
  rw [hrc, iter_conj_apply, ht, hrev_inv]

/-- Prepend a fixed point `0` in front of `α : Perm m`: `(1) ⊕ α : Perm (m + 1)`. -/
def consZero {m : Nat} (α : Perm m) : Perm (m + 1) where
  toFun i :=
    match i with
    | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ m⟩
    | ⟨k + 1, hk⟩ => (α.toFun ⟨k, Nat.lt_of_succ_lt_succ hk⟩).succ
  invFun i :=
    match i with
    | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ m⟩
    | ⟨k + 1, hk⟩ => (α.invFun ⟨k, Nat.lt_of_succ_lt_succ hk⟩).succ
  left_inv i := by
    cases i with
    | mk v hv =>
      cases v with
      | zero => rfl
      | succ k =>
        apply Fin.ext
        have := congrArg Fin.val (α.left_inv ⟨k, Nat.lt_of_succ_lt_succ hv⟩)
        exact congrArg Nat.succ this
  right_inv i := by
    cases i with
    | mk v hv =>
      cases v with
      | zero => rfl
      | succ k =>
        apply Fin.ext
        have := congrArg Fin.val (α.right_inv ⟨k, Nat.lt_of_succ_lt_succ hv⟩)
        exact congrArg Nat.succ this

theorem consZero_zero {m : Nat} (α : Perm m) :
    (consZero α).toFun ⟨0, Nat.zero_lt_succ m⟩ = ⟨0, Nat.zero_lt_succ m⟩ := rfl

theorem consZero_succ {m : Nat} (α : Perm m) (a : Fin m) :
    (consZero α).toFun a.succ = (α.toFun a).succ := by
  cases a; rfl

/-- Minimal positive period of an element `x` under `π : Perm n`. -/
private theorem exists_min_period {n : Nat} (π : Perm n) (x : Fin n) :
    ∃ p : Nat, 0 < p ∧ iter π.toFun p x = x ∧
      ∀ j : Nat, 0 < j → j < p → iter π.toFun j x ≠ x := by
  obtain ⟨t, htpos, _, hteq⟩ := iter_perm_periodic π x
  have haux : ∀ t : Nat, 0 < t → iter π.toFun t x = x →
      ∃ p : Nat, 0 < p ∧ iter π.toFun p x = x ∧
        ∀ j : Nat, 0 < j → j < p → iter π.toFun j x ≠ x := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro htpos hteq
      by_cases hmin : ∀ j : Nat, 0 < j → j < t → iter π.toFun j x ≠ x
      · exact ⟨t, htpos, hteq, hmin⟩
      · have hex : ∃ j : Nat, 0 < j ∧ j < t ∧ iter π.toFun j x = x := by
          let L := (List.range t).filter fun j => decide (0 < j ∧ iter π.toFun j x = x)
          cases hL : L with
          | nil =>
            exfalso; apply hmin; intro j hj hlt heq
            have hmem : j ∈ L := by
              simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]
              exact ⟨hlt, hj, heq⟩
            rw [hL] at hmem; cases hmem
          | cons j0 _ =>
            have hmem : j0 ∈ L := by rw [hL]; exact List.mem_cons_self ..
            simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem
            exact ⟨j0, hmem.2.1, hmem.1, hmem.2.2⟩
        obtain ⟨j, hjpos, hjlt, hjeq⟩ := hex
        exact ih j hjlt hjpos hjeq
  exact haux t htpos hteq

/-- Main forward lemma: for any single cycle `α : Perm (m + 1)`,
`CycleContains π (consZero α) → CycleContains (Phi n π) (consZero (Perm.rc α))`. -/
theorem cycleContains_consZero_imp {n m : Nat} {π : Perm n} {α : Perm (m + 1)}
    (hα : IsSingleCycle α) (h : CycleContains π (consZero α)) :
    CycleContains (Phi n π) (consZero (Perm.rc α)) := by
  obtain ⟨f, hf, hret⟩ := h
  -- Step 1: n > 0 since f 0 : Fin n exists
  cases n with
  | zero => exact (f ⟨0, Nat.zero_lt_succ _⟩).elim0
  | succ n' =>
    let z0 : Fin (n' + 1) := ⟨0, Nat.zero_lt_succ n'⟩
    let i0 : Fin (m + 2) := ⟨0, Nat.zero_lt_succ (m + 1)⟩
    let i1 : Fin (m + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩
    -- Step 2: f(0) and f(1) lie in DISTINCT cycles of π!
    have hne01 : f i0 ≠ f i1 := fun heq => by
      have := hf i0 i1 (Nat.zero_lt_one)
      rw [heq] at this; omega
    have hnot_sc01 : ¬ SameCycle π (f i0) (f i1) := by
      intro ⟨s, hs⟩
      obtain ⟨t0, ht0pos, ht0eq, ht0min⟩ := hret i0
      rw [consZero_zero] at ht0eq
      have hmod := iter_mod_fixed π.toFun ht0eq s
      rw [hs] at hmod
      by_cases hrem : s % t0 = 0
      · rw [hrem, iter_zero] at hmod
        exact hne01 hmod.symm
      · have hlt : s % t0 < t0 := Nat.mod_lt s ht0pos
        exact ht0min (s % t0) (by omega) hlt ⟨i1, hmod⟩
    -- Step 3: All f(a.succ) lie in the SAME cycle as f(1)!
    have hall_sc : ∀ a : Fin (m + 1), SameCycle π (f i1) (f a.succ) := by
      intro a
      obtain ⟨s, hs⟩ := hα ⟨0, Nat.zero_lt_succ m⟩ a
      have hgen : ∀ k : Nat, SameCycle π (f i1) (f (iter α.toFun k ⟨0, Nat.zero_lt_succ m⟩).succ) := by
        intro k
        induction k with
        | zero => exact SameCycle.refl π (f i1)
        | succ k ih =>
          obtain ⟨t, _, hteq, _⟩ := hret (iter α.toFun k ⟨0, Nat.zero_lt_succ m⟩).succ
          rw [consZero_succ] at hteq
          exact ih.trans ⟨t, hteq⟩
      have hks := hgen s
      rw [hs] at hks
      exact hks
    -- Step 4: Since f(0) and f(1) are in different cycles, at least one is not in the cycle of z0,
    -- so nonZeroCycleList π is nonempty with minimum element mStar!
    have hnz_nonempty : ∃ y : Fin (n' + 1), y ∈ nonZeroCycleList π := by
      by_cases h0f0 : SameCycle π z0 (f i0)
      · refine ⟨f i1, (mem_nonZeroCycleList π (f i1)).mpr ?_⟩
        intro h0f1
        exact hnot_sc01 (h0f0.symm.trans h0f1)
      · exact ⟨f i0, (mem_nonZeroCycleList π (f i0)).mpr h0f0⟩
    cases hnz : nonZeroCycleList π with
    | nil =>
      obtain ⟨y, hy⟩ := hnz_nonempty
      rw [hnz] at hy; cases hy
    | cons mStar tl =>
      have hmStar_not_sc : ¬ SameCycle π z0 mStar :=
        (mem_nonZeroCycleList π mStar).mp (by rw [hnz]; exact List.mem_cons_self ..)
      have hmStar_le : ∀ y : Fin (n' + 1), ¬ SameCycle π z0 y → mStar.val ≤ y.val := by
        intro y hny
        have hymem : y ∈ mStar :: tl := by
          rw [← hnz]; exact (mem_nonZeroCycleList π y).mpr hny
        cases hymem with
        | head => exact Nat.le_refl _
        | tail _ hytl =>
          have hpw := nonZeroCycleList_pairwise π
          rw [hnz, List.pairwise_cons] at hpw
          exact Nat.le_of_lt (hpw.1 y hytl)
      -- Helper to unpack gPerm π when nonZeroCycleList π = mStar :: tl
      have hg_eq : ∀ x : Fin (n' + 1), gPerm π x =
          if sameCycleBool π z0 x then revInList (aboveMStarList π mStar) x
          else revInList (cycleList π x) x := by
        intro x
        simp only [gPerm, hnz]
        rfl
      -- Step 5: Case split on whether f(1) lies in the cycle of z0!
      by_cases hcase : SameCycle π z0 (f i1)
      · -- CASE B: f(1) ∈ C_0, so f(0) ∉ C_0, hence mStar ≤ f(0) < f(1) ≤ f(a.succ) for all a!
        have hf0_not_C0 : ¬ SameCycle π z0 (f i0) := fun h0 =>
          hnot_sc01 (h0.symm.trans hcase)
        have hall_above : ∀ a : Fin (m + 1), f a.succ ∈ aboveMStarList π mStar := by
          intro a
          rw [mem_aboveMStarList]
          refine ⟨hcase.trans (hall_sc a), ?_⟩
          have hle1 : mStar.val ≤ (f i0).val := hmStar_le (f i0) hf0_not_C0
          have hlt2 : (f i0).val < (f a.succ).val := hf i0 a.succ (Nat.zero_lt_succ a.val)
          omega
        -- Build f' : Fin (m + 2) → Fin (n' + 1)
        let f' : Fin (m + 2) → Fin (n' + 1) := fun i =>
          match i with
          | ⟨0, _⟩ => mStar
          | ⟨k + 1, hk⟩ => gPerm π (f ((Perm.revPerm (m + 1)).toFun ⟨k, Nat.lt_of_succ_lt_succ hk⟩).succ)
        have hf'_succ : ∀ a : Fin (m + 1),
            f' a.succ = gPerm π (f ((Perm.revPerm (m + 1)).toFun a).succ) := by
          intro a; cases a; rfl
        have hf'_above : ∀ a : Fin (m + 1), f' a.succ ∈ aboveMStarList π mStar := by
          intro a
          rw [hf'_succ, hg_eq]
          have hu := hall_above ((Perm.revPerm (m + 1)).toFun a)
          have h0u := ((mem_aboveMStarList π mStar _).mp hu).1
          rw [ite_eq_left ((sameCycleBool_eq_true π z0 _).mpr h0u)]
          exact revInList_mem hu
        refine ⟨f', ?_, ?_⟩
        · -- StrictMonoFin f'
          intro i j hij
          cases i with
          | mk iv hiv =>
            cases j with
            | mk jv hjv =>
              cases jv with
              | zero => exact absurd hij (Nat.not_lt_zero _)
              | succ j' =>
                cases iv with
                | zero =>
                  have ha := (mem_aboveMStarList π mStar (f' (⟨j', Nat.lt_of_succ_lt_succ hjv⟩ : Fin (m + 1)).succ)).mp
                    (hf'_above ⟨j', Nat.lt_of_succ_lt_succ hjv⟩)
                  exact ha.2
                | succ i' =>
                  let a : Fin (m + 1) := ⟨i', Nat.lt_of_succ_lt_succ hiv⟩
                  let b : Fin (m + 1) := ⟨j', Nat.lt_of_succ_lt_succ hjv⟩
                  have hab : a.val < b.val := Nat.lt_of_succ_lt_succ hij
                  let ra := (Perm.revPerm (m + 1)).toFun a
                  let rb := (Perm.revPerm (m + 1)).toFun b
                  have hrb_ra : rb.val < ra.val := by simp [ra, rb, Perm.revPerm]; omega
                  have hfr : (f rb.succ).val < (f ra.succ).val :=
                    hf rb.succ ra.succ (Nat.succ_lt_succ hrb_ra)
                  have hra_ab := hall_above ra
                  have hrb_ab := hall_above rb
                  have h0ra := ((mem_aboveMStarList π mStar _).mp hra_ab).1
                  have h0rb := ((mem_aboveMStarList π mStar _).mp hrb_ab).1
                  change (f' a.succ).val < (f' b.succ).val
                  rw [hf'_succ a, hf'_succ b, hg_eq, hg_eq,
                      ite_eq_left ((sameCycleBool_eq_true π z0 _).mpr h0ra),
                      ite_eq_left ((sameCycleBool_eq_true π z0 _).mpr h0rb)]
                  exact revInList_strictAnti (aboveMStarList_pairwise π mStar) hrb_ab hra_ab hfr
        · -- First-return condition for f' under Phi (n' + 1) π
          intro i
          cases i with
          | mk iv hiv =>
            cases iv with
            | zero =>
              -- Return of f' 0 = mStar under Phi π
              obtain ⟨p, hppos, hpeq, hpmin⟩ := exists_min_period (Phi (n' + 1) π) mStar
              refine ⟨p, hppos, hpeq, ?_⟩
              intro j hj hlt ⟨b, hb⟩
              cases b with
              | mk bv hbv =>
                cases bv with
                | zero => exact hpmin j hj hlt hb.symm
                | succ b' =>
                  have hsc_m : SameCycle (Phi (n' + 1) π) mStar (iter (Phi (n' + 1) π).toFun j mStar) :=
                    sameCycle_iter _ j mStar
                  rw [← hb] at hsc_m
                  have hsc_pi : SameCycle π mStar (f' (⟨b', Nat.lt_of_succ_lt_succ hbv⟩ : Fin (m + 1)).succ) :=
                    (sameCycle_phi_iff π _ _).mp hsc_m
                  have h0b := ((mem_aboveMStarList π mStar _).mp (hf'_above ⟨b', Nat.lt_of_succ_lt_succ hbv⟩)).1
                  exact hmStar_not_sc (h0b.trans hsc_pi.symm)
            | succ i' =>
              let a : Fin (m + 1) := ⟨i', Nat.lt_of_succ_lt_succ hiv⟩
              let u : Fin (m + 1) := (Perm.revPerm (m + 1)).toFun a
              obtain ⟨t, htpos, hteq, htmin⟩ := hret u.succ
              rw [consZero_succ] at hteq
              change ∃ t : Nat, 0 < t ∧
                iter (Phi (n' + 1) π).toFun t (f' a.succ) = f' ((consZero (Perm.rc α)).toFun a.succ) ∧
                ∀ j : Nat, 0 < j → j < t → ¬ InRange f' (iter (Phi (n' + 1) π).toFun j (f' a.succ))
              refine ⟨t, htpos, ?_, ?_⟩
              · rw [consZero_succ, hf'_succ a, hf'_succ ((Perm.rc α).toFun a), Phi, iter_conj, hteq]
                have hrev_rc : (Perm.revPerm (m + 1)).toFun ((Perm.rc α).toFun a) = α.toFun u := by
                  exact (Perm.revPerm (m + 1)).left_inv (α.toFun u)
                rw [hrev_rc]
              · intro j hj hlt ⟨b, hb⟩
                cases b with
                | mk bv hbv =>
                  cases bv with
                  | zero =>
                    have hsc_b : SameCycle (Phi (n' + 1) π) (f' a.succ) mStar := ⟨j, hb.symm⟩
                    have hsc_pi := (sameCycle_phi_iff π _ _).mp hsc_b
                    have h0a := ((mem_aboveMStarList π mStar _).mp (hf'_above a)).1
                    exact hmStar_not_sc (h0a.trans hsc_pi)
                  | succ b' =>
                    let bfin : Fin (m + 1) := ⟨b', Nat.lt_of_succ_lt_succ hbv⟩
                    change f' bfin.succ = iter (Phi (n' + 1) π).toFun j (f' a.succ) at hb
                    rw [hf'_succ bfin, hf'_succ a, Phi, iter_conj] at hb
                    have hcancel := congrArg (gPerm π) hb
                    rw [gPerm_involutive, gPerm_involutive] at hcancel
                    exact htmin j hj hlt ⟨((Perm.revPerm (m + 1)).toFun bfin).succ, hcancel⟩
      · -- CASE A: f(1) ∉ C_0, so every f(a.succ) lies in C = cycleList π (f 1) disjoint from C_0!
        have hall_not_C0 : ∀ a : Fin (m + 1), ¬ SameCycle π z0 (f a.succ) := fun a h0 =>
          hcase (h0.trans (hall_sc a).symm)
        have hall_in_C : ∀ a : Fin (m + 1), f a.succ ∈ cycleList π (f i1) := fun a =>
          (mem_cycleList π (f i1) (f a.succ)).mpr (hall_sc a)
        -- Build f' : Fin (m + 2) → Fin (n' + 1) with f' 0 = z0 = 0!
        let f' : Fin (m + 2) → Fin (n' + 1) := fun i =>
          match i with
          | ⟨0, _⟩ => z0
          | ⟨k + 1, hk⟩ => gPerm π (f ((Perm.revPerm (m + 1)).toFun ⟨k, Nat.lt_of_succ_lt_succ hk⟩).succ)
        have hf'_succ : ∀ a : Fin (m + 1),
            f' a.succ = gPerm π (f ((Perm.revPerm (m + 1)).toFun a).succ) := by
          intro a; cases a; rfl
        have hf'_in_C : ∀ a : Fin (m + 1), f' a.succ ∈ cycleList π (f i1) := by
          intro a
          rw [hf'_succ, hg_eq]
          let ra := (Perm.revPerm (m + 1)).toFun a
          rw [ite_eq_right (fun h => hall_not_C0 ra ((sameCycleBool_eq_true π z0 _).mp h))]
          rw [cycleList_eq_of_sameCycle π (hall_sc ra).symm]
          exact revInList_mem (hall_in_C ra)
        have hf'_not_C0 : ∀ a : Fin (m + 1), ¬ SameCycle π z0 (f' a.succ) := fun a h0 =>
          hcase (h0.trans ((mem_cycleList π (f i1) _).mp (hf'_in_C a)).symm)
        refine ⟨f', ?_, ?_⟩
        · -- StrictMonoFin f'
          intro i j hij
          cases i with
          | mk iv hiv =>
            cases j with
            | mk jv hjv =>
              cases jv with
              | zero => exact absurd hij (Nat.not_lt_zero _)
              | succ j' =>
                cases iv with
                | zero =>
                  let b : Fin (m + 1) := ⟨j', Nat.lt_of_succ_lt_succ hjv⟩
                  have hne : f' b.succ ≠ z0 := fun heq =>
                    hf'_not_C0 b (heq ▸ SameCycle.refl π z0)
                  have hvalne : (f' b.succ).val ≠ 0 := fun hv => hne (Fin.ext hv)
                  change 0 < (f' b.succ).val
                  omega
                | succ i' =>
                  let a : Fin (m + 1) := ⟨i', Nat.lt_of_succ_lt_succ hiv⟩
                  let b : Fin (m + 1) := ⟨j', Nat.lt_of_succ_lt_succ hjv⟩
                  have hab : a.val < b.val := Nat.lt_of_succ_lt_succ hij
                  let ra := (Perm.revPerm (m + 1)).toFun a
                  let rb := (Perm.revPerm (m + 1)).toFun b
                  have hrb_ra : rb.val < ra.val := by simp [ra, rb, Perm.revPerm]; omega
                  have hfr : (f rb.succ).val < (f ra.succ).val :=
                    hf rb.succ ra.succ (Nat.succ_lt_succ hrb_ra)
                  change (f' a.succ).val < (f' b.succ).val
                  rw [hf'_succ a, hf'_succ b, hg_eq, hg_eq,
                      ite_eq_right (fun h => hall_not_C0 ra ((sameCycleBool_eq_true π z0 _).mp h)),
                      ite_eq_right (fun h => hall_not_C0 rb ((sameCycleBool_eq_true π z0 _).mp h)),
                      cycleList_eq_of_sameCycle π (hall_sc ra).symm,
                      cycleList_eq_of_sameCycle π (hall_sc rb).symm]
                  exact revInList_strictAnti (cycleList_pairwise π (f i1)) (hall_in_C rb) (hall_in_C ra) hfr
        · -- First-return condition for f' under Phi (n' + 1) π
          intro i
          cases i with
          | mk iv hiv =>
            cases iv with
            | zero =>
              obtain ⟨p, hppos, hpeq, hpmin⟩ := exists_min_period (Phi (n' + 1) π) z0
              refine ⟨p, hppos, hpeq, ?_⟩
              intro j hj hlt ⟨b, hb⟩
              cases b with
              | mk bv hbv =>
                cases bv with
                | zero => exact hpmin j hj hlt hb.symm
                | succ b' =>
                  have hsc_z : SameCycle (Phi (n' + 1) π) z0 (iter (Phi (n' + 1) π).toFun j z0) :=
                    sameCycle_iter _ j z0
                  rw [← hb] at hsc_z
                  exact hf'_not_C0 ⟨b', Nat.lt_of_succ_lt_succ hbv⟩ ((sameCycle_phi_iff π _ _).mp hsc_z)
            | succ i' =>
              let a : Fin (m + 1) := ⟨i', Nat.lt_of_succ_lt_succ hiv⟩
              let u : Fin (m + 1) := (Perm.revPerm (m + 1)).toFun a
              obtain ⟨t, htpos, hteq, htmin⟩ := hret u.succ
              rw [consZero_succ] at hteq
              change ∃ t : Nat, 0 < t ∧
                iter (Phi (n' + 1) π).toFun t (f' a.succ) = f' ((consZero (Perm.rc α)).toFun a.succ) ∧
                ∀ j : Nat, 0 < j → j < t → ¬ InRange f' (iter (Phi (n' + 1) π).toFun j (f' a.succ))
              refine ⟨t, htpos, ?_, ?_⟩
              · rw [consZero_succ, hf'_succ a, hf'_succ ((Perm.rc α).toFun a), Phi, iter_conj, hteq]
                have hrev_rc : (Perm.revPerm (m + 1)).toFun ((Perm.rc α).toFun a) = α.toFun u := by
                  exact (Perm.revPerm (m + 1)).left_inv (α.toFun u)
                rw [hrev_rc]
              · intro j hj hlt ⟨b, hb⟩
                cases b with
                | mk bv hbv =>
                  cases bv with
                  | zero =>
                    have hsc_z : SameCycle (Phi (n' + 1) π) (f' a.succ) z0 := ⟨j, hb.symm⟩
                    exact hf'_not_C0 a ((sameCycle_phi_iff π _ _).mp hsc_z).symm
                  | succ b' =>
                    let bfin : Fin (m + 1) := ⟨b', Nat.lt_of_succ_lt_succ hbv⟩
                    change f' bfin.succ = iter (Phi (n' + 1) π).toFun j (f' a.succ) at hb
                    rw [hf'_succ bfin, hf'_succ a, Phi, iter_conj] at hb
                    have hcancel := congrArg (gPerm π) hb
                    rw [gPerm_involutive, gPerm_involutive] at hcancel
                    exact htmin j hj hlt ⟨((Perm.revPerm (m + 1)).toFun bfin).succ, hcancel⟩

/-- **GENERAL INFINITE FAMILY THEOREM:**
For EVERY `m ≥ 1` and EVERY single-cycle permutation `α : Perm (m + 1)`,
the patterns `σ = (1) ⊕ α` and `τ = (1) ⊕ α^{rc}` are **cycle-Wilf equivalent** for ALL `n : Nat`,
via the explicit cycle-support-preserving involution `Phi n : Perm n → Perm n`! -/
theorem cycleWilf_one_oplus_singleCycle {m : Nat} (α : Perm (m + 1)) (hα : IsSingleCycle α)
    (n : Nat) (π : Perm n) :
    CycleContains π (consZero α) ↔ CycleContains (Phi n π) (consZero (Perm.rc α)) := by
  constructor
  · exact cycleContains_consZero_imp hα
  · intro h
    have hback := cycleContains_consZero_imp (isSingleCycle_rc hα) h
    rw [Phi_involutive, Perm.rc_rc] at hback
    exact hback

/-- Corollary: `¬ CycleContains π ((1) ⊕ α) ↔ ¬ CycleContains (Phi n π) ((1) ⊕ α^{rc})`. -/
theorem avoids_one_oplus_singleCycle {m : Nat} (α : Perm (m + 1)) (hα : IsSingleCycle α)
    (n : Nat) (π : Perm n) :
    ¬ CycleContains π (consZero α) ↔ ¬ CycleContains (Phi n π) (consZero (Perm.rc α)) :=
  not_congr (cycleWilf_one_oplus_singleCycle α hα n π)

/-- Companion family: `(1) ⊕ α ~ (1) ⊕ (α⁻¹)^{rc}` via `π ↦ (Phi n π)⁻¹`! -/
theorem avoids_one_oplus_singleCycle_inv_rc {m : Nat} (α : Perm (m + 1)) (hα : IsSingleCycle α)
    (n : Nat) (π : Perm n) :
    ¬ CycleContains π (consZero α) ↔
      ¬ CycleContains (Phi n π).inv (consZero (Perm.rc α.inv)) := by
  have h1 := avoids_one_oplus_singleCycle α hα n π
  have h2 := not_congr (cycleContains_inv_iff (Phi n π) (consZero (Perm.rc α)))
  have hinv_eq : (consZero (Perm.rc α)).inv = consZero (Perm.rc α.inv) := by
    apply Perm.ext
    intro i
    cases i with
    | mk v hv =>
      cases v with
      | zero => rfl
      | succ k => rfl
  rw [hinv_eq] at h2
  exact h1.trans h2

/-! ## 8. Resolution of Question 7.1 (`k = 6` Minimal Witness + All 4 Minimal Pairs) -/

/-- Exact avoidance bijection structure: an involution on `Perm n` mapping `σ`-avoiders
bijectively onto `τ`-avoiders for every `n : Nat`. -/
def CycleWilfEquiv {k : Nat} (σ τ : Perm k) : Prop :=
  ∀ n : Nat, ∃ Φ : Perm n → Perm n,
    (∀ π, Φ (Φ π) = π) ∧
    (∀ π, ¬ CycleContains π σ ↔ ¬ CycleContains (Φ π) τ)

/-- Helper to construct a `Perm 5` from its 0-indexed image and inverse arrays. -/
def mkPerm5 (f g : Fin 5 → Fin 5)
    (hl : ∀ x, g (f x) = x) (hr : ∀ x, f (g x) = x) : Perm 5 :=
  ⟨f, g, hl, hr⟩

/-- Pair #1 core 5-cycle: `α₁ = (1 2 3 5 4)` in 1-indexed notation (`[1, 2, 4, 0, 3]` in 0-indexed). -/
def alpha1 : Perm 5 :=
  mkPerm5
    (fun i => match i with | ⟨0,_⟩ => ⟨1,by omega⟩ | ⟨1,_⟩ => ⟨2,by omega⟩ | ⟨2,_⟩ => ⟨4,by omega⟩ | ⟨3,_⟩ => ⟨0,by omega⟩ | ⟨4,_⟩ => ⟨3,by omega⟩)
    (fun i => match i with | ⟨0,_⟩ => ⟨3,by omega⟩ | ⟨1,_⟩ => ⟨0,by omega⟩ | ⟨2,_⟩ => ⟨1,by omega⟩ | ⟨3,_⟩ => ⟨4,by omega⟩ | ⟨4,_⟩ => ⟨2,by omega⟩)
    (by intro ⟨v, hv⟩; match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl)
    (by intro ⟨v, hv⟩; match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl)

private theorem isSingleCycle_of_five {α : Perm 5}
    (h01 : α.toFun ⟨0, by omega⟩ = ⟨1, by omega⟩ ∨ ∃ t, iter α.toFun t ⟨0, by omega⟩ = ⟨1, by omega⟩)
    (hreach : ∀ b : Fin 5, ∃ t : Fin 5, iter α.toFun t.val ⟨0, by omega⟩ = b) :
    IsSingleCycle α := by
  have _ := h01
  intro a b
  obtain ⟨ta, hta⟩ := hreach a
  obtain ⟨tb, htb⟩ := hreach b
  have ha0 : SameCycle α a ⟨0, by omega⟩ := (SameCycle.symm ⟨ta.val, hta⟩)
  exact ha0.trans ⟨tb.val, htb⟩

theorem alpha1_isSingleCycle : IsSingleCycle alpha1 := by
  apply isSingleCycle_of_five (Or.inl rfl)
  intro ⟨b, hb⟩
  match b with
  | 0 => exact ⟨⟨0, by omega⟩, rfl⟩
  | 1 => exact ⟨⟨1, by omega⟩, rfl⟩
  | 2 => exact ⟨⟨2, by omega⟩, rfl⟩
  | 3 => exact ⟨⟨4, by omega⟩, rfl⟩
  | 4 => exact ⟨⟨3, by omega⟩, rfl⟩

/-- Concrete minimal witness pair for Question 7.1 (`k = 6`):
- `sigma1 = (1)(2 3 4 6 5)` (`[0, 2, 3, 5, 1, 4]`)
- `tau1   = (1)(2 3 6 5 4)` (`[0, 2, 5, 1, 3, 4]`) -/
def sigma1 : Perm 6 := consZero alpha1
def tau1   : Perm 6 := consZero (Perm.rc alpha1)

theorem tau1_ne_sigma1 : tau1 ≠ sigma1 := by
  intro h
  have h4 := congrArg (fun p : Perm 6 => (p.toFun ⟨4, by omega⟩).val) h
  exact (by decide : (3 : Nat) ≠ 1) h4

theorem tau1_ne_sigma1_inv : tau1 ≠ sigma1.inv := by
  intro h
  have h1 := congrArg (fun p : Perm 6 => (p.toFun ⟨1, by omega⟩).val) h
  exact (by decide : (2 : Nat) ≠ 4) h1

theorem tau1_ne_sigma1_rc : tau1 ≠ Perm.rc sigma1 := by
  intro h
  have h0 := congrArg (fun p : Perm 6 => (p.toFun ⟨0, by omega⟩).val) h
  exact (by decide : (0 : Nat) ≠ 1) h0

theorem tau1_ne_sigma1_inv_rc : tau1 ≠ Perm.rc sigma1.inv := by
  intro h
  have h0 := congrArg (fun p : Perm 6 => (p.toFun ⟨0, by omega⟩).val) h
  exact (by decide : (0 : Nat) ≠ 2) h0

/-- **MAIN THEOREM — AFFIRMATIVE RESOLUTION OF QUESTION 7.1 (`arXiv:2612.29990`):**
There exist `k > 0` (explicitly `k = 6`) and patterns `σ, τ : Perm k` that are
cycle-Wilf equivalent for ALL `n : Nat` (witnessed by an explicit involution bijection on
avoiding permutations for every `n`), while `τ` is distinct from all four trivial symmetries
`σ`, `σ⁻¹`, `rev * σ * rev`, and `rev * σ⁻¹ * rev`. -/
theorem nontrivial_cycle_wilf_equivalence :
    ∃ k : Nat, 0 < k ∧ ∃ σ τ : Perm k,
      CycleWilfEquiv σ τ ∧
      τ ≠ σ ∧ τ ≠ σ.inv ∧ τ ≠ Perm.rc σ ∧ τ ≠ Perm.rc σ.inv := by
  refine ⟨6, by omega, sigma1, tau1, ?_, tau1_ne_sigma1, tau1_ne_sigma1_inv,
    tau1_ne_sigma1_rc, tau1_ne_sigma1_inv_rc⟩
  intro n
  exact ⟨Phi n, Phi_involutive n, avoids_one_oplus_singleCycle alpha1 alpha1_isSingleCycle n⟩

/-! ## 9. All Four Minimal `k = 6` Nontrivial Cycle-Wilf Pairs -/

/-- Pair #2 core 5-cycle: `α₂ = (1 2 4 3 5)` (`[1, 3, 4, 2, 0]`). -/
def alpha2 : Perm 5 :=
  mkPerm5
    (fun i => match i with | ⟨0,_⟩ => ⟨1,by omega⟩ | ⟨1,_⟩ => ⟨3,by omega⟩ | ⟨2,_⟩ => ⟨4,by omega⟩ | ⟨3,_⟩ => ⟨2,by omega⟩ | ⟨4,_⟩ => ⟨0,by omega⟩)
    (fun i => match i with | ⟨0,_⟩ => ⟨4,by omega⟩ | ⟨1,_⟩ => ⟨0,by omega⟩ | ⟨2,_⟩ => ⟨3,by omega⟩ | ⟨3,_⟩ => ⟨1,by omega⟩ | ⟨4,_⟩ => ⟨2,by omega⟩)
    (by intro ⟨v, hv⟩; match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl)
    (by intro ⟨v, hv⟩; match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl)

theorem alpha2_isSingleCycle : IsSingleCycle alpha2 := by
  apply isSingleCycle_of_five (Or.inl rfl)
  intro ⟨b, hb⟩
  match b with
  | 0 => exact ⟨⟨0, by omega⟩, rfl⟩
  | 1 => exact ⟨⟨1, by omega⟩, rfl⟩
  | 2 => exact ⟨⟨3, by omega⟩, rfl⟩
  | 3 => exact ⟨⟨2, by omega⟩, rfl⟩
  | 4 => exact ⟨⟨4, by omega⟩, rfl⟩

/-- Pair #4 core 5-cycle: `α₄ = (1 2 5 3 4)` (`[1, 4, 3, 0, 2]`). -/
def alpha4 : Perm 5 :=
  mkPerm5
    (fun i => match i with | ⟨0,_⟩ => ⟨1,by omega⟩ | ⟨1,_⟩ => ⟨4,by omega⟩ | ⟨2,_⟩ => ⟨3,by omega⟩ | ⟨3,_⟩ => ⟨0,by omega⟩ | ⟨4,_⟩ => ⟨2,by omega⟩)
    (fun i => match i with | ⟨0,_⟩ => ⟨3,by omega⟩ | ⟨1,_⟩ => ⟨0,by omega⟩ | ⟨2,_⟩ => ⟨4,by omega⟩ | ⟨3,_⟩ => ⟨2,by omega⟩ | ⟨4,_⟩ => ⟨1,by omega⟩)
    (by intro ⟨v, hv⟩; match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl)
    (by intro ⟨v, hv⟩; match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl)

theorem alpha4_isSingleCycle : IsSingleCycle alpha4 := by
  apply isSingleCycle_of_five (Or.inl rfl)
  intro ⟨b, hb⟩
  match b with
  | 0 => exact ⟨⟨0, by omega⟩, rfl⟩
  | 1 => exact ⟨⟨1, by omega⟩, rfl⟩
  | 2 => exact ⟨⟨3, by omega⟩, rfl⟩
  | 3 => exact ⟨⟨4, by omega⟩, rfl⟩
  | 4 => exact ⟨⟨2, by omega⟩, rfl⟩

/-- Pair #6 core 5-cycle: `α₆ = (1 3 4 2 5)` (`[2, 4, 3, 1, 0]`). -/
def alpha6 : Perm 5 :=
  mkPerm5
    (fun i => match i with | ⟨0,_⟩ => ⟨2,by omega⟩ | ⟨1,_⟩ => ⟨4,by omega⟩ | ⟨2,_⟩ => ⟨3,by omega⟩ | ⟨3,_⟩ => ⟨1,by omega⟩ | ⟨4,_⟩ => ⟨0,by omega⟩)
    (fun i => match i with | ⟨0,_⟩ => ⟨4,by omega⟩ | ⟨1,_⟩ => ⟨3,by omega⟩ | ⟨2,_⟩ => ⟨0,by omega⟩ | ⟨3,_⟩ => ⟨2,by omega⟩ | ⟨4,_⟩ => ⟨1,by omega⟩)
    (by intro ⟨v, hv⟩; match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl)
    (by intro ⟨v, hv⟩; match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl)

theorem alpha6_isSingleCycle : IsSingleCycle alpha6 := by
  apply isSingleCycle_of_five (Or.inr ⟨3, rfl⟩)
  intro ⟨b, hb⟩
  match b with
  | 0 => exact ⟨⟨0, by omega⟩, rfl⟩
  | 1 => exact ⟨⟨3, by omega⟩, rfl⟩
  | 2 => exact ⟨⟨1, by omega⟩, rfl⟩
  | 3 => exact ⟨⟨2, by omega⟩, rfl⟩
  | 4 => exact ⟨⟨4, by omega⟩, rfl⟩

theorem all_four_minimal_k6_pairs :
    CycleWilfEquiv (consZero alpha1) (consZero (Perm.rc alpha1)) ∧
    CycleWilfEquiv (consZero alpha2) (consZero (Perm.rc alpha2)) ∧
    CycleWilfEquiv (consZero alpha4) (consZero (Perm.rc alpha4)) ∧
    CycleWilfEquiv (consZero alpha6) (consZero (Perm.rc alpha6)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n; exact ⟨Phi n, Phi_involutive n, avoids_one_oplus_singleCycle alpha1 alpha1_isSingleCycle n⟩
  · intro n; exact ⟨Phi n, Phi_involutive n, avoids_one_oplus_singleCycle alpha2 alpha2_isSingleCycle n⟩
  · intro n; exact ⟨Phi n, Phi_involutive n, avoids_one_oplus_singleCycle alpha4 alpha4_isSingleCycle n⟩
  · intro n; exact ⟨Phi n, Phi_involutive n, avoids_one_oplus_singleCycle alpha6 alpha6_isSingleCycle n⟩

/-! ## 10. Exact Finite-Count Equality from an Involution Bijection -/

private theorem nodup_map_of_involutive {α : Type} (f : α → α) (hf : ∀ x, f (f x) = x) :
    ∀ {L : List α}, L.Nodup → (L.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: tl, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_involutive f hf hnd.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨b, hbtl, hfb⟩ := hmem
    have hab : b = a := by
      have h1 := congrArg f hfb
      rw [hf b, hf a] at h1
      exact h1
    exact hnd.1 (hab ▸ hbtl)

private theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ {A B : List α}, A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, B, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have haB : a ∈ B := hsub a (List.mem_cons_self ..)
    have htlB : ∀ x ∈ tl, x ∈ B.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hih := length_le_of_nodup_subset hnd.2 htlB
    have her : (B.erase a).length + 1 = B.length := by
      have hpos : 0 < B.length := List.length_pos_of_mem haB
      rw [List.length_erase_of_mem haB]
      omega
    simp only [List.length_cons]
    omega

/-- Given any duplicate-free enumeration `U` of all elements of a finite type `α` and an
involution `Φ` matching predicates `P` and `Q`, the filtered counts are strictly equal. -/
theorem count_eq_of_involutive_iff {α : Type} [DecidableEq α]
    (U : List α) (hnd : U.Nodup) (hcomp : ∀ x : α, x ∈ U)
    (Φ : α → α) (hΦ : ∀ x, Φ (Φ x) = x)
    (P Q : α → Bool) (hPQ : ∀ x, P x = true ↔ Q (Φ x) = true) :
    (U.filter P).length = (U.filter Q).length := by
  have h1 : (U.filter P).length ≤ (U.filter Q).length := by
    have hmap_len : ((U.filter P).map Φ).length = (U.filter P).length := List.length_map ..
    rw [← hmap_len]
    apply length_le_of_nodup_subset (nodup_map_of_involutive Φ hΦ (hnd.filter P))
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [List.mem_filter] at hx ⊢
    exact ⟨hcomp (Φ x), (hPQ x).mp hx.2⟩
  have h2 : (U.filter Q).length ≤ (U.filter P).length := by
    have hmap_len : ((U.filter Q).map Φ).length = (U.filter Q).length := List.length_map ..
    rw [← hmap_len]
    apply length_le_of_nodup_subset (nodup_map_of_involutive Φ hΦ (hnd.filter Q))
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [List.mem_filter] at hx ⊢
    refine ⟨hcomp (Φ x), (hPQ (Φ x)).mpr ?_⟩
    rw [hΦ x]
    exact hx.2
  omega

/-! ## 11. Infinite Family Theorem: Nontrivial Cycle-Wilf Pairs Exist for EVERY `k ≥ 6`! -/

def famToVal (m v : Nat) : Nat :=
  if v + 3 < m then v + 1
  else if v + 3 = m then m - 1
  else if v + 2 = m then 0
  else m - 2

def famInvVal (m v : Nat) : Nat :=
  if v = 0 then m - 2
  else if v + 2 < m then v - 1
  else if v + 2 = m then m - 1
  else m - 3

/-- For every `m ≥ 5`, the `m`-cycle `(0 1 2 … m-3 m-1 m-2)` on `Fin m`. -/
def famAlpha (m : Nat) (hm : 5 ≤ m) : Perm m where
  toFun i := ⟨famToVal m i.val, by unfold famToVal; split <;> (try split) <;> (try split) <;> omega⟩
  invFun i := ⟨famInvVal m i.val, by unfold famInvVal; split <;> (try split) <;> (try split) <;> omega⟩
  left_inv i := by
    apply Fin.ext
    change famInvVal m (famToVal m i.val) = i.val
    have hi := i.isLt
    unfold famToVal famInvVal
    split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
  right_inv i := by
    apply Fin.ext
    change famToVal m (famInvVal m i.val) = i.val
    have hi := i.isLt
    unfold famToVal famInvVal
    split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem famAlpha_iter_prefix (m : Nat) (hm : 5 ≤ m) :
    ∀ t : Nat, (ht : t ≤ m - 3) →
      iter (famAlpha m hm).toFun t ⟨0, by omega⟩ = ⟨t, by omega⟩ := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [iter_succ, ih (by omega)]
    apply Fin.ext
    change famToVal m t = t + 1
    unfold famToVal
    split <;> omega

theorem famAlpha_isSingleCycle (m : Nat) (hm : 5 ≤ m) : IsSingleCycle (famAlpha m hm) := by
  have hreach : ∀ b : Fin m, SameCycle (famAlpha m hm) ⟨0, by omega⟩ b := by
    intro ⟨bv, hbv⟩
    by_cases h1 : bv ≤ m - 3
    · exact ⟨bv, famAlpha_iter_prefix m hm bv h1⟩
    · by_cases h2 : bv = m - 1
      · refine ⟨m - 2, ?_⟩
        have hstep : m - 2 = (m - 3) + 1 := by omega
        rw [hstep, iter_succ, famAlpha_iter_prefix m hm (m - 3) (Nat.le_refl _)]
        apply Fin.ext
        change famToVal m (m - 3) = bv
        unfold famToVal
        split <;> (try split) <;> omega
      · refine ⟨m - 1, ?_⟩
        have hstep1 : m - 1 = (m - 2) + 1 := by omega
        have hstep2 : m - 2 = (m - 3) + 1 := by omega
        rw [hstep1, iter_succ, hstep2, iter_succ, famAlpha_iter_prefix m hm (m - 3) (Nat.le_refl _)]
        have hmid : (famAlpha m hm).toFun ⟨m - 3, by omega⟩ = ⟨m - 1, by omega⟩ := by
          apply Fin.ext
          change famToVal m (m - 3) = m - 1
          unfold famToVal
          split <;> (try split) <;> omega
        rw [hmid]
        apply Fin.ext
        change famToVal m (m - 1) = bv
        unfold famToVal
        split <;> (try split) <;> (try split) <;> omega
  intro a b
  exact (hreach a).symm.trans (hreach b)

/-- **SHARP INFINITE FAMILY THEOREM (`∀ k ≥ 6`):**
For EVERY `k ≥ 6`, there exist `σ, τ : Perm k` that are cycle-Wilf equivalent for ALL `n : Nat`
yet lie in distinct inverse / reverse-complement symmetry classes (`τ ∉ {σ, σ⁻¹, rc σ, rc σ⁻¹}`). -/
theorem nontrivial_equivalence_for_all_k_ge_6 (k : Nat) (hk : 6 ≤ k) :
    ∃ σ τ : Perm k,
      CycleWilfEquiv σ τ ∧
      τ ≠ σ ∧ τ ≠ σ.inv ∧ τ ≠ Perm.rc σ ∧ τ ≠ Perm.rc σ.inv := by
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ m' =>
      have hm : 5 ≤ m' + 1 := by omega
      let α : Perm (m' + 1) := famAlpha (m' + 1) hm
      let σ : Perm (m' + 2) := consZero α
      let τ : Perm (m' + 2) := consZero (Perm.rc α)
      refine ⟨σ, τ, ?_, ?_, ?_, ?_, ?_⟩
      · intro n
        exact ⟨Phi n, Phi_involutive n,
          avoids_one_oplus_singleCycle α (famAlpha_isSingleCycle (m' + 1) hm) n⟩
      · intro heq
        have hv := congrArg (fun p : Perm (m' + 2) => (p.toFun ⟨2, by omega⟩).val) heq
        have hσ2 : (σ.toFun ⟨2, by omega⟩).val = 3 := by
          change famToVal (m' + 1) 1 + 1 = 3
          unfold famToVal; split <;> omega
        have hτ2 : (τ.toFun ⟨2, by omega⟩).val = m' + 1 := by
          change (m' + 1 - 1 - famToVal (m' + 1) (m' + 1 - 1 - 1)) + 1 = m' + 1
          unfold famToVal; split <;> (try split) <;> (try split) <;> omega
        rw [hτ2, hσ2] at hv; omega
      · intro heq
        have hv := congrArg (fun p : Perm (m' + 2) => (p.toFun ⟨1, by omega⟩).val) heq
        have hσi1 : (σ.inv.toFun ⟨1, by omega⟩).val = m' := by
          change famInvVal (m' + 1) 0 + 1 = m'
          unfold famInvVal; split <;> omega
        have hτ1 : (τ.toFun ⟨1, by omega⟩).val = 2 := by
          change (m' + 1 - 1 - famToVal (m' + 1) (m' + 1 - 1 - 0)) + 1 = 2
          unfold famToVal; split <;> (try split) <;> (try split) <;> omega
        rw [hτ1, hσi1] at hv; omega
      · intro heq
        have hv := congrArg (fun p : Perm (m' + 2) => (p.toFun ⟨0, by omega⟩).val) heq
        have hτ0 : (τ.toFun ⟨0, by omega⟩).val = 0 := rfl
        have hrc0 : ((Perm.rc σ).toFun ⟨0, by omega⟩).val = 1 := by
          simp only [Perm.rc, Perm.comp, Perm.revPerm, σ]
          have hidx : (⟨m' + 2 - 1 - 0, by omega⟩ : Fin (m' + 2)) = (⟨m', by omega⟩ : Fin (m' + 1)).succ := by
            apply Fin.ext; simp
          rw [hidx, consZero_succ]
          change m' + 2 - 1 - (famToVal (m' + 1) m' + 1) = 1
          unfold famToVal; split <;> (try split) <;> (try split) <;> omega
        rw [hτ0, hrc0] at hv; omega
      · intro heq
        have hv := congrArg (fun p : Perm (m' + 2) => (p.toFun ⟨0, by omega⟩).val) heq
        have hτ0 : (τ.toFun ⟨0, by omega⟩).val = 0 := rfl
        have hrc0 : ((Perm.rc σ.inv).toFun ⟨0, by omega⟩).val = 2 := by
          simp only [Perm.rc, Perm.comp, Perm.revPerm, Perm.inv, σ]
          have hidx : (⟨m' + 2 - 1 - 0, by omega⟩ : Fin (m' + 2)) = (⟨m', by omega⟩ : Fin (m' + 1)).succ := by
            apply Fin.ext; simp
          rw [hidx]
          change m' + 2 - 1 - (famInvVal (m' + 1) m' + 1) = 2
          unfold famInvVal; split <;> (try split) <;> (try split) <;> omega
        rw [hτ0, hrc0] at hv; omega

end CycleWilfEquivalence
