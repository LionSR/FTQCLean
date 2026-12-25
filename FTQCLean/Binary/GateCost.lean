/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# The size of Boolean circuits

A bit that depends on `a : α` is a function `α → ZMod 2`. `Cost I F n` says that all bits in `F` can
be computed from the bits in `I` and the constants with at most `n` gates. A gate computes any
function of two bits that were computed before, and every bit may be used any number of times. So
`n` bounds the size of a Boolean circuit of fan-in two and unbounded fan-out. The circuit may
depend on all parameters other than `a`.

* `Cost.trans`, `Cost.union`, `Cost.biUnion`, `Cost.chain`: composition of circuits.
* `Cost.sum`, `Cost.exists`: sums and disjunctions of many bits.
* `Cost.any`: every function of `n` bits needs at most `2^n (2n + 2)` gates.
-/

open Finset

/-- Bits that depend on `a`. -/
abbrev BitFn (α : Type*) : Type _ := α → ZMod 2

/-- `Built I n S`: the bits `S` are the inputs, the constants and the results of `n` gates. -/
inductive Built {α : Type*} (I : Set (BitFn α)) : ℕ → Set (BitFn α) → Prop
  | start : Built I 0 (I ∪ {0, 1})
  | gate {n : ℕ} {S : Set (BitFn α)} (op : ZMod 2 → ZMod 2 → ZMod 2) {f g : BitFn α} :
      Built I n S → f ∈ S → g ∈ S → Built I (n + 1) (insert (fun a => op (f a) (g a)) S)

/-- The bits `F` can be computed from the bits `I` with at most `n` gates. -/
def Cost {α : Type*} (I F : Set (BitFn α)) (n : ℕ) : Prop :=
  ∃ m ≤ n, ∃ S, Built I m S ∧ F ⊆ S

variable {α β ι : Type*} {I J F G : Set (BitFn α)} {m n : ℕ}

theorem Built.subset {S : Set (BitFn α)} (h : Built I n S) : I ∪ {0, 1} ⊆ S := by
  induction h with
  | start => exact subset_rfl
  | gate _ _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

/-- A circuit continues another one. -/
theorem Built.append {S S' : Set (BitFn α)} (h : Built I m S) (hJ : J ⊆ S) (h' : Built J n S') :
    ∃ S'', Built I (m + n) S'' ∧ S ⊆ S'' ∧ S' ⊆ S'' := by
  induction h' with
  | start => exact ⟨S, h, subset_rfl, Set.union_subset hJ
      (Set.subset_union_right.trans h.subset)⟩
  | gate op _ hf hg ih =>
    obtain ⟨S'', h1, h2, h3⟩ := ih
    exact ⟨_, .gate op h1 (h3 hf) (h3 hg), h2.trans (Set.subset_insert _ _),
      Set.insert_subset_insert h3⟩

namespace Cost

theorem of_subset (h : F ⊆ I) : Cost I F n :=
  ⟨0, Nat.zero_le _, _, .start, h.trans Set.subset_union_left⟩

theorem mono (h : Cost I F m) (hmn : m ≤ n) (hG : G ⊆ F) : Cost I G n := by
  obtain ⟨k, hk, S, h1, h2⟩ := h
  exact ⟨k, hk.trans hmn, S, h1, hG.trans h2⟩

theorem trans (h : Cost I F m) (h' : Cost (I ∪ F) G n) : Cost I (F ∪ G) (m + n) := by
  obtain ⟨k, hk, S, h1, h2⟩ := h
  obtain ⟨k', hk', S', h1', h2'⟩ := h'
  obtain ⟨S'', h3, h4, h5⟩ := h1.append
    (Set.union_subset (Set.subset_union_left.trans h1.subset) h2) h1'
  exact ⟨k + k', by omega, S'', h3, Set.union_subset (h2.trans h4) (h2'.trans h5)⟩

theorem mono_left (h : Cost I F n) (hJ : I ⊆ J) : Cost J F n := by
  obtain ⟨k, hk, S, h1, h2⟩ := h
  obtain ⟨S'', h3, -, h5⟩ := (Built.start (I := J)).append
    (hJ.trans Set.subset_union_left) h1
  exact ⟨k, hk, S'', by rwa [Nat.zero_add] at h3, h2.trans h5⟩

theorem union (h : Cost I F m) (h' : Cost I G n) : Cost I (F ∪ G) (m + n) :=
  h.trans (h'.mono_left Set.subset_union_left)

/-- Compute `F` first and then `G` from it. -/
theorem comp (h : Cost I F m) (h' : Cost (I ∪ F) G n) : Cost I G (m + n) :=
  (h.trans h').mono le_rfl Set.subset_union_right

theorem biUnion (s : Finset ι) {F : ι → Set (BitFn α)} (h : ∀ i ∈ s, Cost I (F i) n) :
    Cost I (⋃ i ∈ s, F i) (#s * n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_subset (by simp)
  | insert i s hi ih =>
    have h1 := (ih fun j hj => h j (mem_insert_of_mem hj)).union (h i (mem_insert_self i s))
    rw [card_insert_of_notMem hi, add_mul, one_mul]
    refine h1.mono le_rfl fun f hf => ?_
    simp only [Set.mem_iUnion, mem_insert, exists_prop, Set.mem_union] at hf ⊢
    obtain ⟨j, rfl | hj, hf⟩ := hf
    · exact Or.inr hf
    · exact Or.inl ⟨j, hj, hf⟩

/-- One bit for every element of a finite set. -/
theorem family (s : Finset ι) {f : ι → BitFn α} (h : ∀ i ∈ s, Cost I {f i} n) :
    Cost I (f '' s) (#s * n) := by
  refine (biUnion s h).mono le_rfl ?_
  rintro _ ⟨i, hi, rfl⟩
  exact Set.mem_biUnion hi rfl

/-- A computation in `n` rounds, each of which uses the results of the round before. -/
theorem chain {S : ℕ → Set (BitFn α)} {c₀ c : ℕ} (h0 : Cost I (S 0) c₀) (n : ℕ)
    (h : ∀ k < n, Cost (I ∪ S k) (S (k + 1)) c) : Cost I (⋃ k ≤ n, S k) (c₀ + n * c) := by
  induction n with
  | zero => exact h0.mono (by omega) (by simp)
  | succ n ih =>
    have h1 := ih fun k hk => h k (by omega)
    have hsub : S n ⊆ ⋃ k ≤ n, S k := fun f hf => by
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨n, le_rfl, hf⟩
    have h2 := h1.trans ((h n (Nat.lt_succ_self n)).mono_left (Set.union_subset_union_right I hsub))
    refine h2.mono (by rw [add_mul, one_mul]; omega) fun f hf => ?_
    simp only [Set.mem_iUnion, exists_prop, Set.mem_union] at hf ⊢
    obtain ⟨k, hk, hf⟩ := hf
    rcases Nat.lt_or_ge n k with h3 | h3
    · obtain rfl : k = n + 1 := by omega
      exact Or.inr hf
    · exact Or.inl ⟨k, h3, hf⟩

/-- The same circuit for inputs that are functions of `b : β`. -/
theorem pull (h : Cost I F n) (φ : β → α) :
    Cost ((fun f b => f (φ b)) '' I) ((fun f b => f (φ b)) '' F) n := by
  obtain ⟨k, hk, S, h1, h2⟩ := h
  have key : ∃ S', Built ((fun f b => f (φ b)) '' I) k S' ∧ (fun f b => f (φ b)) '' S ⊆ S' := by
    clear hk h2
    induction h1 with
    | start =>
      refine ⟨_, .start, ?_⟩
      rintro _ ⟨f, hf | hf, rfl⟩
      · exact Or.inl ⟨f, hf, rfl⟩
      · rcases hf with rfl | hf
        · exact Or.inr (Or.inl rfl)
        · rw [Set.mem_singleton_iff.1 hf]; exact Or.inr (Or.inr rfl)
    | gate op _ hf hg ih =>
      obtain ⟨S', h3, h4⟩ := ih
      refine ⟨_, .gate op h3 (h4 ⟨_, hf, rfl⟩) (h4 ⟨_, hg, rfl⟩), ?_⟩
      rw [Set.image_insert_eq]
      exact Set.insert_subset_insert h4
  obtain ⟨S', h3, h4⟩ := key
  exact ⟨k, hk, S', h3, (Set.image_mono h2).trans h4⟩

/-! ### Single gates -/

theorem op₂ (op : ZMod 2 → ZMod 2 → ZMod 2) {f g : BitFn α} (hf : Cost I {f} m)
    (hg : Cost I {g} n) : Cost I {fun a => op (f a) (g a)} (m + n + 1) := by
  refine (hf.union hg).comp ⟨1, le_rfl, _, .gate op .start (f := f) (g := g) ?_ ?_, ?_⟩
  · exact Or.inl (Or.inr (Or.inl rfl))
  · exact Or.inl (Or.inr (Or.inr rfl))
  · exact Set.singleton_subset_iff.2 (Set.mem_insert _ _)

theorem of_mem {f : BitFn α} (h : f ∈ I) : Cost I {f} n := of_subset (Set.singleton_subset_iff.2 h)

theorem zero : Cost I {fun _ => 0} n :=
  ⟨0, Nat.zero_le _, _, .start, Set.singleton_subset_iff.2 (Or.inr (Or.inl rfl))⟩

theorem one : Cost I {fun _ => 1} n :=
  ⟨0, Nat.zero_le _, _, .start, Set.singleton_subset_iff.2 (Or.inr (Or.inr rfl))⟩

theorem const (c : ZMod 2) : Cost I {fun _ => c} n := by
  fin_cases c
  · exact zero
  · exact one

theorem op₁ (op : ZMod 2 → ZMod 2) {f : BitFn α} (hf : Cost I {f} m) :
    Cost I {fun a => op (f a)} (m + 1) :=
  (hf.op₂ (fun x _ => op x) (n := 0) zero).mono (by omega) subset_rfl

/-- The sum of many bits. -/
theorem sum (s : Finset ι) {f : ι → BitFn α} (h : ∀ i ∈ s, Cost I {f i} n) :
    Cost I {fun a => ∑ i ∈ s, f i a} (#s * (n + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (I := I) (n := 0)
  | insert i s hi ih =>
    have h1 := (h i (mem_insert_self i s)).op₂ (· + ·)
      (ih fun j hj => h j (mem_insert_of_mem hj))
    simp only [sum_insert hi]
    exact h1.mono (by rw [card_insert_of_notMem hi, add_mul, one_mul]; omega) subset_rfl

/-- The constant zero may be used as an input. -/
theorem of_insert_zero (h : Cost (I ∪ {fun _ => 0}) F n) : Cost I F n :=
  ((zero (n := 0)).comp h).mono (by omega) subset_rfl

/-- A sum with at most one term that does not vanish for a reason that does not depend on `a`. -/
theorem sum_unique (s : Finset ι) (p : ι → Prop) [DecidablePred p] {f : ι → BitFn α}
    (hp : ∀ i ∈ s, ∀ j ∈ s, p i → p j → i = j) (h : ∀ i ∈ s, p i → Cost I {f i} n) :
    Cost I {fun a => ∑ i ∈ s, if p i then f i a else 0} n := by
  by_cases hex : ∃ i ∈ s, p i
  · obtain ⟨i, hi, hpi⟩ := hex
    refine (h i hi hpi).mono le_rfl (subset_of_eq ?_)
    congr 1
    funext a
    rw [sum_eq_single_of_mem i hi fun j hj hne => ?_]
    · exact ite_eq_left hpi
    · exact ite_eq_right fun hpj => hne (hp j hj i hi hpj hpi)
  · refine zero.mono le_rfl (subset_of_eq ?_)
    congr 1
    funext a
    exact sum_eq_zero fun i hi => ite_eq_right fun hpi => hex ⟨i, hi, hpi⟩

end Cost

/-! ### Propositions as bits -/

open Classical in
/-- The bit of a proposition. -/
noncomputable def bit (p : Prop) : ZMod 2 := if p then 1 else 0

theorem bit_true {p : Prop} (h : p) : bit p = 1 := by unfold bit; exact ite_eq_left h

theorem bit_false {p : Prop} (h : ¬ p) : bit p = 0 := by unfold bit; exact ite_eq_right h

theorem bit_eq_one {p : Prop} : bit p = 1 ↔ p := by
  by_cases h : p
  · exact ⟨fun _ => h, bit_true⟩
  · rw [bit_false h]; exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩

theorem bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
  by_cases h : p <;> by_cases h' : q <;> simp [bit, h, h']

theorem bit_not (p : Prop) : bit (¬ p) = 1 + bit p := by
  by_cases h : p
  · rw [bit_true h, bit_false (not_not.2 h)]; decide
  · rw [bit_false h, bit_true h]; decide

theorem bit_or (p q : Prop) : bit (p ∨ q) = bit p + bit q + bit p * bit q := by
  by_cases h : p
  · rw [bit_true (Or.inl h), bit_true h, one_mul, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · rw [bit_false h, zero_add, zero_mul, add_zero, or_iff_right h]

theorem bit_eq (x : ZMod 2) : bit (x = 1) = x := by
  have h0 : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
  by_cases h : x = 1
  · rw [bit_true h, h]
  · rw [bit_false h, h0 x h]

namespace Cost

theorem and {p q : α → Prop} (hp : Cost I {fun a => bit (p a)} m)
    (hq : Cost I {fun a => bit (q a)} n) : Cost I {fun a => bit (p a ∧ q a)} (m + n + 1) := by
  simp only [bit_and]; exact hp.op₂ (· * ·) hq

theorem or {p q : α → Prop} (hp : Cost I {fun a => bit (p a)} m)
    (hq : Cost I {fun a => bit (q a)} n) : Cost I {fun a => bit (p a ∨ q a)} (m + n + 1) := by
  simp only [bit_or]; exact hp.op₂ (fun x y => x + y + x * y) hq

theorem not {p : α → Prop} (hp : Cost I {fun a => bit (p a)} m) :
    Cost I {fun a => bit (¬ p a)} (m + 1) := by
  simp only [bit_not]; exact hp.op₁ (1 + ·)

/-- The disjunction of many bits. -/
theorem «exists» (s : Finset ι) {p : ι → α → Prop}
    (h : ∀ i ∈ s, Cost I {fun a => bit (p i a)} n) :
    Cost I {fun a => bit (∃ i ∈ s, p i a)} (#s * (n + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [bit_false] using zero (I := I) (n := 0)
  | insert i s hi ih =>
    have h1 := (h i (mem_insert_self i s)).or (ih fun j hj => h j (mem_insert_of_mem hj))
    simp only [exists_mem_insert]
    exact h1.mono (by rw [card_insert_of_notMem hi, add_mul, one_mul]; omega) subset_rfl

/-- **Every function of few bits**: at most `2^n (2n + 2)` gates for `n` bits. -/
theorem any (s : Finset ι) (f : ι → BitFn α) (hf : ∀ i ∈ s, f i ∈ I)
    (F : (s → ZMod 2) → ZMod 2) :
    Cost I {fun a => F fun i => f i a} (2 ^ #s * (2 * #s + 2)) := by
  classical
  have hcard : #(univ : Finset (s → ZMod 2)) = 2 ^ #s := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe]
  -- the pattern of the bits
  have h1 : ∀ p : s → ZMod 2,
      Cost I {fun a => bit (¬ ∃ i ∈ s.attach, f i a ≠ p i) * F p} (2 * #s + 1) := by
    intro p
    have h2 : Cost I {fun a => bit (∃ i ∈ s.attach, f i a ≠ p i)} (#s.attach * (1 + 1)) :=
      Cost.exists _ fun i _ => (of_mem (n := 0) (hf i i.property)).op₁ fun x => bit (x ≠ p i)
    refine (h2.op₁ fun x => (1 + x) * F p).mono (by rw [card_attach]; omega) ?_
    refine subset_of_eq ?_
    simp only [bit_not]
  have h3 := sum univ fun p _ => h1 p
  rw [hcard] at h3
  refine h3.mono le_rfl (subset_of_eq ?_)
  congr 1
  funext a
  rw [sum_eq_single_of_mem (fun i : s => f i a) (mem_univ _) fun p _ hp => ?_]
  · rw [bit_true (by simp), one_mul]
  · rw [bit_false, zero_mul]
    rw [not_not]
    by_contra hno
    push Not at hno
    exact hp (funext fun i => (hno i (mem_attach _ _)).symm)

end Cost
