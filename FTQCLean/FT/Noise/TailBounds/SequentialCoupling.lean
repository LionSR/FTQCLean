/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.TailBounds.OrderedConflicts

/-!
# Coupling two independent-flag marginals along ordered windows

The first configuration is A. Sweep the second configuration C from
left to right. At position j, compute the conditional probability s that
A misses the conflict set N j. If it does, fire the flag with probability
p/s. Otherwise do not fire. This keeps the conditional firing probability
equal to p given the entire C prefix. The crucial point is to prove
s ≥ 1 − Dp ≥ p uniformly in that prefix.

The density below is relative to the product of the two independent
Bernoulli laws. Fresh coordinates remain independent after conditioning
on all tests so far. This gives the exact recursion for s.
-/

open Finset

namespace OrderedConflicts

variable {α : Type*} [Fintype α] [DecidableEq α] {n D k : ℕ}
  {N : Fin n → Finset α} {p : ℝ}

/-- Maximum conditional firing probability given A and earlier tests. -/
noncomputable def cap (D : ℕ) (p : ℝ) : ℝ := p / (1 - D * p)

/-- A homogeneous rate covered by the ordered-window construction. -/
structure Rates (D : ℕ) (p : ℝ) : Prop where
  pos : 0 ≤ p
  lt : p < 1
  small : (D + 1 : ℝ) * p ≤ 1

theorem Rates.denom (h : Rates D p) : 0 < 1 - D * p := by
  rcases h.pos.eq_or_lt with he | he
  · simp [← he]
  linarith [h.small]

theorem Rates.upper (h : Rates D p) : cap D p ≤ 1 := by
  rw [cap, div_le_iff₀ h.denom]
  linarith [h.small]

theorem Rates.lower (h : Rates D p) : p ≤ cap D p := by
  rw [cap, le_div_iff₀ h.denom]
  exact mul_le_of_le_one_right h.pos (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) h.pos))

theorem Rates.strict (h : Rates D p) (hs : (D + 1 : ℝ) * p < 1) : cap D p < 1 := by
  rw [cap, div_lt_iff₀ h.denom]
  linarith

private structure Prefix (N : Fin n → Finset α) (D : ℕ) (p : ℝ) (k : ℕ) where
  f : Finset α → Finset (Fin n) → ℝ
  nonneg : ∀ A C, 0 ≤ f A C
  left : ∀ C, avg p (fun A => f A C) = 1
  right : ∀ A, avg p (f A) = 1
  safe : ∀ A C, f A C ≠ 0 → ∀ j ∈ C, j.val < k → Disjoint (N j) A
  avoid : ∀ A (T : Finset (Fin n)), (1 - cap D p) ^ T.card ≤ avg p (cut T (f A))
  first : ∀ a, (∀ l : Fin n, l.val < k → a ∉ N l) → ∀ C, Fresh a (fun A => f A C)
  second : ∀ l : Fin n, k ≤ l.val → ∀ A, Fresh l (f A)
  reserve : ∀ i : Fin n, k ≤ i.val → ∀ C, Availability p (N i).card (D + k - i.val)
    (avg p (cut (N i) fun A => f A C))

namespace Prefix

private def start (N : Fin n → Finset α) (r : Rates D p) : Prefix N D p 0 where
  f _ _ := 1
  nonneg _ _ := zero_le_one
  left _ := avg_one p
  right _ := avg_one p
  safe _ _ _ _ _ hj := False.elim (Nat.not_lt_zero _ hj)
  avoid A T := by
    rw [avg_cut_of_fresh _ _ _ (fun _ _ _ => rfl), avg_one, mul_one]
    exact pow_le_pow_left₀ (sub_nonneg.2 r.upper) (sub_le_sub_left r.lower _) _
  first _ _ _ _ := rfl
  second _ _ _ _ := rfl
  reserve i _ _ := by
    rw [avg_cut_of_fresh _ _ _ (fun _ _ _ => rfl), avg_one, mul_one]
    exact Availability.initial r.pos r.lt le_rfl _

variable (x : Prefix N D p k)

private noncomputable def fire (j : Fin n) (A : Finset α) (C : Finset (Fin n)) : ℝ :=
  clear p (N j) (fun B => x.f B C) A

private noncomputable def step (j : Fin n) (A : Finset α) :=
  split p j (x.f A) (x.fire j A)

private theorem fire_second {l : Fin n} (hl : k ≤ l.val) (j : Fin n) (A : Finset α) :
    Fresh l (x.fire j A) := by
  intro C
  unfold fire
  exact congrArg (fun f => clear p (N j) f A) (funext fun B => x.second l hl B C)

private theorem fire_first {a : α} (h : ∀ l : Fin n, l.val < k → a ∉ N l)
    {j : Fin n} (hj : a ∉ N j) (C : Finset (Fin n)) :
    Fresh a (fun A => x.fire j A C) := by
  intro A
  exact congrArg (· / _) ((x.first a h C).cut_of_notMem hj A)

variable (w : Windows N D) (r : Rates D p) {j : Fin n} (hj : j.val = k)

include w r hj in
private theorem available (C : Finset (Fin n)) :
    1 - D * p ≤ avg p (cut (N j) fun A => x.f A C) := by
  have h := x.reserve j hj.ge C
  rw [hj, Nat.add_sub_cancel] at h
  apply h.at_test r.pos r.lt r.denom.le
  simpa using w.overlap (le_refl j)

include w r hj in
private theorem fire_le (A : Finset α) (C : Finset (Fin n)) :
    p * x.fire j A C ≤ cap D p * x.f A C := by
  have hs := x.available w r hj C
  unfold fire clear cut cap
  split_ifs
  · rw [← mul_div_assoc, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_nonneg r.pos (x.nonneg A C)) r.denom hs
  · rw [zero_div, mul_zero]
    exact mul_nonneg (div_nonneg r.pos r.denom.le) (x.nonneg A C)

include w r hj in
private theorem step_left (C : Finset (Fin n)) :
    avg p (fun A => x.step j A C) = 1 := by
  have h : avg p (fun A => x.fire j A C) = 1 :=
    avg_clear (r.denom.trans_le (x.available w r hj C))
  by_cases hc : j ∈ C
  · simpa only [step, split, hc, ite_true] using h
  have he := avg_cut_else p (fun A => x.f A C) (fun A => x.fire j A C) ∅
  have hc' (f : Finset α → ℝ) : cut ∅ f = f := by ext; simp [cut]
  rw [hc', hc', hc', x.left, h, mul_one, div_self (sub_pos.2 r.lt).ne'] at he
  simpa only [step, split, hc, ite_false] using he

include r hj in
private theorem step_right (A : Finset α) : avg p (x.step j A) = 1 := by
  have h := avg_cut_split r.lt (x.second j hj.ge A) (x.fire_second hj.ge j A) ∅
  have hc (f : Finset (Fin n) → ℝ) : cut ∅ f = f := by ext; simp [cut]
  simpa only [hc, notMem_empty, ite_false, x.right, step] using h

include w r hj in
private theorem step_nonneg (A : Finset α) (C : Finset (Fin n)) : 0 ≤ x.step j A C := by
  unfold step split
  split_ifs
  · exact div_nonneg (ite_nonneg (x.nonneg A C) le_rfl)
      (r.denom.le.trans (x.available w r hj C))
  exact div_nonneg (sub_nonneg.2 ((x.fire_le w r hj A C).trans
    (mul_le_of_le_one_left (x.nonneg A C) r.upper))) (sub_nonneg.2 r.lt.le)

include w r hj in
private theorem step_avoid (A : Finset α) (T : Finset (Fin n)) :
    (1 - cap D p) ^ T.card ≤ avg p (cut T (x.step j A)) := by
  unfold step
  rw [avg_cut_split r.lt (x.second j hj.ge A) (x.fire_second hj.ge j A)]
  split_ifs with ha
  · have he : p * avg p (cut (T.erase j) (x.fire j A)) ≤
        cap D p * avg p (cut (T.erase j) (x.f A)) := by
      simp only [avg, mul_sum]
      refine sum_le_sum fun C _ => ?_
      rw [mul_left_comm p, mul_left_comm (cap D p)]
      refine mul_le_mul_of_nonneg_left ?_
        (faultWeight_nonneg (fun _ => r.pos) (fun _ => r.lt.le) C)
      unfold cut
      split_ifs
      · exact x.fire_le w r hj A C
      · simp
    rw [← card_erase_add_one ha, pow_succ]
    refine (mul_le_mul_of_nonneg_right (x.avoid A (T.erase j))
      (sub_nonneg.2 r.upper)).trans ?_
    linarith only [he]
  exact x.avoid A T

include w r hj in
private theorem step_reserve (i : Fin n) (hi : k + 1 ≤ i.val) (C : Finset (Fin n)) :
    Availability p (N i).card (D + (k + 1) - i.val)
      (avg p (cut (N i) fun A => x.step j A C)) := by
  have hj' : j ≤ i := by omega
  have hf : ∀ a ∈ N i \ N j, Fresh a (fun A => x.f A C) := by
    intro a ha
    refine x.first a (fun l hl hal => ?_) C
    exact (mem_sdiff.1 ha).2
      (w.interval (by omega : l ≤ j) hj' (mem_inter.2 ⟨hal, (mem_sdiff.1 ha).1⟩))
  have he : avg p (cut (N i) fun A => x.fire j A C) = (1 - p) ^ #(N i \ N j) :=
    avg_cut_clear (r.denom.trans_le (x.available w r hj C)) hf
  by_cases hc : j ∈ C
  · simp only [step, split, hc, ite_true, he]
    exact Availability.initial r.pos r.lt (card_le_card sdiff_subset) _
  simp only [step, split, hc, ite_false]
  rw [avg_cut_else, he]
  refine (x.reserve i (by omega) C).update r.pos r.lt ?_ (by omega)
  have h := w.overlap hj'
  have := card_sdiff_add_card_inter (N i) (N j)
  omega

include hj in
private theorem step_safe (A : Finset α) (C : Finset (Fin n)) (h : x.step j A C ≠ 0)
    (l : Fin n) (hl : l ∈ C) (hval : l.val < k + 1) : Disjoint (N l) A := by
  by_cases he : l = j
  · subst l
    by_contra h₀
    exact h (by simp [step, split, hl, fire, clear, cut, h₀])
  apply x.safe A C _ l hl (by omega)
  intro hz
  exact h (by simp [step, split, fire, clear, cut, hz])

include hj in
private theorem step_first (a : α) (h : ∀ l : Fin n, l.val < k + 1 → a ∉ N l)
    (C : Finset (Fin n)) : Fresh a (fun A => x.step j A C) := by
  have h₀ : ∀ l : Fin n, l.val < k → a ∉ N l := fun l hl => h l (by omega)
  intro A
  simp only [step, split, x.first a h₀ C A, x.fire_first h₀ (h j (by omega)) C A]

include hj in
private theorem step_second (l : Fin n) (hl : k + 1 ≤ l.val) (A : Finset α) :
    Fresh l (x.step j A) := by
  have h : k ≤ l.val := by omega
  intro C
  simp only [step, split, x.second l h A C, x.fire_second h j A C, mem_insert,
    show j ≠ l by omega, false_or]

private noncomputable def advance (j : Fin n) (hj : j.val = k)
    (w : Windows N D) (r : Rates D p) : Prefix N D p (k + 1) where
  f := x.step j
  nonneg := x.step_nonneg w r hj
  left := x.step_left w r hj
  right := x.step_right r hj
  safe := x.step_safe hj
  avoid := x.step_avoid w r hj
  first := x.step_first hj
  second := x.step_second hj
  reserve := x.step_reserve w r hj

private theorem exists_prefix (w : Windows N D) (r : Rates D p) (hk : k ≤ n) :
    Nonempty (Prefix N D p k) := by
  induction k with
  | zero => exact ⟨start N r⟩
  | succ k ih =>
    obtain ⟨x⟩ := ih (by omega)
    exact ⟨x.advance ⟨k, hk⟩ rfl w r⟩

end Prefix

/-- Two product laws with no cross-copy conflicts. Even when the
entire first copy A is known, any fixed set T remains clear in the
second copy with probability at least (1 − cap D p)^|T|. -/
structure Law (N : Fin n → Finset α) (D : ℕ) (p : ℝ) where
  mass : Finset α → Finset (Fin n) → ℝ
  nonneg : ∀ A C, 0 ≤ mass A C
  left : ∀ A, ∑ C, mass A C = faultWeight (fun _ => p) A
  right : ∀ C, ∑ A, mass A C = faultWeight (fun _ => p) C
  safe : ∀ A C, mass A C ≠ 0 → ∀ j ∈ C, Disjoint (N j) A
  avoid : ∀ A (T : Finset (Fin n)),
    (1 - cap D p) ^ T.card * faultWeight (fun _ => p) A ≤
      ∑ C with Disjoint T C, mass A C

/-- **Ordered-window coupling.** It suffices that p ≤ 1/(D+1), even
at equality. For D = 2w − 1 this is the trigger rate 1/(2w) for
overlapping length-w loss windows on a line. -/
theorem exists_law (w : Windows N D) (hp : 0 ≤ p) (hp' : p < 1)
    (h : (D + 1 : ℝ) * p ≤ 1) : Nonempty (Law N D p) := by
  obtain ⟨x⟩ := Prefix.exists_prefix w ⟨hp, hp', h⟩ (le_refl n)
  have hA (A : Finset α) : 0 ≤ faultWeight (fun _ => p) A :=
    faultWeight_nonneg (fun _ => hp) (fun _ => hp'.le) A
  have hC (C : Finset (Fin n)) : 0 ≤ faultWeight (fun _ => p) C :=
    faultWeight_nonneg (fun _ => hp) (fun _ => hp'.le) C
  refine ⟨⟨fun A C => faultWeight (fun _ => p) A * (faultWeight (fun _ => p) C * x.f A C),
    fun A C => mul_nonneg (hA A) (mul_nonneg (hC C) (x.nonneg A C)), ?_, ?_, ?_, ?_⟩⟩
  · intro A
    rw [← mul_sum, show ∑ C, faultWeight (fun _ => p) C * x.f A C = 1 from x.right A, mul_one]
  · intro C
    simp_rw [mul_left_comm _ (faultWeight (fun _ => p) C), ← mul_sum]
    rw [show ∑ A, faultWeight (fun _ => p) A * x.f A C = 1 from x.left C, mul_one]
  · intro A C hn j hj
    exact x.safe A C (fun h₀ => hn (by simp [h₀])) j hj j.isLt
  · intro A T
    rw [← mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_left ((x.avoid A T).trans_eq ?_) (hA A)
    simp only [avg, cut, mul_ite, mul_zero, ← sum_filter]

end OrderedConflicts
