/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Overhead.ReadProtocol
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Noisy quantum computation needs `Ω(s log s)` gates

Two consequences of the inequality `NoisyReads.sum_val_le`, for quantum protocols whose gates read
the classical input through noise.

* `card_mul_log_le`. If the reads are the same on every path, as in a circuit, a function whose
  value at `x` changes on each of `b` disjoint blocks of inputs needs of order `b * log b` reads.
  With blocks of one bit, `b` is the sensitivity `s`. For classical circuits of noisy gates this is
  the theorem of P. Gács and A. Gál (IEEE Trans. Inform. Theory 40, 1994), and for nonadaptive noisy
  queries that of R. Reischuk and B. Schmeltz (FOCS 1991).
* `influence_mul_log_le`. If the reads may depend on earlier outcomes, the mean number of reads on a
  uniformly random input is at least of order `I * log I`, where `I` is the total influence. For
  classical noisy queries this is arXiv:2606.11448. The sensitivity cannot take the place of `I`:
  the function `OR` has `s = n` and needs only `O(n)` adaptive noisy queries.

The error may be any constant `δ < 1/2`. The constants depend on the noise through `log (k / η)`.
-/

open Matrix Finset
open scoped ComplexOrder

namespace NoisyReads

variable {ι α n κ : Type*} [Fintype n] [DecidableEq n] [DecidableEq ι]

namespace Protocol

/-- The expected value of `∑ w I` over the reads. -/
noncomputable def hits (w : Finset ι → ℝ) (x : ι → α) : Protocol ι α n → Matrix n n ℂ → ℝ
  | .done _, _ => 0
  | .free Φ next, ρ => ∑ c, (next c).hits w x (Φ c ρ)
  | .read I G next, ρ => w I * ρ.trace.re + next.hits w x (G x ρ)

/-- The reads of a protocol are the same on every path, and listed in `l`. -/
def ReadsList : Protocol ι α n → List (Finset ι) → Prop
  | .done _, l => l = []
  | .free _ next, l => ∀ c, (next c).ReadsList l
  | .read I _ next, l => ∃ l', l = I :: l' ∧ next.ReadsList l'

/-- Every path has at most `N` reads. -/
def ReadsLe : Protocol ι α n → ℕ → Prop
  | .done _, _ => True
  | .free _ next, N => ∀ c, (next c).ReadsLe N
  | .read _ _ next, N => 0 < N ∧ next.ReadsLe (N - 1)

/-- The protocol with the opposite output. -/
def compl : Protocol ι α n → Protocol ι α n
  | .done E => .done (1 - E)
  | .free Φ next => .free Φ fun c => (next c).compl
  | .read I G next => .read I G next.compl

variable {η : ℝ} {k : ℕ}

omit [DecidableEq n] in
theorem trace_re_nonneg {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) : 0 ≤ ρ.trace.re :=
  (Complex.nonneg_iff.1 hρ.trace_nonneg).1

omit [DecidableEq n] in
theorem sum_trace_re {j : ℕ} {Φ : Fin j → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (h : ∀ ρ, ∑ c, (Φ c ρ).trace = ρ.trace) (ρ : Matrix n n ℂ) :
    ∑ c, (Φ c ρ).trace.re = ρ.trace.re := by rw [← h ρ, Complex.re_sum]

omit [DecidableEq ι] in
theorem IsValid.compl {P : Protocol ι α n} (hP : P.IsValid η k) : P.compl.IsValid η k := by
  induction P with
  | done E => exact ⟨hP.2, by simpa using hP.1⟩
  | free Φ next ih => exact ⟨hP.1, hP.2.1, fun c => ih c (hP.2.2 c)⟩
  | read I G next ih => exact ⟨hP.1, hP.2.1, ih hP.2.2⟩

theorem accept_compl {P : Protocol ι α n} (hP : P.IsValid η k) (x : ι → α) (ρ : Matrix n n ℂ) :
    P.compl.accept x ρ = ρ.trace.re - P.accept x ρ := by
  induction P generalizing ρ with
  | done E => simp [accept, val, Protocol.compl, sub_mul]
  | free Φ next ih =>
    have h := fun c => ih c (hP.2.2 c) (Φ c ρ)
    simp only [accept, val, Protocol.compl] at h ⊢
    rw [sum_congr rfl fun c _ => h c, sum_sub_distrib, sum_trace_re hP.2.1]
  | read I G next ih =>
    have h := ih hP.2.2 (G x ρ)
    simp only [accept, val, Protocol.compl, disjoint_empty_right, ite_true] at h ⊢
    rw [h, hP.1.trace]

omit [DecidableEq ι] in
theorem hits_compl (w : Finset ι → ℝ) (P : Protocol ι α n) (x : ι → α) (ρ : Matrix n n ℂ) :
    P.compl.hits w x ρ = P.hits w x ρ := by
  induction P generalizing ρ with
  | done E => rfl
  | free Φ next ih => simp only [hits, Protocol.compl, ih]
  | read I G next ih => simp only [hits, Protocol.compl, ih]

omit [Fintype n] [DecidableEq ι] in
theorem ReadsList.compl {P : Protocol ι α n} {l : List (Finset ι)} (h : P.ReadsList l) :
    P.compl.ReadsList l := by
  induction P generalizing l with
  | done E => exact h
  | free Φ next ih => exact fun c => ih c (h c)
  | read I G next ih => obtain ⟨l', rfl, h'⟩ := h; exact ⟨l', rfl, ih h'⟩

theorem accept_nonneg {P : Protocol ι α n} (hP : P.IsValid η k) (x : ι → α)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) : 0 ≤ P.accept x ρ := by
  induction P generalizing ρ with
  | done E =>
    simp only [accept, val, zero_mul, add_zero]
    exact (Complex.nonneg_iff.1 (Matrix.PosSemidef.trace_mul_nonneg hP.1 hρ)).1
  | free Φ next ih =>
    simp only [accept, val]
    exact sum_nonneg fun c _ => ih c (hP.2.2 c) (hP.1 c ρ hρ)
  | read I G next ih =>
    have h := ih hP.2.2 (hP.1.pos x ρ hρ)
    simpa only [accept, val, disjoint_empty_right, ite_true] using h

theorem accept_le {P : Protocol ι α n} (hP : P.IsValid η k) (x : ι → α)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) : P.accept x ρ ≤ ρ.trace.re := by
  have := accept_nonneg hP.compl x hρ
  rw [accept_compl hP] at this
  linarith

omit [DecidableEq ι] in
theorem hits_nonneg {w : Finset ι → ℝ} (hw : ∀ I, 0 ≤ w I) {P : Protocol ι α n}
    (hP : P.IsValid η k) (x : ι → α) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ P.hits w x ρ := by
  induction P generalizing ρ with
  | done E => exact le_rfl
  | free Φ next ih => exact sum_nonneg fun c _ => ih c (hP.2.2 c) (hP.1 c ρ hρ)
  | read I G next ih =>
    exact add_nonneg (mul_nonneg (hw I) (trace_re_nonneg hρ)) (ih hP.2.2 (hP.1.pos x ρ hρ))

omit [DecidableEq n] [DecidableEq ι] in
theorem hits_sum {ξ : Type*} (s : Finset ξ) (w : ξ → Finset ι → ℝ) (P : Protocol ι α n)
    (x : ι → α) (ρ : Matrix n n ℂ) :
    ∑ a ∈ s, P.hits (w a) x ρ = P.hits (fun I => ∑ a ∈ s, w a I) x ρ := by
  induction P generalizing ρ with
  | done E => simp [hits]
  | free Φ next ih => simp only [hits]; rw [sum_comm]; exact sum_congr rfl fun c _ => ih c _
  | read I G next ih => simp only [hits, sum_add_distrib, sum_mul, ih]

omit [DecidableEq ι] in
/-- If every read has at most `k` inputs, the weights `w I ≤ r #I` count at most `r k` per read. -/
theorem hits_le_mul {w v : Finset ι → ℝ} {r : ℝ} (hwv : ∀ I, #I ≤ k → w I ≤ r * v I)
    {P : Protocol ι α n} (hP : P.IsValid η k) (x : ι → α) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) : P.hits w x ρ ≤ r * P.hits v x ρ := by
  induction P generalizing ρ with
  | done E => simp [hits]
  | free Φ next ih =>
    simp only [hits, mul_sum]
    exact sum_le_sum fun c _ => ih c (hP.2.2 c) (hP.1 c ρ hρ)
  | read I G next ih =>
    simp only [hits, mul_add]
    refine add_le_add ?_ (ih hP.2.2 (hP.1.pos x ρ hρ))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hwv I hP.2.1) (trace_re_nonneg hρ)

omit [DecidableEq ι] in
theorem hits_one_le {P : Protocol ι α n} (hP : P.IsValid η k) {N : ℕ} (hN : P.ReadsLe N)
    (x : ι → α) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    P.hits (fun _ => 1) x ρ ≤ N * ρ.trace.re := by
  induction P generalizing ρ N with
  | done E => exact mul_nonneg (Nat.cast_nonneg _) (trace_re_nonneg hρ)
  | free Φ next ih =>
    simp only [hits]
    rw [← sum_trace_re hP.2.1, mul_sum]
    exact sum_le_sum fun c _ => ih c (hP.2.2 c) (hN c) (hP.1 c ρ hρ)
  | read I G next ih =>
    have h := ih hP.2.2 hN.2 (hP.1.pos x ρ hρ)
    rw [hP.1.trace, Nat.cast_sub hN.1] at h
    simp only [hits]
    push_cast at h ⊢
    linarith

/-- The value of a truncated protocol is at least that of the rejecting one. -/
theorem accept_sub_le_val {z : ℝ} (hz : -1 ≤ z) (B : Finset ι) {P : Protocol ι α n}
    (hP : P.IsValid η k) (x : ι → α) (m : ℕ) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    P.accept x ρ - ρ.trace.re ≤ P.val z x B m ρ := by
  induction P generalizing ρ m with
  | done E =>
    have := trace_re_nonneg hρ
    simp only [accept, val]
    nlinarith
  | free Φ next ih =>
    simp only [accept, val]
    rw [← sum_trace_re hP.2.1, ← sum_sub_distrib]
    exact sum_le_sum fun c _ => ih c (hP.2.2 c) m (hP.1 c ρ hρ)
  | read I G next ih =>
    have h := fun m => ih hP.2.2 m (hP.1.pos x ρ hρ)
    have h' := accept_le hP.2.2 x (hP.1.pos x ρ hρ)
    simp only [accept, val, disjoint_empty_right, ite_true, hP.1.trace] at h h' ⊢
    split_ifs
    · exact h m
    · linarith
    · exact h _

/-- **Markov's inequality for the budget.** Stopping a protocol that hits `B` more than `m` times
costs at most the expected number of hits divided by `m + 1`. -/
theorem le_val {z : ℝ} (hz : -1 ≤ z) (B : Finset ι) {P : Protocol ι α n}
    (hP : P.IsValid η k) (x : ι → α) (m : ℕ) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (m + 1) * (P.accept x ρ + z * ρ.trace.re - P.val z x B m ρ) ≤
      (1 + z) * P.hits (fun I => if Disjoint I B then 0 else 1) x ρ := by
  induction P generalizing ρ m with
  | done E => simp [accept, val, hits]
  | free Φ next ih =>
    simp only [accept, val, hits]
    rw [← sum_trace_re hP.2.1, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, mul_sum, mul_sum]
    exact sum_le_sum fun c _ => ih c (hP.2.2 c) m (hP.1 c ρ hρ)
  | read I G next ih =>
    have hσ := hP.1.pos x ρ hρ
    have h := fun m => ih hP.2.2 m hσ
    have h0 := accept_le hP.2.2 x hσ
    have h1 := fun m => accept_sub_le_val hz B hP.2.2 x m hσ
    have h2 := hits_nonneg (w := fun I => if Disjoint I B then 0 else 1)
      (fun I => by split_ifs <;> norm_num) hP.2.2 x hσ
    simp only [accept, val, disjoint_empty_right, ite_true, hits, hP.1.trace] at h h0 h1 ⊢
    by_cases hI : Disjoint I B
    · simpa only [hI, ite_true, zero_mul, zero_add] using h m
    · simp only [hI, ite_false, one_mul]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp only [ite_true, Nat.cast_zero, zero_add, one_mul, sub_zero]
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + z) h2]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hm
        have h3 := h j
        have h4 := h1 j
        simp only [zero_add, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
        push_cast
        nlinarith

/-- With enough budget nothing is lost. -/
theorem val_eq_of_readsList (z : ℝ) (B : Finset ι) {P : Protocol ι α n} (hP : P.IsValid η k)
    {l : List (Finset ι)} (hl : P.ReadsList l) (x : ι → α) {m : ℕ}
    (hm : l.countP (fun I => ¬ Disjoint I B) ≤ m) (ρ : Matrix n n ℂ) :
    P.val z x B m ρ = P.accept x ρ + z * ρ.trace.re := by
  induction P generalizing ρ m l with
  | done E => simp [accept, val]
  | free Φ next ih =>
    have h := fun c => ih c (hP.2.2 c) (hl c) hm (Φ c ρ)
    simp only [accept, val] at h ⊢
    rw [sum_congr rfl fun c _ => h c, sum_add_distrib, ← mul_sum, sum_trace_re hP.2.1]
  | read I G next ih =>
    obtain ⟨l', rfl, h'⟩ := hl
    have h := fun {m} hm => ih hP.2.2 h' (m := m) hm (G x ρ)
    simp only [accept, val, disjoint_empty_right, ite_true, hP.1.trace] at h ⊢
    by_cases hI : Disjoint I B
    · rw [List.countP_cons_of_neg (by simpa using hI)] at hm
      rw [ite_eq_left hI, h hm]
    · rw [List.countP_cons_of_pos (by simpa using hI)] at hm
      rw [ite_eq_right hI, ite_eq_right (by omega), h (by omega)]

end Protocol

section Static

variable [Fintype κ] {η δ : ℝ} {k : ℕ}

/-- The weighted form of the static bound: the sum of the probabilities that all reads of one
block are flipped is at most `1 / (4 (1 - 2 δ) ^ 2)`. -/
theorem sum_pow_le (hη : 0 < η) (hη1 : η ≤ 1) (hk : 0 < k) (hδ : δ < 1 / 2)
    {x : ι → α} {y : κ → ι → α} {B : κ → Finset ι}
    (hy : ∀ c, ∀ i ∉ B c, y c i = x i) (hB : Pairwise fun c d => Disjoint (B c) (B d))
    {P : Protocol ι α n} (hP : P.IsValid η k) {l : List (Finset ι)} (hl : P.ReadsList l)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (h : (P.accept x ρ ≤ δ ∧ ∀ c, 1 - δ ≤ P.accept (y c) ρ) ∨
      (1 - δ ≤ P.accept x ρ ∧ ∀ c, P.accept (y c) ρ ≤ δ)) :
    ∑ c, (η / k) ^ l.countP (fun I => ¬ Disjoint I (B c)) ≤ 1 / (4 * (1 - 2 * δ) ^ 2) := by
  classical
  wlog h0 : P.accept x ρ ≤ δ ∧ ∀ c, 1 - δ ≤ P.accept (y c) ρ generalizing P
  · have h1 := h.resolve_left h0
    refine this hP.compl hl.compl (Or.inl ?_) ?_ <;>
    · simp only [Protocol.accept_compl hP, hρ1, Complex.one_re]
      exact ⟨by linarith [h1.1], fun c => by linarith [h1.2 c]⟩
  obtain ⟨h1, h2⟩ := h0
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  set ε := η / k with hε
  have hε0 : 0 < ε := div_pos hη hk'
  have hε1 : ε ≤ 1 := (div_le_one hk').2 (hη1.trans hk1)
  set m : κ → ℕ := fun c => l.countP fun I => ¬ Disjoint I (B c)
  change ∑ c, ε ^ m c ≤ _
  set T := ∑ c, ε ^ m c with hT
  set γ := 1 - 2 * δ with hγ
  have hγ0 : 0 < γ := by linarith
  rcases (sum_nonneg fun c _ => (pow_pos hε0 (m c)).le : 0 ≤ T).eq_or_lt with hT0 | hT0
  · rw [show T = 0 from hT0.symm]; positivity
  have key := sum_val_le (θ := 1 / (8 * γ)) (u := fun c => ε ^ m c / T) (m := m) hε0 hε1
    (by rw [hε, mul_div_cancel₀ _ hk'.ne']) (by positivity) hy hB hP hρ
    (fun c => by positivity)
  simp only [hρ1, Complex.one_re, mul_one] at key
  have hu : ∑ c, ε ^ m c / T = 1 := by rw [← sum_div, div_self hT0.ne']
  have hp : price ε (fun c => ε ^ m c / T) m ≤ 1 / T + 1 := by
    unfold price
    rw [hu, one_pow]
    refine add_le_add_left ?_ 1
    calc ∑ c, (ε ^ m c / T) ^ 2 * (ε⁻¹ ^ m c - 1) ≤ ∑ c, ε ^ m c / T ^ 2 := by
          refine sum_le_sum fun c _ => ?_
          have : (ε ^ m c / T) ^ 2 * (ε⁻¹ ^ m c - 1) =
              ε ^ m c / T ^ 2 * (ε * ε⁻¹) ^ m c - (ε ^ m c / T) ^ 2 := by
            rw [mul_pow]; ring
          rw [this, mul_inv_cancel₀ hε0.ne', one_pow, mul_one]
          linarith [sq_nonneg (ε ^ m c / T)]
      _ = 1 / T := by rw [← sum_div, ← hT]; field_simp
  have hL : 1 - δ + (2 * (1 / (8 * γ)) - 1 / 2) ≤
      ∑ c, ε ^ m c / T * P.val (2 * (1 / (8 * γ)) - 1 / 2) (y c) (B c) (m c) ρ := by
    calc _ = ∑ c, ε ^ m c / T * (1 - δ + (2 * (1 / (8 * γ)) - 1 / 2)) := by
          rw [← sum_mul, hu, one_mul]
      _ ≤ _ := by
          refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Protocol.val_eq_of_readsList _ _ hP hl _ le_rfl, hρ1, Complex.one_re, mul_one]
          linarith [h2 c]
  have h3 : 1 / (8 * γ) * price ε (fun c => ε ^ m c / T) m ≤ 1 / (8 * γ) * (1 / T + 1) :=
    mul_le_mul_of_nonneg_left hp (by positivity)
  have h4 : 1 / (16 * (1 / (8 * γ))) = γ / 2 := by
    rw [show 16 * (1 / (8 * γ)) = 2 / γ by field_simp; norm_num, one_div_div]
  rw [h4] at key
  have h5 : γ / 2 ≤ 1 / (8 * γ) * (1 / T) := by linarith
  rw [le_div_iff₀ (by positivity)]
  have h6 : γ / 2 * (8 * γ * T) ≤ 1 := by
    calc γ / 2 * (8 * γ * T) ≤ 1 / (8 * γ) * (1 / T) * (8 * γ * T) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = 1 := by field_simp; exact div_self hT0.ne'
  linarith

omit [DecidableEq ι] [Fintype κ] in
theorem _root_.NoisyReads.Protocol.IsValid.card_le_of_readsList {P : Protocol ι α n}
    (hP : P.IsValid η k) {l : List (Finset ι)} (hl : P.ReadsList l) {ρ : Matrix n n ℂ}
    (hρ : ρ.trace ≠ 0) : ∀ I ∈ l, #I ≤ k := by
  induction P generalizing l with
  | done E => obtain rfl : l = [] := hl; simp
  | @free j Φ next ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact absurd (hP.2.1 ρ).symm (by simpa using hρ)
    · exact ih ⟨0, hj⟩ (hP.2.2 _) (hl _)
  | read I G next ih =>
    obtain ⟨l', rfl, h'⟩ := hl
    exact List.forall_mem_cons.2 ⟨hP.2.1, ih hP.2.2 h'⟩

theorem sum_countP_le {B : κ → Finset ι} (hB : Pairwise fun c d => Disjoint (B c) (B d))
    {l : List (Finset ι)} (hl : ∀ I ∈ l, #I ≤ k) :
    ∑ c, l.countP (fun I => ¬ Disjoint I (B c)) ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons I l ih =>
    rw [List.forall_mem_cons] at hl
    simp only [List.countP_cons, sum_add_distrib, List.length_cons, mul_add, mul_one]
    refine add_le_add (ih hl.2) (le_trans ?_ hl.1)
    rw [← card_filter]
    simpa using card_filter_not_disjoint_le hB I

/-- **Reliable quantum circuits with noisy gates need `Ω(s log s)` gates.** -/
theorem card_mul_log_le (hη : 0 < η) (hη1 : η ≤ 1) (hk : 0 < k) (hδ : δ < 1 / 2)
    {x : ι → α} {y : κ → ι → α} {B : κ → Finset ι}
    (hy : ∀ c, ∀ i ∉ B c, y c i = x i) (hB : Pairwise fun c d => Disjoint (B c) (B d))
    {P : Protocol ι α n} (hP : P.IsValid η k) {l : List (Finset ι)} (hl : P.ReadsList l)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (h : (P.accept x ρ ≤ δ ∧ ∀ c, 1 - δ ≤ P.accept (y c) ρ) ∨
      (1 - δ ≤ P.accept x ρ ∧ ∀ c, P.accept (y c) ρ ≤ δ)) :
    (Fintype.card κ : ℝ) * Real.log (4 * (1 - 2 * δ) ^ 2 * Fintype.card κ) ≤
      k * l.length * Real.log (k / η) := by
  have key := sum_pow_le hη hη1 hk hδ hy hB hP hl hρ hρ1 h
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
  · rw [h0, Nat.cast_zero, zero_mul]
    have : (1 : ℝ) ≤ k / η := (one_le_div hη).2 (hη1.trans (Nat.one_le_cast.2 hk))
    have := Real.log_nonneg this
    positivity
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hγ0 : 0 < 1 - 2 * δ := by linarith
  have hb : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 h0
  set b : ℝ := (Fintype.card κ : ℝ) with hbdef
  set γ := 1 - 2 * δ
  set m : κ → ℕ := fun c => l.countP fun I => ¬ Disjoint I (B c) with hm
  set L := Real.log (k / η) with hL
  have hL0 : 0 ≤ L :=
    Real.log_nonneg ((one_le_div hη).2 (hη1.trans (Nat.one_le_cast.2 hk)))
  set v := 1 / (4 * γ ^ 2 * b) with hv
  have hv0 : 0 < v := by positivity
  -- the tangent of the exponential at the mean
  have h1 : ∀ c, v * (1 + (Real.log (4 * γ ^ 2 * b) - m c * L)) ≤ (η / k) ^ m c := by
    intro c
    have hq : 0 < (η / k) ^ m c / v := by positivity
    have h2 := Real.add_one_le_exp (Real.log ((η / k) ^ m c / v))
    rw [Real.exp_log hq, Real.log_div (by positivity) hv0.ne', Real.log_pow, le_div_iff₀ hv0] at h2
    have h3 : Real.log (η / k) = -L := by rw [hL, ← Real.log_inv, inv_div]
    have h4 : Real.log v = -Real.log (4 * γ ^ 2 * b) := by rw [hv, one_div, Real.log_inv]
    rw [h3, h4] at h2
    linarith
  have h2 := (sum_le_sum fun c (_ : c ∈ univ) => h1 c).trans key
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, sum_const, ← sum_mul,
    card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one, ← hbdef] at h2
  have h3 : 1 / (4 * γ ^ 2) = v * b := by rw [hv]; field_simp
  rw [h3] at h2
  have h4 := le_of_mul_le_mul_left h2 hv0
  have h5 : (∑ c, (m c : ℝ)) ≤ k * l.length := by
    have := sum_countP_le (k := k) hB (l := l)
      (hP.card_le_of_readsList hl (by rw [hρ1]; exact one_ne_zero))
    exact_mod_cast this
  have h6 := mul_le_mul_of_nonneg_right h5 hL0
  linarith

end Static

section Adaptive

variable [Fintype ι] {η δ : ℝ} {k : ℕ}

/-- The input `x` with the bit `i` flipped. -/
def flip (x : ι → Bool) (i : ι) : ι → Bool := Function.update x i (!x i)

/-- The bits to which `f` is sensitive at `x`. -/
def sens (f : (ι → Bool) → Bool) (x : ι → Bool) : Finset ι :=
  univ.filter fun i => f (flip x i) ≠ f x

omit [Fintype ι] in
theorem flip_flip (x : ι → Bool) (i : ι) : flip (flip x i) i = x := by
  simp [flip]

/-- The protocol `P` computes `f` with error at most `δ`. -/
def Computes (P : Protocol ι Bool n) (ρ : Matrix n n ℂ) (f : (ι → Bool) → Bool) (δ : ℝ) : Prop :=
  ∀ x, if f x then 1 - δ ≤ P.accept x ρ else P.accept x ρ ≤ δ

/-- One input: if the reads of the sensitive bits at the neighbours of `x` are few on average, the
number `m` of reads is at least logarithmic. -/
theorem two_mul_sq_mul_card_le (hη : 0 < η) (hη1 : η ≤ 1) (hk : 0 < k) (hδ0 : 0 ≤ δ)
    (hδ : δ < 1 / 2)
    {f : (ι → Bool) → Bool} {P : Protocol ι Bool n} (hP : P.IsValid η k)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hf : Computes P ρ f δ)
    (x : ι → Bool) (m : ℕ)
    (hm : ∑ i ∈ sens f x, P.hits (fun I => if Disjoint I {i} then 0 else 1) (flip x i) ρ ≤
      (m + 1) * ((1 - 2 * δ) ^ 2 / 3) * #(sens f x)) :
    2 * (1 - 2 * δ) ^ 2 * #(sens f x) ≤ (k / η) ^ m := by
  classical
  wlog h0 : f x = false generalizing f P
  · have hx : f x = true := by simpa using h0
    have hs : sens (fun x => !f x) x = sens f x := by
      ext i; simp [sens]
    have := this (f := fun x => !f x) hP.compl (fun z => ?_) (by
      rw [hs]; simpa only [Protocol.hits_compl] using hm) (by simp [hx])
    · rwa [hs] at this
    · have hz := hf z
      rw [Protocol.accept_compl hP, hρ1, Complex.one_re]
      cases hfz : f z <;> simp only [hfz, Bool.not_true, Bool.not_false, ite_true,
        Bool.false_eq_true, ite_false] at hz ⊢ <;> linarith
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  set ε := η / k with hε
  have hε0 : 0 < ε := div_pos hη hk'
  have hε1 : ε ≤ 1 := (div_le_one hk').2 (hη1.trans hk1)
  have hεi : (k / η : ℝ) = ε⁻¹ := by rw [hε, inv_div]
  rw [hεi]
  set γ := 1 - 2 * δ with hγ
  have hγ0 : 0 < γ := by linarith
  have hγ1 : γ ≤ 1 := by linarith
  rcases Nat.eq_zero_or_pos #(sens f x) with hs | hs
  · rw [hs, Nat.cast_zero, mul_zero]; positivity
  set s : ℝ := (#(sens f x) : ℝ) with hsdef
  have hs0 : 0 < s := Nat.cast_pos.2 hs
  set θ := 1 / (8 * γ) with hθ
  have hθ0 : 0 < θ := by positivity
  have key := sum_val_le (κ := {i // i ∈ sens f x}) (θ := θ) (u := fun _ => 1 / s)
    (m := fun _ => m) hε0 hε1 (by rw [hε, mul_div_cancel₀ _ hk'.ne']) hθ0
    (x := x) (y := fun c => flip x c) (B := fun c => {c.val})
    (fun c i hi => Function.update_of_ne (by simpa using hi) _ _)
    (fun c d hcd => disjoint_singleton.2 fun h => hcd (Subtype.ext h)) hP hρ
    (fun c => by positivity)
  simp only [hρ1, Complex.one_re, mul_one] at key
  have h1 : ∑ c : {i // i ∈ sens f x}, (1 / s) = 1 := by
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, ← hsdef]
    exact mul_one_div_cancel hs0.ne'
  have hp : price ε (fun _ : {i // i ∈ sens f x} => 1 / s) (fun _ => m) ≤ ε⁻¹ ^ m / s + 1 := by
    unfold price
    rw [h1, one_pow, ← sum_mul]
    have : ∑ c : {i // i ∈ sens f x}, (1 / s) ^ 2 = 1 / s := by
      rw [sum_congr rfl fun c _ => sq (1 / s), ← mul_sum, h1, mul_one]
    rw [this, mul_sub, mul_one, one_div, mul_comm, ← div_eq_mul_inv]
    linarith [inv_pos.2 hs0]
  have hz : -1 ≤ 2 * θ - 1 / 2 := by linarith
  have hx0 : P.accept x ρ ≤ δ := by simpa [h0] using hf x
  have hval : ∀ c : {i // i ∈ sens f x}, 1 - δ + (2 * θ - 1 / 2) - (2 * θ + 1 / 2) *
      (P.hits (fun I => if Disjoint I {c.val} then 0 else 1) (flip x c) ρ / (m + 1)) ≤
      P.val (2 * θ - 1 / 2) (flip x c) {c.val} m ρ := by
    intro c
    have h2 := Protocol.le_val hz {c.val} hP (flip x c) m hρ
    have h3 : f (flip x c) = true := by
      have := (mem_filter.1 c.property).2
      rw [h0] at this
      simpa using this
    have h4 : 1 - δ ≤ P.accept (flip x c) ρ := by simpa [h3] using hf (flip x c)
    rw [hρ1, Complex.one_re, mul_one] at h2
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    have h5 := (le_div_iff₀' hm1).2 h2
    rw [mul_div_assoc] at h5
    linarith
  have h6 := sum_le_sum fun (c : {i // i ∈ sens f x}) (_ : c ∈ univ) =>
    mul_le_mul_of_nonneg_left (hval c) (one_div_pos.2 hs0).le
  simp only [mul_sub] at h6
  rw [sum_sub_distrib, ← sum_mul, h1, one_mul] at h6
  have h7 : ∑ c : {i // i ∈ sens f x}, 1 / s * ((2 * θ + 1 / 2) *
      (P.hits (fun I => if Disjoint I {c.val} then 0 else 1) (flip x c) ρ / (m + 1))) ≤
      (2 * θ + 1 / 2) * (γ ^ 2 / 3) := by
    have e : ∀ c : {i // i ∈ sens f x}, 1 / s * ((2 * θ + 1 / 2) *
        (P.hits (fun I => if Disjoint I {c.val} then 0 else 1) (flip x c) ρ / (m + 1))) =
        (2 * θ + 1 / 2) / (s * (m + 1)) *
          P.hits (fun I => if Disjoint I {c.val} then 0 else 1) (flip x c) ρ := fun c => by
      field_simp
    rw [sum_congr rfl fun c _ => e c, ← mul_sum, sum_coe_sort (sens f x) fun i =>
      P.hits (fun I => if Disjoint I {i} then 0 else 1) (flip x i) ρ]
    refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
    field_simp
  have h8 : θ * price ε (fun _ : {i // i ∈ sens f x} => 1 / s) (fun _ => m) ≤
      θ * (ε⁻¹ ^ m / s + 1) := mul_le_mul_of_nonneg_left hp hθ0.le
  have h4 : 1 / (16 * θ) = γ / 2 := by
    rw [hθ, show 16 * (1 / (8 * γ)) = 2 / γ by field_simp; norm_num, one_div_div]
  rw [h4] at key
  have h9 : (2 * θ + 1 / 2) * (γ ^ 2 / 3) = γ / 12 + γ ^ 2 / 6 := by
    rw [hθ]; field_simp; ring
  rw [h9] at h7
  have h10 : γ ^ 2 ≤ γ := by nlinarith
  have h11 : γ / 4 ≤ θ * (ε⁻¹ ^ m / s) := by linarith
  have h12 : γ / 4 * (8 * γ * s) ≤ θ * (ε⁻¹ ^ m / s) * (8 * γ * s) :=
    mul_le_mul_of_nonneg_right h11 (by positivity)
  have h13 : θ * (ε⁻¹ ^ m / s) * (8 * γ * s) = ε⁻¹ ^ m := by rw [hθ]; field_simp
  linarith

/-- The total influence of `f`: the mean number of sensitive bits. -/
noncomputable def influence (f : (ι → Bool) → Bool) : ℝ :=
  (∑ x, (#(sens f x) : ℝ)) / Fintype.card (ι → Bool)

theorem sum_sens_flip (f : (ι → Bool) → Bool) (g : (ι → Bool) → ι → ℝ) :
    ∑ x, ∑ i ∈ sens f x, g (flip x i) i = ∑ x, ∑ i ∈ sens f x, g x i := by
  simp only [sens, sum_filter]
  rw [sum_comm, sum_comm (f := fun x i => if f (flip x i) ≠ f x then g x i else 0)]
  refine sum_congr rfl fun i _ => ?_
  refine sum_nbij' (fun x => flip x i) (fun x => flip x i) (by simp) (by simp)
    (fun x _ => flip_flip x i) (fun x _ => flip_flip x i) fun x _ => ?_
  simp only [flip_flip, ne_comm]

/-- If the mean number of reads is small compared with `(m + 1) I`, the influence `I` is at most
exponential in `m`. -/
theorem sq_mul_influence_le (hη : 0 < η) (hη1 : η ≤ 1) (hk : 0 < k) (hδ0 : 0 ≤ δ)
    (hδ : δ < 1 / 2) {f : (ι → Bool) → Bool} {P : Protocol ι Bool n} (hP : P.IsValid η k)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hf : Computes P ρ f δ) (m : ℕ)
    (hm : k * ((∑ x, P.hits (fun _ => 1) x ρ) / Fintype.card (ι → Bool)) <
      (m + 1) * ((1 - 2 * δ) ^ 2 / 6 * influence f)) :
    (1 - 2 * δ) ^ 2 * influence f ≤ (k / η) ^ m := by
  by_contra hcon
  rw [not_le] at hcon
  set γ := 1 - 2 * δ with hγ
  have hγ0 : 0 < γ := by linarith
  set C : ℝ := (Fintype.card (ι → Bool) : ℝ) with hC
  have hC0 : 0 < C := Nat.cast_pos.2 Fintype.card_pos
  have hJ : ∑ x, (#(sens f x) : ℝ) = C * influence f := by
    unfold influence; rw [mul_div_cancel₀ _ hC0.ne']
  have hnn : ∀ (i : ι) (x : ι → Bool),
      0 ≤ P.hits (fun I => if Disjoint I {i} then 0 else 1) x ρ := fun i x =>
    Protocol.hits_nonneg (fun I => by split_ifs <;> norm_num) hP x hρ
  have h1 : ∀ x, (m + 1) * (γ ^ 2 / 3) * (#(sens f x) - influence f / 2) ≤
      ∑ i ∈ sens f x, P.hits (fun I => if Disjoint I {i} then 0 else 1) (flip x i) ρ := by
    intro x
    by_cases hx : influence f / 2 ≤ #(sens f x)
    · by_contra h2
      have h3 := two_mul_sq_mul_card_le hη hη1 hk hδ0 hδ hP hρ hρ1 hf x m (by
        refine (not_le.1 h2).le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have : 0 ≤ influence f := by unfold influence; positivity
        linarith)
      have h4 : γ ^ 2 * influence f ≤ 2 * γ ^ 2 * #(sens f x) := by nlinarith [sq_nonneg γ]
      linarith
    · refine le_trans ?_ (sum_nonneg fun i _ => hnn i _)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [not_le.1 hx])
  have h2 := sum_le_sum fun x (_ : x ∈ (univ : Finset (ι → Bool))) => h1 x
  rw [← mul_sum, sum_sub_distrib, hJ, sum_const, card_univ, nsmul_eq_mul, ← hC,
    sum_sens_flip f fun x i => P.hits (fun I => if Disjoint I {i} then 0 else 1) x ρ] at h2
  have h3 : ∑ x, ∑ i ∈ sens f x, P.hits (fun I => if Disjoint I {i} then 0 else 1) x ρ ≤
      ∑ x, k * P.hits (fun _ => 1) x ρ := by
    refine sum_le_sum fun x _ => ?_
    calc _ ≤ ∑ i, P.hits (fun I => if Disjoint I {i} then 0 else 1) x ρ :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hnn i x
      _ = P.hits (fun I => ∑ i, if Disjoint I {i} then 0 else 1) x ρ := Protocol.hits_sum _ _ _ _ _
      _ ≤ k * P.hits (fun _ => 1) x ρ := by
          refine Protocol.hits_le_mul (fun I hI => ?_) hP x hρ
          have : ∑ i, (if Disjoint I {i} then (0 : ℝ) else 1) = #I := by
            simp [disjoint_singleton_right]
          rw [this, mul_one]
          exact Nat.cast_le.2 hI
  rw [← mul_sum] at h3
  rw [← mul_div_assoc, div_lt_iff₀ hC0] at hm
  nlinarith

/-- **Adaptive protocols.** The mean number of noisy reads over uniformly random inputs is at least
`Ω(I log I)` for a function of total influence `I`. -/
theorem influence_mul_log_le (hη : 0 < η) (hη1 : η ≤ 1) (hk : 0 < k) (hδ0 : 0 ≤ δ)
    (hδ : δ < 1 / 2) {f : (ι → Bool) → Bool} {P : Protocol ι Bool n} (hP : P.IsValid η k)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hf : Computes P ρ f δ) :
    (1 - 2 * δ) ^ 2 / 6 * influence f * Real.log ((1 - 2 * δ) ^ 2 * influence f) ≤
      k * ((∑ x, P.hits (fun _ => 1) x ρ) / Fintype.card (ι → Bool)) * Real.log (k / η) := by
  have key := sq_mul_influence_le hη hη1 hk hδ0 hδ hP hρ hρ1 hf
  have hγ0 : 0 < 1 - 2 * δ := by linarith
  set γ := 1 - 2 * δ with hγ
  have hJ0 : 0 ≤ influence f := by unfold influence; positivity
  set J := influence f
  have hR0 : 0 ≤ (∑ x, P.hits (fun _ => 1) x ρ) / Fintype.card (ι → Bool) :=
    div_nonneg (sum_nonneg fun x _ => Protocol.hits_nonneg (fun _ => zero_le_one) hP x hρ)
      (Nat.cast_nonneg _)
  set R := (∑ x, P.hits (fun _ => 1) x ρ) / Fintype.card (ι → Bool)
  have hkη : 1 ≤ k / η := (one_le_div hη).2 (hη1.trans (Nat.one_le_cast.2 hk))
  have hL := Real.log_nonneg hkη
  by_contra hcon
  rw [not_le] at hcon
  have h0 : 0 < γ ^ 2 / 6 * J * Real.log (γ ^ 2 * J) := lt_of_le_of_lt (by positivity) hcon
  have hlog : 0 < Real.log (γ ^ 2 * J) := by
    by_contra h
    exact absurd h0 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)))
  have hJ : 0 < γ ^ 2 / 6 * J := (pos_iff_pos_of_mul_pos h0).2 hlog
  have hq : 0 < γ ^ 2 * J := by linarith
  rcases hL.eq_or_lt with hL0 | hL0
  · obtain ⟨m, hm⟩ := exists_nat_gt (k * R / (γ ^ 2 / 6 * J))
    have h1 := key m (by
      rw [div_lt_iff₀ hJ] at hm
      nlinarith)
    have h2 := Real.log_le_log hq h1
    rw [Real.log_pow, ← hL0, mul_zero] at h2
    linarith
  · have hpos : 0 < ⌈Real.log (γ ^ 2 * J) / Real.log (k / η)⌉₊ := Nat.ceil_pos.2 (div_pos hlog hL0)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hpos
    rw [zero_add] at hm
    have h1 : Real.log (γ ^ 2 * J) ≤ (m + 1) * Real.log (k / η) := by
      have := Nat.le_ceil (Real.log (γ ^ 2 * J) / Real.log (k / η))
      rw [hm, div_le_iff₀ hL0] at this
      exact_mod_cast this
    have h2 : m * Real.log (k / η) < Real.log (γ ^ 2 * J) := by
      have : m < ⌈Real.log (γ ^ 2 * J) / Real.log (k / η)⌉₊ := by omega
      exact (lt_div_iff₀ hL0).1 (Nat.lt_ceil.1 this)
    have h3 := key m (by
      by_contra h4
      have h5 := mul_le_mul_of_nonneg_right (not_lt.1 h4) hL
      have h6 := mul_le_mul_of_nonneg_left h1 hJ.le
      linarith)
    have h4 := Real.log_le_log hq h3
    rw [Real.log_pow] at h4
    linarith

end Adaptive

end NoisyReads
