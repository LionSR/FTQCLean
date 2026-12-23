/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.ChannelCoding

/-!
# Occam's razor and sample compression schemes

Fix a finite domain `α` with a distribution `r`, a target `c : α → Bool`, and an i.i.d. sample
`x : Fin m → α` labelled by `c`. A hypothesis `h` has error `err(h) = r{a : h a ≠ c a}`.

**Theorem** (`SampleCompression.finite_class`, Occam's razor; Blumer et al. 1987). For a finite
class `H`, the probability that some `h ∈ H` is consistent with the sample but has error
`> ε` is at most `|H| (1 - ε)^m`.

A *sample compression scheme of size `k`* (Littlestone–Warmuth 1986) has a compression map
`κ`, which picks `k` indices of the labelled sample, and a reconstruction map `ρ`, which turns
the `k` chosen labelled examples into a hypothesis. The scheme must be correct: the
reconstructed hypothesis is consistent with the whole sample.

**Theorem** (`SampleCompression.compression_pac`, Littlestone–Warmuth). For a sample compression
scheme of size `k`, the reconstructed hypothesis has error `> ε` with probability at most
`m^k (1 - ε)^{m-k} ≤ exp(k log m - ε (m - k))`. So compression gives PAC learnability with
`m = O((k log m + log(1/δ)) / ε)` samples, with no VC argument.

**Proof.** Union bound over the `m^k` index tuples `ι`. For fixed `ι`, the hypothesis
`ρ(x ∘ ι)` depends only on the coordinates in the range of `ι`. Integrating out the at least
`m - k` remaining coordinates (`sum_iid_restrict`), each of them is classified correctly with
probability `1 - err ≤ 1 - ε`.

## References

* N. Littlestone and M. K. Warmuth, *Relating data compression and learnability*, technical
  report (1986).
* A. Blumer, A. Ehrenfeucht, D. Haussler and M. K. Warmuth, *Occam's razor*, Inform. Process.
  Lett. 24 (1987).
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Theorem 30.2.
-/

open Finset DiscreteEntropy

namespace SampleCompression

section Integrate

variable {M γ : Type*} [Fintype M] [DecidableEq M] [Fintype γ] {r : γ → ℝ}

/-- **Integrating out coordinates**: if `A` and `B` depend only on the coordinates in `p`, then
the coordinates outside `p` can be integrated out:
`E[A · ∏_{j ∉ p} B(x_j)] = E[A · ∏_{j ∉ p} E_b[B(b)]]`. -/
theorem sum_iid_restrict (hr1 : ∑ a, r a = 1) (p : M → Prop) [DecidablePred p]
    (A : ({j // p j} → γ) → ℝ) (B : ({j // p j} → γ) → γ → ℝ) :
    ∑ x : M → γ, iid r x * (A (fun j => x j) * ∏ j : {j // ¬p j}, B (fun j => x j) (x j)) =
      ∑ x : M → γ, iid r x * (A (fun j => x j) *
        ∏ _j : {j // ¬p j}, ∑ b, r b * B (fun j => x j) b) := by
  set e := Equiv.piEquivPiSubtypeProd p (fun _ => γ)
  have hiid : ∀ w, iid r (e.symm w) = (∏ i, r (w.1 i)) * ∏ i, r (w.2 i) := by
    rintro ⟨y, z⟩
    rw [iid, ← Fintype.prod_subtype_mul_prod_subtype p]
    congr 1
    · exact Fintype.prod_congr _ _ fun i => by simp [e, Equiv.piEquivPiSubtypeProd, i.property]
    · exact Fintype.prod_congr _ _ fun i => by simp [e, Equiv.piEquivPiSubtypeProd, i.property]
  have h1 : ∀ w, (fun j : {j // p j} => e.symm w j) = w.1 := by
    rintro ⟨y, z⟩
    funext j
    simp [e, Equiv.piEquivPiSubtypeProd, j.property]
  have h2 : ∀ w (j : {j // ¬p j}), e.symm w j = w.2 j := by
    rintro ⟨y, z⟩ j
    simp [e, Equiv.piEquivPiSubtypeProd, j.property]
  rw [← e.symm.sum_comp, ← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  simp only [hiid, h1, h2]
  have hz : ∑ z : {j // ¬p j} → γ, ∏ i, r (z i) = 1 := by
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun _ _ => hr1
  calc ∑ z : {j // ¬p j} → γ, (∏ i, r (y i)) * (∏ i, r (z i)) *
        (A y * ∏ j, B y (z j))
      = (∏ i, r (y i)) * A y * ∑ z : {j // ¬p j} → γ, ∏ i, (r (z i) * B y (z i)) := by
        rw [mul_sum]
        refine sum_congr rfl fun z _ => ?_
        rw [prod_mul_distrib]
        ring
    _ = (∏ i, r (y i)) * A y * ∏ _i : {j // ¬p j}, ∑ b, r b * B y b := by
        rw [Fintype.prod_sum]
    _ = ∑ z : {j // ¬p j} → γ, (∏ i, r (y i)) * (∏ i, r (z i)) *
        (A y * ∏ _j : {j // ¬p j}, ∑ b, r b * B y b) := by
        rw [← sum_mul, ← mul_sum, hz]
        ring

end Integrate

variable {α : Type*} [Fintype α] (r : α → ℝ) (c : α → Bool)

/-- The error of a hypothesis. -/
noncomputable def err (h : α → Bool) : ℝ := ∑ a, if h a = c a then 0 else r a

theorem sum_correct (hr1 : ∑ a, r a = 1) (h : α → Bool) :
    ∑ a, r a * (if h a = c a then 1 else 0) = 1 - err r c h := by
  rw [show (1 : ℝ) - err r c h = ∑ a, r a - err r c h by rw [hr1], err, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

theorem err_le_one (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1) (h : α → Bool) :
    err r c h ≤ 1 := by
  rw [← hr1]
  exact sum_le_sum fun a _ => by split_ifs <;> linarith [hr0 a]

/-- **Occam's razor** for a single hypothesis: `P[h consistent with the sample] = (1 - err h)^m`.
-/
theorem consistent_prob (hr1 : ∑ a, r a = 1) {m : ℕ} (h : α → Bool) :
    ∑ x : Fin m → α, iid r x * (if ∀ j, h (x j) = c (x j) then 1 else 0) =
      (1 - err r c h) ^ m := by
  have hx : ∀ x : Fin m → α, iid r x * (if ∀ j, h (x j) = c (x j) then (1 : ℝ) else 0) =
      ∏ j, (r (x j) * if h (x j) = c (x j) then 1 else 0) := by
    intro x
    rw [prod_mul_distrib, Fintype.prod_boole, iid]
    congr 1
    by_cases hc : ∀ j, h (x j) = c (x j) <;> simp [hc]
  rw [sum_congr rfl fun x _ => hx x,
    ← Fintype.prod_sum (f := fun _ a => r a * if h a = c a then 1 else 0)]
  simp only [sum_correct r c hr1, prod_const, card_univ, Fintype.card_fin]

/-- **Occam's razor**: for a finite class `H`, the probability that some `h ∈ H` with error
`> ε` is consistent with the sample is at most `|H| (1 - ε)^m`. -/
theorem finite_class (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1) {m : ℕ}
    (H : Finset (α → Bool)) {ε : ℝ} (hε : ε ≤ 1) :
    ∑ x : Fin m → α, iid r x *
      (if ∃ h ∈ H, ε < err r c h ∧ ∀ j, h (x j) = c (x j) then 1 else 0) ≤
      #H * (1 - ε) ^ m := by
  classical
  have hpt : ∀ x : Fin m → α,
      (if ∃ h ∈ H, ε < err r c h ∧ ∀ j, h (x j) = c (x j) then (1 : ℝ) else 0) ≤
        ∑ h ∈ H.filter (fun h => ε < err r c h), if ∀ j, h (x j) = c (x j) then 1 else 0 := by
    intro x
    split_ifs with hx
    · obtain ⟨h, hH, he, hc⟩ := hx
      exact (le_of_eq (by simp [hc])).trans (single_le_sum (f := fun h =>
        if ∀ j, h (x j) = c (x j) then (1 : ℝ) else 0) (fun _ _ => by positivity)
        (mem_filter.2 ⟨hH, he⟩))
    · exact sum_nonneg fun _ _ => by positivity
  calc ∑ x : Fin m → α, iid r x *
        (if ∃ h ∈ H, ε < err r c h ∧ ∀ j, h (x j) = c (x j) then 1 else 0)
      ≤ ∑ x : Fin m → α, iid r x * ∑ h ∈ H.filter (fun h => ε < err r c h),
          (if ∀ j, h (x j) = c (x j) then 1 else 0) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (iid_nonneg hr0 x)
    _ = ∑ h ∈ H.filter (fun h => ε < err r c h), (1 - err r c h) ^ m := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun h _ => consistent_prob r c hr1 h
    _ ≤ ∑ _h ∈ H.filter (fun h => ε < err r c h), (1 - ε) ^ m :=
        sum_le_sum fun h hh => pow_le_pow_left₀
          (by linarith [err_le_one r c hr0 hr1 h]) (by linarith [(mem_filter.1 hh).2]) m
    _ ≤ #H * (1 - ε) ^ m := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _)
          (pow_nonneg (by linarith) m)

variable {m k : ℕ}

/-- The labelled sample. -/
def lab (x : Fin m → α) : Fin m → α × Bool := fun j => (x j, c (x j))

/-- The bad event for the index tuple `ι`: the hypothesis reconstructed from the examples at
`ι` has error `> ε` but classifies every other sample point correctly. -/
def Bad (ρ : (Fin k → α × Bool) → α → Bool) (ε : ℝ) (ι : Fin k → Fin m) (x : Fin m → α) :
    Prop :=
  ε < err r c (ρ (lab c x ∘ ι)) ∧ ∀ j, j ∉ Set.range ι → ρ (lab c x ∘ ι) (x j) = c (x j)

/-- **One index tuple**: `P[Bad ι] ≤ (1 - ε)^{m-k}`. -/
theorem bad_prob_le (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1)
    (ρ : (Fin k → α × Bool) → α → Bool) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ι : Fin k → Fin m) :
    haveI := Classical.decPred (Bad r c ρ ε ι)
    ∑ x : Fin m → α, iid r x * (if Bad r c ρ ε ι x then 1 else 0) ≤ (1 - ε) ^ (m - k) := by
  classical
  set p : Fin m → Prop := fun j => j ∈ Set.range ι
  -- the reconstructed hypothesis as a function of the coordinates in `range ι`
  set hyp : ({j // p j} → α) → α → Bool := fun y =>
    ρ (fun i => (y ⟨ι i, ⟨i, rfl⟩⟩, c (y ⟨ι i, ⟨i, rfl⟩⟩)))
  have hhyp : ∀ x : Fin m → α, hyp (fun j => x j) = ρ (lab c x ∘ ι) := fun x => rfl
  set A : ({j // p j} → α) → ℝ := fun y => if ε < err r c (hyp y) then 1 else 0
  set B : ({j // p j} → α) → α → ℝ := fun y a => if hyp y a = c a then 1 else 0
  have hind : ∀ x : Fin m → α, (if Bad r c ρ ε ι x then (1 : ℝ) else 0) =
      A (fun j => x j) * ∏ j : {j // ¬p j}, B (fun j => x j) (x j) := by
    intro x
    simp only [A, B, hhyp, Fintype.prod_boole, Bad]
    by_cases h1 : ε < err r c (ρ (lab c x ∘ ι))
    · simp only [h1, true_and, ↓reduceIte, one_mul]
      congr 1
      exact propext ⟨fun h j => h j j.property, fun h j hj => h ⟨j, hj⟩⟩
    · simp [h1]
  have hcount : m - k ≤ Fintype.card {j // ¬p j} := by
    have : Fintype.card {j // p j} ≤ k := by
      rw [Fintype.card_subtype]
      calc #(univ.filter p) ≤ #(univ.image ι) := card_le_card fun j hj => by
            obtain ⟨i, hi⟩ := (mem_filter.1 hj).2
            exact mem_image.2 ⟨i, mem_univ _, hi⟩
        _ ≤ k := card_image_le.trans (by simp)
    have := Fintype.card_subtype_compl p
    rw [Fintype.card_fin] at this
    omega
  calc ∑ x : Fin m → α, iid r x * (if Bad r c ρ ε ι x then 1 else 0)
      = ∑ x : Fin m → α, iid r x * (A (fun j => x j) *
          ∏ j : {j // ¬p j}, B (fun j => x j) (x j)) := by simp only [hind]
    _ = ∑ x : Fin m → α, iid r x * (A (fun j => x j) *
          ∏ _j : {j // ¬p j}, ∑ b, r b * B (fun j => x j) b) := sum_iid_restrict hr1 p A B
    _ ≤ ∑ x : Fin m → α, iid r x * (1 - ε) ^ (m - k) := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (iid_nonneg hr0 x)
        simp only [A, B, sum_correct r c hr1, prod_const, card_univ]
        split_ifs with he
        · rw [one_mul]
          have h0 : 0 ≤ 1 - err r c (hyp fun j => x j) := by
            linarith [err_le_one r c hr0 hr1 (hyp fun j => x j)]
          calc (1 - err r c (hyp fun j => x j)) ^ Fintype.card {j // ¬p j}
              ≤ (1 - ε) ^ Fintype.card {j // ¬p j} := pow_le_pow_left₀ h0 (by linarith) _
            _ ≤ (1 - ε) ^ (m - k) := pow_le_pow_of_le_one (by linarith) (by linarith) hcount
        · rw [zero_mul]
          exact pow_nonneg (by linarith) _
    _ = (1 - ε) ^ (m - k) := by rw [← sum_mul, sum_iid hr1, one_mul]

/-- **Sample compression implies PAC learning** (Littlestone–Warmuth). Let `κ` pick `k` indices
of the labelled sample and `ρ` reconstruct a hypothesis from them. If the reconstruction is
always consistent with the sample, its error exceeds `ε` with probability at most
`m^k (1 - ε)^{m-k}`. -/
theorem compression_pac (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1)
    (κ : (Fin m → α × Bool) → Fin k → Fin m) (ρ : (Fin k → α × Bool) → α → Bool)
    (hcons : ∀ x : Fin m → α, ∀ j, ρ (lab c x ∘ κ (lab c x)) (x j) = c (x j))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    haveI := Classical.decPred fun x : Fin m → α => ε < err r c (ρ (lab c x ∘ κ (lab c x)))
    ∑ x : Fin m → α, iid r x * (if ε < err r c (ρ (lab c x ∘ κ (lab c x))) then 1 else 0) ≤
      (m : ℝ) ^ k * (1 - ε) ^ (m - k) := by
  classical
  have hpt : ∀ x : Fin m → α,
      (if ε < err r c (ρ (lab c x ∘ κ (lab c x))) then (1 : ℝ) else 0) ≤
        ∑ ι : Fin k → Fin m, if Bad r c ρ ε ι x then 1 else 0 := by
    intro x
    split_ifs with hx
    · refine (le_of_eq ?_).trans (single_le_sum (f := fun ι =>
        if Bad r c ρ ε ι x then (1 : ℝ) else 0) (fun _ _ => by positivity)
        (mem_univ (κ (lab c x))))
      simp only [Bad, hx, true_and]
      rw [ite_eq_left_of_eq_true _ _ (eq_true fun j _ => hcons x j)]
    · exact sum_nonneg fun _ _ => by positivity
  calc ∑ x : Fin m → α, iid r x * (if ε < err r c (ρ (lab c x ∘ κ (lab c x))) then 1 else 0)
      ≤ ∑ x : Fin m → α, iid r x * ∑ ι : Fin k → Fin m, (if Bad r c ρ ε ι x then 1 else 0) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (iid_nonneg hr0 x)
    _ = ∑ ι : Fin k → Fin m, ∑ x : Fin m → α, iid r x * (if Bad r c ρ ε ι x then 1 else 0) := by
        simp only [mul_sum]
        exact sum_comm
    _ ≤ ∑ _ι : Fin k → Fin m, (1 - ε) ^ (m - k) :=
        sum_le_sum fun ι _ => by
          convert bad_prob_le r c hr0 hr1 ρ hε0 hε1 ι
    _ = (m : ℝ) ^ k * (1 - ε) ^ (m - k) := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

end SampleCompression
