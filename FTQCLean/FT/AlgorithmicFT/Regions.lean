/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Circuit

/-!
# The regions of the parities of a transversal circuit with syndrome extraction

The parities of outcomes that we need in the circuit `TimedCircuit.withExtraction` have a common
form. Fix a type `t`. On the blocks, the operator of the parity is a tensor product: a vector over
the blocks times a fixed vector `w` over the qubits of a block. The vector over the blocks is `x n`
before step `n` of the logical circuit `L` and `y n` right after it. The round `n` of syndrome
extraction changes `y n` to `x (n + 1)`; this is possible if `w` is the sum of the checks
`J : K → F2` of type `t`, and then the parity contains the outcomes of these checks in the blocks
of `y n + x (n + 1)`.

* For a detector, `w` is a check and `y n` jumps in one step.
* For a logical output, `w` is a logical operator, or any vector orthogonal to the checks of the
  other type, and `x (n + 1) = y n`: the parity contains no syndrome.

During a round the operator is spread over the data qubits and the ancillas. The circuit measures
all `Z`-checks before all `X`-checks, and this gives the explicit formula
`TimedCircuit.region`.

## Main definitions

* `TimedCircuit.region`: the region in the step `o` of round `n`.
* `TimedCircuit.regionMask`: the parity.
* `TimedCircuit.IsLogicalRegion`: the conditions on `x` and `y`.

## Main statements

* `TimedCircuit.isRegion_withExtraction`: `region` is the region of the parity `regionMask`.
-/

open Finset Matrix

namespace TimedCircuit

variable {β ι K : Type} [DecidableEq β] [Fintype ι] [Fintype K]

/-- **The logical part of a region** of type `t`: the vectors `x n` and `y n` over the blocks,
before and after step `n` of the logical circuit, obey the pull-back rules of the operations of
`L`. The vector `v` tells which measured blocks belong to the parity. The round `n` of syndrome
extraction can only change the vector on live blocks. -/
structure IsLogicalRegion (L : TimedCircuit β) (t : CheckBasis) (v : β → F2) (x y : ℕ → β → F2) :
    Prop where
  /-- The region is empty at the end. -/
  last : x L.N = 0
  /-- The pull-back rules. -/
  pull : ∀ n < L.N, ∀ op ∈ L.ops n, op.Pull v (fun _ => t) (fun _ => t) (x n) (y n)
  /-- Blocks without operation. -/
  stay : ∀ n < L.N, ∀ b, (∀ op ∈ L.ops n, b ∉ op.support) → x n b = y n b
  /-- Blocks without syndrome extraction. -/
  live : ∀ n < L.N, ∀ b, ¬ L.Live (n + 1) b → y n b = x (n + 1) b

variable (L : TimedCircuit β) (τ : K → CheckBasis) (H : Matrix K ι F2) {D : ℕ}
  (col : K → ι → Fin D) (t : CheckBasis) (w : ι → F2) (J : K → F2) (x y : ℕ → β → F2)

/-- **The region** in the step `o` of round `n`. The syndrome of the check `j` in the block `b`
belongs to the parity with the coefficient `(y n b + x (n + 1) b) * J j`. -/
def region (n o : ℕ) : L.PhysicalQubit ι K → F2
  | .inl (b, i) => if o = 0 then x n b * w i else
      x (n + 1) b * w i + (y n b + x (n + 1) b) *
        ∑ j, if o ≤ slot τ col j i then J j * H j i else 0
  | .inr (k, b, j) =>
      if τ j = t then
        (if n < k ∨ n = k ∧ o ≤ 2 * D + 1 then (y k b + x (k + 1) b) * J j else 0)
      else if L.Live (k + 1) b then
        (if t = .Z then x (k + 1) b else y k b) *
          ∑ i, if n < k ∨ n = k ∧ o ≤ slot τ col j i then H j i * w i else 0
      else 0

/-- **The parity**: the outcomes of the qubits of the measured blocks `v` with the coefficients `w`,
and the syndromes of the checks `J` in the blocks of `y n + x (n + 1)`. -/
def regionMask (v : β → F2) : L.PhysicalQubit ι K → F2
  | .inl (b, i) => v b * w i
  | .inr (k, b, j) => (y k b + x (k + 1) b) * J j

variable {L τ H col t w J x y} {v : β → F2}

section Step

omit [Fintype ι] in
/-- The checks measured from the step `o` on, after one more step. -/
theorem sum_slot_succ (o : ℕ) (i : ι) :
    (∑ j, if o ≤ slot τ col j i then J j * H j i else 0) =
      (∑ j, if o + 1 ≤ slot τ col j i then J j * H j i else 0) +
        ∑ j, if o = slot τ col j i then J j * H j i else 0 := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h1 : o = slot τ col j i
  · simp [← h1]
  · by_cases h2 : o + 1 ≤ slot τ col j i
    · simp [h1, h2, show o ≤ slot τ col j i by omega]
    · simp [h1, h2, show ¬ o ≤ slot τ col j i by omega]

/-- The region of a data qubit after the transversal operations. -/
theorem region_data_one
    (hJw : (∀ i, ∑ j, J j * H j i = w i) ∨ ∀ n b, y n b = x (n + 1) b) (n : ℕ) (b : β) (i : ι) :
    L.region τ H col t w J x y n 1 (.inl (b, i)) = y n b * w i := by
  have h1 : (∑ j, if 1 ≤ slot τ col j i then J j * H j i else 0) = ∑ j, J j * H j i :=
    sum_congr rfl fun j _ => ite_eq_left (slot_pos j i)
  simp only [region, one_ne_zero, ite_false, h1]
  rcases hJw with h | h
  · rw [h, ← add_mul, ← add_assoc, add_comm (x (n + 1) b), add_assoc, F2.add_self, add_zero]
  · rw [h, F2.add_self, zero_mul, add_zero]

/-- The region of a data qubit during syndrome extraction. -/
theorem region_data_succ {n o : ℕ} (ho : o ≠ 0) (b : β) (i : ι) :
    L.region τ H col t w J x y n o (.inl (b, i)) =
      L.region τ H col t w J x y n (o + 1) (.inl (b, i)) + (y n b + x (n + 1) b) *
        ∑ j, if o = slot τ col j i then J j * H j i else 0 := by
  simp only [region, ho, Nat.succ_ne_zero, ite_false, sum_slot_succ o i]
  ring

/-- The end of a round is the beginning of the next. -/
theorem region_round (n : ℕ) :
    L.region τ H col t w J x y n (2 * D + 2) = L.region τ H col t w J x y (n + 1) 0 := by
  funext q
  rcases q with ⟨b, i⟩ | ⟨k, b, j⟩
  · have h1 : (∑ j, if 2 * D + 2 ≤ slot τ col j i then J j * H j i else 0) = 0 :=
      sum_eq_zero fun j _ => ite_eq_right (by have := slot_le (τ := τ) (col := col) j i; omega)
    simp [region, h1]
  · have h1 : (n < k ∨ n = k ∧ 2 * D + 2 ≤ 2 * D + 1) ↔
        (n + 1 < k ∨ n + 1 = k ∧ 0 ≤ 2 * D + 1) := by omega
    have h2 : ∀ i, (n < k ∨ n = k ∧ 2 * D + 2 ≤ slot τ col j i) ↔
        (n + 1 < k ∨ n + 1 = k ∧ 0 ≤ slot τ col j i) := fun i => by
      have := slot_le (τ := τ) (col := col) j i
      omega
    simp only [region, h1, h2]

/-- The region of an ancilla of type `t` changes only in its measurement. -/
theorem region_ancilla_own {n o : ℕ} {k : Fin L.N} {b : β} {j : K} (hj : τ j = t)
    (ho : ¬ (n = k ∧ o = 2 * D + 1)) (ho' : o ≤ 2 * D + 1) :
    L.region τ H col t w J x y n o (.inr (k, b, j)) =
      L.region τ H col t w J x y n (o + 1) (.inr (k, b, j)) := by
  have h : (n < k ∨ n = k ∧ o ≤ 2 * D + 1) ↔ (n < k ∨ n = k ∧ o + 1 ≤ 2 * D + 1) := by omega
  simp only [region, hj, ite_true, h]

/-- The region of an ancilla of the other type changes only in its gates. -/
theorem region_ancilla_other {n o : ℕ} {k : Fin L.N} {b : β} {j : K} (hj : τ j ≠ t) :
    L.region τ H col t w J x y n o (.inr (k, b, j)) =
      L.region τ H col t w J x y n (o + 1) (.inr (k, b, j)) +
        if L.Live (k + 1) b then (if t = .Z then x (k + 1) b else y k b) *
          ∑ i, if n = k ∧ o = slot τ col j i then H j i * w i else 0 else 0 := by
  simp only [region, hj, ite_false]
  by_cases hl : L.Live (k + 1) b
  swap
  · simp [hl]
  simp only [hl, ite_true]
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases h1 : n = k ∧ o = slot τ col j i
  · have h2 : ¬ (n < k ∨ n = k ∧ o + 1 ≤ slot τ col j i) := by omega
    have h3 : n < k ∨ n = k ∧ o ≤ slot τ col j i := by omega
    rw [ite_eq_left h1, ite_eq_left h3, ite_eq_right h2, zero_add]
  · have h2 : (n < k ∨ n = k ∧ o ≤ slot τ col j i) ↔
      (n < k ∨ n = k ∧ o + 1 ≤ slot τ col j i) := by omega
    simp only [h1, h2, ite_false, add_zero]

/-- The region of a data qubit in a round, seen by the ancillas of the other type. -/
theorem region_data_other (hJ : ∀ j, J j ≠ 0 → τ j = t)
    (hJw : (∀ i, ∑ j, J j * H j i = w i) ∨ ∀ n b, y n b = x (n + 1) b) {j : K} (hj : τ j ≠ t)
    (n : ℕ) (b : β) (i : ι) :
    L.region τ H col t w J x y n (slot τ col j i + 1) (.inl (b, i)) =
      (if t = .Z then x (n + 1) b else y n b) * w i := by
  simp only [region, Nat.succ_ne_zero, ite_false]
  by_cases ht : t = .Z
  · subst ht
    have h1 : (∑ j', if slot τ col j i + 1 ≤ slot τ col j' i then J j' * H j' i else 0) = 0 := by
      refine sum_eq_zero fun j' _ => ?_
      by_cases h : J j' = 0
      · simp [h]
      have h2 := slot_le_of_eq (col := col) (hJ j' h) i
      have h3 := lt_slot_of_ne (col := col) hj i
      exact ite_eq_right (by omega)
    simp only [h1, ite_true, mul_zero, add_zero]
  · have hZ : τ j = .Z := by cases h1 : τ j <;> cases h2 : t <;> simp_all
    have h1 : (∑ j', if slot τ col j i + 1 ≤ slot τ col j' i then J j' * H j' i else 0) =
        ∑ j', J j' * H j' i := by
      refine sum_congr rfl fun j' _ => ?_
      by_cases h : J j' = 0
      · simp [h]
      have h2 := lt_slot_of_ne (col := col) (fun h' => ht ((hJ j' h).symm.trans h')) i
      have h3 := slot_le_of_eq (col := col) hZ i
      exact ite_eq_left (by omega)
    simp only [h1, ht, ite_false]
    rcases hJw with h | h
    · rw [h, ← add_mul, ← add_assoc, add_comm (x (n + 1) b), add_assoc, F2.add_self, add_zero]
    · rw [h, F2.add_self, zero_mul, add_zero]

end Step

/-- The region changes only on the qubits of an operation. -/
theorem region_rest [DecidableEq ι] [DecidableEq K] (hx : L.IsLogicalRegion t v x y)
    (hJw : (∀ i, ∑ j, J j * H j i = w i) ∨ ∀ n b, y n b = x (n + 1) b) {n o : ℕ} (hn : n < L.N)
    (ho : o < 2 * D + 2) {q : L.PhysicalQubit ι K}
    (hq : ∀ op, L.HasGate τ H col n o op → q ∉ op.support) :
    L.region τ H col t w J x y n o q = L.region τ H col t w J x y n (o + 1) q := by
  rcases q with ⟨b, i⟩ | ⟨k, b, j⟩
  · rcases Nat.eq_zero_or_pos o with rfl | ho'
    · rw [region_data_one hJw]
      simp only [region, ite_true]
      rw [hx.stay n hn b fun op hop hb => hq _ (.data hop rfl i) ?_]
      rw [TimedOp.support_map]
      exact mem_image_of_mem _ hb
    rw [region_data_succ ho'.ne']
    by_cases hl : L.Live (n + 1) b
    · rw [sum_eq_zero fun j _ => ?_, mul_zero, add_zero]
      split_ifs with h
      · by_cases hi : H j i = 0
        · rw [hi, mul_zero]
        · exact absurd (mem_support_checkGate.2 (.inl rfl))
            (hq _ (.check (k := ⟨n, hn⟩) rfl hl hi h))
      · rfl
    · rw [hx.live n hn b hl, F2.add_self, zero_mul, add_zero]
  by_cases hj : τ j = t
  · by_cases h : n = k ∧ o = 2 * D + 1
    · by_cases hl : L.Live (k + 1) b
      · exact absurd (mem_singleton_self _) (hq _ (.measAncilla h.1 hl h.2 j))
      · simp only [region, hj, ite_true, hx.live k k.isLt b hl, F2.add_self, zero_mul, ite_self]
    · exact region_ancilla_own hj h (by omega)
  · rw [region_ancilla_other hj]
    by_cases hl : L.Live (k + 1) b
    · rw [ite_eq_left hl, sum_eq_zero fun i _ => ?_, mul_zero, add_zero]
      split_ifs with h
      · by_cases hi : H j i = 0
        · rw [hi, zero_mul]
        · exact absurd (mem_support_checkGate.2 (.inr rfl)) (hq _ (.check h.1 hl hi h.2))
      · rfl
    · rw [ite_eq_right hl, add_zero]

/-- The change of the region in a gate of the syndrome extraction. -/
theorem region_check (hcol : IsSchedule τ H col) (hJ : ∀ j, J j ≠ 0 → τ j = t)
    (hJw : (∀ i, ∑ j, J j * H j i = w i) ∨ ∀ n b, y n b = x (n + 1) b) {k : Fin L.N} {b : β}
    {j : K} {i : ι} (hl : L.Live (k + 1) b) (hi : H j i ≠ 0) :
    L.region τ H col t w J x y k (slot τ col j i) (.inl (b, i)) =
        L.region τ H col t w J x y k (slot τ col j i + 1) (.inl (b, i)) +
          (if τ j = t then L.region τ H col t w J x y k (slot τ col j i + 1) (.inr (k, b, j))
            else 0) ∧
      L.region τ H col t w J x y k (slot τ col j i) (.inr (k, b, j)) =
        L.region τ H col t w J x y k (slot τ col j i + 1) (.inr (k, b, j)) +
          if τ j = t then 0
            else L.region τ H col t w J x y k (slot τ col j i + 1) (.inl (b, i)) := by
  classical
  have h1 := slot_pos (τ := τ) (col := col) j i
  have h2 := slot_le (τ := τ) (col := col) j i
  have hi1 : H j i = 1 := (F2.eq_zero_or_eq_one _).resolve_left hi
  constructor
  · rw [region_data_succ (by omega)]
    congr 1
    by_cases hj : τ j = t
    · rw [sum_eq_single j (fun j' _ hne => ?_) (by simp)]
      · have h3 : slot τ col j i + 1 ≤ 2 * D + 1 := by omega
        simp [region, hj, hi1, h3]
      · split_ifs with h
        · by_cases hi' : H j' i = 0
          · rw [hi', mul_zero]
          · obtain ⟨h4, h5⟩ := eq_of_slot_eq h
            exact absurd (hcol.2 i j j' h4 hi hi' h5).symm hne
        · rfl
    · rw [ite_eq_right hj, sum_eq_zero fun j' _ => ?_, mul_zero]
      split_ifs with h
      · by_cases h3 : J j' = 0
        · rw [h3, zero_mul]
        · exact absurd ((eq_of_slot_eq h).1.trans (hJ j' h3)) hj
      · rfl
  · by_cases hj : τ j = t
    · rw [ite_eq_left hj, add_zero]
      exact region_ancilla_own hj (by omega) (by omega)
    · rw [region_ancilla_other hj, ite_eq_left hl, ite_eq_right hj, region_data_other hJ hJw hj]
      congr 2
      rw [sum_eq_single i (fun i' _ hne => ?_) (by simp)]
      · simp [hi1]
      · split_ifs with h
        · by_cases hi' : H j i' = 0
          · rw [hi', zero_mul]
          · exact absurd (hcol.1 j i i' hi hi' (eq_of_slot_eq h.2).2).symm hne
        · rfl

/-- The pull-back rules of the physical operations. -/
theorem region_pull (hcol : IsSchedule τ H col) (hL : ∀ n b, .had b ∉ L.ops n)
    (hJ : ∀ j, J j ≠ 0 → τ j = t)
    (hJw : (∀ i, ∑ j, J j * H j i = w i) ∨ ∀ n b, y n b = x (n + 1) b)
    (hx : L.IsLogicalRegion t v x y) {n o : ℕ} (hn : n < L.N)
    {op : TimedOp (L.PhysicalQubit ι K)} (hop : L.HasGate τ H col n o op) :
    op.Pull (L.regionMask w J x y v) (fun _ => t) (fun _ => t)
      (L.region τ H col t w J x y n o) (L.region τ H col t w J x y n (o + 1)) := by
  cases hop with
  | data h ho i =>
    subst ho
    have h0 : ∀ b, L.region τ H col t w J x y n 0 (.inl (b, i)) = x n b * w i := fun b => by
      simp [region]
    have h1 := hx.pull n hn _ h
    rename_i lop
    cases lop with
    | prep s b | idle b => exact ⟨rfl, by rw [region_data_one hJw, h0, h1.2]⟩
    | had b => exact absurd h (hL n b)
    | cnot c d =>
      obtain ⟨-, -, -, h2, h3⟩ := h1
      refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> rw [region_data_one hJw, region_data_one hJw, h0]
      · rw [h2, add_mul, ite_mul, zero_mul]
      · rw [h3, add_mul, ite_mul, zero_mul]
    | meas s b =>
      obtain ⟨-, h2, h3⟩ := h1
      refine ⟨rfl, ?_, fun hne => ?_⟩
      · rw [region_data_one hJw, h0, h2, add_mul]
        rfl
      · obtain ⟨h4, h5⟩ := h3 hne
        refine ⟨?_, by rw [region_data_one hJw, h5, zero_mul]⟩
        change v b * w i = 0
        rw [h4, zero_mul]
  | prepAncilla hk h ho j =>
    subst ho
    refine ⟨rfl, ?_⟩
    by_cases hj : τ j = t
    · exact region_ancilla_own hj (by omega) (by omega)
    · rw [region_ancilla_other hj, sum_eq_zero fun i _ => ?_, mul_zero, ite_self, add_zero]
      have := slot_pos (τ := τ) (col := col) j i
      exact ite_eq_right (by omega)
  | check hk h hi ho =>
    subst hk ho
    obtain ⟨h1, h2⟩ := region_check (x := x) (y := y) hcol hJ hJw h hi
    unfold checkGate
    split_ifs with hz
    · refine ⟨rfl, rfl, rfl, h1.trans ?_, h2.trans ?_⟩
      · rw [hz]
        simp only [eq_comm]
      · rw [hz]
        simp only [eq_comm]
    · rename_i k b j i
      have hz' : ∀ t : CheckBasis, τ j = t ↔ ¬ t = .Z := by
        intro t
        cases h3 : τ j <;> cases t <;> simp_all
      refine ⟨rfl, rfl, rfl, h2.trans ?_, h1.trans ?_⟩
      · by_cases ht : t = .Z <;> simp [hz', ht]
      · by_cases ht : t = .Z <;> simp [hz', ht]
  | measAncilla hk h ho j =>
    subst hk ho
    rename_i k b
    by_cases hj : τ j = t
    · refine ⟨rfl, ?_, fun hne => absurd hj.symm hne⟩
      simp [region, regionMask, hj]
    · have h1 : L.region τ H col t w J x y k (2 * D + 1 + 1) (.inr (k, b, j)) = 0 := by
        have h2 : ∀ i, ¬ 2 * D + 1 + 1 ≤ slot τ col j i := fun i => by
          have := slot_le (τ := τ) (col := col) j i
          omega
        simp [region, hj, h2]
      have h2 : L.regionMask w J x y v (.inr (k, b, j)) = 0 := by
        have : J j = 0 := by
          by_contra h
          exact hj (hJ j h)
        simp [regionMask, this]
      refine ⟨rfl, ?_, fun _ => ⟨h2, h1⟩⟩
      rw [h1, h2, region_ancilla_other hj, h1, sum_eq_zero fun i _ => ?_, mul_zero, ite_self]
      have := slot_le (τ := τ) (col := col) j i
      exact ite_eq_right (by omega)

variable [DecidableEq ι] [DecidableEq K] [Fintype β]

/-- **The region of a parity of the physical circuit.** Here `J` contains only checks of
type `t`, and either `w` is the sum of the checks `J`, or the vector over the blocks does not change
in the syndrome extraction. -/
theorem isRegion_withExtraction (hcol : IsSchedule τ H col) (hL : ∀ n b, .had b ∉ L.ops n)
    (hJ : ∀ j, J j ≠ 0 → τ j = t)
    (hJw : (∀ i, ∑ j, J j * H j i = w i) ∨ ∀ n b, y n b = x (n + 1) b)
    (hx : L.IsLogicalRegion t v x y) :
    (L.withExtraction τ H col hcol).IsRegion (fun _ _ => t) (L.regionMask w J x y v)
      (fun m => L.region τ H col t w J x y (m / (2 * D + 2)) (m % (2 * D + 2))) := by
  have hstep : ∀ m, L.region τ H col t w J x y ((m + 1) / (2 * D + 2)) ((m + 1) % (2 * D + 2)) =
      L.region τ H col t w J x y (m / (2 * D + 2)) (m % (2 * D + 2) + 1) := by
    intro m
    have hlt := Nat.mod_lt m (show 0 < 2 * D + 2 by omega)
    by_cases h : m % (2 * D + 2) + 1 = 2 * D + 2
    · rw [h, region_round]
      congr 1
      · rw [Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.one_mod_eq_one.2
          (by omega), h, Nat.mod_self]))]
      · rw [Nat.add_mod, Nat.one_mod_eq_one.2 (by omega), h, Nat.mod_self]
    · have h1 : (m + 1) % (2 * D + 2) = m % (2 * D + 2) + 1 := by
        rw [Nat.add_mod, Nat.one_mod_eq_one.2 (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.succ_div_of_not_dvd fun h2 => by
        rw [Nat.dvd_iff_mod_eq_zero, h1] at h2
        omega]
  have hdiv : ∀ {m}, m < (2 * D + 2) * L.N → m / (2 * D + 2) < L.N := fun h =>
    Nat.div_lt_of_lt_mul h
  constructor
  · change L.region τ H col t w J x y ((2 * D + 2) * L.N / (2 * D + 2))
      ((2 * D + 2) * L.N % (2 * D + 2)) = 0
    rw [Nat.mul_div_cancel_left _ (by omega), Nat.mul_mod_right]
    funext q
    rcases q with ⟨b, i⟩ | ⟨k, b, j⟩
    · simp [region, hx.last]
    · have hk : ¬ L.N < k := by omega
      have hk' : L.N ≠ k := by omega
      simp [region, hk, hk']
  · intro m hm op hop
    rw [hstep]
    rcases mem_withExtraction_ops.1 hop with h | ⟨q, rfl, -, h⟩
    · exact region_pull hcol hL hJ hJw hx (hdiv hm) h
    · exact ⟨rfl, region_rest hx hJw (hdiv hm) (Nat.mod_lt _ (by omega)) h⟩
  · intro m hm q hq
    rw [hstep]
    exact ⟨rfl, region_rest hx hJw (hdiv hm) (Nat.mod_lt _ (by omega)) fun op h =>
      hq op (mem_withExtraction_ops.2 (.inl h))⟩

end TimedCircuit
