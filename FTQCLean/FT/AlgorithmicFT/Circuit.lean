/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.Timed

/-!
# Transversal circuits with one round of syndrome extraction per step

A logical circuit on blocks of a CSS code is a timed circuit `L` on the set `β` of blocks: in each
step, blocks are prepared in `|0̄⟩` or `|+̄⟩`, pairs of blocks take part in transversal `CNOT`
gates, blocks are measured transversally, or blocks wait. Zhou et al. (`2406.17653v2`) show that
one round of syndrome extraction after each step is enough, if all outcomes are decoded together.

This file constructs the circuit of physical qubits. The code has the checks `j : K`, where `τ j`
is the type of a check and the row `H j` its support. One step of `L` becomes `2 D + 2` steps:

| step | operations |
|---|---|
| `0` | the transversal operations of `L`; preparation of the ancillas |
| `1, …, D` | `CNOT` gates from the data qubits to the ancillas of the `Z`-checks |
| `D + 1, …, 2 D` | `CNOT` gates from the ancillas of the `X`-checks to the data qubits |
| `2 D + 1` | measurement of the ancillas |

The gate between the qubit `i` and the ancilla of the check `j` has the position `col j i < D` in
its group. An ancilla is a new qubit in every round, and it is prepared and measured in the basis
`τ j`. A block has a syndrome extraction only while it is live, that is, between its preparation and
its measurement. A live qubit that takes part in no operation of a step waits, so it is exposed to
noise.

## Main definitions

* `TimedCircuit.Live`: a block is prepared and not yet measured.
* `TimedCircuit.IsTransversal`: the conditions on the logical circuit.
* `TimedCircuit.withExtraction`: the physical circuit.
-/

open Finset

/-- An operation on renamed qubits. -/
def TimedOp.map {ι ι' : Type*} (f : ι → ι') : TimedOp ι → TimedOp ι'
  | prep b q => prep b (f q)
  | idle q => idle (f q)
  | had q => had (f q)
  | cnot c t => cnot (f c) (f t)
  | meas b q => meas b (f q)

theorem TimedOp.support_map {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι'] (f : ι → ι')
    (op : TimedOp ι) : (op.map f).support = op.support.image f := by
  cases op <;> simp [map, support, image_insert]

namespace TimedCircuit

variable {β : Type} [DecidableEq β]

/-- The block `b` is **live** before step `n`: it was prepared, and it was not measured. -/
def Live (L : TimedCircuit β) (n : ℕ) (b : β) : Prop :=
  (∃ m < n, ∃ t, .prep t b ∈ L.ops m) ∧ ∀ m < n, ∀ t, .meas t b ∉ L.ops m

instance (L : TimedCircuit β) (n : ℕ) (b : β) : Decidable (L.Live n b) := by
  unfold Live
  infer_instance

/-- **The conditions on a logical circuit**: it has no Hadamard gates, a block `b` is prepared at
most once, in the basis `pb b`, and measured in the basis `mb b`, and it takes part in other
operations only while it is live. -/
structure IsTransversal (L : TimedCircuit β) (pb mb : β → CheckBasis) : Prop where
  /-- There are no Hadamard gates. -/
  had_notMem : ∀ n b, .had b ∉ L.ops n
  /-- The preparations have the bases `pb`. -/
  prep_eq : ∀ n t b, .prep t b ∈ L.ops n → t = pb b
  /-- The measurements have the bases `mb`. -/
  meas_eq : ∀ n t b, .meas t b ∈ L.ops n → t = mb b
  /-- A block is prepared at most once. -/
  prep_unique : ∀ n m t s b, .prep t b ∈ L.ops n → .prep s b ∈ L.ops m → n = m
  /-- All other operations act on live blocks. -/
  live : ∀ n, ∀ op ∈ L.ops n, (∀ t b, op ≠ .prep t b) → ∀ b ∈ op.support, L.Live n b

theorem Live.not_prep {L : TimedCircuit β} {pb mb : β → CheckBasis}
    (hL : L.IsTransversal pb mb) {n : ℕ} {b : β} (h : L.Live n b) (t : CheckBasis) :
    .prep t b ∉ L.ops n := by
  obtain ⟨⟨m, hm, s, hs⟩, -⟩ := h
  exact fun ht => hm.ne (hL.prep_unique _ _ _ _ _ hs ht)

theorem Live.of_succ {L : TimedCircuit β} {n : ℕ} {b : β} (h : L.Live (n + 1) b)
    (hp : ∀ t, .prep t b ∉ L.ops n) : L.Live n b := by
  obtain ⟨⟨m, hm, s, hs⟩, h2⟩ := h
  refine ⟨⟨m, ?_, s, hs⟩, fun m hm => h2 m (by omega)⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
  · exact h
  · exact absurd hs (hp s)

theorem Live.succ {L : TimedCircuit β} {n : ℕ} {b : β} (h : L.Live n b)
    (hm : ∀ t, .meas t b ∉ L.ops n) : L.Live (n + 1) b := by
  obtain ⟨⟨m, hm', s, hs⟩, h2⟩ := h
  refine ⟨⟨m, by omega, s, hs⟩, fun m hmn => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hmn with h | rfl
  · exact h2 m h
  · exact hm

theorem live_succ_of_prep {L : TimedCircuit β} {pb mb : β → CheckBasis}
    (hL : L.IsTransversal pb mb) {n : ℕ} {b : β} {t : CheckBasis}
    (h : .prep t b ∈ L.ops n) : L.Live (n + 1) b := by
  refine ⟨⟨n, n.lt_succ_self, t, h⟩, fun m hm s hs => ?_⟩
  obtain ⟨⟨m', hm', s', hs'⟩, -⟩ := hL.live m _ hs (by simp) b (by simp [TimedOp.support])
  have := hL.prep_unique _ _ _ _ _ h hs'
  omega

/-- After the measurement of a block no operation acts on it. -/
theorem IsTransversal.notMem_support_of_meas {L : TimedCircuit β} {pb mb : β → CheckBasis}
    (hL : L.IsTransversal pb mb) {n m : ℕ} {t : CheckBasis} {b : β} (h : .meas t b ∈ L.ops n)
    (hm : n < m) {op : TimedOp β} (hop : op ∈ L.ops m) : b ∉ op.support := by
  intro hb
  have hn := hL.live n _ h (by simp) b (by simp [TimedOp.support])
  by_cases hp : ∃ s b', op = .prep s b'
  · obtain ⟨s, b', rfl⟩ := hp
    obtain rfl : b = b' := by simpa [TimedOp.support] using hb
    obtain ⟨⟨m', hm', s', hs'⟩, -⟩ := hn
    have := hL.prep_unique _ _ _ _ _ hop hs'
    omega
  · push Not at hp
    exact (hL.live m op hop hp b hb).2 n hm t h

/-- Before the preparation of a block no operation acts on it. -/
theorem IsTransversal.notMem_support_of_prep {L : TimedCircuit β} {pb mb : β → CheckBasis}
    (hL : L.IsTransversal pb mb) {n m : ℕ} {t : CheckBasis} {b : β} (h : .prep t b ∈ L.ops n)
    (hm : m < n) {op : TimedOp β} (hop : op ∈ L.ops m) : b ∉ op.support := by
  intro hb
  by_cases hp : ∃ s b', op = .prep s b'
  · obtain ⟨s, b', rfl⟩ := hp
    obtain rfl : b = b' := by simpa [TimedOp.support] using hb
    have := hL.prep_unique _ _ _ _ _ h hop
    omega
  · push Not at hp
    obtain ⟨⟨m', hm', s', hs'⟩, -⟩ := hL.live m op hop hp b hb
    have := hL.prep_unique _ _ _ _ _ h hs'
    omega

section Extraction

variable {ι K : Type} [DecidableEq ι] [DecidableEq K] (L : TimedCircuit β) (τ : K → CheckBasis)
  (H : Matrix K ι F2) {D : ℕ} (col : K → ι → Fin D)

/-- The step of a round in which the gate between the qubit `i` and the ancilla of the check `j`
takes place. -/
def slot (j : K) (i : ι) : ℕ :=
  1 + (if τ j = .Z then 0 else D) + col j i

/-- The physical qubits: the qubits of the blocks, and the ancillas of the checks in every round. -/
abbrev PhysicalQubit (L : TimedCircuit β) (ι K : Type) : Type :=
  (β × ι) ⊕ (Fin L.N × β × K)

/-- The gate between the qubit `i` of the block `b` and the ancilla of the check `j` in round `k`:
the ancilla of a `Z`-check is the target, the ancilla of an `X`-check is the control. -/
def checkGate (k : Fin L.N) (b : β) (j : K) (i : ι) : TimedOp (L.PhysicalQubit ι K) :=
  if τ j = .Z then .cnot (.inl (b, i)) (.inr (k, b, j)) else .cnot (.inr (k, b, j)) (.inl (b, i))

/-- The operations in the step `o` of round `n`, apart from waiting: the transversal operations of
`L`, and the syndrome extraction of the blocks that are live after step `n` of `L`. -/
inductive HasGate (n o : ℕ) : TimedOp (L.PhysicalQubit ι K) → Prop
  | data {op} (h : op ∈ L.ops n) (ho : o = 0) (i : ι) :
      HasGate n o (op.map fun b => .inl (b, i))
  | prepAncilla {k : Fin L.N} {b} (hk : n = k) (h : L.Live (k + 1) b) (ho : o = 0) (j : K) :
      HasGate n o (.prep (τ j) (.inr (k, b, j)))
  | check {k : Fin L.N} {b j i} (hk : n = k) (h : L.Live (k + 1) b) (hi : H j i ≠ 0)
      (ho : o = slot τ col j i) : HasGate n o (L.checkGate τ k b j i)
  | measAncilla {k : Fin L.N} {b} (hk : n = k) (h : L.Live (k + 1) b) (ho : o = 2 * D + 1)
      (j : K) : HasGate n o (.meas (τ j) (.inr (k, b, j)))

/-- The qubit takes part in the step `o` of round `n`: it belongs to a live block. -/
def Present (n o : ℕ) : L.PhysicalQubit ι K → Prop
  | .inl (b, _) => if o = 0 then L.Live n b else L.Live (n + 1) b
  | .inr (k, b, _) => n = k ∧ o ≠ 0 ∧ L.Live (k + 1) b

/-- The operations in the step `o` of round `n`: the gates, and the waiting live qubits. -/
def HasTimedOp (n o : ℕ) (op : TimedOp (L.PhysicalQubit ι K)) : Prop :=
  L.HasGate τ H col n o op ∨ ∃ q, op = .idle q ∧ L.Present n o q ∧
    ∀ op', L.HasGate τ H col n o op' → q ∉ op'.support

variable {L τ H col}

omit [DecidableEq ι] [DecidableEq K] in
theorem slot_pos (j : K) (i : ι) : 1 ≤ slot τ col j i := by
  unfold slot
  omega

omit [DecidableEq ι] [DecidableEq K] in
theorem slot_le (j : K) (i : ι) : slot τ col j i ≤ 2 * D := by
  have := (col j i).isLt
  unfold slot
  split_ifs <;> omega

omit [DecidableEq ι] [DecidableEq K] in
theorem slot_le_of_eq {j : K} (h : τ j = .Z) (i : ι) : slot τ col j i ≤ D := by
  have := (col j i).isLt
  simp only [slot, h, ite_true]
  omega

omit [DecidableEq ι] [DecidableEq K] in
theorem lt_slot_of_ne {j : K} (h : τ j ≠ .Z) (i : ι) : D < slot τ col j i := by
  simp only [slot, h, ite_false]
  omega

omit [DecidableEq ι] [DecidableEq K] in
/-- Two gates of a step have the same type of check and the same position. -/
theorem eq_of_slot_eq {j j' : K} {i i' : ι} (h : slot τ col j i = slot τ col j' i') :
    τ j = τ j' ∧ col j i = col j' i' := by
  have h1 := (col j i).isLt
  have h2 := (col j' i').isLt
  unfold slot at h
  have hτ : τ j = .Z ↔ τ j' = .Z := by
    constructor <;> intro hz <;> by_contra hn <;> simp only [hz, hn, ite_true, ite_false] at h <;>
      omega
  have h3 : τ j = τ j' := by
    cases a : τ j <;> cases b : τ j' <;> simp_all
  refine ⟨h3, Fin.ext ?_⟩
  rw [h3] at h
  omega

/-- **The positions of the gates**: the gates of a check are in different steps, and so are the
gates of checks of the same type on a qubit. -/
def IsSchedule (τ : K → CheckBasis) (H : Matrix K ι F2) (col : K → ι → Fin D) : Prop :=
  (∀ j i i', H j i ≠ 0 → H j i' ≠ 0 → col j i = col j i' → i = i') ∧
    ∀ i j j', τ j = τ j' → H j i ≠ 0 → H j' i ≠ 0 → col j i = col j' i → j = j'

omit [DecidableEq ι] [DecidableEq K] in
theorem checkGate_ne_cnot {k : Fin L.N} {b : β} {j : K} {i : ι}
    {q : L.PhysicalQubit ι K} : L.checkGate τ k b j i ≠ .cnot q q := by
  unfold checkGate
  split_ifs <;> simp only [ne_eq, TimedOp.cnot.injEq, not_and] <;> rintro rfl <;> simp

theorem mem_support_checkGate {k : Fin L.N} {b : β} {j : K} {i : ι} {q : L.PhysicalQubit ι K} :
    q ∈ (L.checkGate τ k b j i).support ↔ q = .inl (b, i) ∨ q = .inr (k, b, j) := by
  unfold checkGate
  split_ifs <;> simp [TimedOp.support, or_comm]

/-- The operations on a data qubit. -/
theorem HasGate.of_mem_data {n o : ℕ} {op : TimedOp (L.PhysicalQubit ι K)}
    (h : L.HasGate τ H col n o op) {b : β} {i : ι} (hq : .inl (b, i) ∈ op.support) :
    (o = 0 ∧ ∃ lop ∈ L.ops n, b ∈ lop.support ∧ op = lop.map fun b => .inl (b, i)) ∨
      ∃ (k : Fin L.N) (j : K), n = k ∧ L.Live (k + 1) b ∧ H j i ≠ 0 ∧ o = slot τ col j i ∧
        op = L.checkGate τ k b j i := by
  cases h with
  | data h ho i' =>
    rw [TimedOp.support_map, mem_image] at hq
    obtain ⟨b', hb', h'⟩ := hq
    obtain ⟨rfl, rfl⟩ : b' = b ∧ i' = i := by simpa using h'
    exact .inl ⟨ho, _, h, hb', rfl⟩
  | prepAncilla hk h ho j => simp [TimedOp.support] at hq
  | measAncilla hk h ho j => simp [TimedOp.support] at hq
  | check hk h hi ho =>
    rw [mem_support_checkGate] at hq
    obtain ⟨rfl, rfl⟩ : b = _ ∧ i = _ := by simpa using hq
    exact .inr ⟨_, _, hk, h, hi, ho, rfl⟩

/-- The operations on an ancilla. -/
theorem HasGate.of_mem_ancilla {n o : ℕ} {op : TimedOp (L.PhysicalQubit ι K)}
    (h : L.HasGate τ H col n o op) {k : Fin L.N} {b : β} {j : K}
    (hq : .inr (k, b, j) ∈ op.support) : n = k ∧ L.Live (k + 1) b ∧
      ((o = 0 ∧ op = .prep (τ j) (.inr (k, b, j))) ∨
        (o = 2 * D + 1 ∧ op = .meas (τ j) (.inr (k, b, j))) ∨
        ∃ i, H j i ≠ 0 ∧ o = slot τ col j i ∧ op = L.checkGate τ k b j i) := by
  cases h with
  | data h ho i' =>
    rw [TimedOp.support_map, mem_image] at hq
    obtain ⟨b', hb', h'⟩ := hq
    simp at h'
  | prepAncilla hk h ho j =>
    obtain ⟨rfl, rfl, rfl⟩ : k = _ ∧ b = _ ∧ _ = j := by simpa [TimedOp.support] using hq
    exact ⟨hk, h, .inl ⟨ho, rfl⟩⟩
  | measAncilla hk h ho j =>
    obtain ⟨rfl, rfl, rfl⟩ : k = _ ∧ b = _ ∧ _ = j := by simpa [TimedOp.support] using hq
    exact ⟨hk, h, .inr (.inl ⟨ho, rfl⟩)⟩
  | check hk h hi ho =>
    rw [mem_support_checkGate] at hq
    obtain ⟨rfl, rfl, rfl⟩ : k = _ ∧ b = _ ∧ j = _ := by simpa using hq
    exact ⟨hk, h, .inr (.inr ⟨_, hi, ho, rfl⟩)⟩

/-- Two operations of a step on the same qubit are equal. -/
theorem HasGate.eq_of_mem_support (hcol : IsSchedule τ H col) {n o : ℕ}
    {op op' : TimedOp (L.PhysicalQubit ι K)} (h : L.HasGate τ H col n o op)
    (h' : L.HasGate τ H col n o op') {q : L.PhysicalQubit ι K} (hq : q ∈ op.support)
    (hq' : q ∈ op'.support) : op = op' := by
  have hs : ∀ j i, 1 ≤ slot τ col j i ∧ slot τ col j i ≤ 2 * D := fun j i =>
    ⟨slot_pos j i, slot_le j i⟩
  rcases q with ⟨b, i⟩ | ⟨k, b, j⟩
  · rcases h.of_mem_data hq with ⟨h1, a, ha, hb, rfl⟩ | ⟨k, j, h1, h2, h3, h4, rfl⟩ <;>
      rcases h'.of_mem_data hq' with ⟨h1', a', ha', hb', rfl⟩ | ⟨k', j', h1', h2', h3', h4', rfl⟩
    · by_contra hne
      refine disjoint_left.1 (L.disjoint n _ ha _ ha' fun h => hne (by rw [h])) hb hb'
    · have := hs j' i
      omega
    · have := hs j i
      omega
    · obtain rfl : k = k' := Fin.ext (h1.symm.trans h1')
      obtain ⟨h5, h6⟩ := eq_of_slot_eq (h4.symm.trans h4')
      rw [hcol.2 i j j' h5 h3 h3' h6]
  · obtain ⟨-, -, h1⟩ := h.of_mem_ancilla hq
    obtain ⟨-, -, h1'⟩ := h'.of_mem_ancilla hq'
    rcases h1 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨i, h3, h4, rfl⟩ <;>
      rcases h1' with ⟨h1', rfl⟩ | ⟨h1', rfl⟩ | ⟨i', h3', h4', rfl⟩
    any_goals rfl
    any_goals omega
    · have := hs j i'
      omega
    · have := hs j i'
      omega
    · have := hs j i
      omega
    · have := hs j i
      omega
    · rw [hcol.1 j i i' h3 h3' (eq_of_slot_eq (h4.symm.trans h4')).2]

theorem HasTimedOp.eq_of_mem_support (hcol : IsSchedule τ H col)
    {n o : ℕ} {op op' : TimedOp (L.PhysicalQubit ι K)} (h : L.HasTimedOp τ H col n o op)
    (h' : L.HasTimedOp τ H col n o op') {q : L.PhysicalQubit ι K} (hq : q ∈ op.support)
    (hq' : q ∈ op'.support) : op = op' := by
  rcases h with h | ⟨p, rfl, -, h⟩ <;> rcases h' with h' | ⟨p', rfl, -, h'⟩
  · exact h.eq_of_mem_support hcol h' hq hq'
  · obtain rfl : q = p' := by simpa [TimedOp.support] using hq'
    exact absurd hq (h' _ h)
  · obtain rfl : q = p := by simpa [TimedOp.support] using hq
    exact absurd hq' (h _ h')
  · obtain rfl : q = p := by simpa [TimedOp.support] using hq
    obtain rfl : q = p' := by simpa [TimedOp.support] using hq'
    rfl

variable [Fintype β] [Fintype ι] [Fintype K]

open Classical in
/-- **The physical circuit**: the transversal circuit `L` with one round of syndrome extraction
after each step. -/
noncomputable def withExtraction (L : TimedCircuit β) (τ : K → CheckBasis) (H : Matrix K ι F2)
    (col : K → ι → Fin D) (hcol : IsSchedule τ H col) : TimedCircuit (L.PhysicalQubit ι K) where
  N := (2 * D + 2) * L.N
  ops m := univ.filter (L.HasTimedOp τ H col (m / (2 * D + 2)) (m % (2 * D + 2)))
  disjoint _ _ h _ h' hne := disjoint_left.2 fun _ hq hq' =>
    hne ((mem_filter.1 h).2.eq_of_mem_support hcol (mem_filter.1 h').2 hq hq')
  cnot_ne n c t h := by
    rcases (mem_filter.1 h).2 with h | ⟨q, hq, -⟩
    · rintro rfl
      generalize hop : TimedOp.cnot c c = op at h
      cases h with
      | data h ho i =>
        rename_i lop
        cases lop <;> simp only [TimedOp.map, reduceCtorEq, TimedOp.cnot.injEq] at hop
        exact L.cnot_ne _ _ _ h (by simpa using hop.1.symm.trans hop.2)
      | prepAncilla hk h ho j => simp at hop
      | measAncilla hk h ho j => simp at hop
      | check hk h hi ho => exact checkGate_ne_cnot hop.symm
    · simp at hq

@[simp] theorem withExtraction_N (hcol : IsSchedule τ H col) :
    (L.withExtraction τ H col hcol).N = (2 * D + 2) * L.N := rfl

theorem mem_withExtraction_ops {hcol : IsSchedule τ H col} {m : ℕ}
    {op : TimedOp (L.PhysicalQubit ι K)} : op ∈ (L.withExtraction τ H col hcol).ops m ↔
      L.HasTimedOp τ H col (m / (2 * D + 2)) (m % (2 * D + 2)) op := by
  simp [withExtraction]

end Extraction

end TimedCircuit
