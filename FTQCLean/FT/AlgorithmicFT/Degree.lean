/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Distance

/-!
# The decoding problem of a transversal circuit is sparse

A detector `(n₀, b₀, j)` of the circuit `L.withExtraction` compares the syndromes of two consecutive
rounds, so its region lies in the rounds `n₀ - 1` and `n₀`, on the block `b₀` and on the block that
shares a `CNOT` gate with `b₀` in step `n₀`. We bound the number of faults that flip a detector and
the number of detectors that a fault flips, in terms of the row weight `r` and the column weight `c`
of the checks and the number `D` of gate steps for each type of check. The bounds do not depend on
the size of the code and of the circuit. The constants are not optimized.

This is the condition for the threshold in Zhou et al. (`2406.17653v2`), Methods: the decoding
problem of the whole circuit is a code with sparse checks.

## Main definitions

* `TimedCircuit.blockNeighbors`: the block, and its partner in a `CNOT` gate.
* `TimedCircuit.IsNear`: the wires near a detector.

## Main statements

* `TimedCircuit.isNear_of_detectorRegion_ne_zero`: a fault that flips a detector is near it.
* `TimedCircuit.hammingNorm_row_le`, `TimedCircuit.hammingNorm_col_le`: the weights of the rows and
  columns.
-/

open Matrix Finset FlatCircuit QuantumCircuit

namespace TimedCircuit

section Wire

variable {ι : Type} [DecidableEq ι] {C : TimedCircuit ι} {φ : ℕ → ι → CheckBasis}

/-- The wire of a fault belongs to its operation. -/
theorem wire_spec {μ : C.Mech} {w : ℕ × ι} (h : C.wire φ μ = some w) :
    μ.2.1 ∈ C.ops μ.1 ∧ w.2 ∈ μ.2.1.support ∧ (w.1 = μ.1 ∨ w.1 = μ.1 + 1) := by
  obtain ⟨n, op, P⟩ := μ
  unfold wire at h
  split_ifs at h with hop
  refine ⟨hop, ?_⟩
  cases op with
  | cnot c t =>
    simp only [TimedOp.wire] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;>
      simp [TimedOp.support]
  | _ =>
    simp only [TimedOp.wire] at h
    split_ifs at h
    simp only [Option.some.injEq] at h
    subst h
    simp [TimedOp.support]

/-- At most `32` faults act on a wire. -/
theorem card_wire_le [Fintype ι] (w : ℕ × ι) : #{μ : C.Mech | C.wire φ μ = some w} ≤ 32 := by
  have hcard : (univ : Finset (Bool × ((F2 × F2) × (F2 × F2)))).card = 32 := by decide
  rw [← hcard]
  refine card_le_card_of_injOn (fun μ => (decide (w.1 = μ.1), μ.2.2)) (fun _ _ => mem_univ _) ?_
  rintro ⟨n, op, P⟩ hμ ⟨n', op', P'⟩ hμ' h
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hμ hμ'
  obtain ⟨h1, h2, h3⟩ := wire_spec hμ
  obtain ⟨h1', h2', h3'⟩ := wire_spec hμ'
  simp only [Prod.mk.injEq, decide_eq_decide] at h h3 h3' h1 h1' h2 h2' ⊢
  obtain rfl : n = n' := by
    refine Fin.ext ?_
    omega
  refine ⟨rfl, ?_, h.2⟩
  by_contra hne
  exact disjoint_left.1 (C.disjoint n _ h1 _ h1' hne) h2 h2'

/-- If the region of a parity contains only wires of the set `S`, at most `32 |S|` faults flip the
parity. -/
theorem hammingNorm_le_of_wire [Fintype ι] {f : C.Mech → F2} {R : ℕ → ι → F2}
    (hf : ∀ μ, f μ = (C.wire φ μ).elim 0 fun w => R w.1 w.2) (S : Finset (ℕ × ι))
    (hS : ∀ μ w, C.wire φ μ = some w → R w.1 w.2 ≠ 0 → w ∈ S) : hammingNorm f ≤ #S * 32 := by
  classical
  refine le_trans (card_le_card (t := S.biUnion fun w => {μ | C.wire φ μ = some w}) fun μ hμ => ?_)
    (card_biUnion_le_card_mul _ _ _ fun w _ => card_wire_le w)
  have h1 : f μ ≠ 0 := (mem_filter.1 hμ).2
  rw [hf] at h1
  cases hw : C.wire φ μ with
  | none => simp [hw] at h1
  | some w =>
    rw [hw] at h1
    exact mem_biUnion.2 ⟨w, hS μ w hw h1, mem_filter.2 ⟨mem_univ _, hw⟩⟩

end Wire

variable {β ι K : Type} [DecidableEq β] [Fintype β] {L : TimedCircuit β}
  {pb mb : β → CheckBasis}

/-- The block `b`, and the block that shares an operation with it in step `n`. -/
def blockNeighbors (L : TimedCircuit β) (n : ℕ) (b : β) : Finset β :=
  {b' | b' = b ∨ ∃ op ∈ L.ops n, b ∈ op.support ∧ b' ∈ op.support}

theorem mem_blockNeighbors {n : ℕ} {b b' : β} : b' ∈ L.blockNeighbors n b ↔
    b' = b ∨ ∃ op ∈ L.ops n, b ∈ op.support ∧ b' ∈ op.support := by
  simp [blockNeighbors]

theorem mem_blockNeighbors_comm {n : ℕ} {b b' : β} :
    b' ∈ L.blockNeighbors n b ↔ b ∈ L.blockNeighbors n b' := by
  simp only [mem_blockNeighbors, eq_comm, and_comm]

theorem card_blockNeighbors_le (n : ℕ) (b : β) : #(L.blockNeighbors n b) ≤ 2 := by
  by_cases h : ∃ op ∈ L.ops n, b ∈ op.support
  · obtain ⟨op, hop, hb⟩ := h
    have h1 : L.blockNeighbors n b ⊆ op.support := by
      intro b' hb'
      rcases mem_blockNeighbors.1 hb' with rfl | ⟨op', hop', h2, h3⟩
      · exact hb
      · by_contra h4
        have : op ≠ op' := fun h => h4 (h ▸ h3)
        exact disjoint_left.1 (L.disjoint n _ hop _ hop' this) hb h2
    refine (card_le_card h1).trans ?_
    cases op <;> simp [TimedOp.support, card_le_two]
  · have h1 : L.blockNeighbors n b ⊆ {b} := by
      intro b' hb'
      rcases mem_blockNeighbors.1 hb' with rfl | ⟨op', hop', h2, -⟩
      · exact mem_singleton_self _
      · exact absurd ⟨op', hop', h2⟩ h
    exact (card_le_card h1).trans (by simp)

/-- The region of a detector right before step `n₀` lies on the block and its partner. -/
theorem mem_blockNeighbors_of_back_ne_zero {t : CheckBasis} {n₀ : ℕ} {b₀ b : β}
    (h : L.back t (L.detectorMeas t n₀ b₀) n₀ (L.detectorJump pb t n₀ b₀) b ≠ 0) :
    b ∈ L.blockNeighbors n₀ b₀ := by
  rw [mem_blockNeighbors]
  by_cases h0 : L.detectorJump pb t n₀ b₀ b = 0
  swap
  · exact .inl (eq_of_detectorJump_ne_zero h0).1
  rw [back, h0, zero_add] at h
  obtain ⟨op, hop, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  cases op with
  | cnot c d =>
    refine .inr ⟨_, hop, ?_⟩
    simp only [TimedOp.back] at h1
    split_ifs at h1
    · obtain rfl : b = c := by
        by_contra h2
        exact h1 (Pi.single_eq_of_ne h2 _)
      rw [Pi.single_eq_same] at h1
      obtain ⟨rfl, -⟩ := eq_of_detectorJump_ne_zero h1
      simp [TimedOp.support]
    · obtain rfl : b = d := by
        by_contra h2
        exact h1 (Pi.single_eq_of_ne h2 _)
      rw [Pi.single_eq_same] at h1
      obtain ⟨rfl, -⟩ := eq_of_detectorJump_ne_zero h1
      simp [TimedOp.support]
  | meas s b' =>
    simp only [TimedOp.back] at h1
    obtain rfl : b = b' := by
      by_contra h2
      exact h1 (Pi.single_eq_of_ne h2 _)
    rw [Pi.single_eq_same] at h1
    exact .inl (eq_of_detectorMeas_ne_zero h1).1
  | _ => exact absurd rfl h1

omit [Fintype β] in
theorem detectorY_ne_zero {t : CheckBasis} {n₀ n : ℕ} {b₀ b : β}
    (h : L.detectorY pb t n₀ b₀ n b ≠ 0) :
    b = b₀ ∧ (n = n₀ ∨ n < n₀ ∧ ∃ s, .prep s b₀ ∈ L.ops n₀) := by
  unfold detectorY at h
  split_ifs at h with h1
  · obtain ⟨h2, h3, -⟩ := eq_of_detectorJump_ne_zero h
    exact ⟨h2, h1.imp_right fun h4 => ⟨h4.1, exists_prep_of_not_live h4.2 h3⟩⟩
  · exact absurd rfl h

theorem detectorX_ne_zero {t : CheckBasis} {n₀ n : ℕ} {b₀ b : β}
    (h : L.detectorX pb t n₀ b₀ n b ≠ 0) : b ∈ L.blockNeighbors n₀ b₀ ∧
      (n = n₀ ∨ n < n₀ ∧ b = b₀ ∧ ∃ s, .prep s b₀ ∈ L.ops n₀) := by
  unfold detectorX at h
  split_ifs at h with h1 h1
  · exact ⟨mem_blockNeighbors_of_back_ne_zero h, .inl h1⟩
  · obtain ⟨rfl, h3, -⟩ := eq_of_detectorJump_ne_zero h
    exact ⟨mem_blockNeighbors.2 (.inl rfl), .inr ⟨h1.1, rfl, exists_prep_of_not_live h1.2 h3⟩⟩
  · exact absurd rfl h

variable [DecidableEq ι] [DecidableEq K] [Fintype ι] [Fintype K] {τ : K → CheckBasis}
  {H : Matrix K ι F2} {D : ℕ} {col : K → ι → Fin D}

/-- The wires near the detector `(n₀, b₀, j)`: the wires of the rounds `n₀ - 1` and `n₀` on the data
qubits of the check `j` and on the ancillas of the checks that share a qubit with `j`, in the block
`b₀` and its partner. -/
def IsNear (L : TimedCircuit β) (H : Matrix K ι F2) (D : ℕ) (d : Fin L.N × β × K) (m : ℕ) :
    L.PhysicalQubit ι K → Prop
  | .inl (b, i) => ((2 * D + 2) * d.1 ≤ m + (2 * D + 2) ∧ m ≤ (2 * D + 2) * d.1 + (2 * D + 2)) ∧
      b ∈ L.blockNeighbors d.1 d.2.1 ∧ H d.2.2 i ≠ 0
  | .inr (k, b, j) =>
      ((2 * D + 2) * d.1 ≤ m + (2 * D + 2) ∧ m ≤ (2 * D + 2) * d.1 + (2 * D + 2)) ∧
        ((k : ℕ) = d.1 ∨ (k : ℕ) + 1 = d.1) ∧ b ∈ L.blockNeighbors d.1 d.2.1 ∧
          (j = d.2.2 ∨ ∃ i, H j i ≠ 0 ∧ H d.2.2 i ≠ 0)

omit [Fintype β] [Fintype ι] [Fintype K] in
/-- A block takes part in the circuit only from its preparation on. -/
theorem le_of_mem_support_of_prep (hL : L.IsTransversal pb mb) {n₀ n o : ℕ} {s : CheckBasis}
    {b : β} (hs : .prep s b ∈ L.ops n₀) {op : TimedOp (L.PhysicalQubit ι K)}
    (h : L.HasTimedOp τ H col n o op) {i : ι} (hq : .inl (b, i) ∈ op.support) : n₀ ≤ n := by
  have hlive : ∀ {m}, L.Live m b → n₀ < m := by
    rintro m ⟨⟨m', hm', s', hs'⟩, -⟩
    exact (hL.prep_unique _ _ _ _ _ hs hs').trans_lt hm'
  rcases h with h | ⟨q, rfl, hp, -⟩
  · rcases h.of_mem_data hq with ⟨-, lop, hlop, hb, -⟩ | ⟨k, j, hk, hl, -⟩
    · by_contra hlt
      exact hL.notMem_support_of_prep hs (by omega) hlop hb
    · have := hlive hl
      omega
  · obtain rfl : .inl (b, i) = q := by simpa [TimedOp.support] using hq
    simp only [Present] at hp
    split_ifs at hp
    · exact (hlive hp).le
    · exact Nat.lt_succ_iff.1 (hlive hp)

omit [Fintype β] [Fintype ι] [Fintype K] in
/-- An ancilla takes part in the circuit only in its round. -/
theorem eq_and_live_of_mem_support {n o : ℕ} {op : TimedOp (L.PhysicalQubit ι K)}
    (h : L.HasTimedOp τ H col n o op) {k : Fin L.N} {b : β} {j : K}
    (hq : .inr (k, b, j) ∈ op.support) : n = k ∧ L.Live (k + 1) b := by
  rcases h with h | ⟨q, rfl, hp, -⟩
  · exact ⟨(h.of_mem_ancilla hq).1, (h.of_mem_ancilla hq).2.1⟩
  · obtain rfl : .inr (k, b, j) = q := by simpa [TimedOp.support] using hq
    exact ⟨hp.1, hp.2.2⟩

/-- **A fault that flips a detector is near the detector.** -/
theorem isNear_of_detectorRegion_ne_zero (hL : L.IsTransversal pb mb) (hcol : IsSchedule τ H col)
    {d : Fin L.N × β × K} {t : CheckBasis} {μ : (L.withExtraction τ H col hcol).Mech}
    {w : ℕ × L.PhysicalQubit ι K}
    (hw : (L.withExtraction τ H col hcol).wire (fun _ _ => t) μ = some w)
    (h : L.detectorRegion pb τ H col d w.1 w.2 ≠ 0) : L.IsNear H D d w.1 w.2 := by
  obtain ⟨m, q⟩ := w
  obtain ⟨n₀, b₀, j⟩ := d
  obtain ⟨hop, hq, hm⟩ := wire_spec hw
  obtain ⟨⟨n, _⟩, op, P⟩ := μ
  rw [mem_withExtraction_ops] at hop
  simp only at hop hq hm h ⊢
  set W := 2 * D + 2 with hW
  have hn := Nat.div_add_mod n W
  have hn' := Nat.mod_lt n (show 0 < W by omega)
  have hm1 := Nat.div_add_mod m W
  have hm2 := Nat.mod_lt m (show 0 < W by omega)
  have hmono : ∀ {a b : ℕ}, a ≤ b → W * a ≤ W * b := fun h => Nat.mul_le_mul_left W h
  rcases q with ⟨b, i⟩ | ⟨k, b, j'⟩
  · have key : ∀ x, (x = (n₀ : ℕ) ∨ x < n₀ ∧ b = b₀ ∧ ∃ s, .prep s b₀ ∈ L.ops n₀) →
        x ≤ m / W + 1 → W * n₀ ≤ m + W := by
      rintro x (rfl | ⟨-, rfl, s, hs⟩) hx
      · have := hmono hx
        rw [mul_add, mul_one] at this
        omega
      · have := hmono (le_of_mem_support_of_prep hL hs hop hq)
        omega
    have hup : ∀ x, (x = (n₀ : ℕ) ∨ x < n₀ ∧ b = b₀ ∧ ∃ s, .prep s b₀ ∈ L.ops n₀) →
        m / W ≤ x → m ≤ W * n₀ + W := by
      intro x hx hx'
      have h1 : m / W ≤ n₀ := hx'.trans (hx.elim le_of_eq fun h => h.1.le)
      have := hmono h1
      omega
    have hY : ∀ {x}, L.detectorY pb (τ j) n₀ b₀ x b ≠ 0 → b ∈ L.blockNeighbors n₀ b₀ ∧
        (x = (n₀ : ℕ) ∨ x < n₀ ∧ b = b₀ ∧ ∃ s, .prep s b₀ ∈ L.ops n₀) := fun h => by
      obtain ⟨h1, h2⟩ := detectorY_ne_zero h
      exact ⟨mem_blockNeighbors.2 (.inl h1), h2.imp_right fun h3 => ⟨h3.1, h1, h3.2⟩⟩
    simp only [detectorRegion, region] at h
    simp only [IsNear]
    split_ifs at h with ho
    · obtain ⟨h1, h2⟩ := detectorX_ne_zero (left_ne_zero_of_mul h)
      exact ⟨⟨key _ h2 (Nat.le_succ _), hup _ h2 le_rfl⟩, h1, right_ne_zero_of_mul h⟩
    · have hi : H j i ≠ 0 := by
        intro hi
        refine h ?_
        rw [hi, mul_zero, zero_add, sum_eq_zero fun j' _ => ?_, mul_zero]
        split_ifs
        · by_cases hj : j' = j
          · rw [hj, hi, mul_zero]
          · rw [Pi.single_eq_of_ne hj, zero_mul]
        · rfl
      by_cases hx : L.detectorX pb (τ j) n₀ b₀ (m / W + 1) b = 0
      · have hy : L.detectorY pb (τ j) n₀ b₀ (m / W) b ≠ 0 := fun hy => h (by
          rw [hx, hy, zero_mul, zero_add, add_zero, zero_mul])
        obtain ⟨h1, h2⟩ := hY hy
        exact ⟨⟨key _ h2 (Nat.le_succ _), hup _ h2 le_rfl⟩, h1, hi⟩
      · obtain ⟨h1, h2⟩ := detectorX_ne_zero hx
        exact ⟨⟨key _ h2 le_rfl, hup _ h2 (Nat.le_succ _)⟩, h1, hi⟩
  · obtain ⟨hk, hl⟩ := eq_and_live_of_mem_support hop hq
    have hprep : ∀ {x : ℕ}, (k : ℕ) ≤ x → x < n₀ → b = b₀ → (∃ s, .prep s b₀ ∈ L.ops n₀) →
        False := by
      rintro x hx hx' rfl ⟨s, hs⟩
      obtain ⟨⟨m', hm', s', hs'⟩, -⟩ := hl
      have := hL.prep_unique _ _ _ _ _ hs hs'
      omega
    have hY : L.detectorY pb (τ j) n₀ b₀ k b ≠ 0 →
        ((k : ℕ) = n₀ ∨ (k : ℕ) + 1 = n₀) ∧ b ∈ L.blockNeighbors n₀ b₀ := fun h => by
      obtain ⟨h1, h2 | ⟨h2, h3⟩⟩ := detectorY_ne_zero h
      · exact ⟨.inl h2, mem_blockNeighbors.2 (.inl h1)⟩
      · exact (hprep le_rfl h2 h1 h3).elim
    have hX : L.detectorX pb (τ j) n₀ b₀ (k + 1) b ≠ 0 →
        ((k : ℕ) = n₀ ∨ (k : ℕ) + 1 = n₀) ∧ b ∈ L.blockNeighbors n₀ b₀ := fun h => by
      obtain ⟨h1, h2 | ⟨h2, h3, h4⟩⟩ := detectorX_ne_zero h
      · exact ⟨.inr h2, h1⟩
      · exact (hprep (Nat.le_succ _) h2 h3 h4).elim
    have hwin : ((k : ℕ) = n₀ ∨ (k : ℕ) + 1 = n₀) → W * n₀ ≤ m + W ∧ m ≤ W * n₀ + W := by
      rw [hk] at hn
      rintro (h1 | h1) <;> rw [← h1]
      · omega
      · rw [mul_add, mul_one]
        omega
    suffices h1 : (((k : ℕ) = n₀ ∨ (k : ℕ) + 1 = n₀) ∧ b ∈ L.blockNeighbors n₀ b₀) ∧
        (j' = j ∨ ∃ i, H j' i ≠ 0 ∧ H j i ≠ 0) from ⟨hwin h1.1.1, h1.1.1, h1.1.2, h1.2⟩
    simp only [detectorRegion, region] at h
    split_ifs at h with h1 h2 h2
    · refine ⟨?_, .inl ?_⟩
      · by_cases hy : L.detectorY pb (τ j) n₀ b₀ k b = 0
        · exact hX fun hx => h (by rw [hy, hx, add_zero, zero_mul])
        · exact hY hy
      · by_contra h3
        exact h (by rw [Pi.single_eq_of_ne h3, mul_zero])
    · exact absurd rfl h
    · obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
      refine ⟨hX (left_ne_zero_of_mul h), .inr ⟨i, ?_⟩⟩
      split_ifs at hi
      · exact ⟨left_ne_zero_of_mul hi, right_ne_zero_of_mul hi⟩
      · exact absurd rfl hi
    · obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
      refine ⟨hY (left_ne_zero_of_mul h), .inr ⟨i, ?_⟩⟩
      split_ifs at hi
      · exact ⟨left_ne_zero_of_mul hi, right_ne_zero_of_mul hi⟩
      · exact absurd rfl hi

section Count

variable {r c : ℕ}

open Classical in
/-- The check `j`, and the checks that share a qubit with it. -/
noncomputable def checkNeighbors (H : Matrix K ι F2) (j : K) : Finset K :=
  {j' | j' = j ∨ ∃ i, H j' i ≠ 0 ∧ H j i ≠ 0}

omit [DecidableEq ι] in
theorem mem_checkNeighbors {j j' : K} :
    j' ∈ checkNeighbors H j ↔ j' = j ∨ ∃ i, H j' i ≠ 0 ∧ H j i ≠ 0 := by
  simp [checkNeighbors]

omit [DecidableEq ι] in
theorem card_checkNeighbors_le (hr : ∀ j, hammingNorm (H j) ≤ r) (hc : ∀ i, #{j | H j i ≠ 0} ≤ c)
    (j : K) : #(checkNeighbors H j) ≤ 1 + r * c := by
  classical
  calc #(checkNeighbors H j)
      ≤ #({j} ∪ ({i | H j i ≠ 0} : Finset ι).biUnion fun i => {j' | H j' i ≠ 0}) := by
        refine card_le_card fun j' hj' => ?_
        simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton, mem_biUnion]
        exact (mem_checkNeighbors.1 hj').imp_right fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩
    _ ≤ 1 + #({i | H j i ≠ 0} : Finset ι) * c :=
        (card_union_le _ _).trans (add_le_add (by simp) (card_biUnion_le_card_mul _ _ _ fun i _ =>
          hc i))
    _ ≤ 1 + r * c := by
        have := hr j
        gcongr
        exact this

omit [DecidableEq ι] [DecidableEq K] in
/-- The number of wires near a detector. -/
theorem card_isNear_le (hr : ∀ j, hammingNorm (H j) ≤ r) (hc : ∀ i, #{j | H j i ≠ 0} ≤ c)
    (d : Fin L.N × β × K) : ∃ S : Finset (ℕ × L.PhysicalQubit ι K),
      (∀ m q, L.IsNear H D d m q → (m, q) ∈ S) ∧
        #S ≤ (4 * D + 5) * (2 * r + 4 * (1 + r * c)) := by
  classical
  obtain ⟨n₀, b₀, j⟩ := d
  set T : Finset ℕ := Icc ((2 * D + 2) * n₀ - (2 * D + 2)) ((2 * D + 2) * n₀ + (2 * D + 2))
  set I : Finset ι := {i | H j i ≠ 0} with hI
  set M : Finset (Fin L.N) := {k | (k : ℕ) = n₀ ∨ (k : ℕ) + 1 = n₀} with hM
  set A : Finset (β × ι) := L.blockNeighbors n₀ b₀ ×ˢ I with hA
  set B : Finset (Fin L.N × β × K) := M ×ˢ L.blockNeighbors n₀ b₀ ×ˢ checkNeighbors H j with hB
  refine ⟨T ×ˢ A.disjSum B, ?_, ?_⟩
  · rintro m (⟨b, i⟩ | ⟨k, b, j'⟩) h
    · obtain ⟨h1, h2, h3⟩ := h
      simp only at h1 h2 h3
      simp only [T, hA, hI, mem_product, mem_Icc, inl_mem_disjSum, mem_filter, mem_univ, true_and]
      exact ⟨by omega, h2, h3⟩
    · obtain ⟨h1, h2, h3, h4⟩ := h
      simp only at h1 h2 h3 h4
      simp only [T, hB, hM, mem_product, mem_Icc, inr_mem_disjSum, mem_filter, mem_univ, true_and,
        mem_checkNeighbors]
      exact ⟨by omega, h2, h3, h4⟩
  · have h1 : #T ≤ 4 * D + 5 := by
      rw [Nat.card_Icc]
      omega
    have h2 : #A ≤ 2 * r := by
      rw [hA, card_product]
      exact Nat.mul_le_mul (card_blockNeighbors_le _ _) (hr j)
    have h3 : #M ≤ 2 := by
      refine (card_le_card_of_injOn (t := {(n₀ : ℕ), (n₀ : ℕ) - 1}) Fin.val
        (fun k hk => ?_) Fin.val_injective.injOn).trans card_le_two
      simp only [hM, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hk
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    have h4 : #B ≤ 2 * (2 * (1 + r * c)) := by
      rw [hB, card_product, card_product]
      exact Nat.mul_le_mul h3
        (Nat.mul_le_mul (card_blockNeighbors_le _ _) (card_checkNeighbors_le hr hc j))
    rw [card_product, card_disjSum]
    exact Nat.mul_le_mul h1 (by omega)

omit [DecidableEq ι] [DecidableEq K] in
/-- The number of detectors near a wire. -/
theorem card_isNear_le' (hr : ∀ j, hammingNorm (H j) ≤ r) (hc : ∀ i, #{j | H j i ≠ 0} ≤ c)
    (m : ℕ) (q : L.PhysicalQubit ι K) : ∃ S : Finset (Fin L.N × β × K),
      (∀ d, L.IsNear H D d m q → d ∈ S) ∧ #S ≤ 6 * (1 + c + r * c) := by
  classical
  have hn : #({n | (2 * D + 2) * (n : ℕ) ≤ m + (2 * D + 2) ∧
      m ≤ (2 * D + 2) * n + (2 * D + 2)} : Finset (Fin L.N)) ≤ 3 := by
    refine (card_le_card_of_injOn (t := Icc (m / (2 * D + 2) - 1) (m / (2 * D + 2) + 1))
      Fin.val (fun k hk => ?_) Fin.val_injective.injOn).trans ?_
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hk
      simp only [coe_Icc, Set.mem_Icc]
      have h1 : m / (2 * D + 2) ≤ k + 1 := Nat.div_le_of_le_mul (by rw [mul_add, mul_one]; omega)
      have h2 : (k : ℕ) ≤ (m + (2 * D + 2)) / (2 * D + 2) :=
        (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; omega)
      rw [Nat.add_div_right _ (by omega)] at h2
      omega
    · rw [Nat.card_Icc]
      omega
  have key : ∀ (b : β) (J : Finset K), #J ≤ 1 + c + r * c → ∃ S : Finset (Fin L.N × β × K),
      (∀ d : Fin L.N × β × K, ((2 * D + 2) * (d.1 : ℕ) ≤ m + (2 * D + 2) ∧
        m ≤ (2 * D + 2) * d.1 + (2 * D + 2)) → b ∈ L.blockNeighbors d.1 d.2.1 → d.2.2 ∈ J →
          d ∈ S) ∧ #S ≤ 6 * (1 + c + r * c) := by
    intro b J hJ
    refine ⟨({n | (2 * D + 2) * (n : ℕ) ≤ m + (2 * D + 2) ∧
      m ≤ (2 * D + 2) * n + (2 * D + 2)} : Finset (Fin L.N)).biUnion fun n =>
        {n} ×ˢ L.blockNeighbors n b ×ˢ J, ?_, ?_⟩
    · rintro ⟨n, b', j⟩ h1 h2 h3
      simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_product, mem_singleton]
      exact ⟨n, h1, rfl, mem_blockNeighbors_comm.1 h2, h3⟩
    · refine (card_biUnion_le_card_mul _ _ (2 * (1 + c + r * c)) fun n _ => ?_).trans ?_
      · rw [card_product, card_product, card_singleton, one_mul]
        exact Nat.mul_le_mul (card_blockNeighbors_le _ _) hJ
      · calc _ ≤ 3 * (2 * (1 + c + r * c)) := Nat.mul_le_mul_right _ hn
          _ = 6 * (1 + c + r * c) := by ring
  rcases q with ⟨b, i⟩ | ⟨k, b, j'⟩
  · obtain ⟨S, h1, h2⟩ := key b {j | H j i ≠ 0} ((hc i).trans (by omega))
    exact ⟨S, fun d h => h1 d h.1 h.2.1 (by simpa using h.2.2), h2⟩
  · obtain ⟨S, h1, h2⟩ := key b (checkNeighbors H j')
      ((card_checkNeighbors_le hr hc j').trans (by omega))
    refine ⟨S, fun d h => h1 d h.1 h.2.2.1 ?_, h2⟩
    rw [mem_checkNeighbors]
    exact h.2.2.2.imp Eq.symm fun ⟨i, h3, h4⟩ => ⟨i, h4, h3⟩

variable {Λ : Type} [Fintype Λ] {G : CheckBasis → Matrix Λ ι F2}

/-- The entries of the decoding problem: a fault flips a detector iff the region of the detector
contains the wire of the fault. -/
theorem dem_H_eq (hcol : IsSchedule τ H col) (hL : L.IsTransversal pb mb) (d : Fin L.N × β × K)
    (μ : (L.withExtraction τ H col hcol).Mech) :
    (dem _ (L.detectorData pb mb τ H col hcol G) (L.withExtraction τ H col hcol).faultModel).H d μ =
      ((L.withExtraction τ H col hcol).wire (fun _ _ => τ d.2.2) μ).elim 0
        fun w => L.detectorRegion pb τ H col d w.1 w.2 :=
  (isRegion_detector hcol hL d).parityMask_dotProduct_flipVec μ

/-- **A detector is flipped by a bounded number of faults.** -/
theorem hammingNorm_row_le (hcol : IsSchedule τ H col) (hL : L.IsTransversal pb mb)
    (hr : ∀ j, hammingNorm (H j) ≤ r) (hc : ∀ i, #{j | H j i ≠ 0} ≤ c) (d : Fin L.N × β × K) :
    hammingNorm ((dem _ (L.detectorData pb mb τ H col hcol G)
      (L.withExtraction τ H col hcol).faultModel).H.row d) ≤
        (4 * D + 5) * (2 * r + 4 * (1 + r * c)) * 32 := by
  obtain ⟨S, hS, hcard⟩ := card_isNear_le (L := L) (D := D) hr hc d
  exact (hammingNorm_le_of_wire (dem_H_eq hcol hL d) S fun μ w hw h =>
    hS _ _ (isNear_of_detectorRegion_ne_zero hL hcol hw h)).trans (Nat.mul_le_mul_right _ hcard)

/-- **A fault flips a bounded number of detectors.** -/
theorem hammingNorm_col_le (hcol : IsSchedule τ H col) (hL : L.IsTransversal pb mb)
    (hr : ∀ j, hammingNorm (H j) ≤ r) (hc : ∀ i, #{j | H j i ≠ 0} ≤ c)
    (μ : (L.withExtraction τ H col hcol).Mech) :
    hammingNorm ((dem _ (L.detectorData pb mb τ H col hcol G)
      (L.withExtraction τ H col hcol).faultModel).H.col μ) ≤ 12 * (1 + c + r * c) := by
  classical
  have key : ∀ t : CheckBasis, ∃ S : Finset (Fin L.N × β × K), (∀ d, τ d.2.2 = t →
      (dem _ (L.detectorData pb mb τ H col hcol G)
        (L.withExtraction τ H col hcol).faultModel).H d μ ≠ 0 → d ∈ S) ∧
          #S ≤ 6 * (1 + c + r * c) := by
    intro t
    cases hw : (L.withExtraction τ H col hcol).wire (fun _ _ => t) μ with
    | none =>
      refine ⟨∅, fun d hd h => ?_, by simp⟩
      rw [dem_H_eq hcol hL, hd, hw] at h
      exact absurd rfl h
    | some w =>
      obtain ⟨S, hS, hcard⟩ := card_isNear_le' (L := L) (D := D) hr hc w.1 w.2
      refine ⟨S, fun d hd h => hS d ?_, hcard⟩
      rw [dem_H_eq hcol hL, hd, hw] at h
      exact isNear_of_detectorRegion_ne_zero hL hcol hw h
  obtain ⟨S, hS, hSc⟩ := key .X
  obtain ⟨S', hS', hSc'⟩ := key .Z
  refine le_trans (card_le_card (t := S ∪ S') fun d hd => ?_)
    ((card_union_le _ _).trans (by omega))
  have h1 : (dem _ (L.detectorData pb mb τ H col hcol G)
      (L.withExtraction τ H col hcol).faultModel).H d μ ≠ 0 := (mem_filter.1 hd).2
  rw [mem_union]
  cases ht : τ d.2.2 with
  | X => exact .inl (hS d ht h1)
  | Z => exact .inr (hS' d ht h1)

end Count

end TimedCircuit
