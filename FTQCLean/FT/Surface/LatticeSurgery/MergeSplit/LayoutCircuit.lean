/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.StripGadget
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.TimedRegion

/-!
# Circuits of the surface code with a layout that changes in time

A layout (`Layout`) says which data qubits of a large patch are used in every round and which checks
are measured in every round. A data qubit that comes into use is prepared, and a data qubit that
goes out of use is measured, both in its own basis. The same qubit can be used and measured many
times. All other operations are those of the printed circuit of Fowler (`1206.0800v2`), and a gate
between a used and an unused qubit is replaced by waiting. So one circuit can contain any sequence
of merges and splits of patches of any shape.

* `Layout.circuit`: the circuit.
* `Layout.IsLayoutFun`: the condition on a function on the vertices of the matching graph for a
  region.
* `Layout.isRegionV`: **the regions of both bases**.
* `Layout.faultSign_eq`: the sign of a fault for a function on the vertices.

A prepared qubit is in the state that its last measurement left; the outcome is part of the
syndrome. So a preparation needs no correction of the state.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT

namespace FowlerCircuit

variable {m T : ℕ} {a : CheckBasis}

/-- **A layout that changes in time.** -/
structure Layout (m T : ℕ) where
  /-- The data qubits that are used in a round. -/
  on : ℕ → Qubit m T → Prop
  /-- The ancillas that are used. Every round of a check has its own ancilla. -/
  run : Qubit m T → Prop
  /-- The basis in which a data qubit is prepared and measured when its use starts and ends. -/
  kind : Qubit m T → CheckBasis

namespace Layout

variable {L : Layout m T}

/-- The qubit has no operation in step `n`. -/
def Absent (L : Layout m T) (n : ℕ) (q : Qubit m T) : Prop :=
  (IsData q ∧ ¬ L.on (n / 8) q) ∨ (¬ IsData q ∧ ¬ L.run q)

/-- The use of a data qubit starts in step `n`. -/
def Starts (L : Layout m T) (n : ℕ) (q : Qubit m T) : Prop :=
  IsData q ∧ 0 < n ∧ n % 8 = 0 ∧ ¬ L.on (n / 8 - 1) q

/-- The use of a data qubit ends in step `n`. -/
def Stops (L : Layout m T) (n : ℕ) (q : Qubit m T) : Prop :=
  IsData q ∧ n < 8 * T + 7 ∧ n % 8 = 7 ∧ ¬ L.on (n / 8 + 1) q

open Classical in
/-- **The operation of the new circuit** in the place of an operation of the printed circuit. -/
noncomputable def convert (L : Layout m T) (n : ℕ) :
    TimedOp (Qubit m T) → Option (TimedOp (Qubit m T))
  | .prep b' q => if L.Absent n q then none
      else if IsData q then some (.idle q) else some (.prep b' q)
  | .idle q => if L.Absent n q then none
      else if L.Starts n q then some (.prep (L.kind q) q)
      else if L.Stops n q then some (.meas (L.kind q) q) else some (.idle q)
  | .had q => if L.Absent n q then none else some (.had q)
  | .cnot c t => if L.Absent n c then
        (if L.Absent n t then none else some (.idle t))
      else if L.Absent n t then some (.idle c) else some (.cnot c t)
  | .meas b' q => if L.Absent n q then none
      else if IsData q then none else some (.meas b' q)

theorem support_convert {n : ℕ} {op op' : TimedOp (Qubit m T)}
    (h : L.convert n op = some op') : op'.support ⊆ op.support := by
  cases op <;> simp only [convert] at h <;> split_ifs at h <;>
    cases h <;> simp [TimedOp.support]

/-- An operation on one qubit becomes an operation on this qubit. -/
theorem support_mem_of_convert {n : ℕ} {op op' : TimedOp (Qubit m T)} {q : Qubit m T}
    (h : L.convert n op = some op') (ho : op.support = {q}) : q ∈ op'.support := by
  have h1 := support_convert h
  rw [ho] at h1
  obtain ⟨q', hq'⟩ : op'.support.Nonempty := by cases op' <;> simp [TimedOp.support]
  exact mem_singleton.1 (h1 hq') ▸ hq'

/-- A qubit of an operation of the new circuit is present. -/
theorem not_absent_of_convert {n : ℕ} {op op' : TimedOp (Qubit m T)}
    (h : L.convert n op = some op') {q : Qubit m T} (hq : q ∈ op'.support) :
    ¬ L.Absent n q := by
  cases op <;> simp only [convert] at h <;> split_ifs at h <;>
    cases h <;> simp only [TimedOp.support, mem_singleton, mem_insert] at hq <;>
    first
    | (subst hq; assumption)
    | (rcases hq with rfl | rfl <;> assumption)

open Classical in
/-- **The circuit of a layout.** -/
noncomputable def circuit (L : Layout m T) : TimedCircuit (Qubit m T) where
  N := 8 * T + 8
  ops n := ((FowlerCircuit.circuit .Z m T).ops n).biUnion fun op => (L.convert n op).toFinset
  disjoint n op h op' h' hne := by
    obtain ⟨o, ho, h1⟩ := mem_biUnion.1 h
    obtain ⟨o', ho', h1'⟩ := mem_biUnion.1 h'
    rw [Option.mem_toFinset, Option.mem_def] at h1 h1'
    refine disjoint_of_subset_left (support_convert h1) (disjoint_of_subset_right
      (support_convert h1') ((FowlerCircuit.circuit .Z m T).disjoint n o ho o' ho' ?_))
    rintro rfl
    exact hne (Option.some.inj (h1.symm.trans h1'))
  cnot_ne n c t h := by
    obtain ⟨o, ho, h1⟩ := mem_biUnion.1 h
    rw [Option.mem_toFinset, Option.mem_def] at h1
    cases o <;> simp only [convert] at h1 <;> split_ifs at h1 <;>
      cases h1
    exact (FowlerCircuit.circuit .Z m T).cnot_ne n _ _ ho

theorem mem_ops {n : ℕ} {op' : TimedOp (Qubit m T)} :
    op' ∈ L.circuit.ops n ↔ ∃ op, HasOp .Z n op ∧ L.convert n op = some op' := by
  refine mem_biUnion.trans (exists_congr fun op => ?_)
  rw [FowlerCircuit.mem_ops, Option.mem_toFinset, Option.mem_def]

/-! ### Regions -/

open Classical in
/-- The frames of the regions: those of the memory experiment in the basis `a`, but an ancilla that
is never used keeps its frame. -/
noncomputable def frame (L : Layout m T) (a : CheckBasis) (n : ℕ) (q : Qubit m T) : CheckBasis :=
  if ¬ IsData q ∧ ¬ L.run q then .Z else FowlerCircuit.frame a n q

/-- The rounds from `r` on in which a data qubit is used. -/
def later (L : Layout m T) (r : ℕ) (q : Qubit m T) : Set ℕ := {s | r ≤ s ∧ s ≤ T ∧ L.on s q}

open Classical in
/-- The region of a data qubit in round `r`, step `n`: that of the memory experiment if the qubit is
used, and otherwise the region when its next use starts. -/
noncomputable def dataRegion (L : Layout m T) (a : CheckBasis) (f : ℤ × ℤ × ℤ → F2) (n : ℕ)
    (q : Qubit m T) : F2 :=
  if L.on (n / 8) q then potential a f n (q.role a)
  else if (L.later (n / 8) q).Nonempty then potential a f (8 * sInf (L.later (n / 8) q)) (q.role a)
  else 0

open Classical in
/-- **The region of a function on the vertices.** The data qubits keep their region after the last
round. -/
noncomputable def region (L : Layout m T) (a : CheckBasis) (f : ℤ × ℤ × ℤ → F2) (n : ℕ)
    (q : Qubit m T) : F2 :=
  if IsData q then L.dataRegion a f (min n (8 * T + 7)) q
  else if L.run q then potential a f n (q.role a) else 0

/-- The outcomes in the parity of a function on the vertices. -/
noncomputable def parity (L : Layout m T) (a : CheckBasis) (f : ℤ × ℤ × ℤ → F2) (n : ℕ)
    (q : Qubit m T) : F2 := L.region a f n q + L.region a f (n + 1) q

/-- **The condition for the regions.** -/
structure IsLayoutFun (L : Layout m T) (a : CheckBasis) (f : ℤ × ℤ × ℤ → F2) : Prop where
  /-- The function is constant on the first side. -/
  left : ∃ c, ∀ t Y, f (t, 0, Y) = c
  /-- The function is constant on the second side. -/
  right : ∃ c, ∀ t Y, f (t, (m : ℤ) + 1, Y) = c
  /-- An absent target in the frame `Z`. -/
  target : a = .Z → ∀ n (c t : Qubit m T), HasCNOT n c t → ¬ L.Absent n c →
    L.Absent n t → potential a f (n + 1) (t.role a) = 0
  /-- An absent control in the frame `X`. -/
  control : a = .X → ∀ n (c t : Qubit m T), HasCNOT n c t → L.Absent n c →
    ¬ L.Absent n t → potential a f (n + 1) (c.role a) = 0
  /-- The start of the use of a data qubit in the other basis. -/
  start : ∀ r (q : Qubit m T), IsData q → L.kind q ≠ a → r < T → ¬ L.on r q → L.on (r + 1) q →
    potential a f (8 * (r + 1)) (q.role a) = 0
  /-- The end of the use of a data qubit in the other basis. -/
  stop : ∀ r (q : Qubit m T), IsData q → L.kind q ≠ a → r < T → L.on r q → ¬ L.on (r + 1) q →
    potential a f (8 * r + 7) (q.role a) = 0

section Region

variable {f : ℤ × ℤ × ℤ → F2} {n : ℕ} {q : Qubit m T}

theorem on_of_not_absent (h : ¬ L.Absent n q) (hd : IsData q) : L.on (n / 8) q := by
  by_contra h'
  exact h (Or.inl ⟨hd, h'⟩)

theorem run_of_not_absent (h : ¬ L.Absent n q) (hd : ¬ IsData q) : L.run q := by
  by_contra h'
  exact h (Or.inr ⟨hd, h'⟩)

theorem region_eq (h : ¬ L.Absent n q) (hd : IsData q → n ≤ 8 * T + 7) :
    L.region a f n q = potential a f n (q.role a) := by
  unfold region
  by_cases h1 : IsData q
  · rw [ite_eq_left h1, min_eq_left (hd h1), dataRegion, ite_eq_left (on_of_not_absent h h1)]
  · rw [ite_eq_right h1, ite_eq_left (run_of_not_absent h h1)]

theorem region_succ_eq (h : ¬ L.Absent n q) (hs : IsData q → n % 8 = 7 → L.on (n / 8 + 1) q)
    (hd : IsData q → n + 1 ≤ 8 * T + 7) :
    L.region a f (n + 1) q = potential a f (n + 1) (q.role a) := by
  by_cases h1 : IsData q
  · refine region_eq (fun h' => ?_) hd
    rcases h' with h' | h'
    · refine h'.2 ?_
      by_cases h7 : n % 8 = 7
      · rw [show (n + 1) / 8 = n / 8 + 1 by omega]
        exact hs h1 h7
      · rw [show (n + 1) / 8 = n / 8 by omega]
        exact on_of_not_absent h h1
    · exact h'.1 h1
  · unfold region
    rw [ite_eq_right h1, ite_eq_left (run_of_not_absent h h1)]

theorem frame_eq (h : ¬ L.Absent n q) (n' : ℕ) : L.frame a n' q = FowlerCircuit.frame a n' q :=
  ite_eq_right fun h' => h (Or.inr h')

/-- The region of an unused qubit does not change. -/
theorem region_of_absent (h : L.Absent n q) (hn : n < 8 * T + 8) :
    L.region a f n q = L.region a f (n + 1) q := by
  unfold region
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  swap
  · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2]
  rw [ite_eq_left h1, ite_eq_left h1, min_eq_left (by omega)]
  by_cases h3 : n = 8 * T + 7
  · rw [min_eq_right (by omega), h3]
  rw [min_eq_left (by omega)]
  unfold dataRegion
  by_cases h7 : n % 8 = 7
  swap
  · rw [show (n + 1) / 8 = n / 8 by omega, ite_eq_right h2, ite_eq_right h2]
  rw [show (n + 1) / 8 = n / 8 + 1 by omega, ite_eq_right h2]
  have h4 : L.later (n / 8) q = L.later (n / 8 + 1) q := Set.ext fun s =>
    ⟨fun hs => ⟨Nat.lt_of_le_of_ne hs.1 fun h => h2 (h ▸ hs.2.2), hs.2⟩,
      fun hs => ⟨(Nat.le_succ _).trans hs.1, hs.2⟩⟩
  rw [h4]
  by_cases h5 : L.on (n / 8 + 1) q
  · have h6 : n / 8 + 1 ∈ L.later (n / 8 + 1) q := ⟨le_rfl, by omega, h5⟩
    have h8 : sInf (L.later (n / 8 + 1) q) = n / 8 + 1 :=
      le_antisymm (Nat.sInf_le h6) (Nat.sInf_mem ⟨_, h6⟩).1
    rw [ite_eq_left h5, ite_eq_left ⟨_, h6⟩, h8, show 8 * (n / 8 + 1) = n + 1 by omega]
  · rw [ite_eq_right h5]

/-- After the end of its use in the other basis a data qubit has no region. -/
theorem region_after_stop (hf : L.IsLayoutFun a f) (hd : IsData q) (hk : L.kind q ≠ a) {r : ℕ}
    (hr : r < T) (h2 : ¬ L.on (r + 1) q) :
    L.region a f (8 * r + 8) q = 0 := by
  unfold region
  rw [ite_eq_left hd, min_eq_left (by omega)]
  unfold dataRegion
  rw [show (8 * r + 8) / 8 = r + 1 by omega, ite_eq_right h2]
  split_ifs with h3
  · have h4 := Nat.sInf_mem h3
    set s := sInf (L.later (r + 1) q) with hs
    have h5 : r + 1 ≠ s := fun h => h2 (h ▸ h4.2.2)
    obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by have := h4.1; omega⟩
    have h6 : ¬ L.on s' q := fun h => by
      have h7 : s ≤ s' := Nat.sInf_le ⟨by have := h4.1; omega, by have := h4.2.1; omega, h⟩
      omega
    rw [hs']
    exact hf.start s' q hd hk (by have := h4.2.1; omega) h6 (hs' ▸ h4.2.2)
  · rfl

/-- A present qubit with an operation in the printed circuit has one in the new circuit, except a
data qubit in the last step. -/
theorem last_of_no_op {op : TimedOp (Qubit m T)}
    (hA : ¬ L.Absent n q) (hop : HasOp .Z n op) (hqo : q ∈ op.support)
    (hq : ∀ op ∈ L.circuit.ops n, q ∉ op.support) : IsData q ∧ n = 8 * T + 7 := by
  have hsome : ∀ op', L.convert n op = some op' → q ∉ op'.support := fun op' h1 =>
    hq op' (mem_ops.2 ⟨op, hop, h1⟩)
  cases op with
  | cnot c t =>
    exfalso
    by_cases hAc : L.Absent n c <;> by_cases hAt : L.Absent n t <;>
      simp only [convert, hAc, hAt, ite_true, ite_false, Option.some.injEq, forall_eq',
        TimedOp.support, mem_singleton, mem_insert, reduceCtorEq] at hsome hqo
    · rcases hqo with rfl | rfl
      · exact hA hAc
      · exact hA hAt
    · rcases hqo with rfl | rfl
      · exact hA hAc
      · exact hsome rfl
    · rcases hqo with rfl | rfl
      · exact hsome rfl
      · exact hA hAt
    · exact hsome hqo
  | meas b' q' =>
    obtain rfl := mem_singleton.1 hqo
    by_cases hd : IsData q
    · refine ⟨hd, ?_⟩
      cases q <;> first | exact hop.2 | exact hd.elim
    · simp only [convert, ite_eq_right hA, ite_eq_right hd, Option.some.injEq, forall_eq',
        TimedOp.support, mem_singleton, not_true_eq_false] at hsome
  | had q' =>
    obtain rfl := mem_singleton.1 hqo
    exact absurd (mem_singleton_self q) (hsome (.had q) (ite_eq_right hA))
  | _ =>
    obtain rfl := mem_singleton.1 hqo
    exfalso
    simp only [convert, ite_eq_right hA] at hsome
    split_ifs at hsome <;> exact hsome _ rfl (mem_singleton_self _)

/-- **The regions of the circuit of a layout.** -/
theorem isRegionV (hf : L.IsLayoutFun a f) :
    L.circuit.IsRegionV (L.frame a) (L.parity a f) (L.region a f) := by
  obtain ⟨c₀, ha⟩ := hf.left
  obtain ⟨c₁, hb⟩ := hf.right
  have hcc : ∀ x y : F2, x = y + (x + y) := by decide
  have h := isRegion_potential (b := a) (T := T) ha hb
  -- a preparation or a waiting qubit of the printed circuit
  have hone : ∀ n < 8 * T + 8, ∀ q : Qubit m T,
      (∃ b', HasOp .Z n (.prep b' q)) ∨ HasOp .Z n (.idle q) →
      FowlerCircuit.frame a n q = FowlerCircuit.frame a (n + 1) q ∧
        potential a f n (q.role a) = potential a f (n + 1) (q.role a) := by
    rintro n hn q (⟨b', h1⟩ | h1)
    · have h2 := h.pull n hn _ (FowlerCircuit.mem_ops.2 (h1.rebase a))
      cases q <;> exact h2
    · exact h.pull n hn _ (FowlerCircuit.mem_ops.2 (h1.rebase a))
  have hcnot : ∀ n < 8 * T + 8, ∀ c t : Qubit m T, HasOp .Z n (.cnot c t) → _ :=
    fun n hn c t h1 => h.pull n hn _ (FowlerCircuit.mem_ops.2 (h1.rebase a))
  refine ⟨fun n hn op' hop' => ?_, fun n hn q hq => ?_⟩
  · have hn : n < 8 * T + 8 := hn
    obtain ⟨op, hop, hc⟩ := mem_ops.1 hop'
    have hab := fun q hq => not_absent_of_convert (q := q) hc hq
    -- a qubit of a new operation that does not end its use
    have hq2 : ∀ q ∈ op'.support, (IsData q → n % 8 = 7 → L.on (n / 8 + 1) q) →
        (IsData q → n + 1 ≤ 8 * T + 7) →
        FowlerCircuit.frame a n q = FowlerCircuit.frame a (n + 1) q →
        potential a f n (q.role a) = potential a f (n + 1) (q.role a) →
        L.frame a n q = L.frame a (n + 1) q ∧
          L.region a f n q = L.region a f (n + 1) q := by
      intro q hq hs hd h1 h2
      rw [frame_eq (hab q hq), frame_eq (hab q hq), region_succ_eq (hab q hq) hs hd,
        region_eq (hab q hq) fun h => by have := hd h; omega]
      exact ⟨h1, h2⟩
    cases op with
    | prep b' q =>
      obtain ⟨h1, h2⟩ := hone n hn q (Or.inl ⟨b', hop⟩)
      have hd : IsData q → n = 0 := fun hd => by
        cases q <;> first | exact hop.2 | exact hd.elim
      have hgoal := hq2 q (support_mem_of_convert hc rfl)
        (fun h' => by have := hd h'; omega) (fun h' => by have := hd h'; omega) h1 h2
      simp only [convert] at hc
      split_ifs at hc <;> cases hc <;> exact hgoal
    | idle q =>
      obtain ⟨h1, h2⟩ := hone n hn q (Or.inr hop)
      have hd : IsData q → n + 1 ≤ 8 * T + 7 := fun hd => by
        cases q <;> first | exact hop.2.1 | exact hd.elim
      have hq := hab q (support_mem_of_convert hc rfl)
      by_cases hlast : L.Stops n q
      · have hns : ¬ L.Starts n q := fun h' => by
          have h3 := h'.2.2.1
          have h4 := hlast.2.2.1
          omega
        simp only [convert, ite_eq_right hns, ite_eq_left hlast] at hc
        split_ifs at hc
        cases hc
        obtain ⟨hdat, h3, h4, h5⟩ := hlast
        refine ⟨by rw [frame_eq hq, frame_eq hq, frame_of_isData hdat, frame_of_isData hdat],
          hcc _ _, fun hne => ?_⟩
        rw [frame_eq hq, frame_of_isData hdat] at hne
        have hr : n / 8 < T := by omega
        have h6 : L.region a f (n + 1) q = 0 := by
          rw [show n + 1 = 8 * (n / 8) + 8 by omega]
          exact region_after_stop hf hdat (Ne.symm hne) hr h5
        refine ⟨?_, h6⟩
        unfold parity
        rw [h6, add_zero, region_eq hq fun _ => by omega]
        have h7 := hf.stop (n / 8) q hdat (Ne.symm hne) hr (on_of_not_absent hq hdat) h5
        rwa [show 8 * (n / 8) + 7 = n by omega] at h7
      · have hgoal := hq2 q (support_mem_of_convert hc rfl) (fun h3 h4 => by
          by_contra h5
          exact hlast ⟨h3, by have := hd h3; omega, h4, h5⟩) hd h1 h2
        simp only [convert, ite_eq_right hlast] at hc
        split_ifs at hc <;> cases hc <;> exact hgoal
    | had q =>
      have h1 := h.pull n hn _ (FowlerCircuit.mem_ops.2 (hop.rebase a))
      have hd : ¬ IsData q := fun hd => by cases q <;> first | exact hop | exact hd
      have hq := hab q (support_mem_of_convert hc rfl)
      simp only [convert] at hc
      split_ifs at hc
      cases hc
      have h3 : TimedOp.Pull (L.parity a f n) (FowlerCircuit.frame a n)
          (FowlerCircuit.frame a (n + 1)) (fun q => potential a f n (q.role a))
          (fun q => potential a f (n + 1) (q.role a)) (.had q) := h1
      refine h3.congr fun q' hq' => ?_
      obtain rfl := mem_singleton.1 hq'
      exact ⟨(frame_eq hq _).symm, (frame_eq hq _).symm,
        (region_eq hq fun h' => (hd h').elim).symm,
        (region_succ_eq hq (fun h' => (hd h').elim) fun h' => (hd h').elim).symm⟩
    | cnot c t =>
      obtain ⟨p1, p2, p3, p4, p5⟩ := hcnot n hn c t hop
      have hn8 : 2 ≤ n % 8 ∧ n % 8 ≤ 5 ∧ n + 1 ≤ 8 * T + 7 := by
        cases c <;> cases t <;> simp only [HasOp, HasCNOT] at hop <;> omega
      have hfr : FowlerCircuit.frame a (n + 1) c = a := (HasCNOT.frame_eq (b := a) hop).1
      by_cases hAc : L.Absent n c
      · by_cases hAt : L.Absent n t
        · simp only [convert, ite_eq_left hAc, ite_eq_left hAt] at hc
          cases hc
        · simp only [convert, ite_eq_left hAc, ite_eq_right hAt] at hc
          cases hc
          refine hq2 t (mem_singleton_self _) (fun _ _ => by omega) (fun _ => hn8.2.2) p2 ?_
          rw [hfr] at p5
          refine p5.trans ?_
          cases a
          · rw [ite_eq_right (by decide)]
            exact (congrArg (_ + ·) (hf.control rfl n c t hop hAc hAt)).trans (add_zero _)
          · rw [ite_eq_left rfl, add_zero]
      · by_cases hAt : L.Absent n t
        · simp only [convert, ite_eq_right hAc, ite_eq_left hAt] at hc
          cases hc
          refine hq2 c (mem_singleton_self _) (fun _ _ => by omega) (fun _ => hn8.2.2) p1 ?_
          rw [hfr] at p4
          refine p4.trans ?_
          cases a
          · rw [ite_eq_right (by decide), add_zero]
          · rw [ite_eq_left rfl]
            exact (congrArg (_ + ·) (hf.target rfl n c t hop hAc hAt)).trans (add_zero _)
        · simp only [convert, ite_eq_right hAc, ite_eq_right hAt] at hc
          cases hc
          have h3 : TimedOp.Pull (L.parity a f n) (FowlerCircuit.frame a n)
              (FowlerCircuit.frame a (n + 1)) (fun q => potential a f n (q.role a))
              (fun q => potential a f (n + 1) (q.role a)) (.cnot c t) := ⟨p1, p2, p3, p4, p5⟩
          refine h3.congr fun q' hq' => ?_
          have hq := hab q' hq'
          exact ⟨(frame_eq hq _).symm, (frame_eq hq _).symm,
            (region_eq hq fun _ => by omega).symm,
            (region_succ_eq hq (fun _ _ => by omega) fun _ => by omega).symm⟩
    | meas b' q =>
      have hq := hab q (support_mem_of_convert hc rfl)
      have hd : ¬ IsData q := fun hd => by
        simp only [convert, ite_eq_right hq, ite_eq_left hd] at hc
        cases hc
      have h1 := h.pull n hn _ (FowlerCircuit.mem_ops.2 (hop.rebase a))
      simp only [convert, ite_eq_right hq, ite_eq_right hd] at hc
      cases hc
      have h2 : FowlerCircuit.frame a n q = FowlerCircuit.frame a (n + 1) q ∧
          (FowlerCircuit.frame a (n + 1) q ≠ b' → potential a f n (q.role a) = 0 ∧
            potential a f (n + 1) (q.role a) = 0) := by
        have h3 : ∀ {x y u : F2}, x = y + u → u = 0 ∧ y = 0 → x = 0 ∧ y = 0 := by decide
        cases q with
        | h X Y => exact (hd trivial).elim
        | v i Y => exact (hd trivial).elim
        | _ => exact ⟨h1.1, fun hne => h3 h1.2.1 (h1.2.2 hne)⟩
      have e1 := region_eq (a := a) (f := f) hq fun h' => (hd h').elim
      have e2 := region_succ_eq (a := a) (f := f) hq (fun h' => (hd h').elim)
        fun h' => (hd h').elim
      refine ⟨by rw [frame_eq hq, frame_eq hq]; exact h2.1, hcc _ _, fun hne => ?_⟩
      rw [frame_eq hq] at hne
      obtain ⟨h3, h4⟩ := h2.2 hne
      unfold parity
      rw [e1, e2, h3, h4]
      exact ⟨rfl, rfl⟩
  · have hn : n < 8 * T + 8 := hn
    by_cases hA : L.Absent n q
    · refine ⟨?_, region_of_absent hA hn⟩
      unfold frame
      rcases hA with ⟨h1, -⟩ | hA
      · rw [ite_eq_right fun h' => h'.1 h1, ite_eq_right fun h' => h'.1 h1, frame_of_isData h1,
          frame_of_isData h1]
      · rw [ite_eq_left hA, ite_eq_left hA]
    by_cases hop : ∃ op, HasOp .Z n op ∧ q ∈ op.support
    · obtain ⟨op, hop, hqo⟩ := hop
      obtain ⟨h1, h2⟩ := last_of_no_op hA hop hqo hq
      unfold frame region
      rw [ite_eq_right fun h' => h'.1 h1, ite_eq_right fun h' => h'.1 h1, frame_of_isData h1,
        frame_of_isData h1, ite_eq_left h1, ite_eq_left h1, min_eq_left (by omega),
        min_eq_right (by omega), h2]
      exact ⟨rfl, rfl⟩
    · have hno : ∀ op ∈ (FowlerCircuit.circuit a m T).ops n, q ∉ op.support := fun op h1 h2 =>
        hop ⟨rebase .Z op, (FowlerCircuit.mem_ops.1 h1).rebase .Z, by rwa [rebase_support]⟩
      have hd : ¬ IsData q := fun hd => by
        obtain ⟨op, ⟨h1, h2⟩, -⟩ := existsUnique_op .Z hn (q := q)
          (by cases q <;> trivial)
        exact hop ⟨op, h1, h2⟩
      obtain ⟨h1, h2⟩ := h.stay n hn q hno
      rw [frame_eq hA, frame_eq hA, region_eq hA fun h' => (hd h').elim,
        region_succ_eq hA (fun h' => (hd h').elim) fun h' => (hd h').elim]
      exact ⟨h1, h2⟩

end Region

/-! ### The links of the faults -/

/-- A fault acts before the end of the use of its qubits. -/
theorem on_of_mem {n : ℕ} {op : TimedOp (Qubit m T)} (h : op ∈ L.circuit.ops n)
    (hm : ∀ b' q, op ≠ .meas b' q) {q : Qubit m T} (hq : q ∈ op.support) :
    (IsData q → n % 8 = 7 → L.on (n / 8 + 1) q) ∧ (IsData q → n + 1 ≤ 8 * T + 7) := by
  obtain ⟨o, ho, hc⟩ := mem_ops.1 h
  cases o with
  | prep b' q' =>
    obtain rfl := mem_singleton.1 (support_convert hc hq)
    have hd : IsData q → n = 0 := fun hd => by
      cases q <;> first | exact ho.2 | exact hd.elim
    exact ⟨fun h' _ => by have := hd h'; omega, fun h' => by have := hd h'; omega⟩
  | idle q' =>
    obtain rfl := mem_singleton.1 (support_convert hc hq)
    have hd : IsData q → n + 1 ≤ 8 * T + 7 := fun hd => by
      cases q <;> first | exact ho.2.1 | exact hd.elim
    refine ⟨fun h1 h2 => ?_, hd⟩
    by_contra h3
    have hA := not_absent_of_convert hc hq
    have hs : L.Stops n q := ⟨h1, by have := hd h1; omega, h2, h3⟩
    have hns : ¬ L.Starts n q := fun h' => by
      have := h'.2.2.1
      omega
    simp only [convert, ite_eq_right hA, ite_eq_right hns, ite_eq_left hs] at hc
    cases hc
    exact hm _ q rfl
  | had q' =>
    obtain rfl := mem_singleton.1 (support_convert hc hq)
    have hd : ¬ IsData q := fun hd => by cases q <;> first | exact ho | exact hd
    exact ⟨fun h' => (hd h').elim, fun h' => (hd h').elim⟩
  | cnot c t =>
    have hn8 : 2 ≤ n % 8 ∧ n % 8 ≤ 5 ∧ n + 1 ≤ 8 * T + 7 := by
      cases c <;> cases t <;> simp only [HasOp, HasCNOT] at ho <;> omega
    exact ⟨fun _ _ => by omega, fun _ => hn8.2.2⟩
  | meas b' q' =>
    simp only [convert] at hc
    split_ifs at hc
    cases hc
    exact (hm b' q' rfl).elim

/-- The wires of the faults, with the frames of the memory experiment. -/
theorem wire_eq (a : CheckBasis) (μ : L.circuit.Mech) :
    L.circuit.wire (L.frame a) μ = L.circuit.wire (FowlerCircuit.frame a) μ := by
  unfold TimedCircuit.wire
  split_ifs with h
  · obtain ⟨o, ho, hc⟩ := mem_ops.1 h
    have hA := fun q hq => frame_eq (a := a) (not_absent_of_convert (q := q) hc hq)
    generalize μ.2.1 = op at hA
    cases op with
    | cnot c t =>
      simp only [TimedOp.wire, hA c (by simp [TimedOp.support])]
    | _ => simp only [TimedOp.wire, hA _ (mem_singleton_self _)]
  · rfl

/-- **The link of a fault**, as in the memory experiment. -/
noncomputable def lab (L : Layout m T) (a : CheckBasis) (μ : L.circuit.Mech) :
    Option (Sym2 (ℤ × ℤ × ℤ)) :=
  (L.circuit.wire (FowlerCircuit.frame a) μ).bind fun w => link a w.1 (w.2.role a)

end Layout

end FowlerCircuit
