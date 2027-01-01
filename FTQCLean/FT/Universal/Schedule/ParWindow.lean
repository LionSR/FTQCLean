/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Schedule.ParSched

/-!
# The schedule of the compiled circuit: one window of 459 steps per time step

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.5 (the
storage gadget: a wait on every qubit of the block), Definition 10.6 (error correction after
every gadget, storage gadgets included), Section 15.5.1.

The compilation `QSpec.compile` replaces a location by its segment, a gadget followed by the
EC gadgets of its blocks, of at most `459` locations. A schedule `τ` of the circuit gives the
schedule `QSpec.ctime` of the compiled circuit: the location `t` of the segment of `j` runs at
the step `459 τ j + t`. The segments of the locations of one step of the circuit run in
parallel; inside a segment the locations run one per step. More generally, `QSpec.pctime` has
windows of `P ≥ 459` steps in which the segment of `j` starts at the step `o j`.

The segment of a wait location is seven physical wait locations followed by the EC gadget of
the block: the storage gadget of Definition 10.5 with its error correction.

If the circuit has no idle step, a qubit of the compiled circuit is idle for at most `916`
steps before a location that is not a preparation: a data qubit is used in every segment on
its block, and the other qubits of a block are prepared afresh before their first use in every
segment. So at most `1835` wait locations precede a location of the compiled circuit.

## Main definitions

* `QSpec.pctime`, `QSpec.ctime`: the schedules of the compiled circuit.

## Main statements

* `QSpec.isSched_pctime`, `QSpec.isSched_compile`: they are valid schedules.
* `segOp_ws_prep_or_earlier`, `segOp_touch_data`: the use of the qubits of a block in a segment.
* `QSpec.gap_pctime_le`, `QSpec.gap_compile_le`: a qubit is idle for at most `2 P - 2` steps, hence
  at most `916` steps for `P = 459`.
* `QSpec.wlen_compile_le`: the bound `1836`.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- A data qubit of a block is not a qubit of a verification of the EC gadget. -/
theorem dq_ne_jV (i : Fin 7) (κ : Fin 2) (p : Fin 3 × Fin 7) : dq i ≠ jV κ p := by
  unfold dq jV
  split_ifs
  · simp only [ne_eq, Sum.inl.injEq, Prod.mk.injEq, not_and]
    exact fun h => absurd h.symm (Fin.succ_ne_zero κ)
  · simp

/-- The column location `i.val` of a segment of seven column locations is the location on the
data qubit `i`. -/
theorem fin7_val (i : Fin 7) : SteaneCh.fin7 i.val = i :=
  Fin.ext (SteaneCh.fin7_val_of_lt i.isLt)

omit [Fintype Q] in
/-- **The verified preparation prepares each of its qubits before using it**: inside a part of
a segment running the verified preparation of the block `q₀` from the position `o` on, a qubit
of a location is prepared there or used before. -/
theorem vK_part_prep_or_earlier {a : QK Q} {q₀ : Q} {o t : ℕ} (hot : o ≤ t)
    (hseg : ∀ l, o + l ≤ t → segOp a (o + l) = vK q₀ l) {x : Q × MQ}
    (hx : x ∈ (segOp a t).supp) : segOp a t = .prep x ∨ ∃ s < t, x ∈ (segOp a s).supp := by
  have ht : segOp a t = vK q₀ (t - o) := by
    rw [← hseg (t - o) (by omega), Nat.add_sub_cancel' hot]
  rw [ht] at hx ⊢
  obtain ⟨p, rfl⟩ := exists_of_mem_supp_conv (ιP_injective q₀) _ _ hx
  have hle := le_of_mem_supp_vOp ((mem_supp_conv_iff (ιP_injective q₀) _ _ p).1 hx)
  have hp : vK q₀ (19 * p.1.val + p.2.val) = .prep (ιP q₀ p) := by
    simp only [vK, vOp_first]
    rfl
  rcases lt_or_eq_of_le hle with h | h
  · refine Or.inr ⟨o + (19 * p.1.val + p.2.val), by omega, ?_⟩
    rw [hseg _ (by omega), hp]
    simp [QK.supp, QK.op, QOp.supp]
  · rw [← h, hp]
    exact Or.inl rfl

omit [Fintype Q] in
/-- **The EC gadget prepares each qubit of its verifications before using it**: inside a part
of a segment running the EC gadget of the block `q₀` from the position `o` on, a qubit of a
verification is prepared there or used before. -/
theorem ecK_part_prep_or_earlier {a : QK Q} {q₀ : Q} {o t : ℕ} (hot : o ≤ t)
    (hseg : ∀ l, o + l ≤ t → segOp a (o + l) = ecK q₀ l) {q : Q} {κ : Fin 2}
    {p : Fin 3 × Fin 7} (hx : (q, jV κ p) ∈ (segOp a t).supp) :
    segOp a t = .prep (q, jV κ p) ∨ ∃ s < t, (q, jV κ p) ∈ (segOp a s).supp := by
  have ht : segOp a t = ecK q₀ (t - o) := by
    rw [← hseg (t - o) (by omega), Nat.add_sub_cancel' hot]
  rw [ht] at hx ⊢
  obtain rfl : q = q₀ := ecK_supp q₀ _ _ hx
  have hle := le_of_mem_supp_ecOp ((mem_supp_conv_iff (ιB_injective q) _ _ _).1 hx)
  have hp : ecK q (92 * κ.val + (19 * p.1.val + p.2.val)) = .prep (q, jV κ p) := by
    simp only [ecK, ecOp_first]
    rfl
  rcases lt_or_eq_of_le hle with h | h
  · refine Or.inr ⟨o + (92 * κ.val + (19 * p.1.val + p.2.val)), by omega, ?_⟩
    rw [hseg _ (by omega), hp]
    simp [QK.supp, QK.op, QOp.supp]
  · rw [← h, hp]
    exact Or.inl rfl

omit [Fintype Q] in
/-- **The qubits of a block outside the data are prepared afresh in every segment**: a location
of a segment acting on a qubit of a verification of the EC gadget is the preparation of that
qubit, or is preceded in the segment by a location acting on it. -/
theorem segOp_ws_prep_or_earlier {a : QK Q} {t : ℕ} (ht : t < a.len) {q : Q} {κ : Fin 2}
    {p : Fin 3 × Fin 7} (hx : (q, jV κ p) ∈ (segOp a t).supp) :
    segOp a t = .prep (q, jV κ p) ∨ ∃ s < t, (q, jV κ p) ∈ (segOp a s).supp := by
  have hj : ∀ i, jV κ p ≠ dq i := fun i h => dq_ne_jV i κ p h.symm
  cases a with
  | prep q₀ =>
    by_cases h92 : t < 92
    · exact vK_part_prep_or_earlier (o := 0) (q₀ := q₀) (Nat.zero_le t)
        (fun l hl => by simp [segOp, segPrep, show l < 92 by omega]) hx
    · exact ecK_part_prep_or_earlier (o := 92) (q₀ := q₀) (by omega)
        (fun l hl => by simp [segOp, segPrep]) hx
  | cx q₀ q₁ =>
    by_cases h7 : t < 7
    · simp [segOp, segCx, h7, QK.supp, QK.op, QOp.supp, hj] at hx
    by_cases h233 : t < 233
    · exact ecK_part_prep_or_earlier (o := 7) (q₀ := q₀) (by omega)
        (fun l hl => by simp [segOp, segCx, show 7 + l < 233 by omega]) hx
    · exact ecK_part_prep_or_earlier (o := 233) (q₀ := q₁) (by omega)
        (fun l hl => by simp [segOp, segCx, show ¬ 233 + l < 7 by omega]) hx
  | measZ q₀ =>
    by_cases h7 : t < 7
    · simp [segOp, segMeas, h7, QK.supp, QK.op, QOp.supp, hj] at hx
    by_cases h99 : t < 99
    · exact vK_part_prep_or_earlier (o := 7) (q₀ := q₀) (by omega)
        (fun l hl => by simp [segOp, segMeas, show 7 + l < 99 by omega]) hx
    by_cases h106 : t < 106
    · simp [segOp, segMeas, h7, h99, h106, QK.supp, QK.op, QOp.supp, hj] at hx
    · exact ecK_part_prep_or_earlier (o := 106) (q₀ := q₀) (by omega)
        (fun l hl => by
          simp [segOp, segMeas, show ¬ 106 + l < 7 by omega, show ¬ 106 + l < 99 by omega]) hx
  | measX q₀ =>
    by_cases h7 : t < 7
    · simp [segOp, segMeas, h7, QK.supp, QK.op, QOp.supp, hj] at hx
    by_cases h99 : t < 99
    · exact vK_part_prep_or_earlier (o := 7) (q₀ := q₀) (by omega)
        (fun l hl => by simp [segOp, segMeas, show 7 + l < 99 by omega]) hx
    by_cases h106 : t < 106
    · simp [segOp, segMeas, h7, h99, h106, QK.supp, QK.op, QOp.supp, hj] at hx
    · exact ecK_part_prep_or_earlier (o := 106) (q₀ := q₀) (by omega)
        (fun l hl => by
          simp [segOp, segMeas, show ¬ 106 + l < 7 by omega, show ¬ 106 + l < 99 by omega]) hx
  | inj q₀ =>
    by_cases h21 : t < 21
    · simp only [segOp, segInj, h21, ↓reduceIte, iK] at hx
      obtain ⟨i, hi⟩ := exists_of_mem_supp_conv (ιD_injective q₀) _ _ hx
      exact absurd (congrArg Prod.snd hi) (dq_ne_jV i κ p)
    · exact ecK_part_prep_or_earlier (o := 21) (q₀ := q₀) (by omega)
        (fun l hl => by simp [segOp, segInj]) hx
  | _ q₀ =>
    by_cases h7 : t < 7
    · simp [segOp, seg1, h7, QK.supp, QK.op, QOp.supp, hj] at hx
    · exact ecK_part_prep_or_earlier (o := 7) (q₀ := q₀) (by omega)
        (fun l hl => by simp [segOp, seg1]) hx

omit [Fintype Q] in
/-- **Every segment on a block acts on each of its data qubits.** -/
theorem segOp_touch_data {a : QK Q} {q : Q} (hq : q ∈ a.supp) (i : Fin 7) :
    ∃ t < a.len, (q, dq i) ∈ (segOp a t).supp := by
  have hi := i.isLt
  cases a with
  | prep q₀ =>
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at hq
    subst hq
    refine ⟨i.val, by simp only [QK.len]; omega, ?_⟩
    have h := vOp_first (0, i)
    simp only [Fin.val_zero, mul_zero, zero_add] at h
    simp only [segOp, segPrep, show i.val < 92 by omega, ↓reduceIte, vK, h]
    simp [conv, ιP, dq, QK.supp, QK.op, QOp.supp]
  | cx q₀ q₁ =>
    refine ⟨i.val, by simp only [QK.len]; omega, ?_⟩
    simp only [QK.supp, QK.op, QOp.supp, mem_insert, mem_singleton] at hq
    simp only [segOp, segCx, hi, ↓reduceIte, fin7_val]
    rcases hq with rfl | rfl <;> simp [QK.supp, QK.op, QOp.supp]
  | inj q₀ =>
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at hq
    subst hq
    refine ⟨i.val, by simp only [QK.len]; omega, ?_⟩
    simp only [segOp, segInj, show i.val < 21 by omega, ↓reduceIte, iK]
    rcases injOp_val (R := Unit) i with h | h <;> rw [h] <;>
      simp [conv, ιD, QK.supp, QK.op, QOp.supp]
  | _ =>
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at hq
    subst hq
    refine ⟨i.val, by simp only [QK.len]; omega, ?_⟩
    simp [segOp, seg1, segMeas, hi, fin7_val, QK.supp, QK.op, QOp.supp]

/-- **A segment reads no slot written by the segment of a location on other blocks**, when the
location reads no slot written by the other one: the segment of `a₁` reads the slots of its own
blocks, untouched by the segment of `a₂`, and the decoded data slots of the other blocks, which
the segment of `a₂` changes only on the blocks whose slot `a₂` writes. -/
theorem segOp_readsOn_compl {a₁ a₂ : QK Q} (hd : Disjoint a₁.supp a₂.supp)
    (hr : a₁.ReadsOn {x | x ∉ a₂.wr}) (t₁ t₂ : ℕ) :
    (segOp a₁ t₁).ReadsOn {x | x ∉ (segOp a₂ t₂).wr} := by
  set S : Set (Q × MQ) := {x | x ∉ (segOp a₂ t₂).wr}
  have h3 : ∀ m m' : Q × MQ → F2, (∀ x ∈ S, m x = m' x) →
      ∀ x ∈ {x : Q × MQ | x.1 ∈ a₁.supp}, m x = m' x := fun m m' hm x hx => hm x fun hxw =>
    disjoint_left.1 hd hx (segOp_supp a₂ t₂ x (QK.wr_subset_supp _ hxw))
  have h2 : ∀ m m' : Q × MQ → F2, (∀ x ∈ S, m x = m' x) →
      ∀ q ∈ {q | q ∉ a₂.wr}, memDecQ m q = memDecQ m' q := by
    intro m m' hm q hq
    simp only [memDecQ]
    congr 1
    funext i
    refine hm _ fun hxw => hq ?_
    rcases (segOp_wr_data hxw rfl).2 with h | h <;> rw [h] <;> simp [QK.wr]
  have hloc : ∀ c : QK (Q × MQ), c.ReadsOn {x | x.1 ∈ a₁.supp} → c.ReadsOn S :=
    fun c hc m m' hm => hc m m' (h3 m m' hm)
  have hec : ∀ q ∈ a₁.supp, ∀ l, (ecK q l).ReadsOn S :=
    fun q hq l => hloc _ ((ecK_reads q l).mono fun x hx => by
      simp only [Set.mem_ofPred_eq, hx.1]
      exact hq)
  have hv : ∀ q ∈ a₁.supp, ∀ l, (vK q l).ReadsOn S :=
    fun q hq l => hloc _ ((vK_reads q l).mono fun x hx => by
      change x.1 ∈ a₁.supp
      rw [hx]
      exact hq)
  have hq1 : ∀ q : Q, a₁.supp = {q} → q ∈ a₁.supp := fun q h => by
    rw [h]
    exact mem_singleton_self q
  have hdec : ∀ q ∈ a₁.supp, ∀ m m' : Q × MQ → F2, (∀ x ∈ S, m x = m' x) →
      memDecQ m q = memDecQ m' q := fun q hq m m' hm => by
    simp only [memDecQ]
    congr 1
    funext i
    exact h3 m m' hm _ hq
  cases a₁ with
  | prep q =>
    simp only [segOp, segPrep]
    split_ifs
    · exact hv q (hq1 q rfl) t₁
    · exact hec q (hq1 q rfl) _
  | had q =>
    simp only [segOp, seg1]
    split_ifs
    · exact QK.readsOn_had _ _
    · exact hec q (hq1 q rfl) _
  | cx q q' =>
    simp only [segOp, segCx]
    split_ifs
    · exact QK.readsOn_cx _ _ _
    · exact hec q (by simp [QK.supp, QK.op, QOp.supp]) _
    · exact hec q' (by simp [QK.supp, QK.op, QOp.supp]) _
  | measZ q =>
    simp only [segOp, segMeas]
    split_ifs
    · exact QK.readsOn_measZ _ _
    · exact hv q (hq1 q rfl) _
    · exact QK.readsOn_pauli _ fun m m' hm => by rw [hdec q (hq1 q rfl) m m' hm]
    · exact hec q (hq1 q rfl) _
  | measX q =>
    simp only [segOp, segMeas]
    split_ifs
    · exact QK.readsOn_measX _ _
    · exact hv q (hq1 q rfl) _
    · exact QK.readsOn_pauli _ fun m m' hm => by rw [hdec q (hq1 q rfl) m m' hm]
    · exact hec q (hq1 q rfl) _
  | pauli q f =>
    simp only [segOp, seg1]
    split_ifs
    · exact QK.readsOn_pauli _ fun m m' hm =>
        pauli_eq_of_gate_eq (a := .pauli q f) rfl (hr _ _ (h2 m m' hm))
    · exact hec q (hq1 q rfl) _
  | phase q f =>
    simp only [segOp, seg1]
    split_ifs
    · exact QK.readsOn_phase _ fun m m' hm => by
        rw [phase_eq_of_gate_eq (a := .phase q f) rfl (hr _ _ (h2 m m' hm))]
    · exact hec q (hq1 q rfl) _
  | inj q =>
    simp only [segOp, segInj]
    split_ifs
    · exact iK_reads q t₁ _
    · exact hec q (hq1 q rfl) _

omit [Fintype Q] [DecidableEq Q] in
/-- **The last element of a filtered `finRange`** is the element satisfying the filter after
which no element satisfies it. -/
theorem getLast?_filter_finRange_eq_some_iff {N : ℕ} (P : Fin N → Prop) [DecidablePred P]
    (i : Fin N) :
    ((List.finRange N).filter P).getLast? = some i ↔ P i ∧ ∀ k, i < k → ¬ P k := by
  have hdir : ∀ i, ((List.finRange N).filter P).getLast? = some i →
      P i ∧ ∀ k, i < k → ¬ P k := by
    intro i h
    have hs : ((List.finRange N).filter P).Pairwise (· < ·) :=
      (List.pairwise_lt_finRange _).filter _
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 h
    have hi : i ∈ (List.finRange N).filter P := by
      rw [hys]
      simp
    refine ⟨by simpa using hi, fun k hik hP => ?_⟩
    have hk : k ∈ (List.finRange N).filter P := by simpa using hP
    rw [hys, List.pairwise_append] at hs
    rw [hys] at hk
    rcases List.mem_append.1 hk with hk | hk
    · exact absurd (hs.2.2 k hk i (by simp)) (not_lt.2 hik.le)
    · exact absurd (List.mem_singleton.1 hk) (ne_of_gt hik)
  refine ⟨hdir i, fun ⟨hP, hmax⟩ => ?_⟩
  have hne : (List.finRange N).filter P ≠ [] :=
    List.ne_nil_of_mem (a := i) (by simpa using hP)
  obtain ⟨i', hi'⟩ := Option.ne_none_iff_exists'.1 (mt List.getLast?_eq_none_iff.1 hne)
  obtain ⟨hP', hmax'⟩ := hdir i' hi'
  rw [hi']
  rcases lt_trichotomy i i' with h | h | h
  · exact absurd hP' (hmax i' h)
  · rw [h]
  · exact absurd hP (hmax' i h)

omit [Fintype Q] in
/-- A reset on a qubit is the preparation of `|0⟩` or of `|A⟩` on it. -/
theorem QK.eq_reset_of_mem_supp {a : QK Q} {q : Q} (hr : a.IsReset) (hq : q ∈ a.supp) :
    a = .prep q ∨ a = .inj q := by
  cases a <;> simp_all [QK.IsReset, QK.supp, QK.op, QOp.supp]

namespace QSpec

/-- **The previous location on a qubit** is the location before `j` on `q` after which no
location before `j` acts on `q`. -/
theorem prev_eq_some_iff_forall_not (A : QSpec Q n Out) {j i : Fin (n + 2)} {q : Q} :
    A.prev j q = some i ↔
      (i < j ∧ q ∈ A.blk i) ∧ ∀ k, i < k → ¬ (k < j ∧ q ∈ A.blk k) :=
  getLast?_filter_finRange_eq_some_iff _ i

/-- The locations of the segment of `j` precede those of the segment of a later `k`. -/
theorem locEq_lt_of_lt (A : QSpec Q n Out) {j k : Fin (n + 2)} (t : Fin (A.kind j).len)
    (s : Fin (A.kind k).len) (h : j < k) : A.locEq ⟨j, t⟩ < A.locEq ⟨k, s⟩ := by
  rw [Fin.lt_def, locEq_val, locEq_val]
  have := A.off_add_len_le h
  have := t.isLt
  simp only
  omega

/-- **The schedule of the compiled circuit in windows of `P` steps**: the location `t` of the
segment of `j` runs at the step `P τ j + o j + t`. -/
def pctime (A : QSpec Q n Out) (P : ℕ) (τ o : Fin (n + 2) → ℕ) (y : Fin (A.nc + 2)) : ℕ :=
  P * τ (A.locEq.symm y).1 + o (A.locEq.symm y).1 + (A.locEq.symm y).2.val

theorem pctime_locEq (A : QSpec Q n Out) (P : ℕ) (τ o : Fin (n + 2) → ℕ) (j : Fin (n + 2))
    (t : Fin (A.kind j).len) : A.pctime P τ o (A.locEq ⟨j, t⟩) = P * τ j + o j + t.val := by
  unfold pctime
  rw [Equiv.symm_apply_apply]

/-- **The schedule of the compiled circuit**: the location `t` of the segment of `j` runs at
the step `459 τ j + t`. -/
def ctime (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) : Fin (A.nc + 2) → ℕ :=
  A.pctime 459 τ fun _ => 0

/-- **The compiled circuit of a scheduled circuit is scheduled** by `pctime`, if the segment of
every location fits into its window: the segments of two locations that may run in either order act
on disjoint blocks, read the memory of other blocks only through their decoded data slots, and write
data slots only when their location writes the slot of the block. -/
theorem isSched_pctime {A : QSpec Q n Out} {τ o : Fin (n + 2) → ℕ} (h : A.IsSched τ) {P : ℕ}
    (ho : ∀ j, o j + 459 ≤ P) : A.compile.IsSched (A.pctime P τ o) := by
  intro y₁ y₂ hlt hle
  obtain ⟨⟨j₁, t₁⟩, rfl⟩ := A.locEq.surjective y₁
  obtain ⟨⟨j₂, t₂⟩, rfl⟩ := A.locEq.surjective y₂
  obtain ⟨hj, ht⟩ := A.locEq_lt hlt
  rw [pctime_locEq, pctime_locEq] at hle
  have hj' : j₁ < j₂ := lt_of_le_of_ne hj fun e => by
    subst e
    have := ht rfl
    simp only at this
    omega
  have hτ : τ j₂ ≤ τ j₁ := by
    have := t₁.isLt
    have := QK.len_le (A.kind j₁)
    have := ho j₁
    by_contra hc
    have := Nat.mul_le_mul_left P (show τ j₁ + 1 ≤ τ j₂ by omega)
    rw [Nat.mul_succ] at this
    omega
  obtain ⟨hd, h₁, h₂⟩ := h j₁ j₂ hj' hτ
  simp only [QSpec.blk, compile_kind]
  refine ⟨disjoint_left.2 fun x hx₁ hx₂ => disjoint_left.1 hd (segOp_supp _ _ x hx₁)
    (segOp_supp _ _ x hx₂), segOp_readsOn_compl hd h₁ _ _,
    segOp_readsOn_compl hd.symm h₂ _ _⟩

/-- **The compiled circuit of a scheduled circuit is scheduled** by `ctime`. -/
theorem isSched_compile {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ) :
    A.compile.IsSched (A.ctime τ) :=
  isSched_pctime h fun _ => le_rfl

/-- **A qubit of the compiled circuit of a full circuit is idle for at most `2 P - 2` steps**
before a location acting on it. -/
theorem gap_pctime_le {A : QSpec Q n Out} {τ o : Fin (n + 2) → ℕ} (hS : A.IsSched τ)
    (hF : A.IsFull τ) {P : ℕ} (ho : ∀ j, o j + 459 ≤ P) (y : Fin (A.nc + 2)) {x : Q × MQ}
    (hx : x ∈ A.compile.blk y) : A.compile.gap (A.pctime P τ o) y x ≤ 2 * P - 2 := by
  obtain ⟨⟨j, t⟩, rfl⟩ := A.locEq.surjective y
  obtain ⟨q, μ⟩ := x
  unfold gap
  split_ifs with hres
  · omega
  rcases hp : A.compile.prev (A.locEq ⟨j, t⟩) (q, μ) with _ | y'
  · simp
  obtain ⟨⟨j', t'⟩, rfl⟩ := A.locEq.surjective y'
  simp only [Option.elim, pctime_locEq]
  obtain ⟨⟨hlt, hx'⟩, hmax⟩ := A.compile.prev_eq_some_iff_forall_not.1 hp
  obtain ⟨hjj, -⟩ := A.locEq_lt hlt
  have htl : t.val < 459 := t.isLt.trans_le (QK.len_le _)
  have hP := ho j
  rcases lt_or_eq_of_le hjj with hj | rfl
  swap
  · simp only at htl ⊢
    omega
  simp only [QSpec.blk, compile_kind] at hx hx' hres
  have hbet : ∀ k (s : Fin (A.kind k).len), j' < k → A.locEq ⟨k, s⟩ < A.locEq ⟨j, t⟩ →
      (q, μ) ∉ (segOp (A.kind k) s).supp := fun k s hk hks hm =>
    hmax _ (A.locEq_lt_of_lt t' s hk) ⟨hks, by simpa [QSpec.blk, compile_kind] using hm⟩
  have hearly : ∀ s < t.val, (q, μ) ∉ (segOp (A.kind j) s).supp := fun s hs =>
    hbet j ⟨s, hs.trans t.isLt⟩ hj (A.locEq_lt_same (t' := ⟨s, hs.trans t.isLt⟩) hs)
  obtain ⟨i, rfl⟩ : ∃ i, μ = dq i := by
    rcases eq_dq_or_eq_jV μ with h | ⟨κ, p, rfl⟩
    · exact h
    rcases segOp_ws_prep_or_earlier t.isLt hx with h | ⟨s, hs, hm⟩
    · exact absurd (by rw [h]; trivial) hres
    · exact absurd hm (hearly s hs)
  have hq : q ∈ A.blk j := segOp_supp _ _ _ hx
  have hprev : A.prev j q = some j' := by
    refine A.prev_eq_some_iff_forall_not.2 ⟨⟨hj, segOp_supp _ _ _ hx'⟩, fun k hk ⟨hkj, hqk⟩ => ?_⟩
    obtain ⟨s, hs, hm⟩ := segOp_touch_data hqk i
    exact hbet k ⟨s, hs⟩ hk (A.locEq_lt_of_lt _ _ hkj) hm
  have hnr : ¬ (A.kind j).IsReset := by
    intro hr
    obtain ⟨t₀, -, hk₀, hs₀⟩ := segOp_first_reset (QK.eq_reset_of_mem_supp hr hq) (dq i)
    have hm₀ : (q, dq i) ∈ (segOp (A.kind j) t₀).supp := by
      rcases hk₀ with h | h <;> rw [h] <;> simp [QK.supp, QK.op, QOp.supp]
    rcases lt_trichotomy t.val t₀ with h | h | h
    · exact hs₀ _ h hx
    · subst h
      rcases hk₀ with h | h <;> rw [h] at hres <;> exact hres trivial
    · exact hearly _ h hm₀
  have hτ : τ j' < τ j := lt_of_not_ge fun hle =>
    disjoint_left.1 (hS j' j hj hle).1 (segOp_supp _ _ _ hx') hq
  obtain hτ' : τ j = τ j' + 1 := by
    have := hF j q hq hnr j' hprev
    omega
  rw [hτ', Nat.mul_succ]
  omega

/-- **A qubit of the compiled circuit of a full circuit is idle for at most `916` steps**
before a location acting on it. -/
theorem gap_compile_le {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (hS : A.IsSched τ)
    (hF : A.IsFull τ) (y : Fin (A.nc + 2)) {x : Q × MQ} (hx : x ∈ A.compile.blk y) :
    A.compile.gap (A.ctime τ) y x ≤ 916 :=
  gap_pctime_le hS hF (fun _ => le_rfl) y hx

/-- **At most `1835` wait locations precede a location of the compiled circuit of a full
circuit.** -/
theorem wlen_compile_le {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (hS : A.IsSched τ)
    (hF : A.IsFull τ) (y : Fin (A.nc + 2)) : A.compile.wlen (A.ctime τ) y ≤ 1836 :=
  (A.compile.wlen_le_of_gap_le _ fun _ hq => gap_compile_le hS hF y hq).trans (by norm_num)

end QSpec

end MemTower

end HilbertMB
