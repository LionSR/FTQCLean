/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Universal.ParSched

/-!
# The schedule of the compiled circuit: one window of 459 steps per time step

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.5 (the
storage gadget: a wait on every qubit of the block), Definition 10.6 (error correction after
every gadget, storage gadgets included), Section 15.5.1.

The compilation `QSpec.compile` replaces a location by its segment, a gadget followed by the
EC gadgets of its blocks, of at most `459` locations. A schedule `τ` of the circuit gives the
schedule `QSpec.ctime` of the compiled circuit: the location `t` of the segment of `j` runs at
the step `459 τ j + t`. The segments of the locations of one step of the circuit run in
parallel; inside a segment the locations run one per step.

The segment of a wait location is seven physical wait locations followed by the EC gadget of
the block: the storage gadget of Definition 10.5 with its error correction.

If the circuit has no idle step, a qubit of the compiled circuit is idle for at most `916`
steps before a location that is not a preparation: a data qubit is used in every segment on
its block, and the other qubits of a block are prepared afresh before their first use in every
segment. So at most `1835` wait locations precede a location of the compiled circuit.

## Main definitions

* `QSpec.ctime`: the schedule of the compiled circuit.

## Main statements

* `QSpec.isSched_compile`: it is a valid schedule.
* `segOp_ws_prep_or_earlier`, `segOp_touch_data`: the use of the qubits of a block in a segment.
* `QSpec.gap_compile_le`, `QSpec.wlen_compile_le`: the bounds `916` and `1836`.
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

namespace QSpec

/-- **The schedule of the compiled circuit**: the location `t` of the segment of `j` runs at
the step `459 τ j + t`. -/
def ctime (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (y : Fin (A.nc + 2)) : ℕ :=
  459 * τ (A.locEq.symm y).1 + (A.locEq.symm y).2.val

theorem ctime_locEq (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2))
    (t : Fin (A.kind j).len) : A.ctime τ (A.locEq ⟨j, t⟩) = 459 * τ j + t.val := by
  unfold ctime
  rw [Equiv.symm_apply_apply]

-- SKEL unit=g10.par_window size=M route=τ j₂ ≤ τ j₁; segOp_supp; only segMeas writes data slots
/-- **The compiled circuit of a scheduled circuit is scheduled** by `ctime`: the segments of
two locations that may run in either order act on disjoint blocks, read the memory of other
blocks only through their decoded data slots, and write data slots only when their location
writes the slot of the block. -/
theorem isSched_compile {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ) :
    A.compile.IsSched (A.ctime τ) := by
  sorry

-- SKEL unit=g10.par_window size=L route=prev in the segment: ≤ 458; else a data qubit and IsFull
/-- **A qubit of the compiled circuit of a full circuit is idle for at most `916` steps**
before a location acting on it. -/
theorem gap_compile_le {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (hS : A.IsSched τ)
    (hF : A.IsFull τ) (y : Fin (A.nc + 2)) {x : Q × MQ} (hx : x ∈ A.compile.blk y) :
    A.compile.gap (A.ctime τ) y x ≤ 916 := by
  sorry

-- SKEL unit=g10.par_window size=S route=wcells: at most two qubits, gap_compile_le
/-- **At most `1835` wait locations precede a location of the compiled circuit of a full
circuit.** -/
theorem wlen_compile_le {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (hS : A.IsSched τ)
    (hF : A.IsFull τ) (y : Fin (A.nc + 2)) : A.compile.wlen (A.ctime τ) y ≤ 1836 := by
  sorry

end QSpec

end MemTower

end HilbertMB
