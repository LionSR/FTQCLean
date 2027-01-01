/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.ExtractionProgramRun

/-!
# One syndrome-extraction slot of a CSS code: syndromes and hook errors

Gottesman (`arXiv:1310.2984v3`, Section 5) extracts the syndrome of a CSS code with checks
`HX` (the `Z`-type checks, which read `X` errors) and `HZ` (the `X`-type checks, which read `Z`
errors). This file instantiates the slot of `FTQCLean.FT.Tower.CSS.Circuits.ExtractionProgram` with
one ancilla per check of either kind (ancillas indexed by `CX ⊕ CZ`, check matrix `cssH HX HZ`,
schedule `cssτ τX τZ`) under the conditions `ExtractionSchedule.XFirst` (every `CNOT` of `HX`
precedes every `CNOT` of `HZ`).

The ancilla of a check of `HX` is prepared in `|0⟩`, is the target of `CNOT`s from its data
qubits and is measured in the `Z` basis; that of a check of `HZ` is prepared in `|+⟩`, is the
control of `CNOT`s onto its data qubits and is measured in the `X` basis (`SlotBasis`). In the
`X` picture the first are readers and the second writers, in the `Z` picture the other way round.

## Main statements

* `ExtProg.slot_run_zero_x`, `ExtProg.slot_run_zero_z`: **without faults** the records are the
  exact syndromes `HX x` and `HZ z` of the incoming data, and the data move only by the
  stabilizers `∑ c', w_{c'} (HZ)_{c'}` and `∑ c, w_c (HX)_c` driven by the preparation bits `w`
  of the tape. The `Z` picture uses `HX HZᵀ = 0`: the `X`-type ancillas read the data after the
  `Z` stabilizer was added, an even number of times on every check.
* `ExtProg.slot_run_fault_x`, `ExtProg.slot_run_fault_z`: **the faults alone** (zero tape, zero
  incoming state): the record of a check is the parity of the flips `flipX` (resp. `flipZ`) of
  its data qubits strictly before its `CNOT`, plus the faults of its ancilla; the data carry all
  flips. A flip at step `j` is the fault of an idle data qubit, the data part of the fault of its
  `CNOT`, or a **hook error**: for a writer, the faults on its ancilla at the steps before `j`.
* `ExtProg.slot_run_r_of_ne_x`, `ExtProg.slot_run_r_of_ne_z`, `ExtProg.slotProg_nodup_css`,
  `ExtProg.prepFirst_slotProg_css`.

The faults `F : L → PF` are those of one picture: `fun l => (F l).1` for the `X` picture and
`fun l => (F l).2` for the `Z` picture of a fault pattern `F : L → Fault`.

## Index conventions

The steps of a slot are `j : Fin S₀`; step `0` prepares and step `S₀ - 1` measures. A flip at
step `j` acts after the operations of step `j`, so the `CNOT` of a check at step `τ` sees the
flips of the steps `j < τ` (strict). In the engine of
`FTQCLean.FT.ConstantOverhead.SingleShot.CircuitGates`, a round of depth `s · S₀` has data flips
indexed by `k : Fin (s · S₀ + 1)`, and the measured outcome `measuredG` of a check with `CNOT` at
time `T` sees the flips `k ≤ T`: the flip of step `j` of the slot `σ` is the engine index
`k = σ S₀ + j + 1`, the flips that precede the slot (index `0`, after the gate, and the earlier
slots) form the incoming state, and `j < τ` is `k ≤ σ S₀ + τ` (`ExtractionSchedule.stagger`).

**Scope restriction (bare ancillas, `X`-sector first):** the extraction uses one bare ancilla per
check, with the hook errors above, not the Shor cat-state ancillas of Gottesman
(`arXiv:1310.2984v3`, Section 5); and every `CNOT` of the `Z`-type checks precedes every `CNOT` of
the `X`-type checks of the slot. With interleaved `CNOT`s of the two kinds the record of a
`Z`-type check can contain the uniformly random preparation bit of an `X`-type ancilla, and the
record is not the syndrome. The bare-ancilla restriction is that of the engine
(`FTQCLean.FT.ConstantOverhead.HGP.Overhead.Stagger`, `FTQCLean.FT.ConstantOverhead.Protocol.CSS`).
See `docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Section 5.
-/

open Finset ExtractionSchedule

namespace CSSTower.ExtProg

/-! ### Generic evaluations without faults or without tape -/

section Generic

variable {A Q L : Type} {S₀ : ℕ} {H : Matrix A Q F2} {τ : A → Q → Fin S₀}
  {lab : Lab A Q S₀ → L} {rd : A → Bool} {F : L → PF} {ω : L → Bool}

theorem wv_zero_tape (a : A) (n : ℕ) :
    wv lab F 0 a n = ∑ j : Fin S₀ with j.val < n, F2.ofBool (F (lab (.anc a j))).1.1 := by
  simp only [wv, Pi.zero_apply, bf_zero, ite_self, add_zero]

/-- Without faults, a writer carries its tape bit after its preparation. -/
theorem wv_zero_faults (a : A) {n : ℕ} (hn : 0 < n) (h2 : 2 ≤ S₀) :
    wv lab 0 ω a n = F2.ofBool (ω (lab (.anc a (firstStep h2)))) := by
  simp only [wv, Pi.zero_apply, Prod.fst_zero, bf_zero, zero_add]
  rw [sum_eq_single (firstStep h2)]
  · simp
  · intro j _ hj
    exact ite_eq_right fun h => hj (Fin.ext h)
  · intro h
    exact absurd (mem_filter.2 ⟨mem_univ _, by simpa using hn⟩) h

theorem dataFlip_zero_faults [Fintype A] (j : Fin S₀) (q : Q) :
    dataFlip H τ lab rd 0 ω j q =
      ∑ a, if τ a q = j then H a q * (if rd a then 0 else wv lab 0 ω a j) else 0 := by
  simp only [dataFlip, Pi.zero_apply, Prod.snd_zero, Prod.fst_zero, bf_zero, zero_add, ite_self,
    add_zero]

theorem sum_dataFlip_zero_faults [Fintype A] (n : ℕ) (q : Q) :
    ∑ j : Fin S₀ with j.val < n, dataFlip H τ lab rd 0 ω j q =
      ∑ a, if (τ a q : ℕ) < n then H a q * (if rd a then 0 else wv lab 0 ω a (τ a q))
        else 0 := by
  simp only [dataFlip_zero_faults]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_ite_eq]
  simp only [mem_filter, mem_univ, true_and]

theorem sum_univ_eq_sum_filter_lt {M : Type} [AddCommMonoid M] (f : Fin S₀ → M) :
    ∑ j, f j = ∑ j : Fin S₀ with j.val < S₀, f j := by
  rw [filter_true_of_mem fun j _ => j.isLt]

/-- Without faults, a writer of a `CNOT` adds its tape bit. -/
theorem mul_wv_zero_faults (hs : Sched H τ) (a : A) (q : Q) :
    H a q * wv lab 0 ω a (τ a q) = H a q * F2.ofBool (ω (lab (.anc a (firstStep hs.two_le)))) := by
  by_cases h0 : H a q = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [wv_zero_faults a (hs.pos a q h0) hs.two_le]

end Generic

/-! ### The slot of a CSS code -/

variable {CX CZ Q R L : Type} {S₀ : ℕ}
  (HX : Matrix CX Q F2) (HZ : Matrix CZ Q F2) (τX : CX → Q → Fin S₀) (τZ : CZ → Q → Fin S₀)

/-- The checks of both kinds: `HX` on the ancillas `inl c`, `HZ` on the ancillas `inr c`. -/
def cssH : Matrix (CX ⊕ CZ) Q F2 :=
  Sum.elim HX HZ

/-- The schedules of both kinds. -/
def cssτ : CX ⊕ CZ → Q → Fin S₀ :=
  Sum.elim τX τZ

@[simp] theorem cssH_inl (c : CX) (q : Q) : cssH HX HZ (.inl c) q = HX c q := rfl

@[simp] theorem cssH_inr (c : CZ) (q : Q) : cssH HX HZ (.inr c) q = HZ c q := rfl

@[simp] theorem cssτ_inl (c : CX) (q : Q) : cssτ τX τZ (.inl c) q = τX c q := rfl

@[simp] theorem cssτ_inr (c : CZ) (q : Q) : cssτ τX τZ (.inr c) q = τZ c q := rfl

/-- **The `X` flip of the data qubit `q` at step `j`**: the data part of the fault of a `CNOT`
of `HX` with `q` at step `j`, or the data part of the fault of a `CNOT` of `HZ` with `q` at step
`j` plus the hook error (the `X` faults on that ancilla at the steps before `j`), or the fault of
the wait of `q` if it is idle at step `j`. -/
def flipX [Fintype CX] [Fintype CZ] (lab : Lab (CX ⊕ CZ) Q S₀ → L) (F : L → PF) (j : Fin S₀)
    (q : Q) : F2 :=
  ((∑ c, if τX c q = j then HX c q * F2.ofBool (F (lab (.anc (.inl c) j))).1.2 else 0) +
    ∑ c, if τZ c q = j then HZ c q * (F2.ofBool (F (lab (.anc (.inr c) j))).1.2 +
      ∑ j' : Fin S₀ with j'.val < j.val, F2.ofBool (F (lab (.anc (.inr c) j'))).1.1) else 0) +
    if Busy (cssH HX HZ) (cssτ τX τZ) j q then 0 else F2.ofBool (F (lab (.dat q j))).1.1

/-- **The `Z` flip of the data qubit `q` at step `j`**: as `flipX` with the roles of the two
kinds of checks exchanged; the hook errors come from the ancillas of `HX`. -/
def flipZ [Fintype CX] [Fintype CZ] (lab : Lab (CX ⊕ CZ) Q S₀ → L) (F : L → PF) (j : Fin S₀)
    (q : Q) : F2 :=
  ((∑ c, if τX c q = j then HX c q * (F2.ofBool (F (lab (.anc (.inl c) j))).1.2 +
      ∑ j' : Fin S₀ with j'.val < j.val, F2.ofBool (F (lab (.anc (.inl c) j'))).1.1) else 0) +
    ∑ c, if τZ c q = j then HZ c q * F2.ofBool (F (lab (.anc (.inr c) j))).1.2 else 0) +
    if Busy (cssH HX HZ) (cssτ τX τZ) j q then 0 else F2.ofBool (F (lab (.dat q j))).1.1

variable {HX HZ τX τZ}

/-- **An `XFirst` slot satisfies the schedule conditions** for the checks of both kinds: two
`CNOT`s of different kinds on one data qubit are at different steps since the `HX` ones come
first. -/
theorem _root_.ExtractionSchedule.XFirst.sched (h : XFirst HX HZ τX τZ) :
    Sched (cssH HX HZ) (cssτ τX τZ) where
  two_le := h.two_le
  pos a q _ := by
    cases a with
    | inl c => exact h.posX c q
    | inr c => exact h.posZ c q
  last a q _ := by
    cases a with
    | inl c => exact h.lastX c q
    | inr c => exact h.lastZ c q
  valid := by
    refine ⟨fun a q q' h₁ h₂ hne => ?_, fun a a' q h₁ h₂ hne => ?_⟩
    · cases a with
      | inl c => exact h.validX.1 c q q' h₁ h₂ hne
      | inr c => exact h.validZ.1 c q q' h₁ h₂ hne
    · cases a with
      | inl c =>
        cases a' with
        | inl c' => exact h.validX.2 c c' q h₁ h₂ fun e => hne (e ▸ rfl)
        | inr c' => exact fun he => (h.lt c q c' q).ne (congrArg Fin.val he)
      | inr c =>
        cases a' with
        | inl c' => exact fun he => (h.lt c' q c q).ne' (congrArg Fin.val he)
        | inr c' => exact h.validZ.2 c c' q h₁ h₂ fun e => hne (e ▸ rfl)

/-- **The bases of the slot** (`X` picture): the ancillas of `HX` are prepared in `|0⟩`, are
targets of their `CNOT`s and measured in the `Z` basis; those of `HZ` are prepared in `|+⟩`, are
controls of their `CNOT`s and measured in the `X` basis. -/
def SlotBasis (β : L → Bool) (lab : Lab (CX ⊕ CZ) Q S₀ → L) : Prop :=
  ∀ a j, β (lab (.anc a j)) = ancBasis Sum.isLeft a j

theorem SlotBasis.not {β : L → Bool} {lab : Lab (CX ⊕ CZ) Q S₀ → L} (hβ : SlotBasis β lab)
    (a : CX ⊕ CZ) (j : Fin S₀) :
    (fun l => !β l) (lab (.anc a j)) = ancBasis (fun a => !a.isLeft) a j := by
  rw [← not_ancBasis, ← hβ]

variable [Fintype CX] [Fintype CZ] [Fintype Q] [DecidableEq R] [DecidableEq L]
  {lab : Lab (CX ⊕ CZ) Q S₀ → L}
  {W : Qubits (CX ⊕ CZ) Q R} {β : L → Bool}

omit [DecidableEq R] [DecidableEq L] in
theorem slotProg_nodup_css (h : XFirst HX HZ τX τZ) (hlab : Function.Injective lab) :
    ((slotProg (cssH HX HZ) (cssτ τX τZ) lab W).map Prod.fst).Nodup :=
  slotProg_nodup h.sched.valid hlab

omit [DecidableEq R] [DecidableEq L] in
theorem prepFirst_slotProg_css (h : XFirst HX HZ τX τZ) {S : Set R} (hS : ∀ q, W.dq q ∈ S) :
    PrepFirst S (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) :=
  prepFirst_slotProg h.sched hS

/-! ### Without faults -/

/-- **One slot without faults, `X` picture** (Gottesman, `arXiv:1310.2984v3`, Section 5): the
record of every check of `HX` is the syndrome `∑ q, HX c q x_q` of the incoming `X` bits, and the
`X` bits of the data move only by the `X` stabilizers `∑ c', w_{c'} (HZ)_{c'}` of the preparation
bits `w_{c'}` of the ancillas of `HZ`. -/
theorem slot_run_zero_x (h : XFirst HX HZ τX τZ) (hlab : Function.Injective lab)
    (hβ : SlotBasis β lab) (ω : L → Bool) (s : PSt R L) :
    (∀ c, F2.ofBool ((run β (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) 0 ω s).r
        (lab (.anc (.inl c) (lastStep h.two_le)))) = ∑ q, HX c q * toF s.v (W.dq q)) ∧
    ∀ q, toF (run β (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) 0 ω s).v (W.dq q) =
      toF s.v (W.dq q) + ∑ c, HZ c q * F2.ofBool (ω (lab (.anc (.inr c) (firstStep h.two_le)))) :=
        by
  refine ⟨fun c => ?_, fun q => ?_⟩
  · rw [bf_run_slotProg_rec h.sched hlab hβ (a := .inl c) rfl]
    simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, bf_zero, sum_const_zero, add_zero]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_dataFlip_zero_faults, Fintype.sum_sum_type, sum_eq_zero, sum_eq_zero, add_zero,
      add_zero, cssH_inl]
    · intro c' _
      rw [ite_eq_right (by simpa using (h.lt c q c' q).not_gt)]
    · intro c' _
      simp
  · rw [toF_run_slotProg_dat h.sched hlab hβ, sum_univ_eq_sum_filter_lt,
      sum_dataFlip_zero_faults, Fintype.sum_sum_type]
    simp only [cssτ_inl, cssτ_inr, cssH_inl, cssH_inr, Fin.is_lt, ↓reduceIte, Sum.isLeft_inl,
      Sum.isLeft_inr, mul_zero, sum_const_zero, zero_add, Bool.false_eq_true]
    congr 1
    exact sum_congr rfl fun c _ => mul_wv_zero_faults h.sched (.inr c) q

/-- **One slot without faults, `Z` picture** (Gottesman, `arXiv:1310.2984v3`, Section 5): the
record of every check of `HZ` is the syndrome `∑ q, HZ c q z_q` of the incoming `Z` bits, and
the `Z` bits of the data move only by the `Z` stabilizers `∑ c, w_c (HX)_c` of the preparation
bits of the ancillas of `HX`. The ancillas of `HZ` read the data after those stabilizers were
added, on an even number of qubits of every check (`hcomm`, i.e. `HX HZᵀ = 0`). -/
theorem slot_run_zero_z (h : XFirst HX HZ τX τZ) (hcomm : ∀ c c', ∑ q, HX c q * HZ c' q = 0)
    (hlab : Function.Injective lab) (hβ : SlotBasis β lab) (ω : L → Bool) (s : PSt R L) :
    (∀ c', F2.ofBool ((run (fun l => !β l) (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) 0 ω s).r
        (lab (.anc (.inr c') (lastStep h.two_le)))) = ∑ q, HZ c' q * toF s.v (W.dq q)) ∧
    ∀ q, toF (run (fun l => !β l) (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) 0 ω s).v
        (W.dq q) =
      toF s.v (W.dq q) + ∑ c, HX c q * F2.ofBool (ω (lab (.anc (.inl c) (firstStep h.two_le)))) :=
        by
  set w : CX → F2 := fun c => F2.ofBool (ω (lab (.anc (.inl c) (firstStep h.two_le)))) with hw
  refine ⟨fun c' => ?_, fun q => ?_⟩
  · rw [bf_run_slotProg_rec h.sched hlab hβ.not (a := .inr c') rfl]
    simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, bf_zero, sum_const_zero, add_zero]
    have hread : ∀ q, ∑ j : Fin S₀ with j.val < ((cssτ τX τZ) (.inr c') q).val,
        dataFlip (cssH HX HZ) (cssτ τX τZ) lab (fun a => !a.isLeft) 0 ω j q =
          ∑ c, HX c q * w c := by
      intro q
      rw [sum_dataFlip_zero_faults, Fintype.sum_sum_type]
      simp only [cssτ_inl, cssτ_inr, cssH_inl, cssH_inr, Sum.isLeft_inl, Sum.isLeft_inr,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, mul_zero, ite_self,
        sum_const_zero, add_zero]
      refine sum_congr rfl fun c _ => ?_
      rw [ite_eq_left (h.lt c q c' q)]
      exact mul_wv_zero_faults (lab := lab) (ω := ω) h.sched (.inl c) q
    simp only [cssH_inr, hread, mul_add, sum_add_distrib]
    have hz : ∑ q, HZ c' q * ∑ c, HX c q * w c = 0 := by
      calc ∑ q, HZ c' q * ∑ c, HX c q * w c = ∑ q, ∑ c, w c * (HX c q * HZ c' q) :=
            sum_congr rfl fun q _ => by rw [mul_sum]; exact sum_congr rfl fun c _ => by ring
        _ = ∑ c, ∑ q, w c * (HX c q * HZ c' q) := sum_comm
        _ = ∑ c, w c * ∑ q, HX c q * HZ c' q := sum_congr rfl fun c _ => (mul_sum ..).symm
        _ = 0 := sum_eq_zero fun c _ => by rw [hcomm c c', mul_zero]
    rw [hz, add_zero]
  · rw [toF_run_slotProg_dat h.sched hlab hβ.not, sum_univ_eq_sum_filter_lt,
      sum_dataFlip_zero_faults, Fintype.sum_sum_type]
    simp only [cssτ_inl, cssτ_inr, cssH_inl, cssH_inr, Fin.is_lt, ↓reduceIte, Sum.isLeft_inl,
      Sum.isLeft_inr, Bool.not_true, Bool.not_false, Bool.false_eq_true, mul_zero,
      sum_const_zero, add_zero]
    congr 1
    exact sum_congr rfl fun c _ => mul_wv_zero_faults h.sched (.inl c) q

/-! ### The faults alone -/

omit [Fintype Q] [DecidableEq R] [DecidableEq L] in
theorem dataFlip_eq_flipX (F : L → PF) (j : Fin S₀) (q : Q) :
    dataFlip (cssH HX HZ) (cssτ τX τZ) lab Sum.isLeft F 0 j q = flipX HX HZ τX τZ lab F j q := by
  simp only [dataFlip, flipX, Fintype.sum_sum_type, cssτ_inl, cssτ_inr, cssH_inl, cssH_inr,
    Sum.isLeft_inl, Sum.isLeft_inr, ↓reduceIte, Bool.false_eq_true, add_zero, wv_zero_tape]

omit [Fintype Q] [DecidableEq R] [DecidableEq L] in
theorem dataFlip_eq_flipZ (F : L → PF) (j : Fin S₀) (q : Q) :
    dataFlip (cssH HX HZ) (cssτ τX τZ) lab (fun a => !a.isLeft) F 0 j q =
      flipZ HX HZ τX τZ lab F j q := by
  simp only [dataFlip, flipZ, Fintype.sum_sum_type, cssτ_inl, cssτ_inr, cssH_inl, cssH_inr,
    Sum.isLeft_inl, Sum.isLeft_inr, Bool.not_true, Bool.not_false, ↓reduceIte,
    Bool.false_eq_true, add_zero, wv_zero_tape]

/-- **The faults of one slot, `X` picture** (zero tape, zero incoming state): the record of the
check `c` of `HX` is the parity of the `X` flips of its data qubits strictly before its `CNOT`,
plus the `X` faults on its ancilla before the measurement and the flip of the measurement; the
data carry all their `X` flips, hook errors included. -/
theorem slot_run_fault_x (h : XFirst HX HZ τX τZ) (hlab : Function.Injective lab)
    (hβ : SlotBasis β lab) (F : L → PF) :
    (∀ c, F2.ofBool ((run β (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) F 0 0).r
        (lab (.anc (.inl c) (lastStep h.two_le)))) =
      (∑ q, HX c q * ∑ j : Fin S₀ with j.val < (τX c q).val, flipX HX HZ τX τZ lab F j q) +
        (∑ j : Fin S₀ with j.val < S₀ - 1, F2.ofBool (F (lab (.anc (.inl c) j))).1.1) +
        F2.ofBool (F (lab (.anc (.inl c) (lastStep h.two_le)))).2) ∧
    ∀ q, toF (run β (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) F 0 0).v (W.dq q) =
      ∑ j, flipX HX HZ τX τZ lab F j q := by
  refine ⟨fun c => ?_, fun q => ?_⟩
  · rw [bf_run_slotProg_rec h.sched hlab hβ (a := .inl c) rfl]
    simp only [PSt.zero_v, toF_zero, Pi.zero_apply, zero_add, cssH_inl, cssτ_inl,
      dataFlip_eq_flipX]
    rfl
  · rw [toF_run_slotProg_dat h.sched hlab hβ]
    simp only [PSt.zero_v, toF_zero, Pi.zero_apply, zero_add, dataFlip_eq_flipX]

/-- **The faults of one slot, `Z` picture** (zero tape, zero incoming state): the record of the
check `c'` of `HZ` is the parity of the `Z` flips of its data qubits strictly before its `CNOT`
(hook errors from the ancillas of `HX` included), plus the `Z` faults on its ancilla before the
measurement and the flip of the measurement; the data carry all their `Z` flips. -/
theorem slot_run_fault_z (h : XFirst HX HZ τX τZ) (hlab : Function.Injective lab)
    (hβ : SlotBasis β lab) (F : L → PF) :
    (∀ c', F2.ofBool ((run (fun l => !β l) (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) F 0 0).r
        (lab (.anc (.inr c') (lastStep h.two_le)))) =
      (∑ q, HZ c' q * ∑ j : Fin S₀ with j.val < (τZ c' q).val, flipZ HX HZ τX τZ lab F j q) +
        (∑ j : Fin S₀ with j.val < S₀ - 1, F2.ofBool (F (lab (.anc (.inr c') j))).1.1) +
        F2.ofBool (F (lab (.anc (.inr c') (lastStep h.two_le)))).2) ∧
    ∀ q, toF (run (fun l => !β l) (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) F 0 0).v
        (W.dq q) = ∑ j, flipZ HX HZ τX τZ lab F j q := by
  refine ⟨fun c' => ?_, fun q => ?_⟩
  · rw [bf_run_slotProg_rec h.sched hlab hβ.not (a := .inr c') rfl]
    simp only [PSt.zero_v, toF_zero, Pi.zero_apply, zero_add, cssH_inr, cssτ_inr,
      dataFlip_eq_flipZ]
    rfl
  · rw [toF_run_slotProg_dat h.sched hlab hβ.not]
    simp only [PSt.zero_v, toF_zero, Pi.zero_apply, zero_add, dataFlip_eq_flipZ]

/-! ### Nothing else is recorded -/

/-- In the `X` picture the slot writes only the records of the checks of `HX`. -/
theorem slot_run_r_of_ne_x (h : XFirst HX HZ τX τZ) (hβ : SlotBasis β lab) (F : L → PF)
    (ω : L → Bool) (s : PSt R L) {l : L}
    (hl : ∀ c, l ≠ lab (.anc (.inl c) (lastStep h.two_le))) :
    (run β (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) F ω s).r l = s.r l :=
  run_slotProg_r_of_ne h.sched hβ fun a ha => by
    cases a with
    | inl c => exact hl c
    | inr c => exact absurd ha (by simp)

/-- In the `Z` picture the slot writes only the records of the checks of `HZ`. -/
theorem slot_run_r_of_ne_z (h : XFirst HX HZ τX τZ) (hβ : SlotBasis β lab) (F : L → PF)
    (ω : L → Bool) (s : PSt R L) {l : L}
    (hl : ∀ c, l ≠ lab (.anc (.inr c) (lastStep h.two_le))) :
    (run (fun l => !β l) (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) F ω s).r l = s.r l :=
  run_slotProg_r_of_ne h.sched hβ.not fun a ha => by
    cases a with
    | inl c => exact absurd ha (by simp)
    | inr c => exact hl c

end CSSTower.ExtProg
