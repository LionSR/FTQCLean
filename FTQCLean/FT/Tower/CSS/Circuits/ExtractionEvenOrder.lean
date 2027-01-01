/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.SingleShot.PhysEff

/-!
# Even-overlap extraction slots for bare-ancilla CSS syndrome extraction

In bare-ancilla syndrome extraction for a CSS code with check matrices `HX` (`Z`-type checks,
reading `X` errors) and `HZ` (`X`-type checks, reading `Z` errors),
`FTQCLean/FT/ConstantOverhead/Protocol/ExtractionCompat` and
`FTQCLean/FT/Tower/CSS/Circuits/ExtractionProgramCSS` use the sufficient ordering condition
`ExtractionSchedule.XFirst` (every `CNOT` of `HX` precedes every `CNOT` of `HZ`).

As noted in `docs/paper-gaps/gottesman_bare_ancilla_extraction.tex` (Section 3 & Elimination (i)),
the exact necessary and sufficient condition for fault-free records to equal the exact syndromes
(independently of the uniform ancilla preparation bits) is the **even-overlap ordering condition**
`ExtractionSchedule.EvenOrder`: on every pair of checks `(c, c')`, the number of shared data
qubits `q` on which `c'` precedes `c` (`τZ c' q < τX c q`) is even (equivalently,
`∑ q, if (τZ c' q : ℕ) < τX c q then HX c q * HZ c' q else 0 = 0` in `F2`).

## Main definitions

* `ExtractionSchedule.EvenOrder`: valid combined bare-ancilla slot schedule (`2 ≤ S₀`, strictly
  between preparation and measurement, valid `τX` and `τZ`, no cross-sector collision on the same
  data qubit at the same step) satisfying the even-overlap ordering parity condition.

## Main statements

* `ExtractionSchedule.EvenOrder.evenXBeforeZ`: when `HX HZᵀ = 0`, the `X`-picture parity condition
  `evenZBeforeX` automatically implies its `Z`-picture dual `evenXBeforeZ`.
* `ExtractionSchedule.XFirst.toEvenOrder`, `ExtractionSchedule.EvenOrder.of_zFirst`,
  `ExtractionSchedule.EvenOrder.of_layered`: every `XFirst` slot, every `ZFirst` slot, and every
  layered schedule (in which for every overlapping pair `(c, c')`, one check completely precedes
  the other, as in Gottesman's parallel non-overlapping generator schedule) satisfies `EvenOrder`.
* `CSSTower.ExtProg.slot_run_zero_x_of_evenOrder`, `CSSTower.ExtProg.slot_run_zero_z_of_evenOrder`:
  without faults, an `EvenOrder` slot yields the exact syndromes `HX x` and `HZ z` and moves data
  only by stabilizers.
* `CSSTower.ExtProg.slot_run_zero_x_iff_evenZBeforeX`,
  `CSSTower.ExtProg.slot_run_zero_z_iff_evenXBeforeZ`: **exact necessity and sufficiency** — for
  any valid combined schedule `Sched (cssH HX HZ) (cssτ τX τZ)`, the fault-free records equal the
  syndromes for all preparation tapes `ω` if and only if the corresponding even-overlap parity
  condition holds.
* `CSSTower.ExtProg.interleaved_counterexample`: an explicit 2-qubit commuting pair of checks
  `HX = HZ = [[1, 1]]` with a valid interleaved schedule (`τZ` before `τX` on qubit `0`, after on
  qubit `1`) whose fault-free record depends on the ancilla preparation bit `ω`.
* `CSSTower.ExtProg.slot_run_fault_x_of_evenOrder`,
  `CSSTower.ExtProg.slot_run_fault_z_of_evenOrder`, `PhysEff.card_effX_le_of_evenOrder`,
  `PhysEff.card_effZ_le_of_evenOrder`, `PhysEff.mult_effX_le_of_evenOrder`,
  `PhysEff.mult_effZ_le_of_evenOrder`: fault records, hook errors, spreads (`≤ max 2 r`), and
  multiplicities (`≤ S₀`) hold verbatim for every `EvenOrder` slot.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Section 5;
`docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`.
-/

open Finset Matrix ExtractionSchedule CSSTower.ExtProg

namespace ExtractionSchedule

/-- **An even-overlap bare-ancilla extraction slot**: a valid combined schedule of `HX` and `HZ`
checks inside a slot of `S₀ ≥ 2` steps (preparation at step `0`, measurement at step `S₀ - 1`,
no data qubit in two `CNOT`s at the same step) such that for every pair `(c, c')`, the number of
shared qubits on which `c'` precedes `c` is even (`evenZBeforeX`). -/
structure EvenOrder {CX CZ Q : Type*} [Fintype Q] {S₀ : ℕ} (HX : Matrix CX Q F2)
    (HZ : Matrix CZ Q F2) (τX : CX → Q → Fin S₀) (τZ : CZ → Q → Fin S₀) : Prop where
  /-- The slot has a preparation step and a distinct measurement step. -/
  two_le : 2 ≤ S₀
  /-- No `CNOT` of `HX` at the preparation step. -/
  posX : ∀ c q, 0 < (τX c q : ℕ)
  /-- No `CNOT` of `HX` at the measurement step. -/
  lastX : ∀ c q, (τX c q : ℕ) + 1 < S₀
  /-- No `CNOT` of `HZ` at the preparation step. -/
  posZ : ∀ c q, 0 < (τZ c q : ℕ)
  /-- No `CNOT` of `HZ` at the measurement step. -/
  lastZ : ∀ c q, (τZ c q : ℕ) + 1 < S₀
  /-- The schedule of `HX` is valid. -/
  validX : Valid HX τX
  /-- The schedule of `HZ` is valid. -/
  validZ : Valid HZ τZ
  /-- No `X`-check and `Z`-check act on the same data qubit at the same time step. -/
  cross : ∀ c c' q, HX c q ≠ 0 → HZ c' q ≠ 0 → τX c q ≠ τZ c' q
  /-- For every pair `(c, c')`, `c'` precedes `c` on an even number of shared data qubits. -/
  evenZBeforeX : ∀ c c', ∑ q, (if (τZ c' q : ℕ) < τX c q then HX c q * HZ c' q else 0) = 0

section Basic

variable {CX CZ Q : Type} [Fintype Q] {S₀ : ℕ}
  {HX : Matrix CX Q F2} {HZ : Matrix CZ Q F2}
  {τX : CX → Q → Fin S₀} {τZ : CZ → Q → Fin S₀}

/-- **Dual parity symmetry**: under `HX HZᵀ = 0`, the `X`-picture parity condition `evenZBeforeX`
automatically implies the `Z`-picture parity condition `evenXBeforeZ` (since `τX c q ≠ τZ c' q` on
every shared qubit `q`, the two subsets partition the overlap of `c` and `c'`). -/
theorem EvenOrder.evenXBeforeZ (h : EvenOrder HX HZ τX τZ)
    (hcomm : ∀ c c', ∑ q, HX c q * HZ c' q = 0) (c : CX) (c' : CZ) :
    ∑ q, (if (τX c q : ℕ) < τZ c' q then HX c q * HZ c' q else 0) = 0 := by
  have hpart : ∀ q, HX c q * HZ c' q =
      (if (τX c q : ℕ) < τZ c' q then HX c q * HZ c' q else 0) +
      (if (τZ c' q : ℕ) < τX c q then HX c q * HZ c' q else 0) := by
    intro q
    by_cases hX : HX c q = 0
    · simp [hX]
    · by_cases hZ : HZ c' q = 0
      · simp [hZ]
      · have hne : (τX c q : ℕ) ≠ (τZ c' q : ℕ) := fun he => h.cross c c' q hX hZ (Fin.ext he)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [ite_eq_left hlt, ite_eq_right hlt.not_gt, add_zero]
        · rw [ite_eq_right hgt.not_gt, ite_eq_left hgt, zero_add]
  have hsum : ∑ q, HX c q * HZ c' q =
      (∑ q, if (τX c q : ℕ) < τZ c' q then HX c q * HZ c' q else 0) +
      (∑ q, if (τZ c' q : ℕ) < τX c q then HX c q * HZ c' q else 0) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun q _ => hpart q
  rw [hcomm c c', h.evenZBeforeX c c', add_zero] at hsum
  exact hsum.symm

/-- Every `XFirst` slot is an `EvenOrder` slot (since `τZ c' q < τX c q` never holds). -/
theorem XFirst.toEvenOrder (h : XFirst HX HZ τX τZ) : EvenOrder HX HZ τX τZ where
  two_le := h.two_le
  posX := h.posX
  lastX := h.lastX
  posZ := h.posZ
  lastZ := h.lastZ
  validX := h.validX
  validZ := h.validZ
  cross c c' q _ _ he := (h.lt c q c' q).ne (congrArg Fin.val he)
  evenZBeforeX c c' := sum_eq_zero fun q _ => ite_eq_right (h.lt c q c' q).not_gt

/-- Every `ZFirst` slot (all `CNOT`s of `HZ` precede all `CNOT`s of `HX`) is an `EvenOrder` slot
whenever `HX HZᵀ = 0`. -/
theorem EvenOrder.of_zFirst (h : XFirst HZ HX τZ τX)
    (hcomm : ∀ c c', ∑ q, HX c q * HZ c' q = 0) : EvenOrder HX HZ τX τZ where
  two_le := h.two_le
  posX := h.posZ
  lastX := h.lastZ
  posZ := h.posX
  lastZ := h.lastX
  validX := h.validZ
  validZ := h.validX
  cross c c' q _ _ he := (h.lt c' q c q).ne' (congrArg Fin.val he)
  evenZBeforeX c c' := by
    have heq : (∑ q, if (τZ c' q : ℕ) < τX c q then HX c q * HZ c' q else 0) =
        ∑ q, HX c q * HZ c' q :=
      sum_congr rfl fun q _ => ite_eq_left (h.lt c' q c q)
    rw [heq, hcomm c c']

/-- **Layered schedules are `EvenOrder`**: whenever for every pair `(c, c')`, either `c` finishes
entirely before `c'` starts on their shared qubits or `c'` finishes entirely before `c` starts
(for example Gottesman's parallel non-overlapping generator schedule), the slot satisfies
`EvenOrder` whenever `HX HZᵀ = 0`. -/
theorem EvenOrder.of_layered (h2 : 2 ≤ S₀)
    (hposX : ∀ c q, 0 < (τX c q : ℕ)) (hlastX : ∀ c q, (τX c q : ℕ) + 1 < S₀)
    (hposZ : ∀ c q, 0 < (τZ c q : ℕ)) (hlastZ : ∀ c q, (τZ c q : ℕ) + 1 < S₀)
    (hvX : Valid HX τX) (hvZ : Valid HZ τZ)
    (hcomm : ∀ c c', ∑ q, HX c q * HZ c' q = 0)
    (hlayer : ∀ c c', (∀ q, HX c q ≠ 0 → HZ c' q ≠ 0 → (τX c q : ℕ) < τZ c' q) ∨
      (∀ q, HX c q ≠ 0 → HZ c' q ≠ 0 → (τZ c' q : ℕ) < τX c q)) :
    EvenOrder HX HZ τX τZ where
  two_le := h2
  posX := hposX
  lastX := hlastX
  posZ := hposZ
  lastZ := hlastZ
  validX := hvX
  validZ := hvZ
  cross c c' q hX hZ he := by
    rcases hlayer c c' with h1 | h2
    · exact (h1 q hX hZ).ne (congrArg Fin.val he)
    · exact (h2 q hX hZ).ne' (congrArg Fin.val he)
  evenZBeforeX c c' := by
    rcases hlayer c c' with h1 | h2
    · refine sum_eq_zero fun q _ => ?_
      by_cases hX : HX c q = 0
      · simp [hX]
      · by_cases hZ : HZ c' q = 0
        · simp [hZ]
        · exact ite_eq_right (h1 q hX hZ).not_gt
    · have heq : (∑ q, if (τZ c' q : ℕ) < τX c q then HX c q * HZ c' q else 0) =
          ∑ q, HX c q * HZ c' q := by
        refine sum_congr rfl fun q _ => ?_
        by_cases hX : HX c q = 0
        · simp [hX]
        · by_cases hZ : HZ c' q = 0
          · simp [hZ]
          · exact ite_eq_left (h2 q hX hZ)
      rw [heq, hcomm c c']

/-- An `EvenOrder` slot yields a valid combined schedule `Sched (cssH HX HZ) (cssτ τX τZ)`. -/
theorem EvenOrder.sched (h : EvenOrder HX HZ τX τZ) :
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
        | inr c' => exact h.cross c c' q h₁ h₂
      | inr c =>
        cases a' with
        | inl c' => exact fun he => h.cross c' c q h₂ h₁ he.symm
        | inr c' => exact h.validZ.2 c c' q h₁ h₂ fun e => hne (e ▸ rfl)

/-- `EvenOrder` implies `PhysEff.Compat` in the `X` sector. -/
theorem EvenOrder.compatX (h : EvenOrder HX HZ τX τZ) : PhysEff.Compat HX HZ τX τZ :=
  ⟨h.two_le, h.lastX, h.lastZ, h.validX, h.validZ, h.cross⟩

/-- `EvenOrder` implies `PhysEff.Compat` in the `Z` sector. -/
theorem EvenOrder.compatZ (h : EvenOrder HX HZ τX τZ) : PhysEff.Compat HZ HX τZ τX :=
  ⟨h.two_le, h.lastZ, h.lastX, h.validZ, h.validX, fun c' c q hZ hX he =>
    h.cross c c' q hX hZ he.symm⟩

end Basic

end ExtractionSchedule

namespace CSSTower.ExtProg

section GeneralSlot

variable {CX CZ Q R L : Type} {S₀ : ℕ}
  {HX : Matrix CX Q F2} {HZ : Matrix CZ Q F2}
  {τX : CX → Q → Fin S₀} {τZ : CZ → Q → Fin S₀}
  [Fintype CX] [Fintype CZ] [Fintype Q] [DecidableEq R] [DecidableEq L]
  {lab : Lab (CX ⊕ CZ) Q S₀ → L} {W : Qubits (CX ⊕ CZ) Q R} {β : L → Bool}

/-- **Exact fault-free `X`-picture record formula for any valid combined schedule**: the record of
check `c` is its incoming syndrome plus the preparation bits of `Z`-checks `c'` weighted by the
number of shared qubits on which `c'` precedes `c` (mod 2). -/
theorem slot_run_zero_rec_x_eq (hs : Sched (cssH HX HZ) (cssτ τX τZ))
    (hlab : Function.Injective lab) (hβ : SlotBasis β lab) (ω : L → Bool) (s : PSt R L)
    (c : CX) :
    F2.ofBool ((run β (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) 0 ω s).r
        (lab (.anc (.inl c) (lastStep hs.two_le)))) =
      (∑ q, HX c q * toF s.v (W.dq q)) +
      ∑ c', F2.ofBool (ω (lab (.anc (.inr c') (firstStep hs.two_le)))) *
        ∑ q, if (τZ c' q : ℕ) < τX c q then HX c q * HZ c' q else 0 := by
  set w : CZ → F2 := fun c' => F2.ofBool (ω (lab (.anc (.inr c') (firstStep hs.two_le))))
  rw [bf_run_slotProg_rec hs hlab hβ (a := .inl c) rfl]
  simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, bf_zero, sum_const_zero, add_zero,
    cssH_inl, cssτ_inl]
  have hread : ∀ q, ∑ j : Fin S₀ with j.val < (τX c q).val,
      dataFlip (cssH HX HZ) (cssτ τX τZ) lab Sum.isLeft 0 ω j q =
        ∑ c', if (τZ c' q : ℕ) < τX c q then HZ c' q * w c' else 0 := by
    intro q
    rw [sum_dataFlip_zero_faults, Fintype.sum_sum_type]
    simp only [cssτ_inl, cssτ_inr, cssH_inl, cssH_inr, Sum.isLeft_inl, Sum.isLeft_inr,
      ↓reduceIte, Bool.false_eq_true, mul_zero, ite_self, sum_const_zero, zero_add]
    refine sum_congr rfl fun c' _ => ?_
    split_ifs
    · exact mul_wv_zero_faults (lab := lab) (ω := ω) hs (.inr c') q
    · rfl
  simp only [mul_add, sum_add_distrib]
  congr 1
  calc ∑ q, HX c q * ∑ j : Fin S₀ with j.val < (τX c q).val,
          dataFlip (cssH HX HZ) (cssτ τX τZ) lab Sum.isLeft 0 ω j q
      = ∑ q, HX c q * ∑ c', (if (τZ c' q : ℕ) < τX c q then HZ c' q * w c' else 0) :=
          sum_congr rfl fun q _ => by rw [hread q]
    _ = ∑ q, ∑ c', w c' * (if (τZ c' q : ℕ) < τX c q then HX c q * HZ c' q else 0) :=
          sum_congr rfl fun q _ => by
            rw [mul_sum]
            refine sum_congr rfl fun c' _ => ?_
            split_ifs <;> ring
    _ = ∑ c', ∑ q, w c' * (if (τZ c' q : ℕ) < τX c q then HX c q * HZ c' q else 0) := sum_comm
    _ = ∑ c', w c' * ∑ q, if (τZ c' q : ℕ) < τX c q then HX c q * HZ c' q else 0 :=
          sum_congr rfl fun c' _ => (mul_sum ..).symm

/-- **Exact fault-free `Z`-picture record formula for any valid combined schedule**: dual of
`slot_run_zero_rec_x_eq`. -/
theorem slot_run_zero_rec_z_eq (hs : Sched (cssH HX HZ) (cssτ τX τZ))
    (hlab : Function.Injective lab) (hβ : SlotBasis β lab) (ω : L → Bool) (s : PSt R L)
    (c' : CZ) :
    F2.ofBool ((run (fun l => !β l) (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) 0 ω s).r
        (lab (.anc (.inr c') (lastStep hs.two_le)))) =
      (∑ q, HZ c' q * toF s.v (W.dq q)) +
      ∑ c, F2.ofBool (ω (lab (.anc (.inl c) (firstStep hs.two_le)))) *
        ∑ q, if (τX c q : ℕ) < τZ c' q then HX c q * HZ c' q else 0 := by
  set w : CX → F2 := fun c => F2.ofBool (ω (lab (.anc (.inl c) (firstStep hs.two_le))))
  rw [bf_run_slotProg_rec hs hlab hβ.not (a := .inr c') rfl]
  simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, bf_zero, sum_const_zero, add_zero,
    cssH_inr, cssτ_inr]
  have hread : ∀ q, ∑ j : Fin S₀ with j.val < (τZ c' q).val,
      dataFlip (cssH HX HZ) (cssτ τX τZ) lab (fun a => !a.isLeft) 0 ω j q =
        ∑ c, if (τX c q : ℕ) < τZ c' q then HX c q * w c else 0 := by
    intro q
    rw [sum_dataFlip_zero_faults, Fintype.sum_sum_type]
    simp only [cssτ_inl, cssτ_inr, cssH_inl, cssH_inr, Sum.isLeft_inl, Sum.isLeft_inr,
      Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, mul_zero, ite_self,
      sum_const_zero, add_zero]
    refine sum_congr rfl fun c _ => ?_
    split_ifs
    · exact mul_wv_zero_faults (lab := lab) (ω := ω) hs (.inl c) q
    · rfl
  simp only [mul_add, sum_add_distrib]
  congr 1
  calc ∑ q, HZ c' q * ∑ j : Fin S₀ with j.val < (τZ c' q).val,
          dataFlip (cssH HX HZ) (cssτ τX τZ) lab (fun a => !a.isLeft) 0 ω j q
      = ∑ q, HZ c' q * ∑ c, (if (τX c q : ℕ) < τZ c' q then HX c q * w c else 0) :=
          sum_congr rfl fun q _ => by rw [hread q]
    _ = ∑ q, ∑ c, w c * (if (τX c q : ℕ) < τZ c' q then HX c q * HZ c' q else 0) :=
          sum_congr rfl fun q _ => by
            rw [mul_sum]
            refine sum_congr rfl fun c _ => ?_
            split_ifs <;> ring
    _ = ∑ c, ∑ q, w c * (if (τX c q : ℕ) < τZ c' q then HX c q * HZ c' q else 0) := sum_comm
    _ = ∑ c, w c * ∑ q, if (τX c q : ℕ) < τZ c' q then HX c q * HZ c' q else 0 :=
          sum_congr rfl fun c _ => (mul_sum ..).symm

/-- **Exact necessity and sufficiency in the `X` picture**
(`docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`): for a valid combined schedule, the
fault-free `X`-picture records equal the exact syndromes `HX x` for every preparation tape `ω` and
incoming state `s` **if and only if** `evenZBeforeX` holds for every pair `(c, c')`. -/
theorem slot_run_zero_x_iff_evenZBeforeX (hs : Sched (cssH HX HZ) (cssτ τX τZ))
    (hlab : Function.Injective lab) (hβ : SlotBasis β lab) :
    (∀ (ω : L → Bool) (s : PSt R L) (c : CX),
      F2.ofBool ((run β (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) 0 ω s).r
        (lab (.anc (.inl c) (lastStep hs.two_le)))) = ∑ q, HX c q * toF s.v (W.dq q)) ↔
    ∀ c c', ∑ q, (if (τZ c' q : ℕ) < τX c q then HX c q * HZ c' q else 0) = 0 := by
  constructor
  · intro hall c c'
    let ω : L → Bool := fun l => decide (l = lab (.anc (.inr c') (firstStep hs.two_le)))
    have hrec := hall ω 0 c
    rw [slot_run_zero_rec_x_eq hs hlab hβ ω 0 c] at hrec
    have hsum : ∑ c₁, F2.ofBool (ω (lab (.anc (.inr c₁) (firstStep hs.two_le)))) *
        (∑ q, if (τZ c₁ q : ℕ) < τX c q then HX c q * HZ c₁ q else 0) =
        ∑ q, if (τZ c' q : ℕ) < τX c q then HX c q * HZ c' q else 0 := by
      rw [sum_eq_single c']
      · simp [ω]
      · intro c₁ _ hne
        have hl : lab (.anc (.inr c₁) (firstStep hs.two_le)) ≠
            lab (.anc (.inr c') (firstStep hs.two_le)) := fun he =>
          hne (by cases hlab he; rfl)
        simp [ω, hl]
      · intro h; exact absurd (mem_univ c') h
    rw [hsum] at hrec
    have h0 : ∑ q, HX c q * toF (0 : PSt R L).v (W.dq q) = 0 := by
      simp [PSt.zero_v]
    rw [h0, zero_add] at hrec
    exact hrec
  · intro hev ω s c
    rw [slot_run_zero_rec_x_eq hs hlab hβ ω s c]
    have h0 : ∑ c', F2.ofBool (ω (lab (.anc (.inr c') (firstStep hs.two_le)))) *
        (∑ q, if (τZ c' q : ℕ) < τX c q then HX c q * HZ c' q else 0) = 0 :=
      sum_eq_zero fun c' _ => by rw [hev c c', mul_zero]
    rw [h0, add_zero]

/-- **Exact necessity and sufficiency in the `Z` picture**: dual of
`slot_run_zero_x_iff_evenZBeforeX`. -/
theorem slot_run_zero_z_iff_evenXBeforeZ (hs : Sched (cssH HX HZ) (cssτ τX τZ))
    (hlab : Function.Injective lab) (hβ : SlotBasis β lab) :
    (∀ (ω : L → Bool) (s : PSt R L) (c' : CZ),
      F2.ofBool ((run (fun l => !β l) (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) 0 ω s).r
        (lab (.anc (.inr c') (lastStep hs.two_le)))) = ∑ q, HZ c' q * toF s.v (W.dq q)) ↔
    ∀ c c', ∑ q, (if (τX c q : ℕ) < τZ c' q then HX c q * HZ c' q else 0) = 0 := by
  constructor
  · intro hall c c'
    let ω : L → Bool := fun l => decide (l = lab (.anc (.inl c) (firstStep hs.two_le)))
    have hrec := hall ω 0 c'
    rw [slot_run_zero_rec_z_eq hs hlab hβ ω 0 c'] at hrec
    have hsum : ∑ c₁, F2.ofBool (ω (lab (.anc (.inl c₁) (firstStep hs.two_le)))) *
        (∑ q, if (τX c₁ q : ℕ) < τZ c' q then HX c₁ q * HZ c' q else 0) =
        ∑ q, if (τX c q : ℕ) < τZ c' q then HX c q * HZ c' q else 0 := by
      rw [sum_eq_single c]
      · simp [ω]
      · intro c₁ _ hne
        have hl : lab (.anc (.inl c₁) (firstStep hs.two_le)) ≠
            lab (.anc (.inl c) (firstStep hs.two_le)) := fun he =>
          hne (by cases hlab he; rfl)
        simp [ω, hl]
      · intro h; exact absurd (mem_univ c) h
    rw [hsum] at hrec
    have h0 : ∑ q, HZ c' q * toF (0 : PSt R L).v (W.dq q) = 0 := by
      simp [PSt.zero_v]
    rw [h0, zero_add] at hrec
    exact hrec
  · intro hev ω s c'
    rw [slot_run_zero_rec_z_eq hs hlab hβ ω s c']
    have h0 : ∑ c, F2.ofBool (ω (lab (.anc (.inl c) (firstStep hs.two_le)))) *
        (∑ q, if (τX c q : ℕ) < τZ c' q then HX c q * HZ c' q else 0) = 0 :=
      sum_eq_zero fun c _ => by rw [hev c c', mul_zero]
    rw [h0, add_zero]

/-! ### Slot semantics under `EvenOrder` -/

omit [DecidableEq R] [DecidableEq L] in
theorem slotProg_nodup_of_evenOrder (h : EvenOrder HX HZ τX τZ) (hlab : Function.Injective lab) :
    ((slotProg (cssH HX HZ) (cssτ τX τZ) lab W).map Prod.fst).Nodup :=
  slotProg_nodup h.sched.valid hlab

omit [DecidableEq R] [DecidableEq L] in
theorem prepFirst_slotProg_of_evenOrder (h : EvenOrder HX HZ τX τZ) {S : Set R}
    (hS : ∀ q, W.dq q ∈ S) :
    PrepFirst S (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) :=
  prepFirst_slotProg h.sched hS

/-- **One `EvenOrder` slot without faults, `X` picture**: records equal the exact `X`-syndromes
and data move only by `X`-stabilizers. -/
theorem slot_run_zero_x_of_evenOrder (h : EvenOrder HX HZ τX τZ) (hlab : Function.Injective lab)
    (hβ : SlotBasis β lab) (ω : L → Bool) (s : PSt R L) :
    (∀ c, F2.ofBool ((run β (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) 0 ω s).r
        (lab (.anc (.inl c) (lastStep h.two_le)))) = ∑ q, HX c q * toF s.v (W.dq q)) ∧
    ∀ q, toF (run β (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) 0 ω s).v (W.dq q) =
      toF s.v (W.dq q) + ∑ c, HZ c q * F2.ofBool (ω (lab (.anc (.inr c) (firstStep h.two_le)))) :=
        by
  refine ⟨fun c => (slot_run_zero_x_iff_evenZBeforeX h.sched hlab hβ).2 h.evenZBeforeX ω s c,
    fun q => ?_⟩
  rw [toF_run_slotProg_dat h.sched hlab hβ, sum_univ_eq_sum_filter_lt,
    sum_dataFlip_zero_faults, Fintype.sum_sum_type]
  simp only [cssτ_inl, cssτ_inr, cssH_inl, cssH_inr, Fin.is_lt, ↓reduceIte, Sum.isLeft_inl,
    Sum.isLeft_inr, mul_zero, sum_const_zero, zero_add, Bool.false_eq_true]
  congr 1
  exact sum_congr rfl fun c _ => mul_wv_zero_faults h.sched (.inr c) q

/-- **One `EvenOrder` slot without faults, `Z` picture**: records equal the exact `Z`-syndromes
and data move only by `Z`-stabilizers, assuming `HX HZᵀ = 0`. -/
theorem slot_run_zero_z_of_evenOrder (h : EvenOrder HX HZ τX τZ)
    (hcomm : ∀ c c', ∑ q, HX c q * HZ c' q = 0)
    (hlab : Function.Injective lab) (hβ : SlotBasis β lab) (ω : L → Bool) (s : PSt R L) :
    (∀ c', F2.ofBool ((run (fun l => !β l) (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) 0 ω s).r
        (lab (.anc (.inr c') (lastStep h.two_le)))) = ∑ q, HZ c' q * toF s.v (W.dq q)) ∧
    ∀ q, toF (run (fun l => !β l) (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) 0 ω s).v
        (W.dq q) =
      toF s.v (W.dq q) + ∑ c, HX c q * F2.ofBool (ω (lab (.anc (.inl c) (firstStep h.two_le)))) :=
        by
  refine ⟨fun c' => (slot_run_zero_z_iff_evenXBeforeZ h.sched hlab hβ).2
      (h.evenXBeforeZ hcomm) ω s c', fun q => ?_⟩
  rw [toF_run_slotProg_dat h.sched hlab hβ.not, sum_univ_eq_sum_filter_lt,
    sum_dataFlip_zero_faults, Fintype.sum_sum_type]
  simp only [cssτ_inl, cssτ_inr, cssH_inl, cssH_inr, Fin.is_lt, ↓reduceIte, Sum.isLeft_inl,
    Sum.isLeft_inr, Bool.not_true, Bool.not_false, Bool.false_eq_true, mul_zero,
    sum_const_zero, add_zero]
  congr 1
  exact sum_congr rfl fun c _ => mul_wv_zero_faults h.sched (.inl c) q

/-- **The faults of one `EvenOrder` slot, `X` picture** (zero tape, zero incoming state). -/
theorem slot_run_fault_x_of_evenOrder (h : EvenOrder HX HZ τX τZ) (hlab : Function.Injective lab)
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

/-- **The faults of one `EvenOrder` slot, `Z` picture** (zero tape, zero incoming state). -/
theorem slot_run_fault_z_of_evenOrder (h : EvenOrder HX HZ τX τZ) (hlab : Function.Injective lab)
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

theorem slot_run_r_of_ne_x_of_evenOrder (h : EvenOrder HX HZ τX τZ) (hβ : SlotBasis β lab)
    (F : L → PF) (ω : L → Bool) (s : PSt R L) {l : L}
    (hl : ∀ c, l ≠ lab (.anc (.inl c) (lastStep h.two_le))) :
    (run β (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) F ω s).r l = s.r l :=
  run_slotProg_r_of_ne h.sched hβ fun a ha => by
    cases a with
    | inl c => exact hl c
    | inr c => exact absurd ha (by simp)

theorem slot_run_r_of_ne_z_of_evenOrder (h : EvenOrder HX HZ τX τZ) (hβ : SlotBasis β lab)
    (F : L → PF) (ω : L → Bool) (s : PSt R L) {l : L}
    (hl : ∀ c, l ≠ lab (.anc (.inr c) (lastStep h.two_le))) :
    (run (fun l => !β l) (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) F ω s).r l = s.r l :=
  run_slotProg_r_of_ne h.sched hβ.not fun a ha => by
    cases a with
    | inl c => exact absurd ha (by simp)
    | inr c => exact hl c

/-! ### Explicit interleaved counterexample -/

/-- **Interleaved bare-ancilla counterexample**
(`docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`): two commuting checks
`HX = HZ = [[1, 1]]` on `Fin 2` qubits in a `4`-step slot where `c'` acts before `c` on qubit `0`
(`τZ = 1 < 2 = τX`) and after `c` on qubit `1` (`τX = 1 < 2 = τZ`). The combined schedule is valid
(`Sched`), yet the fault-free `X`-picture record of `c = 0` depends on the preparation bit of the
`Z`-check ancilla (so it does NOT equal the syndrome `0` on `s = 0`). -/
theorem interleaved_counterexample :
    ∃ (HX HZ : Matrix Unit (Fin 2) F2) (τX τZ : Unit → Fin 2 → Fin 4),
      (∀ c c', ∑ q, HX c q * HZ c' q = 0) ∧
      Sched (cssH HX HZ) (cssτ τX τZ) ∧
      ¬ (∀ c c', ∑ q, (if (τZ c' q : ℕ) < τX c q then HX c q * HZ c' q else 0) = 0) ∧
      ∀ {R L : Type} [DecidableEq R] [DecidableEq L]
        (lab : Lab (Unit ⊕ Unit) (Fin 2) 4 → L) (W : Qubits (Unit ⊕ Unit) (Fin 2) R)
        (β : L → Bool), Function.Injective lab → SlotBasis β lab →
        ∃ ω : L → Bool,
          F2.ofBool ((run β (slotProg (cssH HX HZ) (cssτ τX τZ) lab W) 0 ω 0).r
            (lab (.anc (.inl ()) (lastStep (show 2 ≤ 4 by omega))))) ≠
          ∑ q, HX () q * toF (0 : PSt R L).v (W.dq q) := by
  let HX : Matrix Unit (Fin 2) F2 := fun _ _ => 1
  let HZ : Matrix Unit (Fin 2) F2 := fun _ _ => 1
  let τX : Unit → Fin 2 → Fin 4 := fun _ q => if q = 0 then ⟨2, by omega⟩ else ⟨1, by omega⟩
  let τZ : Unit → Fin 2 → Fin 4 := fun _ q => if q = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩
  have hcomm : ∀ c c', ∑ q, HX c q * HZ c' q = 0 := fun _ _ => by
    rw [Fin.sum_univ_two]; decide
  have hs : Sched (cssH HX HZ) (cssτ τX τZ) :=
    { two_le := by omega
      pos := fun a q _ => by
        cases a with
        | inl u => cases u; fin_cases q <;> decide
        | inr u => cases u; fin_cases q <;> decide
      last := fun a q _ => by
        cases a with
        | inl u => cases u; fin_cases q <;> decide
        | inr u => cases u; fin_cases q <;> decide
      valid := by
        refine ⟨fun a q q' _ _ hne => ?_, fun a a' q _ _ hne => ?_⟩
        · cases a <;> fin_cases q <;> fin_cases q' <;> simp_all [cssτ, τX, τZ]
        · cases a <;> cases a' <;> fin_cases q <;> simp_all [cssτ, τX, τZ] }
  have hnot : ¬ (∀ c c', ∑ q, (if (τZ c' q : ℕ) < τX c q then HX c q * HZ c' q else 0) = 0) := by
    intro h
    have h0 := h () ()
    rw [Fin.sum_univ_two] at h0
    simp [HX, HZ, τX, τZ] at h0
  refine ⟨HX, HZ, τX, τZ, hcomm, hs, hnot, fun {R L} _ _ lab W β hlab hβ => ?_⟩
  by_contra hall
  push Not at hall
  have hrec := slot_run_zero_rec_x_eq (W := W) hs hlab hβ
    (fun l : L => decide (l = lab (.anc (.inr ()) (firstStep hs.two_le)))) 0 ()
  have h1 := hall (fun l : L => decide (l = lab (.anc (.inr ()) (firstStep hs.two_le))))
  rw [hrec] at h1
  have hzero : ∑ q, HX () q * toF (0 : PSt R L).v (W.dq q) = 0 := by simp [PSt.zero_v]
  rw [hzero, zero_add] at h1
  have hsum : ∑ q, (if (τZ () q : ℕ) < τX () q then HX () q * HZ () q else 0) = 0 := by
    simpa [Fintype.sum_unique] using h1
  exact hnot fun () () => hsum

end GeneralSlot

end CSSTower.ExtProg

namespace PhysEff

open ConstantOverheadCircuit SingleShotSpace

section EvenOrderEff

variable {Q CX CZ : Type} [Fintype Q] [DecidableEq Q] [Fintype CX] [DecidableEq CX]
  [Fintype CZ] [DecidableEq CZ] {B T S₀ s : ℕ}
  {HX : Matrix CX Q F2} {HZ : Matrix CZ Q F2}
  {τX : CX → Q → Fin S₀} {τZ : CZ → Q → Fin S₀}
  {slot : Fin B → Fin s} {live : Fin T → Fin B → Bool}
  {partner : Fin T → Fin B → Option (Fin B)} {isTgt : Fin T → Fin B → Bool}

omit [DecidableEq CZ] in
/-- **`X`-sector spreads under `EvenOrder`**: at most `max 2 r`, `r` the row weight of `HZ`. -/
theorem card_effX_le_of_evenOrder (h : EvenOrder HX HZ τX τZ) {r : ℕ}
    (hr : ∀ c, #(univ.filter fun q => HZ c q ≠ 0) ≤ r) (l : EngineLoc Q (CX ⊕ CZ) B T S₀ s) :
    #(effX HX HZ τX τZ slot live partner isTgt l) ≤ max 2 r :=
  card_eff_le h.validX hr id l

omit [DecidableEq CX] in
/-- **`Z`-sector spreads under `EvenOrder`**: at most `max 2 r`, `r` the row weight of `HX`. -/
theorem card_effZ_le_of_evenOrder (h : EvenOrder HX HZ τX τZ) {r : ℕ}
    (hr : ∀ c, #(univ.filter fun q => HX c q ≠ 0) ≤ r) (l : EngineLoc Q (CX ⊕ CZ) B T S₀ s) :
    #(effZ HX HZ τX τZ slot live partner isTgt l) ≤ max 2 r :=
  card_eff_le h.validZ hr Sum.swap l

set_option synthInstance.maxSize 4096 in
omit [DecidableEq CZ] in
/-- **`X`-sector multiplicities under `EvenOrder`**: at most `S₀`. -/
theorem mult_effX_le_of_evenOrder (h : EvenOrder HX HZ τX τZ)
    (hp : ∀ t i₁ i₂ i', partner t i₁ = some i' → partner t i₂ = some i' → i₁ = i₂)
    (e : ExtLoc (Fin B × Q) (Fin B × CX) (s * S₀) T) :
    #(univ.filter fun l : EngineLoc Q (CX ⊕ CZ) B T S₀ s =>
      e ∈ effX HX HZ τX τZ slot live partner isTgt l) ≤ S₀ :=
  mult_eff_le h.compatX Function.injective_id hp e

set_option synthInstance.maxSize 4096 in
omit [DecidableEq CX] in
/-- **`Z`-sector multiplicities under `EvenOrder`**: at most `S₀`. -/
theorem mult_effZ_le_of_evenOrder (h : EvenOrder HX HZ τX τZ)
    (hp : ∀ t i₁ i₂ i', partner t i₁ = some i' → partner t i₂ = some i' → i₁ = i₂)
    (e : ExtLoc (Fin B × Q) (Fin B × CZ) (s * S₀) T) :
    #(univ.filter fun l : EngineLoc Q (CX ⊕ CZ) B T S₀ s =>
      e ∈ effZ HX HZ τX τZ slot live partner isTgt l) ≤ S₀ :=
  mult_eff_le h.compatZ Sum.swap_leftInverse.injective hp e

end EvenOrderEff

end PhysEff
