/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.ExtractionProgram

/-!
# The run of one extraction slot in one picture

This file computes one picture of the run of the extraction slot
`CSSTower.ExtProg.slotProg` of `FTQCLean.FT.Tower.CSS.Circuits.ExtractionProgram` (Gottesman,
`arXiv:1310.2984v3`, Section 5), with arbitrary faults `F`, tape `ω` and incoming state `s`, in
which the ancillas with `rd a = true` are readers and the others writers.

* `ExtProg.dataFlip F ω j q`: the flip of the data qubit `q` at step `j`: the fault of its wait if
  it is idle, otherwise the data part of the fault of its `CNOT`, plus, when the ancilla of the
  `CNOT` is a writer, the bit of that ancilla before the step (`ExtProg.wv`: its tape bit and the
  faults of its earlier operations, the hook errors).
* `ExtProg.toF_run_slotProg_dat`: after the slot, the data qubit `q` carries its incoming bit plus
  `∑ j, dataFlip F ω j q`.
* `ExtProg.bf_run_slotProg_rec`: the record of a reader `a` is
  `∑ q, H a q · (s q + ∑_{j < τ a q} dataFlip F ω j q)` plus the faults of the ancilla: each data
  qubit is read with the flips of the steps strictly before its `CNOT`.
* `ExtProg.run_slotProg_r_of_ne`, `ExtProg.run_slotProg_v_of_notMem`: no other record cell and no
  qubit outside the slot changes.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Section 5.
-/

open Finset

namespace CSSTower.ExtProg

variable {A Q R L : Type} {S₀ : ℕ}
  (H : Matrix A Q F2) (τ : A → Q → Fin S₀) (lab : Lab A Q S₀ → L) (W : Qubits A Q R)
  (rd : A → Bool) (F : L → PF) (ω : L → Bool) (s : PSt R L)

/-! ### The closed forms -/

/-- **The bit of a writer before step `n`**: its tape bit (from its preparation at step `0`) and
the faults on it of its operations at the steps before `n`. -/
def wv (a : A) (n : ℕ) : F2 :=
  ∑ j : Fin S₀ with j.val < n,
    (F2.ofBool (F (lab (.anc a j))).1.1 + if (j : ℕ) = 0 then F2.ofBool (ω (lab (.anc a j))) else 0)

/-- **The flip of the data qubit `q` at step `j`**: the fault of its wait if it is idle;
otherwise the data part of the fault of its `CNOT` with the ancilla `a`, plus, for a writer `a`,
the bit of `a` before the step. -/
def dataFlip [Fintype A] (j : Fin S₀) (q : Q) : F2 :=
  (∑ a, if τ a q = j then
      H a q * (F2.ofBool (F (lab (.anc a j))).1.2 + if rd a then 0 else wv lab F ω a j) else 0) +
    if Busy H τ j q then 0 else F2.ofBool (F (lab (.dat q j))).1.1

/-- The bit of the data qubit `q` before step `n`. -/
def dv [Fintype A] (n : ℕ) (q : Q) : F2 :=
  toF s.v (W.dq q) + ∑ j : Fin S₀ with j.val < n, dataFlip H τ lab rd F ω j q

/-- The bit of a reader before step `n`: the faults on it of its operations at the steps before
`n`, and the bits of the data qubits it read before `n`, each before the step of its `CNOT`. -/
def rv [Fintype A] [Fintype Q] (a : A) (n : ℕ) : F2 :=
  (∑ j : Fin S₀ with j.val < n, F2.ofBool (F (lab (.anc a j))).1.1) +
    ∑ q, if (τ a q : ℕ) < n then H a q * dv H τ lab W rd F ω s (τ a q) q else 0

theorem sum_filter_lt_succ {M : Type} [AddCommMonoid M] (f : Fin S₀ → M) {n : ℕ}
    (h : n < S₀) :
    ∑ j : Fin S₀ with j.val < n + 1, f j = (∑ j : Fin S₀ with j.val < n, f j) + f ⟨n, h⟩ := by
  have he : (univ.filter fun j : Fin S₀ => (j : ℕ) < n + 1) =
      insert ⟨n, h⟩ (univ.filter fun j : Fin S₀ => (j : ℕ) < n) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [he, sum_insert (by simp), add_comm]

variable {H τ lab W rd F ω s}

theorem wv_succ (a : A) {n : ℕ} (h : n < S₀) :
    wv lab F ω a (n + 1) = wv lab F ω a n +
      (F2.ofBool (F (lab (.anc a ⟨n, h⟩))).1.1 + if n = 0 then F2.ofBool (ω (lab (.anc a ⟨n,
        h⟩))) else 0) :=
  sum_filter_lt_succ _ h

theorem dv_succ [Fintype A] {n : ℕ} (h : n < S₀) (q : Q) :
    dv H τ lab W rd F ω s (n + 1) q =
      dv H τ lab W rd F ω s n q + dataFlip H τ lab rd F ω ⟨n, h⟩ q := by
  rw [dv, dv, sum_filter_lt_succ _ h, add_assoc]

theorem rv_succ [Fintype A] [Fintype Q] (a : A) {n : ℕ} (h : n < S₀) :
    rv H τ lab W rd F ω s a (n + 1) = rv H τ lab W rd F ω s a n +
      F2.ofBool (F (lab (.anc a ⟨n, h⟩))).1.1 +
        ∑ q, if τ a q = ⟨n, h⟩ then H a q * dv H τ lab W rd F ω s n q else 0 := by
  rw [rv, rv, sum_filter_lt_succ _ h]
  have hs : (∑ q, if (τ a q : ℕ) < n + 1 then H a q * dv H τ lab W rd F ω s (τ a q) q else 0) =
      (∑ q, if (τ a q : ℕ) < n then H a q * dv H τ lab W rd F ω s (τ a q) q else 0) +
        ∑ q, if τ a q = ⟨n, h⟩ then H a q * dv H τ lab W rd F ω s n q else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    by_cases h1 : (τ a q : ℕ) < n
    · have h2 : τ a q ≠ ⟨n, h⟩ := fun he => by rw [he] at h1; exact lt_irrefl _ h1
      rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_right h2, add_zero]
    · by_cases h2 : (τ a q : ℕ) = n
      · have h3 : τ a q = ⟨n, h⟩ := Fin.ext h2
        rw [ite_eq_left (by omega), ite_eq_right h1, ite_eq_left h3, zero_add, h2]
      · have h3 : τ a q ≠ ⟨n, h⟩ := fun he => h2 (congrArg Fin.val he)
        rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h3, add_zero]
  rw [hs]
  ring

/-! ### Sums over a step of a valid schedule -/

/-- The checks of a busy ancilla at a step: only its `CNOT` partner counts. -/
theorem sum_ite_of_ancBusy [Fintype Q] (hv : ExtractionSchedule.Valid H τ) {a : A} {q : Q}
    {j : Fin S₀} (hq : H a q ≠ 0) (hτ : τ a q = j) (g : Q → F2) :
    (∑ q', if τ a q' = j then H a q' * g q' else 0) = g q := by
  rw [sum_eq_single q, ite_eq_left hτ, F2.eq_one_of_ne_zero hq, one_mul]
  · intro q' _ hq'
    split_ifs with h'
    · by_cases h0 : H a q' = 0
      · rw [h0, zero_mul]
      · exact absurd (hτ.trans h'.symm) (hv.1 a q q' hq h0 (Ne.symm hq'))
    · rfl
  · simp

theorem sum_ite_of_not_ancBusy [Fintype Q] {a : A} {j : Fin S₀} (ha : ¬ AncBusy H τ j a)
    (g : Q → F2) :
    (∑ q', if τ a q' = j then H a q' * g q' else 0) = 0 := by
  refine sum_eq_zero fun q' _ => ?_
  split_ifs with h'
  · by_cases h0 : H a q' = 0
    · rw [h0, zero_mul]
    · exact absurd ⟨q', h0, h'⟩ ha
  · rfl

theorem dataFlip_of_cnot [Fintype A] (hv : ExtractionSchedule.Valid H τ) {a : A} {q : Q}
    {j : Fin S₀} (hq : H a q ≠ 0) (hτ : τ a q = j) :
    dataFlip H τ lab rd F ω j q =
      F2.ofBool (F (lab (.anc a j))).1.2 + if rd a then 0 else wv lab F ω a j := by
  rw [dataFlip, ite_eq_left ⟨a, hq, hτ⟩, add_zero, sum_eq_single a, ite_eq_left hτ,
    F2.eq_one_of_ne_zero hq, one_mul]
  · intro a' _ ha'
    by_cases h' : τ a' q = j
    · rw [ite_eq_left h']
      by_cases h0 : H a' q = 0
      · rw [h0, zero_mul]
      · exact absurd (hτ.trans h'.symm) (hv.2 a a' q hq h0 (Ne.symm ha'))
    · rw [ite_eq_right h']
  · simp

theorem dataFlip_of_not_busy [Fintype A] {q : Q} {j : Fin S₀} (hq : ¬ Busy H τ j q) :
    dataFlip H τ lab rd F ω j q = F2.ofBool (F (lab (.dat q j))).1.1 := by
  rw [dataFlip, ite_eq_right hq, sum_eq_zero, zero_add]
  intro a _
  by_cases h' : τ a q = j
  · rw [ite_eq_left h']
    by_cases h0 : H a q = 0
    · rw [h0, zero_mul]
    · exact absurd ⟨a, h0, h'⟩ hq
  · rw [ite_eq_right h']

theorem ancBasis_of_mid (a : A) {j : Fin S₀} (h0 : 0 < (j : ℕ)) (h1 : (j : ℕ) + 1 < S₀) :
    ancBasis rd a j = rd a := by
  unfold ancBasis
  cases rd a <;> simp <;> omega

theorem ancBasis_of_end (a : A) {j : Fin S₀} (h : (j : ℕ) = 0 ∨ (j : ℕ) + 1 = S₀)
    (h' : (j : ℕ) ≠ 0 ∨ (j : ℕ) + 1 ≠ S₀) : ancBasis rd a j = !rd a := by
  unfold ancBasis
  cases rd a <;> simp <;> omega

/-! ### The run -/

variable [Fintype A] [Fintype Q] [DecidableEq R] [DecidableEq L]

/-- **The run of the first `n` steps in one picture.** The data bits are `dv n`; after the
preparation and before the measurement, the bit of a reader is `rv a n` and that of a writer
`wv a n`. -/
theorem run_progUpTo (hs : Sched H τ) (hlab : Function.Injective lab) {γ : L → Bool}
    (hγ : ∀ a j, γ (lab (.anc a j)) = ancBasis rd a j) (n : ℕ) (hn : n ≤ S₀) :
    (∀ q, toF (run γ (progUpTo H τ lab W n) F ω s).v (W.dq q) = dv H τ lab W rd F ω s n q) ∧
    ∀ a, 1 ≤ n → n < S₀ → F2.ofBool ((run γ (progUpTo H τ lab W n) F ω s).v (W.aq a)) =
      if rd a then rv H τ lab W rd F ω s a n else wv lab F ω a n := by
  induction n with
  | zero => exact ⟨fun q => by simp [dv, progUpTo], fun a h => absurd h (by omega)⟩
  | succ n ih =>
    have h : n < S₀ := by omega
    obtain ⟨ihd, iha⟩ := ih (by omega)
    set st := run γ (progUpTo H τ lab W n) F ω s with hst
    have hrun : run γ (progUpTo H τ lab W (n + 1)) F ω s =
        run γ (layer H τ lab W ⟨n, h⟩) F ω st := by
      rw [progUpTo_succ, dite_eq_left h, run_append]
    have hP := (pairwise_layer (W := W) hs.valid hlab ⟨n, h⟩).imp And.left
    rw [hrun]
    constructor
    · intro q
      rw [dv_succ h, ← ihd q, toF_apply]
      by_cases hb : Busy H τ ⟨n, h⟩ q
      · obtain ⟨a, ha, hτa⟩ := hb
        have hn0 : 0 < n := by have := hs.pos a q ha; rw [hτa] at this; exact this
        have hn1 : n + 1 < S₀ := by have := hs.last a q ha; rw [hτa] at this; exact this
        rw [run_v_of_pairwise γ hP F ω st (mem_layer_cnot H τ lab W ha hτa) (by simp [Op.supp]),
          bf_step_cnot_snd, hγ, ancBasis_of_mid a hn0 hn1, dataFlip_of_cnot hs.valid ha hτa,
          toF_apply]
        have hw := iha a (by omega) h
        cases hr : rd a
        · rw [hr] at hw
          simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
          rw [hw]
          ring
        · simp only [↓reduceIte]
          ring
      · rw [run_v_of_pairwise γ hP F ω st (mem_layer_dat H τ lab W hb) (by simp [Op.supp]),
          bf_step_wait, dataFlip_of_not_busy hb, toF_apply]
    · intro a _ hn1
      by_cases hb : AncBusy H τ ⟨n, h⟩ a
      · obtain ⟨q, hq, hτq⟩ := hb
        have hn0 : 0 < n := by have := hs.pos a q hq; rw [hτq] at this; exact this
        rw [run_v_of_pairwise γ hP F ω st (mem_layer_cnot H τ lab W hq hτq) (by simp [Op.supp]),
          bf_step_cnot_fst, hγ, ancBasis_of_mid a hn0 hn1]
        have hw := iha a (by omega) h
        cases hr : rd a
        · rw [hr] at hw
          simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
          rw [hw, wv_succ a h, ite_eq_right (by omega)]
          ring
        · rw [hr] at hw
          simp only [↓reduceIte] at hw ⊢
          rw [hw, rv_succ a h, sum_ite_of_ancBusy hs.valid hq hτq, ← ihd q, toF_apply]
          ring
      · have hmem := mem_layer_anc H τ lab W hb
        rw [run_v_of_pairwise γ hP F ω st hmem (by simp [supp_ancOp])]
        by_cases hn0 : n = 0
        · subst hn0
          have hop : ancOp W (⟨0, h⟩ : Fin S₀) a = .prep (W.aq a) := by simp [ancOp]
          rw [hop, bf_step_prep, hγ, ancBasis_of_end a (Or.inl rfl) (Or.inr (by simp; omega))]
          cases hr : rd a
          · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
            have hw0 : wv lab F ω a 0 = 0 := by simp [wv]
            rw [wv_succ a h, ite_eq_left rfl, hw0]
            ring
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
            rw [rv_succ a h, sum_ite_of_not_ancBusy hb, rv]
            simp
        · have hop : ancOp W (⟨n, h⟩ : Fin S₀) a = .wait (W.aq a) := by
            unfold ancOp
            rw [ite_eq_right hn0, ite_eq_right (show ¬ n + 1 = S₀ by omega)]
          rw [hop, bf_step_wait]
          have hw := iha a (by omega) h
          cases hr : rd a
          · rw [hr] at hw
            simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
            rw [hw, wv_succ a h, ite_eq_right hn0, add_zero]
          · rw [hr] at hw
            simp only [↓reduceIte] at hw ⊢
            rw [hw, rv_succ a h, sum_ite_of_not_ancBusy hb, add_zero]

/-- **The data after the slot**: each data qubit carries its incoming bit plus its flips at all
steps (Gottesman, `arXiv:1310.2984v3`, Section 5). -/
theorem toF_run_slotProg_dat (hs : Sched H τ) (hlab : Function.Injective lab) {γ : L → Bool}
    (hγ : ∀ a j, γ (lab (.anc a j)) = ancBasis rd a j) (q : Q) :
    toF (run γ (slotProg H τ lab W) F ω s).v (W.dq q) =
      toF s.v (W.dq q) + ∑ j, dataFlip H τ lab rd F ω j q := by
  rw [slotProg, (run_progUpTo hs hlab hγ S₀ le_rfl).1 q, dv]
  congr 1
  exact sum_congr (filter_true_of_mem fun j _ => j.isLt) fun _ _ => rfl

omit [DecidableEq R] [DecidableEq L] in
theorem slotProg_eq_append (hs : Sched H τ) :
    slotProg H τ lab W = progUpTo H τ lab W (S₀ - 1) ++ layer H τ lab W (lastStep hs.two_le) := by
  have h := progUpTo_succ H τ lab W (S₀ - 1)
  rw [dite_eq_left (by have := hs.two_le; omega)] at h
  rw [show S₀ - 1 + 1 = S₀ by have := hs.two_le; omega] at h
  exact h

/-- **The record of a reader** (Gottesman, `arXiv:1310.2984v3`, Section 5): the parity of the
data bits it read, each with the flips of the steps strictly before its `CNOT`, plus the faults
on the ancilla before its measurement and the flip of the measurement. -/
theorem bf_run_slotProg_rec (hs : Sched H τ) (hlab : Function.Injective lab) {γ : L → Bool}
    (hγ : ∀ a j, γ (lab (.anc a j)) = ancBasis rd a j) {a : A} (ha : rd a = true) :
    F2.ofBool ((run γ (slotProg H τ lab W) F ω s).r (lab (.anc a (lastStep hs.two_le)))) =
      (∑ q, H a q * (toF s.v (W.dq q) +
          ∑ j : Fin S₀ with j.val < (τ a q).val, dataFlip H τ lab rd F ω j q)) +
        (∑ j : Fin S₀ with j.val < S₀ - 1, F2.ofBool (F (lab (.anc a j))).1.1) +
        F2.ofBool (F (lab (.anc a (lastStep hs.two_le)))).2 := by
  have h2 := hs.two_le
  have hna : ¬ AncBusy H τ (lastStep h2) a := fun ⟨q, hq, he⟩ => by
    have := hs.last a q hq
    rw [he, lastStep_val] at this
    omega
  have hmem := mem_layer_anc H τ lab W hna
  have hop : ancOp W (lastStep h2) a = .meas (W.aq a) := by
    unfold ancOp
    rw [lastStep_val, ite_eq_right (show ¬ S₀ - 1 = 0 by omega),
      ite_eq_left (show S₀ - 1 + 1 = S₀ by omega)]
  rw [slotProg_eq_append hs, run_append,
    run_r_of_pairwise γ ((pairwise_layer hs.valid hlab _).imp And.left)
      (List.pairwise_map.2 ((pairwise_layer hs.valid hlab _).imp And.right)) F ω _ hmem]
  simp only
  rw [hop, hγ, ancBasis_of_end a (Or.inr (by simp; omega)) (Or.inl (by simp; omega)), ha,
    Bool.not_true, bf_step_meas_r]
  have hr := (run_progUpTo (W := W) (s := s) (F := F) (ω := ω) hs hlab hγ (S₀ - 1)
    (by omega)).2 a (by omega) (by omega)
  rw [ha, ite_eq_left rfl] at hr
  rw [hr, rv]
  congr 1
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  by_cases h0 : H a q = 0
  · simp [h0]
  · rw [ite_eq_left (by have := hs.last a q h0; omega), dv]

/-- **No other record cell is written.** -/
theorem run_slotProg_r_of_ne (hs : Sched H τ) {γ : L → Bool}
    (hγ : ∀ a j, γ (lab (.anc a j)) = ancBasis rd a j) {l : L}
    (hl : ∀ a, rd a = true → l ≠ lab (.anc a (lastStep hs.two_le))) :
    (run γ (slotProg H τ lab W) F ω s).r l = s.r l := by
  refine run_r_of_forall γ F ω s fun x hx hxl => ?_
  obtain ⟨j, -, hxj⟩ := mem_progUpTo H τ lab W hx
  rcases mem_layer H τ lab W hxj with ⟨a, q, -, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨q, -, rfl⟩
  · exact Or.inl fun q' => by simp
  · by_cases hm : ∃ q', ancOp W j a = .meas q'
    · obtain ⟨q', hq'⟩ := hm
      have hj : (j : ℕ) ≠ 0 ∧ (j : ℕ) + 1 = S₀ := by
        unfold ancOp at hq'
        split_ifs at hq' with h1 h2
        exact ⟨h1, h2⟩
      refine Or.inr ?_
      simp only
      rw [hγ, ancBasis_of_end a (Or.inr hj.2) (Or.inl hj.1)]
      cases hr : rd a
      · rfl
      · have hjl : lastStep hs.two_le = j := Fin.ext (by rw [lastStep_val]; omega)
        exact absurd (by rw [← hxl, hjl]) (hl a hr)
    · exact Or.inl fun q' he => hm ⟨q', he⟩
  · exact Or.inl fun q' => by simp

omit [DecidableEq R] [DecidableEq L] in
theorem mem_supp_of_mem_layer {j : Fin S₀} {x : L × Op R}
    (hx : x ∈ layer H τ lab W j) {r : R} (hr : r ∈ x.2.supp) :
    (∃ a, W.aq a = r) ∨ ∃ q, W.dq q = r := by
  rcases mem_layer H τ lab W hx with ⟨a, q, -, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨q, -, rfl⟩
  · simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨q, rfl⟩
  · rw [supp_ancOp, List.mem_singleton] at hr
    exact Or.inl ⟨a, hr.symm⟩
  · simp only [Op.supp, List.mem_singleton] at hr
    exact Or.inr ⟨q, hr.symm⟩

/-- **The qubits outside the slot are left alone.** -/
theorem run_slotProg_v_of_notMem (γ : L → Bool) {r : R} (ha : ∀ a, W.aq a ≠ r)
    (hq : ∀ q, W.dq q ≠ r) : (run γ (slotProg H τ lab W) F ω s).v r = s.v r := by
  refine BlockProg.run_v_of_notMem _ _ _ _ _ fun x hx hr => ?_
  obtain ⟨j, -, hxj⟩ := mem_progUpTo H τ lab W hx
  rcases mem_supp_of_mem_layer hxj hr with ⟨a, he⟩ | ⟨q, he⟩
  · exact ha a he
  · exact hq q he

end CSSTower.ExtProg
