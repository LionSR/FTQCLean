/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.FTMeasurement

/-!
# Fault-tolerant error correction for stabilizer and CSS codes

This file proves that the three error-correction gadgets of Gottesman's Chapter 12 satisfy the
FT Error Correction Recovery and Correctness Properties (ECRP and ECCP, Definitions 10.17 and
10.18) for *every* code of the relevant class and every `t` with distance at least `2 t + 1`:

* **Shor error correction** for an arbitrary stabilizer code (Theorem 12.3 with
  Section 12.2.2): `N ≥ (t + 1)²` rounds of syndrome extraction, each measuring every generator
  with a non-destructive measurement (for example a verified cat-state measurement), the syndrome
  taken from the last run of `t + 1` consecutive agreeing rounds, and a transversal Pauli
  correction from a syndrome decoder.
* **Steane error correction** for an arbitrary CSS code (Theorem 12.5, Section 12.3): phase-error
  correction with an encoded `|0̄⟩` ancilla, transversal `CNOT` and transversal `X` measurement,
  then bit-flip correction with an encoded `|+̄⟩` ancilla, transversal `CNOT` and transversal `Z`
  measurement, classical decoding and a transversal Pauli correction. The ancillas are produced
  by any preparation gadgets satisfying PPP and PCP. The error bookkeeping is that of Table 12.1.
* **Knill error correction** for an arbitrary stabilizer code (Theorem 12.6, Section 12.4): an
  encoded logical Bell pair from a preparation gadget satisfying PPP and PCP, a transversal Bell
  measurement of the data and the first ancilla block, syndrome decoding of the Bell record, and
  a transversal logical Pauli correction of the second ancilla block (teleportation).

## The fault model

The Pauli-frame model of `FTQCLean.FT.Gadget.FrameGadgets` with stochastic Pauli faults (Gottesman,
Theorem 10.1 and Corollary 10.2): the input carries an arbitrary Pauli frame `e`; every location
of the gadget carries a Pauli operator, and the number of faults is the number of locations where
it is not the identity. Two-qubit gate faults are placed after the gates, measurement faults are
outcome flips, faults of the final transversal correction are a Pauli operator `corr` counted by
its weight, ancilla preparations are abstract gadgets with PPP and PCP, and classical processing
is perfect. Each EC gadget is an `ECGadget` whose branch type lists all of these faults and the
ideal measurement records; its `faults` function counts the faulty locations.

## Main statements

* `PauliFrame.roundTraj_spec`, `PauliFrame.roundBits_eq_syn`: one syndrome-extraction round
  (Claim 12.4 iterated over the generators).
* `PauliFrame.exists_run_fault_free`, `PauliFrame.exists_fault_free_in_run`: the counting lemmas of
  Section 12.2.2 (with at most `t` faulty rounds among `(t + 1)²`, some `t + 1` consecutive rounds
  are fault-free, and every run of `t + 1` rounds contains a fault-free round).
* `PauliFrame.shorEC_isFTEC` (Theorem 12.3) and `PauliFrame.catShorEC_isFTEC` (with verified cat
  states).
* `PauliFrame.steaneEC_isFTEC` (Theorem 12.5).
* `PauliFrame.knillConv_isFTConv`: Knill EC between two codes along a logical correspondence
  (`LogicalMap`), the second Bell block being encoded in the second code (footnote of
  Section 12.4.1).
* `PauliFrame.TwoPrepGadget.exists_bellHat`, `PauliFrame.knillEC_isFTEC` (Theorem 12.6): the case
  of one code.
* The hypotheses can be met for every code: `PauliFrame.shorEC_fullCat_isFTEC`,
  `PauliFrame.exists_steaneEC_isFTEC`, `PauliFrame.knillEC_idealBell_isFTEC` and
  `PauliFrame.repeatedCatMeas_knill_isMCP` instantiate the theorems above with minimum-weight
  decoders and ancillas from an ideal preparation followed by arbitrary Pauli errors
  (`PauliFrame.PrepGadget.idealWithError`, `PauliFrame.TwoPrepGadget.idealWithError`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 12.2–12.4, Theorems 12.3, 12.5 and 12.6, Claim 12.4, Table 12.1.
-/

open Finset Matrix

namespace PauliFrame

/-- The gates strictly after position `n`. -/
def tailPat (w n : ℕ) : Fin w → F2 := fun j => if n < j.val then 1 else 0

/-- After the last gate no gate follows. -/
theorem tailPat_of_le {w n : ℕ} (h : w ≤ n + 1) : tailPat w n = 0 := by
  funext j
  simp only [tailPat, Pi.zero_apply]
  exact ite_eq_right_iff.2 fun _ => by omega

/-! ### One round of syndrome extraction -/

section Round

variable {ι : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {Ψ : ℕ → Type*}

/-- The data frames during one round of syndrome extraction: step `j` measures generator `j`
with the gadget `G j` in branch `ψ j`. -/
def roundTraj (G : (j : ℕ) → StepGadget ι (Ψ j)) (e : Symp ι F2) (ψ : (j : ℕ) → Ψ j) :
    ℕ → Symp ι F2
  | 0 => e
  | j + 1 => (G j).out (roundTraj G e ψ j) (ψ j)

/-- The syndrome reported by one round of `m` generator measurements. -/
def roundBits (G : (j : ℕ) → StepGadget ι (Ψ j)) (m : ℕ) (e : Symp ι F2) (ψ : (j : ℕ) → Ψ j) :
    Fin m → F2 :=
  fun j => (G j).bit (roundTraj G e ψ j) (ψ j)

/-- The number of faults of one round of `m` generator measurements. -/
def roundFaults (G : (j : ℕ) → StepGadget ι (Ψ j)) (m : ℕ) (ψ : (j : ℕ) → Ψ j) : ℕ :=
  ∑ j ∈ range m, (G j).faults (ψ j)

/-- **One round of syndrome extraction, data part** (Claim 12.4 iterated): after the first `k`
measurements the data frame differs from the input by an element of `V` and an error of weight at
most the number of faults so far. -/
theorem roundTraj_spec {M : ℕ → Symp ι F2} {m t : ℕ} (hMV : ∀ j < m, M j ∈ V)
    {G : (j : ℕ) → StepGadget ι (Ψ j)} (hG : ∀ j, (G j).IsMeasStep (M j) t) (e : Symp ι F2)
    (ψ : (j : ℕ) → Ψ j) (hψ : roundFaults G m ψ ≤ t) :
    ∀ k ≤ m, ∃ g : Symp ι F2, Symp.weight g ≤ ∑ j ∈ range k, (G j).faults (ψ j) ∧
      roundTraj G e ψ k + e + g ∈ V := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨0, by simp, by rw [roundTraj, ZModModule.add_self, add_zero]; exact V.zero_mem⟩
  | succ k ih =>
    intro hk
    obtain ⟨g, hg, hm⟩ := ih (by omega)
    have hk' : (G k).faults (ψ k) ≤ t :=
      le_trans (Finset.single_le_sum (f := fun j => (G j).faults (ψ j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))) hψ
    obtain ⟨a, g', hg', hout⟩ := (hG k (roundTraj G e ψ k) (ψ k) hk').data
    refine ⟨g + g', ?_, ?_⟩
    · rw [Finset.sum_range_succ]
      exact (Symp.weight_add_le _ _).trans (Nat.add_le_add hg hg')
    · have : roundTraj G e ψ (k + 1) + e + (g + g') = (roundTraj G e ψ k + e + g) + a • M k := by
        change (G k).out (roundTraj G e ψ k) (ψ k) + e + (g + g') = _
        rw [hout]
        f2_abel
      rw [this]
      exact V.add_mem hm (V.smul_mem a (hMV k (by omega)))

/-- The output of a round differs from the input by an element of `V` and an error of weight at
most the number of faults of the round. -/
theorem roundTraj_out {M : ℕ → Symp ι F2} {m t : ℕ} (hMV : ∀ j < m, M j ∈ V)
    {G : (j : ℕ) → StepGadget ι (Ψ j)} (hG : ∀ j, (G j).IsMeasStep (M j) t) (e : Symp ι F2)
    (ψ : (j : ℕ) → Ψ j) (hψ : roundFaults G m ψ ≤ t) :
    ∃ g : Symp ι F2, Symp.weight g ≤ roundFaults G m ψ ∧ roundTraj G e ψ m + e + g ∈ V :=
  roundTraj_spec hMV hG e ψ hψ m le_rfl

/-- **One round of syndrome extraction, outcome part** (Claim 12.4, zero faults): a fault-free
round reports the syndrome of the incoming frame. -/
theorem roundBits_eq_syn (hV : V ≤ Symp.dual V) {M : ℕ → Symp ι F2} {m t : ℕ}
    (hMV : ∀ j < m, M j ∈ V) {G : (j : ℕ) → StepGadget ι (Ψ j)}
    (hG : ∀ j, (G j).IsMeasStep (M j) t) (e : Symp ι F2) (ψ : (j : ℕ) → Ψ j)
    (h0 : roundFaults G m ψ = 0) : roundBits G m e ψ = syn (fun j : Fin m => M j) e := by
  funext j
  have hzero : ∀ k ∈ range m, (G k).faults (ψ k) = 0 := Finset.sum_eq_zero_iff.1 h0
  have hj0 := hzero j (Finset.mem_range.2 j.isLt)
  obtain ⟨g, hg, hm⟩ := roundTraj_spec hMV hG e ψ (by omega) j (le_of_lt j.isLt)
  have hg0 : g = 0 := by
    refine Symp.weight_eq_zero.1 (Nat.le_zero.1 (le_trans hg (le_of_eq ?_)))
    exact Finset.sum_eq_zero fun k hk =>
      hzero k (Finset.mem_range.2 (lt_trans (Finset.mem_range.1 hk) j.isLt))
  rw [hg0, add_zero] at hm
  have hstep := hG j (roundTraj G e ψ j) (ψ j) (by omega)
  rw [roundBits, syn_apply, hstep.bit hj0]
  exact form_eq_of_add_mem (hV (hMV j j.isLt)) hm

end Round

/-! ### Counting lemmas for repeated syndrome extraction -/

section Counting

theorem sum_range_mul (f : ℕ → ℕ) (a b : ℕ) :
    ∑ i ∈ range (a * b), f i = ∑ j ∈ range a, ∑ k ∈ range b, f (j * b + k) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- **Section 12.2.2, existence of an agreeing run.** If the rounds `0, …, N - 1` with
`N ≥ (t + 1)²` have at most `t` faults in total, some `t + 1` consecutive rounds are fault-free. -/
theorem exists_run_fault_free {t N : ℕ} (f : ℕ → ℕ) (hN : (t + 1) * (t + 1) ≤ N)
    (hf : ∑ i ∈ range N, f i ≤ t) : ∃ j, j + t < N ∧ ∀ k ≤ t, f (j + k) = 0 := by
  by_contra hcon
  push Not at hcon
  have h1 : ∑ i ∈ range ((t + 1) * (t + 1)), f i ≤ t :=
    le_trans (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hN)) hf
  rw [sum_range_mul] at h1
  have hsq : (t + 1) * (t + 1) = t * (t + 1) + t + 1 := by ring
  have h2 : ∀ j ∈ range (t + 1), 1 ≤ ∑ k ∈ range (t + 1), f (j * (t + 1) + k) := by
    intro j hj
    have hjt : j ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hmul := Nat.mul_le_mul_right (t + 1) hjt
    obtain ⟨k, hk, hfk⟩ := hcon (j * (t + 1)) (by omega)
    exact le_trans (Nat.one_le_iff_ne_zero.2 hfk)
      (Finset.single_le_sum (f := fun k => f (j * (t + 1) + k)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))
  have h3 := Finset.sum_le_sum h2
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h3
  omega

/-- **Section 12.2.2, a run contains a fault-free round.** If the rounds `0, …, N - 1` have at most
`t` faults in total, every run of `t + 1` consecutive rounds contains a fault-free round. -/
theorem exists_fault_free_in_run {t N j : ℕ} (f : ℕ → ℕ) (hj : j + t < N)
    (hf : ∑ i ∈ range N, f i ≤ t) : ∃ k ≤ t, f (j + k) = 0 := by
  by_contra hcon
  push Not at hcon
  have h1 : ∑ k ∈ range (t + 1), f (j + k) ≤ ∑ i ∈ range N, f i := by
    have heq : ∑ k ∈ range (t + 1), f (j + k) = ∑ i ∈ Ico j (j + (t + 1)), f i := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    rw [heq]
    exact Finset.sum_le_sum_of_subset fun i hi => Finset.mem_range.2
      (lt_of_lt_of_le (Finset.mem_Ico.1 hi).2 (by omega))
  have h2 : ∀ k ∈ range (t + 1), 1 ≤ f (j + k) := fun k hk =>
    Nat.one_le_iff_ne_zero.2 (hcon k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
  have h3 := Finset.sum_le_sum h2
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h3
  omega

variable {m : ℕ}

open Classical in
/-- The starting rounds of runs of `t + 1` consecutive rounds among `0, …, N - 1` that report the
same syndrome. -/
noncomputable def runStarts (N t : ℕ) (σ : ℕ → Fin m → F2) : Finset ℕ :=
  (range N).filter fun i => i + t < N ∧ ∀ k ≤ t, σ (i + k) = σ i

theorem mem_runStarts {N t i : ℕ} {σ : ℕ → Fin m → F2} :
    i ∈ runStarts N t σ ↔ i < N ∧ i + t < N ∧ ∀ k ≤ t, σ (i + k) = σ i := by
  simp [runStarts]

/-- **The syndrome rule of Shor EC** (Gottesman, Section 12.2.2): the syndrome of the last run of
`t + 1` consecutive agreeing rounds. When there is no such run (which needs more than `t` faults)
the trivial syndrome is used. -/
noncomputable def agreed (N t : ℕ) (σ : ℕ → Fin m → F2) : Fin m → F2 :=
  if h : (runStarts N t σ).Nonempty then σ ((runStarts N t σ).max' h) else 0

theorem exists_agreed_eq {N t : ℕ} {σ : ℕ → Fin m → F2} (h : (runStarts N t σ).Nonempty) :
    ∃ j ∈ runStarts N t σ, agreed N t σ = σ j :=
  ⟨_, Finset.max'_mem _ h, by rw [agreed, dite_eq_left h]⟩

/-- The syndrome rule only reads the first `N` rounds. -/
theorem agreed_congr {N t : ℕ} {σ σ' : ℕ → Fin m → F2} (h : ∀ i < N, σ i = σ' i) :
    agreed N t σ = agreed N t σ' := by
  have hR : runStarts N t σ = runStarts N t σ' := by
    ext i
    simp only [mem_runStarts]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, fun k hk => ?_⟩
    · rw [← h _ (by omega), ← h _ h1]
      exact h3 k hk
    · rw [h _ (by omega), h _ h1]
      exact h3 k hk
  unfold agreed
  simp only [hR]
  split_ifs with hne
  · exact h _ (mem_runStarts.1 (Finset.max'_mem _ hne)).1
  · rfl

end Counting

/-! ### Theorem 12.3: Shor error correction -/

section Shor

variable {ι : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {Ψ : ℕ → Type*}

/-- The branch of a Shor EC gadget: the branches of all generator measurements of all rounds,
and the faults of the final transversal Pauli correction. -/
structure ShorFaults (ι : Type*) [Fintype ι] (Ψ : ℕ → Type*) where
  /-- The branch of measurement `j` in round `i`. -/
  rounds : ℕ → (j : ℕ) → Ψ j
  /-- The Pauli faults of the final transversal correction. -/
  corr : Symp ι F2

/-- The data frames after each round of syndrome extraction. -/
def shorTraj (G : (j : ℕ) → StepGadget ι (Ψ j)) (m : ℕ) (e : Symp ι F2)
    (ψ : ℕ → (j : ℕ) → Ψ j) : ℕ → Symp ι F2
  | 0 => e
  | i + 1 => roundTraj G (shorTraj G m e ψ i) (ψ i) m

/-- The syndrome reported by round `i`. -/
def shorSynd (G : (j : ℕ) → StepGadget ι (Ψ j)) (m : ℕ) (e : Symp ι F2)
    (ψ : ℕ → (j : ℕ) → Ψ j) (i : ℕ) : Fin m → F2 :=
  roundBits G m (shorTraj G m e ψ i) (ψ i)

/-- **The Shor EC gadget** (Gottesman, Sections 12.2.1–12.2.2): `N` rounds of syndrome extraction
of the `m` generators with the measurement gadgets `G j`, the syndrome rule `agreed`, and the
transversal correction by the decoder `δ`, followed by the correction faults. -/
noncomputable def shorEC (G : (j : ℕ) → StepGadget ι (Ψ j)) (m : ℕ)
    (δ : (Fin m → F2) → Symp ι F2) (t N : ℕ) : ECGadget ι (ShorFaults ι Ψ) where
  out e φ := shorTraj G m e φ.rounds N + δ (agreed N t (shorSynd G m e φ.rounds)) + φ.corr
  faults φ := (∑ i ∈ range N, roundFaults G m (φ.rounds i)) + Symp.weight φ.corr

variable {M : ℕ → Symp ι F2} {m t : ℕ} {G : (j : ℕ) → StepGadget ι (Ψ j)}

/-- Accumulation of errors over the rounds `i, …, j - 1`. -/
theorem shorTraj_spec (hMV : ∀ j < m, M j ∈ V) (hG : ∀ j, (G j).IsMeasStep (M j) t)
    (e : Symp ι F2) (ψ : ℕ → (j : ℕ) → Ψ j) {N : ℕ}
    (hψ : ∀ i < N, roundFaults G m (ψ i) ≤ t) (i : ℕ) :
    ∀ j, i ≤ j → j ≤ N → ∃ g : Symp ι F2,
      Symp.weight g ≤ ∑ k ∈ Ico i j, roundFaults G m (ψ k) ∧
      shorTraj G m e ψ j + shorTraj G m e ψ i + g ∈ V := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => ⟨0, by simp, by rw [ZModModule.add_self, add_zero]; exact V.zero_mem⟩
  | succ j hij ih =>
    intro hjN
    obtain ⟨g, hg, hm⟩ := ih (by omega)
    obtain ⟨g', hg', hm'⟩ := roundTraj_out hMV hG (shorTraj G m e ψ j) (ψ j) (hψ j (by omega))
    refine ⟨g + g', ?_, ?_⟩
    · rw [Finset.sum_Ico_succ_top hij]
      exact (Symp.weight_add_le _ _).trans (Nat.add_le_add hg hg')
    · have : shorTraj G m e ψ (j + 1) + shorTraj G m e ψ i + (g + g') =
          (roundTraj G (shorTraj G m e ψ j) (ψ j) m + shorTraj G m e ψ j + g') +
            (shorTraj G m e ψ j + shorTraj G m e ψ i + g) := by
        change roundTraj G (shorTraj G m e ψ j) (ψ j) m + shorTraj G m e ψ i + (g + g') = _
        f2_abel
      rw [this]
      exact V.add_mem hm' hm

/-- **The core of the proof of Theorem 12.3.** With at most `t` faults in the `N ≥ (t + 1)²`
rounds, the syndrome rule returns the syndrome of the frame `shorTraj q` entering some fault-free
round `q`, and the frame after the last round is that frame up to `V` and an error of weight at
most the number of faults in rounds `q, …, N - 1`. -/
theorem shor_core (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hG : ∀ j, (G j).IsMeasStep (M j) t) {N : ℕ} (hN : (t + 1) * (t + 1) ≤ N) (e : Symp ι F2)
    (ψ : ℕ → (j : ℕ) → Ψ j) (hψ : ∑ i ∈ range N, roundFaults G m (ψ i) ≤ t) :
    ∃ q ≤ N, agreed N t (shorSynd G m e ψ) = syn (fun j : Fin m => M j) (shorTraj G m e ψ q) ∧
      ∃ g : Symp ι F2, Symp.weight g ≤ ∑ k ∈ Ico q N, roundFaults G m (ψ k) ∧
        shorTraj G m e ψ N + shorTraj G m e ψ q + g ∈ V := by
  set f : ℕ → ℕ := fun i => roundFaults G m (ψ i) with hf
  have hψt : ∀ i < N, roundFaults G m (ψ i) ≤ t := fun i hi =>
    le_trans (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hi)) hψ
  -- fault-free rounds report the current syndrome and do not change the frame modulo `V`
  have hfree : ∀ i, f i = 0 →
      shorSynd G m e ψ i = syn (fun j : Fin m => M j) (shorTraj G m e ψ i) := fun i hi =>
    roundBits_eq_syn hV hMV hG _ (ψ i) hi
  have hconst : ∀ i j, i ≤ j → j ≤ N → (∀ k ∈ Ico i j, f k = 0) →
      shorTraj G m e ψ j + shorTraj G m e ψ i ∈ V := by
    intro i j hij hjN h0
    obtain ⟨g, hg, hm⟩ := shorTraj_spec hMV hG e ψ hψt i j hij hjN
    have : g = 0 := Symp.weight_eq_zero.1 (Nat.le_zero.1 (le_trans hg (le_of_eq
      (Finset.sum_eq_zero h0))))
    rwa [this, add_zero] at hm
  have hsynV : ∀ u v : Symp ι F2, u + v ∈ V →
      syn (fun j : Fin m => M j) u = syn (fun j : Fin m => M j) v := by
    intro u v huv
    funext j
    exact form_eq_of_add_mem (hV (hMV j j.isLt)) huv
  -- a run exists
  obtain ⟨j₀, hj₀N, hj₀⟩ := exists_run_fault_free f hN hψ
  have hne : (runStarts N t (shorSynd G m e ψ)).Nonempty := by
    have h0 : f j₀ = 0 := by simpa using hj₀ 0 (Nat.zero_le _)
    refine ⟨j₀, mem_runStarts.2 ⟨by omega, hj₀N, fun k hk => ?_⟩⟩
    rw [hfree _ (hj₀ k hk), hfree _ h0]
    refine hsynV _ _ (hconst j₀ (j₀ + k) (by omega) (by omega) fun i hi => ?_)
    have := Finset.mem_Ico.1 hi
    have h := hj₀ (i - j₀) (by omega)
    rwa [Nat.add_sub_cancel' this.1] at h
  obtain ⟨j, hj, hagr⟩ := exists_agreed_eq hne
  obtain ⟨hjN, hjt, hrun⟩ := mem_runStarts.1 hj
  obtain ⟨k, hk, hfk⟩ := exists_fault_free_in_run f hjt hψ
  refine ⟨j + k, by omega, ?_, shorTraj_spec hMV hG e ψ hψt (j + k) N (by omega) le_rfl⟩
  rw [hagr, ← hrun k hk, hfree _ hfk]

/-- **Theorem 12.3 (Shor EC satisfies ECRP and ECCP).** Let the generators `M 0, …, M (m - 1)`
span the stabilizer space `V` of a code of distance at least `2 t + 1`, let every `G j` be a
non-destructive measurement of `M j` obeying Claim 12.4 (`IsMeasStep`), let `δ` be a syndrome
decoder, and let `N ≥ (t + 1)²`. Then the Shor EC gadget with the syndrome rule of
Section 12.2.2 is a fault-tolerant EC gadget. -/
theorem shorEC_isFTEC (hV : V ≤ Symp.dual V)
    (hM : Submodule.span F2 (Set.range fun j : Fin m => M j) = V) (hd : DistGE V (2 * t + 1))
    {N : ℕ} (hN : (t + 1) * (t + 1) ≤ N) (hG : ∀ j, (G j).IsMeasStep (M j) t)
    {δ : (Fin m → F2) → Symp ι F2} (hδ : IsSympDecoder (fun j : Fin m => M j) t δ) :
    (shorEC G m δ t N).IsFTEC V t := by
  have hMV : ∀ j < m, M j ∈ V := fun j hj => generators_mem hM ⟨j, hj⟩
  have hsumIco : ∀ (φ : ShorFaults ι Ψ) (q : ℕ), q ≤ N →
      ∑ k ∈ Ico 0 q, roundFaults G m (φ.rounds k) + ∑ k ∈ Ico q N, roundFaults G m (φ.rounds k) =
        ∑ i ∈ range N, roundFaults G m (φ.rounds i) := fun φ q hq => by
    rw [Finset.sum_Ico_consecutive _ (Nat.zero_le q) hq, Finset.range_eq_Ico]
  refine ⟨fun e φ hφ => ?_, fun r e l φ hl hdec hrs => ?_⟩
  · change (∑ i ∈ range N, roundFaults G m (φ.rounds i)) + Symp.weight φ.corr ≤ t at hφ
    obtain ⟨q, hqN, hagr, g, hg, hm⟩ := shor_core hV hMV hG hN e φ.rounds (by omega)
    change PassesFilter V ((∑ i ∈ range N, roundFaults G m (φ.rounds i)) + Symp.weight φ.corr)
      (shorTraj G m e φ.rounds N + δ (agreed N t (shorSynd G m e φ.rounds)) + φ.corr)
    rw [hagr]
    refine ⟨g + φ.corr, ?_, ?_⟩
    · have h1 := hsumIco φ q hqN
      have h2 := Symp.weight_add_le g φ.corr
      omega
    · have : shorTraj G m e φ.rounds N +
          δ (syn (fun j : Fin m => M j) (shorTraj G m e φ.rounds q)) + φ.corr + (g + φ.corr) =
          (shorTraj G m e φ.rounds N + shorTraj G m e φ.rounds q + g) +
            (shorTraj G m e φ.rounds q +
              δ (syn (fun j : Fin m => M j) (shorTraj G m e φ.rounds q))) := by
        f2_abel
      rw [this]
      exact (Symp.dual V).add_mem (hV hm) (hδ.add_mem_dual hM _)
  · change r + ((∑ i ∈ range N, roundFaults G m (φ.rounds i)) + Symp.weight φ.corr) ≤ t at hrs
    obtain ⟨f, hf, hm0⟩ := hdec
    have hψt : ∀ i < N, roundFaults G m (φ.rounds i) ≤ t := fun i hi =>
      le_trans (Finset.single_le_sum (f := fun i => roundFaults G m (φ.rounds i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)) (by omega)
    obtain ⟨q, hqN, hagr, g, hg, hm⟩ := shor_core hV hMV hG hN e φ.rounds (by omega)
    obtain ⟨E₁, hE₁, hmE⟩ := shorTraj_spec hMV hG e φ.rounds hψt 0 q (Nat.zero_le q) hqN
    have hq0 : shorTraj G m e φ.rounds 0 = e := rfl
    rw [hq0] at hmE
    have hsI := hsumIco φ q hqN
    have hw : Symp.weight (f + E₁) ≤ t := by
      have := Symp.weight_add_le f E₁
      omega
    have hqw : shorTraj G m e φ.rounds q + (f + E₁) + l ∈ V := by
      have : shorTraj G m e φ.rounds q + (f + E₁) + l =
          (shorTraj G m e φ.rounds q + e + E₁) + (e + f + l) := by f2_abel
      rw [this]
      exact V.add_mem hmE hm0
    have hsyn : syn (fun j : Fin m => M j) (shorTraj G m e φ.rounds q) =
        syn (fun j : Fin m => M j) (f + E₁) := by
      refine (syn_eq_syn_iff hM).2 ?_
      have : shorTraj G m e φ.rounds q + (f + E₁) =
          (shorTraj G m e φ.rounds q + (f + E₁) + l) + l := by f2_abel
      rw [this]
      exact (Symp.dual V).add_mem (hV hqw) hl
    have hcorr := hδ.add_mem hM hd hw
    refine ⟨g + φ.corr, ?_, ?_⟩
    · have h2 := Symp.weight_add_le g φ.corr
      omega
    · change shorTraj G m e φ.rounds N + δ (agreed N t (shorSynd G m e φ.rounds)) + φ.corr +
        (g + φ.corr) + l ∈ V
      rw [hagr, hsyn]
      have : shorTraj G m e φ.rounds N + δ (syn (fun j : Fin m => M j) (f + E₁)) + φ.corr +
          (g + φ.corr) + l =
          (shorTraj G m e φ.rounds N + shorTraj G m e φ.rounds q + g) +
            (shorTraj G m e φ.rounds q + (f + E₁) + l) +
            ((f + E₁) + δ (syn (fun j : Fin m => M j) (f + E₁))) := by
        f2_abel
      rw [this]
      exact V.add_mem (V.add_mem hm hqw) hcorr

/-- **Theorem 12.3 with cat-state measurements.** Shor EC in which generator `j` is measured by
a cat-state circuit `C j` (with `(C j).pauli = M j`) from a verified cat preparation `Gc j` is a
fault-tolerant EC gadget. -/
theorem catShorEC_isFTEC {κ Φc : ℕ → Type*} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    [DecidableEq ι] (hV : V ≤ Symp.dual V)
    (hM : Submodule.span F2 (Set.range fun j : Fin m => M j) = V) (hd : DistGE V (2 * t + 1))
    {N : ℕ} (hN : (t + 1) * (t + 1) ≤ N) (C : (j : ℕ) → CatCircuit ι (κ j))
    (hC : ∀ j, (C j).pauli = M j) (Gc : (j : ℕ) → PrepGadget (κ j) (Φc j))
    (hGc : ∀ j φ, (Gc j).faults φ ≤ t → Decodes (catHat (κ j)) ((Gc j).faults φ) ((Gc j).out φ) 0)
    {δ : (Fin m → F2) → Symp ι F2} (hδ : IsSympDecoder (fun j : Fin m => M j) t δ) :
    (shorEC (fun j => (C j).gadget (Gc j)) m δ t N).IsFTEC V t :=
  shorEC_isFTEC hV hM hd hN (fun j => hC j ▸ (C j).gadget_isMeasStep (hGc j)) hδ

end Shor

/-! ### Theorem 12.5: Steane error correction -/

section SteaneEC

variable {ι ρX ρZ Φ0 Φp : Type*} [Fintype ι] [DecidableEq ι]

/-- The branch of a Steane EC gadget (Gottesman, Table 12.1): the `|0̄⟩` ancilla branch for phase
correction, the faults after the first transversal `CNOT` (`c` on the data, `c'` on the ancilla),
the flips `f` of the `X` measurement, the `|+̄⟩` ancilla branch for bit-flip correction, the faults
after the second transversal `CNOT` (`d`, `d'`), the flips `g` of the `Z` measurement, and the
faults `h` of the final correction; and the ideal measured codewords `z₀ ∈ C_X^⊥` and
`x₀ ∈ C_Z^⊥` of the two ancilla measurements. -/
structure SteaneECFaults (C : CSSCode ι) (Φ0 Φp : Type*) where
  /-- The branch of the `|0̄⟩` preparation. -/
  anc0 : Φ0
  /-- Data part of the faults after the phase-correction `CNOT` (`c`). -/
  gate1Data : Symp ι F2
  /-- Ancilla part of the faults after the phase-correction `CNOT` (`c'`). -/
  gate1Anc : Symp ι F2
  /-- Flips of the `X` measurement of the `|0̄⟩` ancilla (`f`). -/
  flip1 : ι → F2
  /-- The branch of the `|+̄⟩` preparation. -/
  ancP : Φp
  /-- Data part of the faults after the bit-flip-correction `CNOT` (`d`). -/
  gate2Data : Symp ι F2
  /-- Ancilla part of the faults after the bit-flip-correction `CNOT` (`d'`). -/
  gate2Anc : Symp ι F2
  /-- Flips of the `Z` measurement of the `|+̄⟩` ancilla (`g`). -/
  flip2 : ι → F2
  /-- Faults of the final transversal correction (`h`). -/
  corr : Symp ι F2
  /-- The ideal `X`-basis record of the `|0̄⟩` ancilla. -/
  z₀ : C.C_X.dual
  /-- The ideal `Z`-basis record of the `|+̄⟩` ancilla. -/
  x₀ : C.C_Z.dual

namespace SteaneECFaults

variable {C : CSSCode ι} (φ : SteaneECFaults C Φ0 Φp)

/-- The number of faulty locations of a Steane EC branch. -/
def count (A0 : PrepGadget ι Φ0) (Ap : PrepGadget ι Φp) : ℕ :=
  A0.faults φ.anc0 + gateCount φ.gate1Data φ.gate1Anc + hammingNorm φ.flip1 + Ap.faults φ.ancP +
    gateCount φ.gate2Data φ.gate2Anc + hammingNorm φ.flip2 + Symp.weight φ.corr

/-- The `X`-basis record of the `|0̄⟩` ancilla (the phase syndrome record of Table 12.1,
`a_z + e_z + c'_z + f`) for the ancilla frame `a` and the data frame `e`. -/
def recZ (a e : Symp ι F2) : ι → F2 :=
  (φ.z₀ : ι → F2) + Symp.z a + Symp.z e + Symp.z φ.gate1Anc + φ.flip1

/-- The `Z`-basis record of the `|+̄⟩` ancilla (the bit-flip syndrome record of Table 12.1,
`b_x + e_x + a_x + c_x + d'_x + g`) for the ancilla frames `a`, `b` and the data frame `e`. -/
def recX (a b e : Symp ι F2) : ι → F2 :=
  (φ.x₀ : ι → F2) + Symp.x b + (Symp.x e + Symp.x a + Symp.x φ.gate1Data) + Symp.x φ.gate2Anc +
    φ.flip2

/-- The residual error of eq. (12.40), with the ancilla errors `a'` and `b'` of weight at most the
number of preparation faults in place of the ancilla frames. -/
def residual (a' b' : Symp ι F2) : Symp ι F2 :=
  Symp.mk (Symp.x b' + Symp.x φ.gate2Data + Symp.x φ.gate2Anc + φ.flip2 + Symp.x φ.corr)
    (Symp.z a' + Symp.z φ.gate1Data + Symp.z φ.gate1Anc + φ.flip1 + Symp.z b' +
      Symp.z φ.gate2Data + Symp.z φ.corr)

/-- The residual error is supported on the faulty locations. -/
theorem weight_residual_le (a' b' : Symp ι F2) :
    Symp.weight (φ.residual a' b') ≤ Symp.weight a' + Symp.weight b' +
      gateCount φ.gate1Data φ.gate1Anc + gateCount φ.gate2Data φ.gate2Anc +
      hammingNorm φ.flip1 + hammingNorm φ.flip2 + Symp.weight φ.corr := by
  classical
  set U₁ := Symp.support φ.gate1Data ∪ Symp.support φ.gate1Anc
  set U₂ := Symp.support φ.gate2Data ∪ Symp.support φ.gate2Anc
  set F₁ := univ.filter fun i => φ.flip1 i ≠ 0
  set F₂ := univ.filter fun i => φ.flip2 i ≠ 0
  refine (weight_mk_le_card (Symp.support a' ∪ Symp.support b' ∪ U₁ ∪ U₂ ∪ F₁ ∪ F₂ ∪
    Symp.support φ.corr) ?_).trans ?_
  · intro i hi
    simp only [U₁, U₂, F₁, F₂, mem_union, not_or] at hi
    obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, hc, hc'⟩, hd, hd'⟩, hf⟩, hg⟩, hh⟩ := hi
    have ha0 := Symp.notMem_support.1 ha
    have hb0 := Symp.notMem_support.1 hb
    have hc0 := Symp.notMem_support.1 hc
    have hc'0 := Symp.notMem_support.1 hc'
    have hd0 := Symp.notMem_support.1 hd
    have hd'0 := Symp.notMem_support.1 hd'
    have hh0 := Symp.notMem_support.1 hh
    simp [ha0.2, hb0.1, hb0.2, hc0.2, hc'0.2, hd0.1, hd0.2, hd'0.1, hh0.1, hh0.2,
      eq_zero_of_notMem_support hf, eq_zero_of_notMem_support hg]
  · have h1 := card_union_le (Symp.support a' ∪ Symp.support b' ∪ U₁ ∪ U₂ ∪ F₁ ∪ F₂)
      (Symp.support φ.corr)
    have h2 := card_union_le (Symp.support a' ∪ Symp.support b' ∪ U₁ ∪ U₂ ∪ F₁) F₂
    have h3 := card_union_le (Symp.support a' ∪ Symp.support b' ∪ U₁ ∪ U₂) F₁
    have h4 := card_union_le (Symp.support a' ∪ Symp.support b' ∪ U₁) U₂
    have h5 := card_union_le (Symp.support a' ∪ Symp.support b') U₁
    have h6 := card_union_le (Symp.support a') (Symp.support b')
    have e1 : gateCount φ.gate1Data φ.gate1Anc = U₁.card := rfl
    have e2 : gateCount φ.gate2Data φ.gate2Anc = U₂.card := rfl
    have e3 : hammingNorm φ.flip1 = F₁.card := rfl
    have e4 : hammingNorm φ.flip2 = F₂.card := rfl
    have e5 : Symp.weight a' = (Symp.support a').card := rfl
    have e6 : Symp.weight b' = (Symp.support b').card := rfl
    have e7 : Symp.weight φ.corr = (Symp.support φ.corr).card := rfl
    omega

end SteaneECFaults

/-- **The Steane EC gadget** for a CSS code (Gottesman, Section 12.3.1, Figures 12.8–12.9, with
phase correction first as in Table 12.1). Phase correction: an ancilla `|0̄⟩` from `A0`, a
transversal `CNOT` from the ancilla (control) to the data, `X` measurement of the ancilla and the
decoder `δX` for a check matrix `HX` of `C_X^⊥`. Bit-flip correction: an ancilla `|+̄⟩` from `Ap`, a
transversal `CNOT` from the data to the ancilla, `Z` measurement and the decoder `δZ` for a check
matrix `HZ` of `C_Z^⊥`. Finally the Pauli correction `(s_x | s_z)` is applied transversally,
followed by its faults. -/
def steaneEC (C : CSSCode ι) (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2)
    (δX : (ρX → F2) → ι → F2) (δZ : (ρZ → F2) → ι → F2) (A0 : PrepGadget ι Φ0)
    (Ap : PrepGadget ι Φp) : ECGadget ι (SteaneECFaults C Φ0 Φp) where
  out e φ :=
    Symp.mk (Symp.x e + Symp.x (A0.out φ.anc0) + Symp.x φ.gate1Data + Symp.x φ.gate2Data +
        δZ (HZ *ᵥ φ.recX (A0.out φ.anc0) (Ap.out φ.ancP) e))
      (Symp.z e + Symp.z φ.gate1Data + Symp.z (Ap.out φ.ancP) + Symp.z φ.gate2Data +
        δX (HX *ᵥ φ.recZ (A0.out φ.anc0) e)) + φ.corr
  faults φ := φ.count A0 Ap

variable {C : CSSCode ι}

/-- **Theorem 12.5 (Steane EC satisfies ECRP and ECCP).** For every CSS code of distance at least
`2 t + 1`, bounded syndrome decoders `δX`, `δZ` for check matrices of `C_X^⊥` and `C_Z^⊥`, and
ancilla preparation gadgets satisfying PPP and PCP for `|0̄⟩` and `|+̄⟩`, the Steane EC gadget is a
fault-tolerant EC gadget. The output is the input logical state with the residual error of
eq. (12.40), of weight at most the number of faults. -/
theorem steaneEC_isFTEC {HX : Matrix ρX ι F2} {HZ : Matrix ρZ ι F2} {t : ℕ}
    {δX : (ρX → F2) → ι → F2} {δZ : (ρZ → F2) → ι → F2} {A0 : PrepGadget ι Φ0}
    {Ap : PrepGadget ι Φp} (hHX : LinearCode.ofCheck HX = C.C_X.dual)
    (hHZ : LinearCode.ofCheck HZ = C.C_Z.dual) (hd : C.toStabCode.DistGE (2 * t + 1))
    (hδX : IsWordDecoder HX t δX) (hδZ : IsWordDecoder HZ t δZ)
    (h0P : A0.IsPPP C.toStabCode.hat t) (h0C : A0.IsPCP (zeroHat C) t)
    (hpP : Ap.IsPPP C.toStabCode.hat t) (hpC : Ap.IsPCP (plusHat C) t) :
    (steaneEC C HX HZ δX δZ A0 Ap).IsFTEC C.toStabCode.hat t := by
  have hdV := StabCode.distGE_iff_frame.1 hd
  -- the ancillas are at most as many errors away from their targets as they have faults
  have hanc : ∀ φ : SteaneECFaults C Φ0 Φp, φ.count A0 Ap ≤ t →
      ∃ a' b' : Symp ι F2, Symp.weight a' ≤ A0.faults φ.anc0 ∧
        Symp.weight b' ≤ Ap.faults φ.ancP ∧ A0.out φ.anc0 + a' ∈ zeroHat C ∧
        Ap.out φ.ancP + b' ∈ plusHat C := by
    intro φ hφ
    unfold SteaneECFaults.count at hφ
    obtain ⟨a', ha', hma⟩ := A0.decodes_of_isPPP_of_isPCP C.toStabCode.hat_le_dual
      (hat_le_zeroHat C) (zeroHat_le_dual C) hdV h0P h0C φ.anc0 (by omega)
    obtain ⟨b', hb', hmb⟩ := Ap.decodes_of_isPPP_of_isPCP C.toStabCode.hat_le_dual
      (hat_le_plusHat C) (plusHat_le_dual C) hdV hpP hpC φ.ancP (by omega)
    rw [add_zero] at hma hmb
    exact ⟨a', b', ha', hb', hma, hmb⟩
  have hres : ∀ (φ : SteaneECFaults C Φ0 Φp) (a' b' : Symp ι F2),
      Symp.weight a' ≤ A0.faults φ.anc0 → Symp.weight b' ≤ Ap.faults φ.ancP →
      Symp.weight (φ.residual a' b') ≤ φ.count A0 Ap := by
    intro φ a' b' ha' hb'
    have := φ.weight_residual_le a' b'
    unfold SteaneECFaults.count
    omega
  refine ⟨fun e φ hφ => ?_, fun r e l φ hl hdec hrs => ?_⟩
  · -- ECRP
    change φ.count A0 Ap ≤ t at hφ
    obtain ⟨a', b', ha', hb', hma, hmb⟩ := hanc φ hφ
    refine ⟨φ.residual a' b', hres φ a' b' ha' hb', ?_⟩
    dsimp only [steaneEC]
    set a := A0.out φ.anc0
    set b := Ap.out φ.ancP
    have hsx : δZ (HZ *ᵥ φ.recX a b e) + φ.recX a b e ∈ C.C_Z.dual := by
      rw [← hHZ, LinearCode.mem_ofCheck, Matrix.mulVec_add, hδZ.matching, ZModModule.add_self]
    have hsz : δX (HX *ᵥ φ.recZ a e) + φ.recZ a e ∈ C.C_X.dual := by
      rw [← hHX, LinearCode.mem_ofCheck, Matrix.mulVec_add, hδX.matching, ZModModule.add_self]
    generalize δZ (HZ *ᵥ φ.recX a b e) = sx at hsx ⊢
    generalize δX (HX *ᵥ φ.recZ a e) = sz at hsz ⊢
    rw [CSSCode.mem_dual_hat_toStabCode]
    constructor
    · convert C.C_Z.dual.add_mem (C.C_Z.dual.add_mem hsx φ.x₀.property) (mem_plusHat.1 hmb).1
        using 1
      simp only [SteaneECFaults.residual, SteaneECFaults.recX, map_add, Symp.x_mk]
      f2_abel
    · convert C.C_X.dual.add_mem (C.C_X.dual.add_mem (C.C_X.dual.add_mem hsz φ.z₀.property)
        (mem_zeroHat.1 hma).2) (C.C_Z_le_C_X_dual (mem_plusHat.1 hmb).2) using 1
      simp only [SteaneECFaults.residual, SteaneECFaults.recZ, map_add, Symp.z_mk]
      f2_abel
  · -- ECCP
    change r + φ.count A0 Ap ≤ t at hrs
    obtain ⟨a', b', ha', hb', hma, hmb⟩ := hanc φ (by omega)
    obtain ⟨f, hf, hm⟩ := hdec
    refine ⟨φ.residual a' b', le_trans (hres φ a' b' ha' hb') (by omega), ?_⟩
    have hcnt := hrs
    unfold SteaneECFaults.count at hcnt
    have hl' := CSSCode.mem_dual_hat_toStabCode.1 hl
    have hm' := CSSCode.mem_hat_toStabCode.1 hm
    have hgA1 := weight_le_gateCount_right φ.gate1Data φ.gate1Anc
    have hgD1 := weight_le_gateCount_left φ.gate1Data φ.gate1Anc
    have hgA2 := weight_le_gateCount_right φ.gate2Data φ.gate2Anc
    dsimp only [steaneEC]
    set a := A0.out φ.anc0
    set b := Ap.out φ.ancP
    -- bit-flip syndrome: the record is a word of `C_Z^⊥` plus at most `t` flips
    have hκx : φ.recX a b e + δZ (HZ *ᵥ φ.recX a b e) +
        ((φ.x₀ : ι → F2) + Symp.x (b + b') + Symp.x l + Symp.x (e + f + l) + Symp.x (a + a')) ∈
          C.C_X := by
      have hrec : φ.recX a b e =
          ((φ.x₀ : ι → F2) + Symp.x (b + b') + Symp.x l + Symp.x (e + f + l) + Symp.x (a + a')) +
            (Symp.x f + Symp.x a' + Symp.x φ.gate1Data + Symp.x b' + Symp.x φ.gate2Anc +
              φ.flip2) := by
        simp only [SteaneECFaults.recX, map_add]
        f2_abel
      have hc : (φ.x₀ : ι → F2) + Symp.x (b + b') + Symp.x l + Symp.x (e + f + l) +
          Symp.x (a + a') ∈ C.C_Z.dual :=
        C.C_Z.dual.add_mem (C.C_Z.dual.add_mem (C.C_Z.dual.add_mem (C.C_Z.dual.add_mem φ.x₀.property
          (mem_plusHat.1 hmb).1) hl'.1) (C.orth hm'.1)) (C.orth (mem_zeroHat.1 hma).1)
      have hw : hammingNorm (Symp.x f + Symp.x a' + Symp.x φ.gate1Data + Symp.x b' +
          Symp.x φ.gate2Anc + φ.flip2) ≤ t := by
        have := hammingNorm_add_le (Symp.x f + Symp.x a' + Symp.x φ.gate1Data + Symp.x b' +
          Symp.x φ.gate2Anc) φ.flip2
        have := hammingNorm_add_le (Symp.x f + Symp.x a' + Symp.x φ.gate1Data + Symp.x b')
          (Symp.x φ.gate2Anc)
        have := hammingNorm_add_le (Symp.x f + Symp.x a' + Symp.x φ.gate1Data) (Symp.x b')
        have := hammingNorm_add_le (Symp.x f + Symp.x a') (Symp.x φ.gate1Data)
        have := hammingNorm_add_le (Symp.x f) (Symp.x a')
        have := hammingNorm_x_le_weight f
        have := hammingNorm_x_le_weight a'
        have := hammingNorm_x_le_weight b'
        have := hammingNorm_x_le_weight φ.gate1Data
        have := hammingNorm_x_le_weight φ.gate2Anc
        omega
      have h := correct_add_mem hHZ (CSSCode.distGE_toStabCode_iff.1 hd).1 hδZ hc hw
      rwa [← hrec, correct] at h
    -- phase syndrome: the record is a word of `C_X^⊥` plus at most `t` flips
    have hκz : φ.recZ a e + δX (HX *ᵥ φ.recZ a e) +
        ((φ.z₀ : ι → F2) + Symp.z (a + a') + Symp.z l + Symp.z (e + f + l)) ∈ C.C_Z := by
      have hrec : φ.recZ a e =
          ((φ.z₀ : ι → F2) + Symp.z (a + a') + Symp.z l + Symp.z (e + f + l)) +
            (Symp.z a' + Symp.z f + Symp.z φ.gate1Anc + φ.flip1) := by
        simp only [SteaneECFaults.recZ, map_add]
        f2_abel
      have hc : (φ.z₀ : ι → F2) + Symp.z (a + a') + Symp.z l + Symp.z (e + f + l) ∈
          C.C_X.dual :=
        C.C_X.dual.add_mem (C.C_X.dual.add_mem (C.C_X.dual.add_mem φ.z₀.property
          (mem_zeroHat.1 hma).2) hl'.2) (C.C_Z_le_C_X_dual hm'.2)
      have hw : hammingNorm (Symp.z a' + Symp.z f + Symp.z φ.gate1Anc + φ.flip1) ≤ t := by
        have := hammingNorm_add_le (Symp.z a' + Symp.z f + Symp.z φ.gate1Anc) φ.flip1
        have := hammingNorm_add_le (Symp.z a' + Symp.z f) (Symp.z φ.gate1Anc)
        have := hammingNorm_add_le (Symp.z a') (Symp.z f)
        have := hammingNorm_z_le_weight f
        have := hammingNorm_z_le_weight a'
        have := hammingNorm_z_le_weight φ.gate1Anc
        omega
      have h := correct_add_mem hHX (CSSCode.distGE_toStabCode_iff.1 hd).2 hδX hc hw
      rwa [← hrec, correct] at h
    generalize δZ (HZ *ᵥ φ.recX a b e) = sx at hκx ⊢
    generalize δX (HX *ᵥ φ.recZ a e) = sz at hκz ⊢
    rw [CSSCode.mem_hat_toStabCode]
    constructor
    · convert C.C_X.add_mem (C.C_X.add_mem hκx hm'.1) (mem_zeroHat.1 hma).1 using 1
      simp only [SteaneECFaults.residual, SteaneECFaults.recX, map_add, Symp.x_mk]
      f2_abel
    · convert C.C_Z.add_mem (C.C_Z.add_mem hκz hm'.2) (mem_plusHat.1 hmb).2 using 1
      simp only [SteaneECFaults.residual, SteaneECFaults.recZ, map_add, Symp.z_mk]
      f2_abel

end SteaneEC

/-! ### Knill error correction with code conversion -/

section KnillConv

variable {ι ι₂ κ Φb : Type*} [Fintype ι] [Fintype ι₂] {V : Submodule F2 (Symp ι F2)}
  {V₂ : Submodule F2 (Symp ι₂ F2)}

/-- **A logical correspondence between two stabilizer codes** with stabilizer spaces `V` (on the
qubits `ι`) and `V₂` (on the qubits `ι₂`): a linear map of Pauli frames sending the normalizer of
the first code into the normalizer of the second and its stabilizer into the stabilizer. It
identifies the logical Pauli operators of the two codes; for two copies of one code the identity
is one (`LogicalMap.id`). -/
structure LogicalMap (V : Submodule F2 (Symp ι F2)) (V₂ : Submodule F2 (Symp ι₂ F2)) where
  /-- The map of Pauli frames. -/
  toLin : Symp ι F2 →ₗ[F2] Symp ι₂ F2
  /-- Logical operators go to logical operators. -/
  map_dual : ∀ u ∈ Symp.dual V, toLin u ∈ Symp.dual V₂
  /-- Stabilizers go to stabilizers. -/
  map_stab : ∀ u ∈ V, toLin u ∈ V₂

/-- The identity correspondence between two copies of one code. -/
def LogicalMap.id (V : Submodule F2 (Symp ι F2)) : LogicalMap V V where
  toLin := LinearMap.id
  map_dual _ h := h
  map_stab _ h := h

/-- **The stabilizer space of the encoded Bell pair across two codes** `∑_j |j̄⟩_1 |λ(j)⟩_2`:
pairs `(u, w)` of normalizer elements of the two codes with `λ u + w` in the stabilizer of the
second code. For `λ = id` it is `PauliFrame.bellHat V`. -/
def bellHat₂ (L : LogicalMap V V₂) : Submodule F2 (Symp ι F2 × Symp ι₂ F2) where
  carrier := {p | p.1 ∈ Symp.dual V ∧ p.2 ∈ Symp.dual V₂ ∧ L.toLin p.1 + p.2 ∈ V₂}
  add_mem' {p q} hp hq := by
    refine ⟨(Symp.dual V).add_mem hp.1 hq.1, (Symp.dual V₂).add_mem hp.2.1 hq.2.1, ?_⟩
    have e : L.toLin (p + q).1 + (p + q).2 = (L.toLin p.1 + p.2) + (L.toLin q.1 + q.2) := by
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      f2_abel
    rw [e]
    exact V₂.add_mem hp.2.2 hq.2.2
  zero_mem' := ⟨(Symp.dual V).zero_mem, (Symp.dual V₂).zero_mem, by simp⟩
  smul_mem' c p hp := by
    refine ⟨(Symp.dual V).smul_mem c hp.1, (Symp.dual V₂).smul_mem c hp.2.1, ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, ← smul_add]
    exact V₂.smul_mem c hp.2.2

/-- A preparation gadget for two blocks of two codes in the Pauli-frame model. -/
structure TwoCodePrepGadget (ι ι₂ Φ : Type*) [Fintype ι] [Fintype ι₂] where
  /-- The Pauli frames of the two output blocks. -/
  out : Φ → Symp ι F2 × Symp ι₂ F2
  /-- The number of faulty locations. -/
  faults : Φ → ℕ

/-- PPP for a two-code preparation gadget: each output block passes the `s`-filter of its
code. -/
def TwoCodePrepGadget.IsPPP (G : TwoCodePrepGadget ι ι₂ Φb) (V : Submodule F2 (Symp ι F2))
    (V₂ : Submodule F2 (Symp ι₂ F2)) (t : ℕ) : Prop :=
  ∀ φ, G.faults φ ≤ t →
    PassesFilter V (G.faults φ) (G.out φ).1 ∧ PassesFilter V₂ (G.faults φ) (G.out φ).2

/-- PCP for a two-code preparation gadget with target stabilizer space `T`. -/
def TwoCodePrepGadget.IsPCP (G : TwoCodePrepGadget ι ι₂ Φb)
    (T : Submodule F2 (Symp ι F2 × Symp ι₂ F2)) (t : ℕ) : Prop :=
  ∀ φ, G.faults φ ≤ t → ∃ f₁ : Symp ι F2, ∃ f₂ : Symp ι₂ F2, Symp.weight f₁ ≤ t ∧
    Symp.weight f₂ ≤ t ∧ ((G.out φ).1 + f₁, (G.out φ).2 + f₂) ∈ T

/-- PPP and PCP for a Bell-pair preparation across two codes of distance at least `2 t + 1`:
with `s ≤ t` faults each block carries at most `s` errors away from the encoded Bell pair. -/
theorem TwoCodePrepGadget.exists_bellHat₂ {G : TwoCodePrepGadget ι ι₂ Φb} {t : ℕ}
    {L : LogicalMap V V₂} (hd : DistGE V (2 * t + 1)) (hd₂ : DistGE V₂ (2 * t + 1))
    (hP : G.IsPPP V V₂ t) (hC : G.IsPCP (bellHat₂ L) t) (φ : Φb) (hφ : G.faults φ ≤ t) :
    ∃ f₁ : Symp ι F2, ∃ f₂ : Symp ι₂ F2, Symp.weight f₁ ≤ G.faults φ ∧
      Symp.weight f₂ ≤ G.faults φ ∧ ((G.out φ).1 + f₁, (G.out φ).2 + f₂) ∈ bellHat₂ L := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hb⟩ := hC φ hφ
  obtain ⟨⟨g₁, hg₁, hm₁⟩, ⟨g₂, hg₂, hm₂⟩⟩ := hP φ hφ
  have h₁ : f₁ + g₁ ∈ V := by
    refine hd _ ?_ (lt_of_le_of_lt ((Symp.weight_add_le _ _).trans (Nat.add_le_add hf₁ hg₁))
      (by omega))
    have : f₁ + g₁ = ((G.out φ).1 + f₁) + ((G.out φ).1 + g₁) := by f2_abel
    rw [this]
    exact (Symp.dual V).add_mem hb.1 hm₁
  have h₂ : f₂ + g₂ ∈ V₂ := by
    refine hd₂ _ ?_ (lt_of_le_of_lt ((Symp.weight_add_le _ _).trans (Nat.add_le_add hf₂ hg₂))
      (by omega))
    have : f₂ + g₂ = ((G.out φ).2 + f₂) + ((G.out φ).2 + g₂) := by f2_abel
    rw [this]
    exact (Symp.dual V₂).add_mem hb.2.1 hm₂
  refine ⟨g₁, g₂, hg₁, hg₂, hm₁, hm₂, ?_⟩
  have : L.toLin ((G.out φ).1 + g₁) + ((G.out φ).2 + g₂) =
      (L.toLin ((G.out φ).1 + f₁) + ((G.out φ).2 + f₂)) + L.toLin (f₁ + g₁) + (f₂ + g₂) := by
    simp only [map_add]
    f2_abel
  change L.toLin ((G.out φ).1 + g₁) + ((G.out φ).2 + g₂) ∈ V₂
  rw [this]
  exact V₂.add_mem (V₂.add_mem hb.2.2 (L.map_stab _ h₁)) h₂

/-- A code-conversion gadget in the Pauli-frame model: a gadget from a block of one code (qubits
`ι`) to a block of another code (qubits `ι₂`). -/
structure ConvGadget (ι ι₂ Φ : Type*) [Fintype ι] [Fintype ι₂] where
  /-- The Pauli frame of the output block as a function of the input frame. -/
  out : Symp ι F2 → Φ → Symp ι₂ F2
  /-- The number of faulty locations. -/
  faults : Φ → ℕ

/-- **A fault-tolerant error-correcting code conversion** (Definitions 10.17–10.18 for a gadget
changing the code along the logical correspondence `L`): with `s ≤ t` faults the output passes
the `s`-filter of the second code (ECRP), and an input at most `r` errors away from the logical
frame `l`, `r + s ≤ t`, gives an output that decodes to `L l` in the second code (ECCP). -/
structure ConvGadget.IsFTConv {Φ : Type*} (G : ConvGadget ι ι₂ Φ) (V : Submodule F2 (Symp ι F2))
    (V₂ : Submodule F2 (Symp ι₂ F2)) (L : LogicalMap V V₂) (t : ℕ) : Prop where
  ecrp : ∀ (e : Symp ι F2) (φ : Φ), G.faults φ ≤ t → PassesFilter V₂ (G.faults φ) (G.out e φ)
  eccp : ∀ (r : ℕ) (e l : Symp ι F2) (φ : Φ), l ∈ Symp.dual V → Decodes V r e l →
    r + G.faults φ ≤ t → Decodes V₂ t (G.out e φ) (L.toLin l)

/-- The branch of a Knill code-conversion gadget: the branch of the Bell-pair preparation, the
faults of the transversal Bell measurement, the faults on the output block during the
correction, and the ideal Bell record. -/
structure KnillConvFaults (V : Submodule F2 (Symp ι F2)) (ι₂ Φb : Type*) where
  /-- The branch of the Bell-pair preparation. -/
  bell : Φb
  /-- The faults of the transversal Bell measurement. -/
  meas : BellFaults ι
  /-- The faults on the output block during the correction. -/
  corr : Symp ι₂ F2
  /-- The ideal Bell record. -/
  ρ₀ : Symp.dual V

variable [DecidableEq ι]

/-- **Knill error correction with code conversion** (Gottesman, Section 12.4.1, footnote): the
data, encoded in the first code, is teleported into the second block of an encoded Bell pair
whose second block is encoded in the second code. The Bell record is decoded in the first code
and the corrected record, a logical operator of the first code, is applied to the output block as
the corresponding logical operator `L (·)` of the second code. -/
def knillConv (V : Submodule F2 (Symp ι F2)) (M : κ → Symp ι F2) (δ : (κ → F2) → Symp ι F2)
    (L : LogicalMap V V₂) (Gb : TwoCodePrepGadget ι ι₂ Φb) :
    ConvGadget ι ι₂ (KnillConvFaults V ι₂ Φb) where
  out e φ :=
    (Gb.out φ.bell).2 +
      L.toLin (((φ.ρ₀ : Symp ι F2) + bellRecord e (Gb.out φ.bell).1 φ.meas) +
        δ (syn M ((φ.ρ₀ : Symp ι F2) + bellRecord e (Gb.out φ.bell).1 φ.meas))) +
      L.toLin ((φ.ρ₀ : Symp ι F2) + δ (syn M φ.ρ₀)) + φ.corr
  faults φ := Gb.faults φ.bell + φ.meas.count + Symp.weight φ.corr

/-- **The Bell record is decoded correctly.** Let the data decode to the logical frame `l` with
at most `r` errors and the first ancilla block to `a + f₁` with `s` errors, and let the
transversal Bell measurement have the faults `g`. If `r + s + g.count ≤ t`, the corrected Bell
record is the logical record `ρ₀ + l + (a + f₁)`, up to the stabilizer. -/
theorem IsSympDecoder.bellRecord_mem {M : κ → Symp ι F2} {t : ℕ}
    {δ : (κ → F2) → Symp ι F2} {V : Submodule F2 (Symp ι F2)} (hδ : IsSympDecoder M t δ)
    (hV : V ≤ Symp.dual V) (hM : Submodule.span F2 (Set.range M) = V)
    (hd : DistGE V (2 * t + 1)) {r s : ℕ} {e l a f₁ ρ₀ : Symp ι F2} (hl : l ∈ Symp.dual V)
    (hdec : Decodes V r e l) (hf₁ : Symp.weight f₁ ≤ s) (ha : a + f₁ ∈ Symp.dual V)
    (hρ₀ : ρ₀ ∈ Symp.dual V) (g : BellFaults ι) (hrs : r + s + g.count ≤ t) :
    ρ₀ + bellRecord e a g + δ (syn M (ρ₀ + bellRecord e a g)) + (ρ₀ + l + (a + f₁)) ∈ V := by
  obtain ⟨f, hf, hm⟩ := hdec
  have hgb := weight_bellFaults_le g
  unfold bellRecord
  generalize Symp.mk (Symp.x g.gateAnc + g.flipX) (Symp.z g.gateData + g.flipZ) = gb at hgb ⊢
  have hn : ρ₀ + l + (e + f + l) + (a + f₁) ∈ Symp.dual V :=
    (Symp.dual V).add_mem ((Symp.dual V).add_mem ((Symp.dual V).add_mem hρ₀ hl) (hV hm)) ha
  have hrec : ρ₀ + (e + a + gb) = (ρ₀ + l + (e + f + l) + (a + f₁)) + (f + f₁ + gb) := by
    f2_abel
  have hw : Symp.weight (f + f₁ + gb) ≤ t := by
    have := Symp.weight_add_le (f + f₁) gb
    have := Symp.weight_add_le f f₁
    omega
  have hcorr := hδ.add_mem hM hd hw
  rw [hrec, syn_add, syn_eq_zero_of_mem_dual (generators_mem hM) hn, zero_add]
  generalize δ (syn M (f + f₁ + gb)) = D at hcorr ⊢
  rw [show ρ₀ + l + (e + f + l) + (a + f₁) + (f + f₁ + gb) + D + (ρ₀ + l + (a + f₁)) =
    (e + f + l) + ((f + f₁ + gb) + D) by f2_abel]
  exact V.add_mem hm hcorr

/-- **Knill EC converts codes fault-tolerantly** (Gottesman, Section 12.4.1, footnote; Theorem
12.6 for two codes). Let the generators `M` span the stabilizer space `V` of a code of distance at
least `2 t + 1`, `δ` a syndrome decoder, `V₂` the stabilizer space of a second code of distance at
least `2 t + 1`, `L` a logical correspondence, and let the Bell-pair preparation across the two
codes satisfy PPP and PCP. Then Knill EC with the second Bell block in the second code is a
fault-tolerant error-correcting code conversion along `L`. -/
theorem knillConv_isFTConv {M : κ → Symp ι F2} {t : ℕ} {δ : (κ → F2) → Symp ι F2}
    {L : LogicalMap V V₂} {Gb : TwoCodePrepGadget ι ι₂ Φb} (hV : V ≤ Symp.dual V)
    (hM : Submodule.span F2 (Set.range M) = V) (hd : DistGE V (2 * t + 1))
    (hd₂ : DistGE V₂ (2 * t + 1)) (hδ : IsSympDecoder M t δ) (hGP : Gb.IsPPP V V₂ t)
    (hGC : Gb.IsPCP (bellHat₂ L) t) : (knillConv V M δ L Gb).IsFTConv V V₂ L t := by
  have hρ : ∀ ρ₀ : Symp.dual V, (ρ₀ : Symp ι F2) + δ (syn M ρ₀) ∈ Symp.dual V := by
    intro ρ₀
    rw [syn_eq_zero_of_mem_dual (generators_mem hM) ρ₀.property]
    exact (Symp.dual V).add_mem ρ₀.property (hV (hδ.zero_mem hM hd))
  refine ⟨fun e φ hφ => ?_, fun r e l φ hl hdec hrs => ?_⟩
  · -- ECRP
    change Gb.faults φ.bell + φ.meas.count + Symp.weight φ.corr ≤ t at hφ
    obtain ⟨f₁, f₂, hf₁, hf₂, hb⟩ := Gb.exists_bellHat₂ hd hd₂ hGP hGC φ.bell (by omega)
    refine ⟨f₂ + φ.corr, ?_, ?_⟩
    · have := Symp.weight_add_le f₂ φ.corr
      change Symp.weight (f₂ + φ.corr) ≤ Gb.faults φ.bell + φ.meas.count + Symp.weight φ.corr
      omega
    · change (Gb.out φ.bell).2 +
        L.toLin (((φ.ρ₀ : Symp ι F2) + bellRecord e (Gb.out φ.bell).1 φ.meas) +
          δ (syn M ((φ.ρ₀ : Symp ι F2) + bellRecord e (Gb.out φ.bell).1 φ.meas))) +
        L.toLin ((φ.ρ₀ : Symp ι F2) + δ (syn M φ.ρ₀)) + φ.corr + (f₂ + φ.corr) ∈ Symp.dual V₂
      generalize (φ.ρ₀ : Symp ι F2) + bellRecord e (Gb.out φ.bell).1 φ.meas = R
      have h1 := L.map_dual _ (hδ.add_mem_dual hM R)
      have h2 := L.map_dual _ (hρ φ.ρ₀)
      generalize L.toLin (R + δ (syn M R)) = D at h1 ⊢
      generalize L.toLin ((φ.ρ₀ : Symp ι F2) + δ (syn M φ.ρ₀)) = D₀ at h2 ⊢
      have : (Gb.out φ.bell).2 + D + D₀ + φ.corr + (f₂ + φ.corr) =
          ((Gb.out φ.bell).2 + f₂) + D + D₀ := by f2_abel
      rw [this]
      exact (Symp.dual V₂).add_mem ((Symp.dual V₂).add_mem hb.2.1 h1) h2
  · -- ECCP
    change r + (Gb.faults φ.bell + φ.meas.count + Symp.weight φ.corr) ≤ t at hrs
    obtain ⟨f₁, f₂, hf₁, hf₂, hb⟩ := Gb.exists_bellHat₂ hd hd₂ hGP hGC φ.bell (by omega)
    obtain ⟨hb₁, -, hb₁₂⟩ := hb
    have hrec := hδ.bellRecord_mem hV hM hd hl hdec hf₁ hb₁ φ.ρ₀.property φ.meas (by omega)
    have hδ0 := hδ.zero_mem hM hd
    refine ⟨f₂ + φ.corr, (Symp.weight_add_le _ _).trans (by omega), ?_⟩
    dsimp only [knillConv]
    rw [syn_eq_zero_of_mem_dual (generators_mem hM) φ.ρ₀.property]
    generalize (φ.ρ₀ : Symp ι F2) + bellRecord e (Gb.out φ.bell).1 φ.meas +
      δ (syn M ((φ.ρ₀ : Symp ι F2) + bellRecord e (Gb.out φ.bell).1 φ.meas)) = R at hrec ⊢
    have key : (Gb.out φ.bell).2 + L.toLin R + L.toLin ((φ.ρ₀ : Symp ι F2) + δ 0) + φ.corr +
        (f₂ + φ.corr) + L.toLin l =
        (L.toLin ((Gb.out φ.bell).1 + f₁) + ((Gb.out φ.bell).2 + f₂)) +
          L.toLin (R + ((φ.ρ₀ : Symp ι F2) + l + ((Gb.out φ.bell).1 + f₁)) + δ 0) := by
      simp only [map_add]
      f2_abel
    rw [key]
    exact V₂.add_mem hb₁₂ (L.map_stab _ (V.add_mem hrec hδ0))

end KnillConv

/-! ### Theorem 12.6: Knill error correction -/

section KnillEC

variable {ι κ Φb : Type*} [Fintype ι] [DecidableEq ι] {V : Submodule F2 (Symp ι F2)}

/-- A preparation gadget for two code blocks in the Pauli-frame model (Definition 10.12 for a
two-block state such as the encoded Bell pair). -/
structure TwoPrepGadget (ι Φ : Type*) [Fintype ι] where
  /-- The Pauli frames of the two output blocks. -/
  out : Φ → Symp ι F2 × Symp ι F2
  /-- The number of faulty locations. -/
  faults : Φ → ℕ

/-- The stabilizer space of the encoded logical Bell pair `∑_j |j̄⟩|j̄⟩` on two blocks of the code
with stabilizer space `V`: pairs `(u, v)` of normalizer elements that agree modulo `V`. It
contains `M ⊗ I` and `I ⊗ M` for every stabilizer `M` and `L ⊗ L` for every logical Pauli `L`
(compare `Gadget.knillBellStab`). -/
def bellHat (V : Submodule F2 (Symp ι F2)) : Submodule F2 (Symp ι F2 × Symp ι F2) where
  carrier := {p | p.1 ∈ Symp.dual V ∧ p.2 ∈ Symp.dual V ∧ p.1 + p.2 ∈ V}
  add_mem' {p q} hp hq := by
    refine ⟨(Symp.dual V).add_mem hp.1 hq.1, (Symp.dual V).add_mem hp.2.1 hq.2.1, ?_⟩
    have h := V.add_mem hp.2.2 hq.2.2
    have e : (p + q).1 + (p + q).2 = p.1 + p.2 + (q.1 + q.2) := by
      simp only [Prod.fst_add, Prod.snd_add]
      f2_abel
    rw [e]
    exact h
  zero_mem' := ⟨(Symp.dual V).zero_mem, (Symp.dual V).zero_mem, by simp⟩
  smul_mem' c p hp := by
    refine ⟨(Symp.dual V).smul_mem c hp.1, (Symp.dual V).smul_mem c hp.2.1, ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, ← smul_add]
    exact V.smul_mem c hp.2.2

/-- PPP for a two-block preparation gadget: each output block passes the `s`-filter. -/
def TwoPrepGadget.IsPPP (G : TwoPrepGadget ι Φb) (V : Submodule F2 (Symp ι F2)) (t : ℕ) :
    Prop :=
  ∀ φ, G.faults φ ≤ t →
    PassesFilter V (G.faults φ) (G.out φ).1 ∧ PassesFilter V (G.faults φ) (G.out φ).2

/-- PCP for a two-block preparation gadget with target stabilizer space `T`: after decoding each
block within the correction radius, the state is the target. -/
def TwoPrepGadget.IsPCP (G : TwoPrepGadget ι Φb) (T : Submodule F2 (Symp ι F2 × Symp ι F2))
    (t : ℕ) : Prop :=
  ∀ φ, G.faults φ ≤ t → ∃ f₁ f₂ : Symp ι F2, Symp.weight f₁ ≤ t ∧ Symp.weight f₂ ≤ t ∧
    ((G.out φ).1 + f₁, (G.out φ).2 + f₂) ∈ T

omit [DecidableEq ι] in
/-- PPP and PCP for a Bell-pair preparation: with `s ≤ t` faults each block carries at most `s`
errors away from the encoded Bell pair. -/
theorem TwoPrepGadget.exists_bellHat {G : TwoPrepGadget ι Φb} {t : ℕ} (hd : DistGE V (2 * t + 1))
    (hP : G.IsPPP V t) (hC : G.IsPCP (bellHat V) t) (φ : Φb) (hφ : G.faults φ ≤ t) :
    ∃ f₁ f₂ : Symp ι F2, Symp.weight f₁ ≤ G.faults φ ∧ Symp.weight f₂ ≤ G.faults φ ∧
      ((G.out φ).1 + f₁, (G.out φ).2 + f₂) ∈ bellHat V :=
  TwoCodePrepGadget.exists_bellHat₂ (G := ⟨G.out, G.faults⟩) (L := .id V) hd hd hP hC φ hφ

/-- The branch of a Knill EC gadget: the branch of the Bell-pair preparation, the faults of the
transversal Bell measurement of the data and the first ancilla block, the faults of the logical
Pauli correction (and the waiting) on the second ancilla block, and the ideal Bell record
`ρ₀ ∈ N(S)` (an ideal Bell record of a codeword and half an encoded Bell pair has trivial
syndrome). -/
structure KnillECFaults (V : Submodule F2 (Symp ι F2)) (Φb : Type*) where
  /-- The branch of the Bell-pair preparation. -/
  bell : Φb
  /-- The faults of the transversal Bell measurement. -/
  meas : BellFaults ι
  /-- The faults on the output block during the correction. -/
  corr : Symp ι F2
  /-- The ideal Bell record. -/
  ρ₀ : Symp.dual V

/-- **The Knill EC gadget** (Gottesman, Section 12.4.1, Figure 12.13): the data is teleported
into the second block of an encoded Bell pair. The Bell record `ρ₀ + bellRecord …` is decoded
with the generators `M` and the decoder `δ`, and the corrected record is applied to the second
block as a Pauli frame correction. The output frame is the second ancilla frame, plus the applied
correction, plus the correction of the ideal run (`ρ₀ + δ (syn M ρ₀)`), plus the correction faults:
by the teleportation identity (`Gadget.knillEC_logical_teleportation`,
`Gadget.knillEC_frame_update_correct`), an error on the measured blocks changes the Bell record
by the same Pauli frame. -/
def knillEC (V : Submodule F2 (Symp ι F2)) (M : κ → Symp ι F2) (δ : (κ → F2) → Symp ι F2)
    (Gb : TwoPrepGadget ι Φb) : ECGadget ι (KnillECFaults V Φb) where
  out e φ :=
    (Gb.out φ.bell).2 +
      (((φ.ρ₀ : Symp ι F2) + bellRecord e (Gb.out φ.bell).1 φ.meas) +
        δ (syn M ((φ.ρ₀ : Symp ι F2) + bellRecord e (Gb.out φ.bell).1 φ.meas))) +
      ((φ.ρ₀ : Symp ι F2) + δ (syn M φ.ρ₀)) + φ.corr
  faults φ := Gb.faults φ.bell + φ.meas.count + Symp.weight φ.corr

/-- **Theorem 12.6 (Knill EC satisfies ECRP and ECCP).** Let the generators `M` span the
stabilizer space `V` of a code of distance at least `2 t + 1`, let `δ` be a syndrome decoder, and
let the Bell-pair preparation satisfy PPP and PCP for the encoded Bell pair. Then Knill EC is a
fault-tolerant EC gadget: its output carries at most the `s₁` errors of the second ancilla block
plus the `s₃` correction faults (ECRP), and, when `r + s ≤ t`, the decoded output is the decoded
input (ECCP). -/
theorem knillEC_isFTEC {M : κ → Symp ι F2} {t : ℕ} {δ : (κ → F2) → Symp ι F2}
    {Gb : TwoPrepGadget ι Φb} (hV : V ≤ Symp.dual V)
    (hM : Submodule.span F2 (Set.range M) = V) (hd : DistGE V (2 * t + 1))
    (hδ : IsSympDecoder M t δ) (hGP : Gb.IsPPP V t) (hGC : Gb.IsPCP (bellHat V) t) :
    (knillEC V M δ Gb).IsFTEC V t :=
  have h := knillConv_isFTConv (L := .id V) (Gb := ⟨Gb.out, Gb.faults⟩) hV hM hd hd hδ hGP hGC
  ⟨fun e φ => h.ecrp e ⟨φ.bell, φ.meas, φ.corr, φ.ρ₀⟩,
    fun r e l φ => h.eccp r e l ⟨φ.bell, φ.meas, φ.corr, φ.ρ₀⟩⟩

end KnillEC

/-! ### Instances: the hypotheses can be met for every code -/

section Instances

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem push_id (v : Symp ι F2) : push id v = v := by
  apply Symp.ext_xz <;> funext i
  · rw [x_push]
    simp only [id_eq, Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton]
  · rw [z_push]
    simp only [id_eq, Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton]

/-- The cat-state measurement of a Pauli `M` with one cat qubit per data qubit: cat qubit `i`
controls the component of `M` on data qubit `i` (the identity off the support of `M`). -/
def CatCircuit.full (M : Symp ι F2) : CatCircuit ι ι where
  pos := id
  pos_injective := Function.injective_id
  ctrl := M

theorem CatCircuit.full_pauli (M : Symp ι F2) : (CatCircuit.full M).pauli = M :=
  push_id M

/-- The ideal preparation of a two-block state followed by an arbitrary Pauli error on each
block, with faults the qubits it acts on. -/
def TwoPrepGadget.idealWithError (ι : Type*) [Fintype ι] :
    TwoPrepGadget ι (Symp ι F2 × Symp ι F2) where
  out φ := φ
  faults φ := Symp.weight φ.1 + Symp.weight φ.2

omit [DecidableEq ι] in
theorem TwoPrepGadget.idealWithError_isPPP (V : Submodule F2 (Symp ι F2)) (t : ℕ) :
    (TwoPrepGadget.idealWithError ι).IsPPP V t := by
  intro φ _
  refine ⟨⟨φ.1, Nat.le_add_right _ _, ?_⟩, ⟨φ.2, Nat.le_add_left _ _, ?_⟩⟩
  · change φ.1 + φ.1 ∈ Symp.dual V
    rw [ZModModule.add_self]
    exact (Symp.dual V).zero_mem
  · change φ.2 + φ.2 ∈ Symp.dual V
    rw [ZModModule.add_self]
    exact (Symp.dual V).zero_mem

omit [DecidableEq ι] in
theorem TwoPrepGadget.idealWithError_isPCP (V : Submodule F2 (Symp ι F2)) (t : ℕ) :
    (TwoPrepGadget.idealWithError ι).IsPCP (bellHat V) t := by
  intro φ hφ
  change Symp.weight φ.1 + Symp.weight φ.2 ≤ t at hφ
  refine ⟨φ.1, φ.2, by omega, by omega, ?_⟩
  change (φ.1 + φ.1, φ.2 + φ.2) ∈ bellHat V
  rw [ZModModule.add_self, ZModModule.add_self]
  exact (bellHat V).zero_mem

/-- **Theorem 12.3 for every stabilizer code.** For every stabilizer code of distance at least
`2 t + 1` and every family of generators, Shor EC with cat-state measurements of the generators
(cat states from an ideal preparation with arbitrary errors), the minimum-weight decoder and
`(t + 1)²` rounds is a fault-tolerant EC gadget. -/
theorem shorEC_fullCat_isFTEC (S : StabCode ι) {m : ℕ} {M : ℕ → Symp ι F2}
    (hM : Submodule.span F2 (Set.range fun j : Fin m => M j) = S.hat) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) :
    (shorEC (fun j => (CatCircuit.full (M j)).gadget (PrepGadget.idealWithError ι)) m
      (minWeightSympDecoder fun j : Fin m => M j) t ((t + 1) * (t + 1))).IsFTEC S.hat t :=
  catShorEC_isFTEC (κ := fun _ => ι) (Φc := fun _ => Symp ι F2) S.hat_le_dual hM
    (StabCode.distGE_iff_frame.1 hd) le_rfl (fun j => CatCircuit.full (M j))
    (fun j => CatCircuit.full_pauli (M j)) (fun _ => PrepGadget.idealWithError ι)
    (fun _ φ _ => PrepGadget.idealWithError_decodes _ φ) (isSympDecoder_minWeightSympDecoder _ t)

/-- **Theorem 12.5 for every CSS code.** Every CSS code of distance at least `2 t + 1` has check
matrices of `C_X^⊥` and `C_Z^⊥` such that Steane EC with the minimum-weight decoders and ancillas
from an ideal preparation with arbitrary errors is a fault-tolerant EC gadget. -/
theorem exists_steaneEC_isFTEC (C : CSSCode ι) {t : ℕ} (hd : C.toStabCode.DistGE (2 * t + 1)) :
    ∃ (rX rZ : ℕ) (HX : Matrix (Fin rX) ι F2) (HZ : Matrix (Fin rZ) ι F2),
      LinearCode.ofCheck HX = C.C_X.dual ∧ LinearCode.ofCheck HZ = C.C_Z.dual ∧
      (steaneEC C HX HZ (LinearCode.minWeightDecoder HX) (LinearCode.minWeightDecoder HZ)
        (PrepGadget.idealWithError ι) (PrepGadget.idealWithError ι)).IsFTEC
          C.toStabCode.hat t := by
  have hle : ∀ L : LinearCode F2 ι, Module.finrank F2 L ≤ Fintype.card ι := fun L =>
    (Submodule.finrank_le L).trans (Module.finrank_fintype_fun_eq_card F2).le
  obtain ⟨HX, -, hHX⟩ := LinearCode.exists_check C.C_X.dual
    (r := Fintype.card ι - Module.finrank F2 C.C_X.dual) (by have := hle C.C_X.dual; omega)
  obtain ⟨HZ, -, hHZ⟩ := LinearCode.exists_check C.C_Z.dual
    (r := Fintype.card ι - Module.finrank F2 C.C_Z.dual) (by have := hle C.C_Z.dual; omega)
  exact ⟨_, _, HX, HZ, hHX, hHZ, steaneEC_isFTEC hHX hHZ hd
    (isWordDecoder_minWeightDecoder HX t) (isWordDecoder_minWeightDecoder HZ t)
    (PrepGadget.idealWithError_isPPP t) (PrepGadget.idealWithError_isPCP _ t)
    (PrepGadget.idealWithError_isPPP t) (PrepGadget.idealWithError_isPCP _ t)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem span_range_subtype_val (V : Submodule F2 (Symp ι F2)) :
    Submodule.span F2 (Set.range (Subtype.val : V → Symp ι F2)) = V := by
  rw [Subtype.range_coe]
  exact Submodule.span_eq V

/-- **Theorem 12.6 for every stabilizer code.** For every stabilizer code of distance at least
`2 t + 1`, Knill EC with the minimum-weight decoder (for the whole stabilizer as generating
family) and an encoded Bell pair from an ideal preparation with arbitrary errors is a
fault-tolerant EC gadget. -/
theorem knillEC_idealBell_isFTEC (S : StabCode ι) {t : ℕ} (hd : S.DistGE (2 * t + 1)) :
    (knillEC S.hat (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
      (TwoPrepGadget.idealWithError ι)).IsFTEC S.hat t :=
  knillEC_isFTEC S.hat_le_dual (span_range_subtype_val S.hat) (StabCode.distGE_iff_frame.1 hd)
    (isSympDecoder_minWeightSympDecoder _ t) (TwoPrepGadget.idealWithError_isPPP _ t)
    (TwoPrepGadget.idealWithError_isPCP _ t)

/-- **Theorem 12.1 for every stabilizer code.** For every stabilizer code of distance at least
`2 t + 1` and every logical Pauli `P ∈ N(S)`, `2 t + 1` cat-state measurements of `P` separated by
Knill EC gadgets, with majority vote, satisfy the MCP. -/
theorem repeatedCatMeas_knill_isMCP (S : StabCode ι) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    {P : Symp ι F2} (hP : P ∈ Symp.dual S.hat) :
    (repeatedMeas ((CatCircuit.full P).gadget (PrepGadget.idealWithError ι))
      (knillEC S.hat (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
        (TwoPrepGadget.idealWithError ι)) t).IsMCP S.hat t (fun _ l => Symp.form l P) := by
  have h := catRepeatedMeas_isMCP S.hat_le_dual (StabCode.distGE_iff_frame.1 hd)
    (CatCircuit.full P) ((CatCircuit.full_pauli P).symm ▸ hP)
    (Gc := PrepGadget.idealWithError ι) (fun φ _ => PrepGadget.idealWithError_decodes _ φ)
    (knillEC_idealBell_isFTEC S hd)
  rwa [CatCircuit.full_pauli] at h

end Instances

end PauliFrame
