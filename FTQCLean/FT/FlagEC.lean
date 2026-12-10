/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FTErrorCorrection

/-!
# Flag fault-tolerant error correction for distance-three codes

Chao and Reichardt measure each stabilizer generator with a single syndrome ancilla and a
single *flag* ancilla. A fault on the syndrome ancilla in the middle of the measurement spreads
to a data error of high weight (a *hook* error), but such a fault also flips the flag. When a
flag or a nontrivial syndrome bit is seen, the protocol stops, extracts the full syndrome once
with unflagged circuits, and decodes with a lookup table adapted to the flagged generator.

This file formalizes the protocol in the Pauli-frame model of `FTQCLean.FT.FrameGadgets` in two
layers.

* **Abstract protocol.** A `FlagStepGadget` measures one Pauli operator `M` and reports a bit
  and a flag. `FlagStepGadget.IsFlagStep M H` says: without faults the gadget is an ideal
  measurement; with one fault and no flag the data error has weight at most one up to `M`; with
  one fault and a raised flag the data error lies in the set `H` of flagged errors. The
  protocol `flagEC` runs the flagged measurements of generators `0, …, m - 1` in order, stops at
  the first nontrivial bit or flag, runs one round of (unflagged) syndrome extraction and
  corrects with a standard decoder `δ`, or with the flag decoder `δF i` when the flag of
  generator `i` was raised.
* **The flagged circuit.** `FlagCircuit` is the circuit of Chao and Reichardt (arXiv:1705.02329,
  Figure 1 and Figure 2): the syndrome ancilla in `|+⟩` controls the single-qubit Paulis of `M`
  on the data qubits in a fixed order, and two `CNOT` gates from the syndrome ancilla to the flag
  ancilla (in `|0⟩`) are placed after the first and before the last controlled gate. Every
  single fault that is not flagged leaves a data error of weight at most one up to `M`; a flagged
  fault leaves a *tail* of `M` (the controlled Paulis after some gate) times a Pauli on the
  data qubit of that gate.

## Main statements

* `PauliFrame.flagEC_isECCP`: the **Chao–Reichardt theorem** in Gottesman's form (ECCP with
  `t = 1`): for every stabilizer code of distance at least `3`, flagged steps satisfying
  `IsFlagStep`, unflagged steps that are ideal when fault-free, a matching decoder correcting
  weight one and flag decoders correcting the flagged error sets, the protocol corrects every
  combination of input errors and faults of total number at most one.
* `PauliFrame.flagEC_isECRP_zero`, `PauliFrame.flagEC_isFTEC`: the recovery property without
  faults, and the full ECRP and ECCP when every frame passes the `1`-filter (perfect codes, such
  as the five-qubit code, every syndrome of which is the syndrome of a weight-one error).
* `PauliFrame.FlagCircuit.gadget_isFlagStep`: the flagged circuit is a flag step for its
  measured Pauli, with the tails of `M` as the flagged errors.
* `PauliFrame.flagDecoder_spec`: when the flagged errors are *distinguishable* (two flagged
  errors with the same syndrome differ by a stabilizer), a flag decoder exists.
* `PauliFrame.flagCircuitEC_isECCP`: the two layers combined, for any choice of supports and
  orderings of the generators.

## Fault model and scope

Pauli faults after every controlled gate (on the syndrome ancilla and the data qubit) and after
each flag `CNOT` (on both ancillas), the nontrivial component of each ancilla preparation (`Z` on
`|+⟩`, `X` on `|0⟩`) and flips of both measurement outcomes. Idle locations are not modelled, as
in the source. Faults of locations that are never executed (after the protocol has stopped) are
counted, as in `PauliFrame.shorEC_isFTEC`. The unflagged extraction is any round of step gadgets
that are ideal when fault-free; with at most one fault in total it is only executed fault-free.

Source: R. Chao, B. W. Reichardt, *Quantum error correction with only two extra qubits*,
Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329v1, Section "Flagged syndrome extraction"
and Figure 1 (distance-three codes, one fault). The ECRP and ECCP properties are those of
Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definitions 10.17 and 10.18.
-/

open Finset

namespace PauliFrame

/-! ### Flag steps -/

section FlagStep

variable {ι : Type*} [Fintype ι] {Ψ : Type*}

/-- A flagged measurement gadget of one Pauli operator in the frame model: the output frame,
the reported syndrome bit (relative to the ideal outcome), the flag bit and the number of faulty
locations of each branch. -/
structure FlagStepGadget (ι Ψ : Type*) [Fintype ι] where
  /-- The data frame after the measurement. -/
  out : Symp ι F2 → Ψ → Symp ι F2
  /-- The reported syndrome bit. -/
  bit : Symp ι F2 → Ψ → F2
  /-- The flag bit. -/
  flag : Symp ι F2 → Ψ → F2
  /-- The number of faulty locations. -/
  faults : Ψ → ℕ

/-- **Flag step** (Chao–Reichardt): the gadget measures `M`; with one fault and no flag the
data error has weight at most one up to `M`, with one fault and a flag it lies in `H`. -/
structure FlagStepGadget.IsFlagStep (G : FlagStepGadget ι Ψ) (M : Symp ι F2)
    (H : Set (Symp ι F2)) : Prop where
  /-- Without faults: an ideal measurement of `M`, no flag. -/
  zero : ∀ e ψ, G.faults ψ = 0 →
    (∃ a : F2, G.out e ψ = e + a • M) ∧ G.bit e ψ = Symp.form e M ∧ G.flag e ψ = 0
  /-- One fault, no flag: a data error of weight at most one up to `M`. -/
  unflagged : ∀ e ψ, G.faults ψ ≤ 1 → G.flag e ψ = 0 →
    ∃ (a : F2) (g : Symp ι F2), Symp.weight g ≤ 1 ∧ G.out e ψ = e + a • M + g
  /-- One fault and a flag: a data error in `H`. -/
  flagged : ∀ e ψ, G.faults ψ ≤ 1 → G.flag e ψ ≠ 0 → ∃ h ∈ H, G.out e ψ = e + h

end FlagStep

/-! ### The protocol -/

section Protocol

variable {ι : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {Ψ Φ : ℕ → Type*} {m : ℕ}

/-- The data frames during the flagged measurements: step `j` measures generator `j` with the
flagged gadget `F j` in branch `ψ j`. -/
def flagTraj (F : (j : ℕ) → FlagStepGadget ι (Ψ j)) (e : Symp ι F2) (ψ : (j : ℕ) → Ψ j) :
    ℕ → Symp ι F2
  | 0 => e
  | j + 1 => (F j).out (flagTraj F e ψ j) (ψ j)

/-- The flagged measurement of generator `j` triggers the full syndrome extraction: its bit or
its flag is nontrivial. -/
def Triggers (F : (j : ℕ) → FlagStepGadget ι (Ψ j)) (e : Symp ι F2) (ψ : (j : ℕ) → Ψ j)
    (j : ℕ) : Prop :=
  (F j).bit (flagTraj F e ψ j) (ψ j) ≠ 0 ∨ (F j).flag (flagTraj F e ψ j) (ψ j) ≠ 0

/-- A branch of the flag protocol: the branches of all flagged measurements and of all
unflagged measurements of the full syndrome extraction. -/
structure FlagBranch (Ψ Φ : ℕ → Type*) where
  /-- The branches of the flagged measurements. -/
  flagged : (j : ℕ) → Ψ j
  /-- The branches of the unflagged syndrome extraction. -/
  plain : (j : ℕ) → Φ j

/-- **The Chao–Reichardt flag error-correction protocol** for `m` generators. The flagged
measurements run in order until the first one that triggers; then one round of unflagged
extraction gives a syndrome `b`, corrected by `δF i b` if generator `i` raised its flag and by
`δ b` otherwise. If nothing triggers, nothing is done. -/
noncomputable def flagEC (m : ℕ) (F : (j : ℕ) → FlagStepGadget ι (Ψ j))
    (P : (j : ℕ) → StepGadget ι (Φ j)) (δ : (Fin m → F2) → Symp ι F2)
    (δF : ℕ → (Fin m → F2) → Symp ι F2) : ECGadget ι (FlagBranch Ψ Φ) where
  out e φ := by
    classical
    exact if h : ∃ j, j < m ∧ Triggers F e φ.flagged j then
      roundTraj P (flagTraj F e φ.flagged (Nat.find h + 1)) φ.plain m +
        (if (F (Nat.find h)).flag (flagTraj F e φ.flagged (Nat.find h))
            (φ.flagged (Nat.find h)) ≠ 0 then
          δF (Nat.find h) (roundBits P m (flagTraj F e φ.flagged (Nat.find h + 1)) φ.plain)
        else δ (roundBits P m (flagTraj F e φ.flagged (Nat.find h + 1)) φ.plain))
    else flagTraj F e φ.flagged m
  faults φ := ∑ j ∈ range m, (F j).faults (φ.flagged j) + roundFaults P m φ.plain

variable {M : ℕ → Symp ι F2} {H : ℕ → Set (Symp ι F2)}
  {F : (j : ℕ) → FlagStepGadget ι (Ψ j)} {P : (j : ℕ) → StepGadget ι (Φ j)}

/-- One unflagged flag step with at most one fault keeps the frame within `faults` errors of
the logical frame (up to a multiple of the measured stabilizer). -/
theorem FlagStepGadget.IsFlagStep.decodes {Ψ₀ : Type*} {G : FlagStepGadget ι Ψ₀} {Mj : Symp ι F2}
    {Hj : Set (Symp ι F2)} (hG : G.IsFlagStep Mj Hj) (hMj : Mj ∈ V) {e l : Symp ι F2} {r : ℕ}
    {ψ : Ψ₀} (he : Decodes V r e l) (h1 : G.faults ψ ≤ 1) (hf : G.flag e ψ = 0) :
    Decodes V (r + G.faults ψ) (G.out e ψ) l := by
  obtain ⟨f, hf', hm⟩ := he
  rcases Nat.eq_zero_or_pos (G.faults ψ) with h0 | hpos
  · obtain ⟨⟨a, ha⟩, -, -⟩ := hG.zero e ψ h0
    refine ⟨f, by omega, ?_⟩
    have : G.out e ψ + f + l = (e + f + l) + a • Mj := by rw [ha]; f2_abel
    rw [this]
    exact V.add_mem hm (V.smul_mem a hMj)
  · obtain ⟨a, g, hg, ho⟩ := hG.unflagged e ψ h1 hf
    refine ⟨f + g, (Symp.weight_add_le _ _).trans (by omega), ?_⟩
    have : G.out e ψ + (f + g) + l = (e + f + l) + a • Mj := by rw [ho]; f2_abel
    rw [this]
    exact V.add_mem hm (V.smul_mem a hMj)

/-- Before the first flag, the frame of the flagged measurements stays within the input errors
plus the faults so far of the logical frame. -/
theorem flagTraj_decodes (hMV : ∀ j < m, M j ∈ V) (hF : ∀ j, (F j).IsFlagStep (M j) (H j))
    {e l : Symp ι F2} {r : ℕ} (ψ : (j : ℕ) → Ψ j) (he : Decodes V r e l)
    (h1 : r + ∑ j ∈ range m, (F j).faults (ψ j) ≤ 1) :
    ∀ k ≤ m, (∀ j < k, (F j).flag (flagTraj F e ψ j) (ψ j) = 0) →
      Decodes V (r + ∑ j ∈ range k, (F j).faults (ψ j)) (flagTraj F e ψ k) l := by
  intro k
  induction k with
  | zero => intro _ _; simpa [flagTraj] using he
  | succ k ih =>
    intro hk hfl
    have hle : ∑ j ∈ range (k + 1), (F j).faults (ψ j) ≤ ∑ j ∈ range m, (F j).faults (ψ j) :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hk)
    have hkk : (F k).faults (ψ k) ≤ 1 := by
      rw [Finset.sum_range_succ] at hle
      omega
    have := (hF k).decodes (hMV k (by omega)) (ih (by omega) fun j hj => hfl j (by omega)) hkk
      (hfl k (by omega))
    rw [Finset.sum_range_succ, ← add_assoc]
    exact this

/-- A fault-free flagged measurement of an error-free state does not trigger. -/
theorem not_triggers_of_decodes_zero (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hF : ∀ j, (F j).IsFlagStep (M j) (H j)) {e l : Symp ι F2} (hl : l ∈ Symp.dual V)
    {ψ : (j : ℕ) → Ψ j} {j : ℕ} (hj : j < m) (h0 : (F j).faults (ψ j) = 0)
    (hd : Decodes V 0 (flagTraj F e ψ j) l) : ¬ Triggers F e ψ j := by
  obtain ⟨-, hb, hfl⟩ := (hF j).zero (flagTraj F e ψ j) (ψ j) h0
  have hm := decodes_zero_iff.1 hd
  have hform : Symp.form (flagTraj F e ψ j) (M j) = 0 := by
    rw [form_eq_of_add_mem (hV (hMV j hj)) hm]
    exact (Symp.mem_dual'.1 hl) _ (hMV j hj)
  rintro (h | h)
  · exact h (by rw [hb, hform])
  · exact h hfl

/-- A fault-free unflagged round of extraction changes the frame only by stabilizers. -/
theorem roundTraj_add_mem_of_zero (hMV : ∀ j < m, M j ∈ V)
    (hP : ∀ j, (P j).IsMeasStep (M j) 0) (e : Symp ι F2) {ψ : (j : ℕ) → Φ j}
    (h0 : roundFaults P m ψ = 0) : roundTraj P e ψ m + e ∈ V := by
  obtain ⟨g, hg, hm⟩ := roundTraj_out hMV hP e ψ h0.le
  rw [h0] at hg
  rwa [Symp.weight_eq_zero.1 (Nat.le_zero.1 hg), add_zero] at hm

/-- **Chao–Reichardt theorem (ECCP, `t = 1`).** For a stabilizer space `V` of distance at
least `3` generated by `M 0, …, M (m - 1)`, flagged steps with flagged error sets `H j`, fault-free
ideal unflagged steps, a decoder correcting weight-one errors and flag decoders correcting the
flagged errors, the flag protocol satisfies the FT error-correction correctness property for one
error: an input at most `r` errors away from the logical frame `l`, with `s` faults and
`r + s ≤ 1`, leaves the protocol decoding to `l`. -/
theorem flagEC_isECCP (hV : V ≤ Symp.dual V)
    (hM : Submodule.span F2 (Set.range fun j : Fin m => M j) = V) (hd : DistGE V 3)
    (hF : ∀ j, (F j).IsFlagStep (M j) (H j)) (hP : ∀ j, (P j).IsMeasStep (M j) 0)
    {δ : (Fin m → F2) → Symp ι F2} (hδ : IsSympDecoder (fun j : Fin m => M j) 1 δ)
    {δF : ℕ → (Fin m → F2) → Symp ι F2}
    (hδF : ∀ i < m, ∀ h ∈ H i, h + δF i (syn (fun j : Fin m => M j) h) ∈ V) :
    (flagEC m F P δ δF).IsECCP V 1 := by
  classical
  have hMV : ∀ j < m, M j ∈ V := fun j hj => generators_mem hM ⟨j, hj⟩
  intro r e l φ hl he hrs
  simp only [flagEC] at hrs ⊢
  set sF := ∑ j ∈ range m, (F j).faults (φ.flagged j)
  have h1 : r + sF ≤ 1 := by omega
  split_ifs with htr hflag
  · -- triggered by a raised flag at the first trigger `i`
    set i := Nat.find htr
    obtain ⟨hi, -⟩ := Nat.find_spec htr
    have hmin : ∀ j < i, ¬ Triggers F e φ.flagged j := fun j hj htj =>
      Nat.find_min htr hj ⟨by omega, htj⟩
    have hnf : ∀ j < i, (F j).flag (flagTraj F e φ.flagged j) (φ.flagged j) = 0 :=
      fun j hj => by_contra fun hne => hmin j hj (Or.inr hne)
    have hsub : ∑ j ∈ range (i + 1), (F j).faults (φ.flagged j) ≤ sF :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
    rw [Finset.sum_range_succ] at hsub
    -- the flag forces a fault at step `i`, so everything else is fault-free
    have hfi : (F i).faults (φ.flagged i) ≠ 0 := fun h0 =>
      hflag ((hF i).zero _ _ h0).2.2
    have hr : r = 0 := by omega
    have hbefore : ∑ j ∈ range i, (F j).faults (φ.flagged j) = 0 := by omega
    have hplain : roundFaults P m φ.plain = 0 := by omega
    have hdi := flagTraj_decodes hMV hF φ.flagged he h1 i hi.le hnf
    rw [hr, hbefore] at hdi
    have hxi := decodes_zero_iff.1 hdi
    obtain ⟨h, hh, hout⟩ := (hF i).flagged _ _ (by omega) hflag
    set e₁ := flagTraj F e φ.flagged (i + 1)
    have he₁ : e₁ = flagTraj F e φ.flagged i + h := hout
    have hb := roundBits_eq_syn hV hMV hP e₁ φ.plain hplain
    have hsyn : syn (fun j : Fin m => M j) e₁ = syn (fun j : Fin m => M j) h := by
      refine (syn_eq_syn_iff hM).2 ?_
      have : e₁ + h = (flagTraj F e φ.flagged i + l) + l := by rw [he₁]; f2_abel
      rw [this]
      exact (Symp.dual V).add_mem (hV hxi) hl
    rw [hb, hsyn]
    refine (decodes_zero_iff.2 ?_).mono (Nat.zero_le _)
    have hround := roundTraj_add_mem_of_zero hMV hP e₁ hplain
    have : roundTraj P e₁ φ.plain m + δF i (syn (fun j : Fin m => M j) h) + l =
        (roundTraj P e₁ φ.plain m + e₁) + (flagTraj F e φ.flagged i + l) +
          (h + δF i (syn (fun j : Fin m => M j) h)) := by rw [he₁]; f2_abel
    rw [this]
    exact V.add_mem (V.add_mem hround hxi) (hδF i hi h hh)
  · -- triggered by a nontrivial bit with no flag at the first trigger `i`
    set i := Nat.find htr
    obtain ⟨hi, htri⟩ := Nat.find_spec htr
    have hmin : ∀ j < i, ¬ Triggers F e φ.flagged j := fun j hj htj =>
      Nat.find_min htr hj ⟨by omega, htj⟩
    have hnf : ∀ j < i + 1, (F j).flag (flagTraj F e φ.flagged j) (φ.flagged j) = 0 := by
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact by_contra fun hne => hmin j hj (Or.inr hne)
      · exact not_not.1 hflag
    have hsub : ∑ j ∈ range (i + 1), (F j).faults (φ.flagged j) ≤ sF :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
    have hd1 := flagTraj_decodes hMV hF φ.flagged he h1 (i + 1) (by omega) hnf
    -- something must have gone wrong before or at step `i`
    have hpos : 1 ≤ r + ∑ j ∈ range (i + 1), (F j).faults (φ.flagged j) := by
      by_contra hcon
      have hr : r = 0 := by omega
      have hs : ∑ j ∈ range (i + 1), (F j).faults (φ.flagged j) = 0 := by omega
      rw [Finset.sum_range_succ] at hs
      have hdi := flagTraj_decodes hMV hF φ.flagged he h1 i hi.le
        (fun j hj => hnf j (by omega))
      rw [hr, (Nat.add_eq_zero_iff.1 hs).1] at hdi
      exact not_triggers_of_decodes_zero hV hMV hF hl hi (Nat.add_eq_zero_iff.1 hs).2 hdi htri
    have hplain : roundFaults P m φ.plain = 0 := by omega
    set e₁ := flagTraj F e φ.flagged (i + 1)
    obtain ⟨f, hf, hm⟩ := hd1.mono (show _ ≤ 1 by omega)
    have hb := roundBits_eq_syn hV hMV hP e₁ φ.plain hplain
    have hsyn : syn (fun j : Fin m => M j) e₁ = syn (fun j : Fin m => M j) f := by
      refine (syn_eq_syn_iff hM).2 ?_
      have : e₁ + f = (e₁ + f + l) + l := by f2_abel
      rw [this]
      exact (Symp.dual V).add_mem (hV hm) hl
    rw [hb, hsyn]
    refine (decodes_zero_iff.2 ?_).mono (Nat.zero_le _)
    have hround := roundTraj_add_mem_of_zero hMV hP e₁ hplain
    have : roundTraj P e₁ φ.plain m + δ (syn (fun j : Fin m => M j) f) + l =
        (roundTraj P e₁ φ.plain m + e₁) + (e₁ + f + l) +
          (f + δ (syn (fun j : Fin m => M j) f)) := by f2_abel
    rw [this]
    exact V.add_mem (V.add_mem hround hm) (hδ.add_mem hM (by simpa using hd) hf)
  · -- nothing triggers
    have hnf : ∀ j < m, (F j).flag (flagTraj F e φ.flagged j) (φ.flagged j) = 0 :=
      fun j hj => by_contra fun hne => htr ⟨j, hj, Or.inr hne⟩
    exact (flagTraj_decodes hMV hF φ.flagged he h1 m le_rfl hnf).mono (by omega)

/-- **ECRP without faults.** A fault-free run of the flag protocol returns a frame in the
normalizer, whatever the input. -/
theorem flagEC_isECRP_zero (hV : V ≤ Symp.dual V)
    (hM : Submodule.span F2 (Set.range fun j : Fin m => M j) = V)
    (hF : ∀ j, (F j).IsFlagStep (M j) (H j)) (hP : ∀ j, (P j).IsMeasStep (M j) 0)
    {δ : (Fin m → F2) → Symp ι F2} (hδ : IsSympDecoder (fun j : Fin m => M j) 1 δ)
    (δF : ℕ → (Fin m → F2) → Symp ι F2) (e : Symp ι F2) (φ : FlagBranch Ψ Φ)
    (h0 : (flagEC m F P δ δF).faults φ = 0) :
    PassesFilter V 0 ((flagEC m F P δ δF).out e φ) := by
  classical
  have hMV : ∀ j < m, M j ∈ V := fun j hj => generators_mem hM ⟨j, hj⟩
  simp only [flagEC] at h0 ⊢
  have hzero : ∀ j < m, (F j).faults (φ.flagged j) = 0 := fun j hj =>
    Finset.sum_eq_zero_iff.1 (Nat.add_eq_zero_iff.1 h0).1 j (Finset.mem_range.2 hj)
  have hplain : roundFaults P m φ.plain = 0 := (Nat.add_eq_zero_iff.1 h0).2
  -- fault-free flagged steps change the frame only by stabilizers
  have htraj : ∀ k ≤ m, flagTraj F e φ.flagged k + e ∈ V := by
    intro k
    induction k with
    | zero => intro _; simp [flagTraj, f2_add_self]
    | succ k ih =>
      intro hk
      obtain ⟨⟨a, ha⟩, -, -⟩ := (hF k).zero (flagTraj F e φ.flagged k) _ (hzero k (by omega))
      have : flagTraj F e φ.flagged (k + 1) + e = (flagTraj F e φ.flagged k + e) + a • M k := by
        change (F k).out _ _ + e = _
        rw [ha]; f2_abel
      rw [this]
      exact V.add_mem (ih (by omega)) (V.smul_mem a (hMV k (by omega)))
  refine ⟨0, by simp, ?_⟩
  rw [add_zero]
  split_ifs with htr hflag
  · exact absurd ((hF _).zero _ _ (hzero _ (Nat.find_spec htr).1)).2.2 hflag
  · set e₁ := flagTraj F e φ.flagged (Nat.find htr + 1)
    rw [roundBits_eq_syn hV hMV hP e₁ φ.plain hplain]
    have : roundTraj P e₁ φ.plain m + δ (syn (fun j : Fin m => M j) e₁) =
        (roundTraj P e₁ φ.plain m + e₁) + (e₁ + δ (syn (fun j : Fin m => M j) e₁)) := by
      f2_abel
    rw [this]
    exact (Symp.dual V).add_mem (hV (roundTraj_add_mem_of_zero hMV hP e₁ hplain))
      (hδ.add_mem_dual hM e₁)
  · have he : e ∈ Symp.dual V := by
      refine mem_dual_of_syn_eq_zero hM (funext fun j => ?_)
      have hnt : ¬ Triggers F e φ.flagged j := fun h => htr ⟨j, j.2, h⟩
      have hb := ((hF j).zero (flagTraj F e φ.flagged j) _ (hzero j j.2)).2.1
      have hform : Symp.form (flagTraj F e φ.flagged j) (M j) = Symp.form e (M j) :=
        form_eq_of_add_mem (hV (hMV j j.2)) (htraj j j.2.le)
      simp only [syn_apply, Pi.zero_apply]
      rw [← hform, ← hb]
      exact not_not.1 fun hne => hnt (Or.inl hne)
    have : flagTraj F e φ.flagged m = (flagTraj F e φ.flagged m + e) + e := by f2_abel
    rw [this]
    exact (Symp.dual V).add_mem (hV (htraj m le_rfl)) he

/-- **The flag protocol is an FT error-correction gadget for `t = 1`** (ECRP and ECCP) when
every frame passes the `1`-filter, as for perfect distance-three codes. -/
theorem flagEC_isFTEC (hV : V ≤ Symp.dual V)
    (hM : Submodule.span F2 (Set.range fun j : Fin m => M j) = V) (hd : DistGE V 3)
    (hperf : ∀ e, PassesFilter V 1 e)
    (hF : ∀ j, (F j).IsFlagStep (M j) (H j)) (hP : ∀ j, (P j).IsMeasStep (M j) 0)
    {δ : (Fin m → F2) → Symp ι F2} (hδ : IsSympDecoder (fun j : Fin m => M j) 1 δ)
    {δF : ℕ → (Fin m → F2) → Symp ι F2}
    (hδF : ∀ i < m, ∀ h ∈ H i, h + δF i (syn (fun j : Fin m => M j) h) ∈ V) :
    (flagEC m F P δ δF).IsFTEC V 1 where
  ecrp e φ hφ := by
    rcases Nat.lt_or_ge ((flagEC m F P δ δF).faults φ) 1 with h0 | h1
    · have h0' : (flagEC m F P δ δF).faults φ = 0 := by omega
      rw [h0']
      exact flagEC_isECRP_zero hV hM hF hP hδ δF e φ h0'
    · rw [show (flagEC m F P δ δF).faults φ = 1 by omega]
      exact hperf _
  eccp := flagEC_isECCP hV hM hd hF hP hδ hδF

end Protocol

/-! ### Flag decoders -/

section FlagDecoder

variable {ι κ : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)}

/-- The flagged errors `H` are **distinguishable** (Chao–Reichardt): two of them with the same
syndrome differ by a stabilizer. -/
def Distinguishable (M : κ → Symp ι F2) (V : Submodule F2 (Symp ι F2)) (H : Set (Symp ι F2)) :
    Prop :=
  ∀ h ∈ H, ∀ h' ∈ H, syn M h = syn M h' → h + h' ∈ V

open Classical in
/-- The flag decoder: a flagged error with the given syndrome, if there is one. -/
noncomputable def flagDecoder (M : κ → Symp ι F2) (H : Set (Symp ι F2)) (σ : κ → F2) :
    Symp ι F2 :=
  if hs : ∃ h ∈ H, syn M h = σ then hs.choose else 0

/-- With distinguishable flagged errors, the flag decoder corrects every flagged error. -/
theorem flagDecoder_spec {M : κ → Symp ι F2} {H : Set (Symp ι F2)}
    (hH : Distinguishable M V H) {h : Symp ι F2} (hh : h ∈ H) :
    h + flagDecoder M H (syn M h) ∈ V := by
  classical
  have hs : ∃ h' ∈ H, syn M h' = syn M h := ⟨h, hh, rfl⟩
  rw [flagDecoder, dite_eq_left_of_eq_true (eq_true hs)]
  exact hH h hh _ hs.choose_spec.1 hs.choose_spec.2.symm

end FlagDecoder

end PauliFrame
