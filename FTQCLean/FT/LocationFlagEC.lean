/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FTErrorCorrection

/-!
# Flag error correction for distance-three codes

Measuring a stabilizer of weight `w` with a single bare ancilla lets one fault on the ancilla
spread to a data error of weight up to `⌊w / 2⌋` (a *hook*); for a distance-three code with checks
of weight four this already breaks fault tolerance (`FTQCLean.FT.CircuitTV.SteaneFlags`).
Chao and Reichardt replace the bare ancilla by an ancilla with one extra *flag* qubit, which is
triggered by every single fault that can spread to a data error of weight two or more. Their
error-correction protocol for distance-three codes is:

1. measure the generators `M 0, …, M (m - 1)` one after another with flagged circuits, and stop at
   the first measurement that is flagged or returns a nontrivial outcome;
2. if no measurement stopped the round, do nothing; otherwise measure all generators once more
   with bare circuits and correct with a decoder that knows which measurement, if any, was
   flagged.

This file states and proves the protocol in the Pauli-frame model of
`FTQCLean.FT.FrameGadgets`, for an arbitrary stabilizer code and arbitrary flagged gadgets
satisfying the *flag property* `LocationFlagGadget.IsFlagStep`: a fault-free run measures the
generator without disturbing the data, and with at most one fault the data error (modulo the
measured generator) has weight at most one unless the flag is raised, in which case it lies in a
prescribed set `H` (the flagged errors of that circuit).

## Main definitions

* `PauliFrame.LocationFlagGadget`, `PauliFrame.LocationFlagGadget.IsFlagStep`: flagged measurement
  gadgets and the flag property.
* `PauliFrame.locationFlagTraj`, `PauliFrame.flagStop`: the data frames of the flagged round and the
  index of the measurement that stops it.
* `PauliFrame.locationFlagEC`: the flag error-correction gadget.

## Main statements

* `PauliFrame.flagEC_decodes`: with `r` input errors and `s` faults, `r + s ≤ 1`, the output is
  at most `r + s` errors away from the input logical frame.
* `PauliFrame.locationFlagEC_isECCP`: the protocol satisfies the error-correction correctness
  property (ECCP, Gottesman, Definition 10.18) for `t = 1`, provided the decoder corrects every
  error of weight at most one and, after a flag of measurement `j`, every flagged error of `H j`.
* `PauliFrame.locationFlagEC_isECRP_zero`: without faults every input is returned to the code space.

## Fault counting

The fault count of a branch counts the faults of *all* gadgets of the branch, including those
of measurements the protocol skips because it stopped early (the second round, the flagged
measurements after the stop). These gadgets do not act on the output, so every physical branch is
represented by a branch with the same output and no faults in skipped gadgets, and the properties
proved here hold for physical branches with their actual fault count.

Source: R. Chao and B. W. Reichardt, *Quantum error correction with only two extra qubits*,
Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329, Section "Flagged syndrome extraction"
and the error-correction procedure for distance-three codes.
-/

open Finset

namespace PauliFrame

section FlagEC

variable {ι : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)}

/-- A flagged measurement gadget of one Pauli operator in the frame model: the output data frame,
the reported outcome bit (relative to the ideal outcome), the flag bit and the number of faults of
each branch. -/
structure LocationFlagGadget (ι Φ : Type*) [Fintype ι] where
  /-- The data frame after the measurement. -/
  out : Symp ι F2 → Φ → Symp ι F2
  /-- The reported outcome bit. -/
  bit : Symp ι F2 → Φ → F2
  /-- The flag bit. -/
  flag : Φ → F2
  /-- The number of faulty locations. -/
  faults : Φ → ℕ

/-- **The flag property** of a measurement gadget for the Pauli operator `M` with flagged-error
set `H`: a fault-free branch changes the data only by a multiple of `M`, reports the commutation
bit of the incoming frame with `M` and raises no flag; a branch with at most one fault changes the
data by a multiple of `M` and an error `g` with `wt g ≤ s` (`s` the number of faults) when the
flag is not raised, and with `g ∈ H` when it is. -/
structure LocationFlagGadget.IsFlagStep {Φ : Type*} (G : LocationFlagGadget ι Φ) (M : Symp ι F2)
    (H : Set (Symp ι F2)) : Prop where
  clean : ∀ e φ, G.faults φ = 0 →
    (∃ a : F2, G.out e φ = e + a • M) ∧ G.bit e φ = Symp.form e M ∧ G.flag φ = 0
  single : ∀ e φ, G.faults φ ≤ 1 → ∃ (a : F2) (g : Symp ι F2), G.out e φ = e + a • M + g ∧
    (G.flag φ = 0 → Symp.weight g ≤ G.faults φ) ∧ (G.flag φ ≠ 0 → g ∈ H)

/-- A flagged gadget, forgetting the flag, as a step of a round of bare measurements. -/
def LocationFlagGadget.toStep {Φ : Type*} (G : LocationFlagGadget ι Φ) : StepGadget ι Φ :=
  ⟨G.out, G.bit, G.faults⟩

/-- A flagged gadget, forgetting the flag, is a measurement step without faults. -/
theorem LocationFlagGadget.IsFlagStep.isMeasStep_toStep {Φ : Type*} {G : LocationFlagGadget ι Φ}
    {M : Symp ι F2} {H : Set (Symp ι F2)} (hG : G.IsFlagStep M H) : G.toStep.IsMeasStep M 0 := by
  intro e ψ hψ
  obtain ⟨⟨a, ha⟩, hb, -⟩ := hG.clean e ψ (Nat.le_zero.1 hψ)
  exact ⟨⟨a, 0, by simp, by rw [add_zero]; exact ha⟩, fun _ => hb⟩

variable {Ψ Ψ' : ℕ → Type*}

/-- The data frames during the flagged round: step `j` measures generator `j` with the flagged
gadget `G j` in branch `ψ j`. -/
def locationFlagTraj (G : (j : ℕ) → LocationFlagGadget ι (Ψ j)) (e : Symp ι F2)
    (ψ : (j : ℕ) → Ψ j) :
    ℕ → Symp ι F2
  | 0 => e
  | j + 1 => (G j).out (locationFlagTraj G e ψ j) (ψ j)

/-- Measurement `j` of the flagged round is flagged or reports a nontrivial outcome. -/
def Trig (G : (j : ℕ) → LocationFlagGadget ι (Ψ j)) (e : Symp ι F2) (ψ : (j : ℕ) → Ψ j) (j : ℕ) :
    Prop :=
  (G j).bit (locationFlagTraj G e ψ j) (ψ j) ≠ 0 ∨ (G j).flag (ψ j) ≠ 0

instance (G : (j : ℕ) → LocationFlagGadget ι (Ψ j)) (e : Symp ι F2) (ψ : (j : ℕ) → Ψ j) (j : ℕ) :
    Decidable (Trig G e ψ j) :=
  inferInstanceAs (Decidable (_ ∨ _))

open Classical in
/-- The measurement that stops the flagged round of `m` measurements: the first one that is
flagged or reports a nontrivial outcome, if any. -/
noncomputable def flagStop (G : (j : ℕ) → LocationFlagGadget ι (Ψ j)) (m : ℕ) (e : Symp ι F2)
    (ψ : (j : ℕ) → Ψ j) : Option ℕ :=
  if h : ∃ j, j < m ∧ Trig G e ψ j then some (Nat.find h) else none

theorem flagStop_eq_none {G : (j : ℕ) → LocationFlagGadget ι (Ψ j)} {m : ℕ} {e : Symp ι F2}
    {ψ : (j : ℕ) → Ψ j} (h : flagStop G m e ψ = none) : ∀ j < m, ¬ Trig G e ψ j := by
  classical
  intro j hj ht
  have hex : ∃ j, j < m ∧ Trig G e ψ j := ⟨j, hj, ht⟩
  simp [flagStop, hex] at h

theorem flagStop_eq_some {G : (j : ℕ) → LocationFlagGadget ι (Ψ j)} {m j : ℕ} {e : Symp ι F2}
    {ψ : (j : ℕ) → Ψ j} (h : flagStop G m e ψ = some j) :
    j < m ∧ Trig G e ψ j ∧ ∀ i < j, ¬ Trig G e ψ i := by
  classical
  unfold flagStop at h
  split_ifs at h with hex
  · obtain rfl := Option.some.inj h
    exact ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2,
      fun i hi ht => Nat.find_min hex hi ⟨lt_trans hi (Nat.find_spec hex).1, ht⟩⟩

theorem flagStop_eq_some_of {G : (j : ℕ) → LocationFlagGadget ι (Ψ j)} {m j : ℕ} {e : Symp ι F2}
    {ψ : (j : ℕ) → Ψ j} (hj : j < m) (ht : Trig G e ψ j) (hmin : ∀ i < j, ¬ Trig G e ψ i) :
    flagStop G m e ψ = some j := by
  classical
  have hex : ∃ j, j < m ∧ Trig G e ψ j := ⟨j, hj, ht⟩
  unfold flagStop
  rw [dite_eq_left hex]
  congr 1
  refine (Nat.find_eq_iff hex).2 ⟨⟨hj, ht⟩, fun i hi h => hmin i hi h.2⟩

/-- The branch of a flag error-correction gadget: the branches of the flagged measurements, of
the bare measurements of the second round, and the faults of the final transversal correction. -/
structure LocationFlagFaults (ι : Type*) [Fintype ι] (Ψ Ψ' : ℕ → Type*) where
  /-- The branch of flagged measurement `j`. -/
  flagged : (j : ℕ) → Ψ j
  /-- The branch of bare measurement `j` of the second round. -/
  bare : (j : ℕ) → Ψ' j
  /-- The Pauli faults of the final transversal correction. -/
  corr : Symp ι F2

/-- The flag information passed to the decoder when measurement `j` stopped the flagged round:
`some j` if it was flagged, `none` otherwise. -/
noncomputable def flagInfo (G : (j : ℕ) → LocationFlagGadget ι (Ψ j)) (ψ : (j : ℕ) → Ψ j) (j : ℕ) :
    Option ℕ :=
  if (G j).flag (ψ j) = 0 then none else some j

/-- The data frame before the final correction faults: the output of the flagged round if no
measurement stopped it; otherwise the output of the second (bare) round corrected by the decoder
`δ` from the flag information and the syndrome of the second round. -/
noncomputable def flagCore (G : (j : ℕ) → LocationFlagGadget ι (Ψ j))
    (B : (j : ℕ) → StepGadget ι (Ψ' j))
    (m : ℕ) (δ : Option ℕ → (Fin m → F2) → Symp ι F2) (e : Symp ι F2)
    (φ : LocationFlagFaults ι Ψ Ψ') : Symp ι F2 :=
  match flagStop G m e φ.flagged with
  | none => locationFlagTraj G e φ.flagged m
  | some j => roundTraj B (locationFlagTraj G e φ.flagged (j + 1)) φ.bare m +
      δ (flagInfo G φ.flagged j) (roundBits B m (locationFlagTraj G e φ.flagged (j + 1)) φ.bare)

/-- **The flag error-correction gadget** (Chao–Reichardt): a flagged round of the `m` generator
measurements `G j`, stopped at the first flag or nontrivial outcome; after a stop, a bare round
`B j` and the correction by the decoder `δ`; then the final correction faults. -/
noncomputable def locationFlagEC (G : (j : ℕ) → LocationFlagGadget ι (Ψ j))
    (B : (j : ℕ) → StepGadget ι (Ψ' j))
    (m : ℕ) (δ : Option ℕ → (Fin m → F2) → Symp ι F2) : ECGadget ι (LocationFlagFaults ι Ψ Ψ') where
  out e φ := flagCore G B m δ e φ + φ.corr
  faults φ := (∑ j ∈ range m, (G j).faults (φ.flagged j)) + roundFaults B m φ.bare +
    Symp.weight φ.corr

variable {M : ℕ → Symp ι F2} {m : ℕ} {H : ℕ → Set (Symp ι F2)}
  {G : (j : ℕ) → LocationFlagGadget ι (Ψ j)} {B : (j : ℕ) → StepGadget ι (Ψ' j)}

/-- A stretch of fault-free flagged measurements changes the data only by stabilizers. -/
theorem flagTraj_clean (hMV : ∀ j < m, M j ∈ V) (hG : ∀ j, (G j).IsFlagStep (M j) (H j))
    (e : Symp ι F2) (ψ : (j : ℕ) → Ψ j) {k₀ : ℕ} :
    ∀ k, k₀ ≤ k → k ≤ m → (∀ j, k₀ ≤ j → j < k → (G j).faults (ψ j) = 0) →
      locationFlagTraj G e ψ k + locationFlagTraj G e ψ k₀ ∈ V := by
  intro k
  induction k with
  | zero =>
    intro h0 _ _
    rw [Nat.le_zero.1 h0, f2_add_self]
    exact V.zero_mem
  | succ k ih =>
    intro hk hkm hz
    rcases Nat.lt_or_ge k k₀ with hlt | hge
    · rw [show k₀ = k + 1 by omega, f2_add_self]
      exact V.zero_mem
    · have ih' := ih hge (by omega) fun j hj1 hj2 => hz j hj1 (by omega)
      obtain ⟨⟨a, ha⟩, -, -⟩ :=
        (hG k).clean (locationFlagTraj G e ψ k) (ψ k) (hz k hge (by omega))
      have : locationFlagTraj G e ψ (k + 1) + locationFlagTraj G e ψ k₀ =
          (locationFlagTraj G e ψ k + locationFlagTraj G e ψ k₀) + a • M k := by
        change (G k).out _ _ + _ = _
        rw [ha]
        f2_abel
      rw [this]
      exact V.add_mem ih' (V.smul_mem a (hMV k (by omega)))

/-- Frames that agree modulo `V` have the same syndrome. -/
theorem syn_eq_of_add_mem (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V) {x y : Symp ι F2}
    (h : x + y ∈ V) : syn (fun j : Fin m => M j) x = syn (fun j : Fin m => M j) y := by
  funext j
  exact form_eq_of_add_mem (hV (hMV j j.isLt)) h

/-- Elements of the normalizer have trivial syndrome. -/
theorem syn_eq_zero_of_dual (hMV : ∀ j < m, M j ∈ V) {x : Symp ι F2} (h : x ∈ Symp.dual V) :
    syn (fun j : Fin m => M j) x = 0 := by
  funext j
  exact (Symp.mem_dual'.1 h) _ (hMV j j.isLt)

/-- A fault-free bare round reports the syndrome of its input and changes it only by
stabilizers. -/
theorem round_clean (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hB : ∀ j, (B j).IsMeasStep (M j) 0) (x : Symp ι F2) (ψ : (j : ℕ) → Ψ' j)
    (h0 : roundFaults B m ψ = 0) :
    roundBits B m x ψ = syn (fun j : Fin m => M j) x ∧ roundTraj B x ψ m + x ∈ V := by
  refine ⟨roundBits_eq_syn hV hMV hB x ψ h0, ?_⟩
  obtain ⟨g, hg, hm⟩ := roundTraj_out hMV hB x ψ (by omega)
  rwa [Symp.weight_eq_zero.1 (Nat.le_zero.1 (hg.trans (le_of_eq h0))), add_zero] at hm

/-- At a fault-free flagged measurement whose input agrees with `y` modulo `V`, the measurement
reports the commutation bit of `y` and is not flagged. -/
theorem trig_clean (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hG : ∀ j, (G j).IsFlagStep (M j) (H j)) {e y : Symp ι F2} {ψ : (j : ℕ) → Ψ j} {j : ℕ}
    (hj : j < m) (h0 : (G j).faults (ψ j) = 0) (hy : locationFlagTraj G e ψ j + y ∈ V) :
    (Trig G e ψ j ↔ Symp.form y (M j) ≠ 0) ∧ (G j).flag (ψ j) = 0 := by
  obtain ⟨-, hb, hf⟩ := (hG j).clean (locationFlagTraj G e ψ j) (ψ j) h0
  refine ⟨?_, hf⟩
  rw [Trig, hb, hf, form_eq_of_add_mem (hV (hMV j hj)) hy]
  simp

/-- Two faults on distinct flagged measurements are bounded by the total. -/
theorem faults_pair_le {f : ℕ → ℕ} {i j : ℕ} (hi : i < m) (hj : j < m) (hij : i ≠ j) :
    f i + f j ≤ ∑ k ∈ range m, f k := by
  rw [← Finset.sum_pair (f := f) hij]
  exact Finset.sum_le_sum_of_subset fun k hk => by
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact Finset.mem_range.2 hi
    · rw [Finset.mem_singleton.1 hk]
      exact Finset.mem_range.2 hj

/-- **Flag error correction, sharp form.** With `r` input errors and `s` faults, `r + s ≤ 1`, the
output of the flag error-correction gadget is at most `r + s` errors away from the input logical
frame, provided the decoder corrects every error of weight at most one without flag information
and every flagged error of `H j` after a flag of measurement `j`. -/
theorem flagEC_decodes (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hG : ∀ j, (G j).IsFlagStep (M j) (H j)) (hB : ∀ j, (B j).IsMeasStep (M j) 0)
    {δ : Option ℕ → (Fin m → F2) → Symp ι F2}
    (hδ0 : ∀ g, Symp.weight g ≤ 1 → g + δ none (syn (fun j : Fin m => M j) g) ∈ V)
    (hδF : ∀ j < m, ∀ g ∈ H j, g + δ (some j) (syn (fun j : Fin m => M j) g) ∈ V)
    {r : ℕ} {e l : Symp ι F2} (φ : LocationFlagFaults ι Ψ Ψ') (hl : l ∈ Symp.dual V)
    (hd : Decodes V r e l) (hs : r + (locationFlagEC G B m δ).faults φ ≤ 1) :
    Decodes V (r + (locationFlagEC G B m δ).faults φ) ((locationFlagEC G B m δ).out e φ) l := by
  set Mm : Fin m → Symp ι F2 := fun j => M j with hMm
  set s1 := ∑ j ∈ range m, (G j).faults (φ.flagged j) with hs1
  set s2 := roundFaults B m φ.bare with hs2
  have hfa : (locationFlagEC G B m δ).faults φ = s1 + s2 + Symp.weight φ.corr := rfl
  rw [hfa] at hs ⊢
  suffices hcore : Decodes V (r + s1 + s2) (flagCore G B m δ e φ) l by
    exact (hcore.add_weight le_rfl).mono (by omega)
  -- the decoded logical frame is unchanged by a frame `y` with `x + y ∈ V`
  have hfin : ∀ {x : Symp ι F2} {o : Option ℕ} {g : Symp ι F2} {j : ℕ},
      flagStop G m e φ.flagged = some j → s2 = 0 →
      locationFlagTraj G e φ.flagged (j + 1) + x ∈ V → x + g + l ∈ V →
      flagInfo G φ.flagged j = o → g + δ o (syn Mm g) ∈ V →
      syn Mm x = syn Mm g → Decodes V 0 (flagCore G B m δ e φ) l := by
    intro x o g j hst h2 hx hgl ho hδ hxg
    obtain ⟨hb, ht⟩ := round_clean hV hMV hB (locationFlagTraj G e φ.flagged (j + 1)) φ.bare h2
    have hsyn : roundBits B m (locationFlagTraj G e φ.flagged (j + 1)) φ.bare = syn Mm g := by
      rw [hb, syn_eq_of_add_mem hV hMV hx, hxg]
    refine decodes_zero_iff.2 ?_
    have : flagCore G B m δ e φ + l =
        (roundTraj B (locationFlagTraj G e φ.flagged (j + 1)) φ.bare m +
          locationFlagTraj G e φ.flagged (j + 1)) + (locationFlagTraj G e φ.flagged (j + 1) + x) +
          (x + g + l) + (g + δ o (syn Mm g)) := by
      simp only [flagCore, hst, ho, hsyn]
      f2_abel
    rw [this]
    exact V.add_mem (V.add_mem (V.add_mem ht hx) hgl) hδ
  by_cases h1 : s1 = 0
  · -- a fault-free flagged round
    have hz : ∀ j < m, (G j).faults (φ.flagged j) = 0 := fun j hj =>
      (Finset.sum_eq_zero_iff.1 h1) j (Finset.mem_range.2 hj)
    have htr : ∀ k ≤ m, locationFlagTraj G e φ.flagged k + e ∈ V := fun k hk =>
      flagTraj_clean (k₀ := 0) hMV hG e φ.flagged k (Nat.zero_le _) hk
        fun j _ hj => hz j (by omega)
    obtain ⟨f, hf, hm⟩ := hd
    cases hst : flagStop G m e φ.flagged with
    | none =>
      have h : Decodes V r (locationFlagTraj G e φ.flagged m) l := by
        refine ⟨f, hf, ?_⟩
        have : locationFlagTraj G e φ.flagged m + f + l = (locationFlagTraj G e φ.flagged m + e) +
            (e + f + l) := by
          f2_abel
        rw [this]
        exact V.add_mem (htr m le_rfl) hm
      have hc : flagCore G B m δ e φ = locationFlagTraj G e φ.flagged m := by
        simp only [flagCore, hst]
      rw [hc]
      exact h.mono (by omega)
    | some j =>
      obtain ⟨hj, ht, -⟩ := flagStop_eq_some hst
      obtain ⟨hti, hfl⟩ := trig_clean hV hMV hG hj (hz j hj) (htr j hj.le)
      have hne : Symp.form e (M j) ≠ 0 := hti.1 ht
      have hef : e + f ∈ Symp.dual V := by
        have : e + f = (e + f + l) + l := by f2_abel
        rw [this]
        exact (Symp.dual V).add_mem (hV hm) hl
      have hr : r ≠ 0 := by
        rintro rfl
        rw [Symp.weight_eq_zero.1 (Nat.le_zero.1 hf), add_zero] at hef
        exact hne ((Symp.mem_dual'.1 hef) _ (hMV j hj))
      have h2 : s2 = 0 := by omega
      have hsyn : syn Mm e = syn Mm f := by
        have h0 := syn_eq_zero_of_dual hMV hef
        rw [syn_add] at h0
        rw [← sub_eq_zero, f2_sub]
        exact h0
      have ho : flagInfo G φ.flagged j = none := by
        simp [flagInfo, hfl]
      exact (hfin hst h2 (htr (j + 1) hj) hm ho (hδ0 f (hf.trans (by omega))) hsyn).mono
        (Nat.zero_le _)
  · -- exactly one faulty flagged measurement, no input errors
    obtain ⟨j0, hj0m, hj0⟩ : ∃ j0 ∈ range m, (G j0).faults (φ.flagged j0) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h1 (Finset.sum_eq_zero hcon)
    have hj0m' := Finset.mem_range.1 hj0m
    have hr : r = 0 := by
      have := Finset.single_le_sum (f := fun j => (G j).faults (φ.flagged j))
        (fun _ _ => Nat.zero_le _) hj0m
      omega
    have h2 : s2 = 0 := by
      have := Finset.single_le_sum (f := fun j => (G j).faults (φ.flagged j))
        (fun _ _ => Nat.zero_le _) hj0m
      omega
    have hone : (G j0).faults (φ.flagged j0) ≤ 1 := by
      have := Finset.single_le_sum (f := fun j => (G j).faults (φ.flagged j))
        (fun _ _ => Nat.zero_le _) hj0m
      omega
    have hz : ∀ j < m, j ≠ j0 → (G j).faults (φ.flagged j) = 0 := by
      intro j hj hne
      have := faults_pair_le (f := fun j => (G j).faults (φ.flagged j)) hj hj0m' hne
      omega
    subst hr
    have hel : e + l ∈ V := decodes_zero_iff.1 hd
    have he : e ∈ Symp.dual V := by
      have : e = (e + l) + l := by f2_abel
      rw [this]
      exact (Symp.dual V).add_mem (hV hel) hl
    have hpre : ∀ k ≤ j0, locationFlagTraj G e φ.flagged k + e ∈ V := fun k hk =>
      flagTraj_clean (k₀ := 0) hMV hG e φ.flagged k (Nat.zero_le _) (by omega)
        fun j _ hj => hz j (by omega) (by omega)
    obtain ⟨a, g, hout, hg0, hgH⟩ := (hG j0).single (locationFlagTraj G e φ.flagged j0)
        (φ.flagged j0) hone
    have hpost : ∀ k, j0 + 1 ≤ k → k ≤ m → locationFlagTraj G e φ.flagged k + (e + g) ∈ V := by
      intro k hk hkm
      have h := flagTraj_clean (k₀ := j0 + 1) hMV hG e φ.flagged k hk hkm
        fun j hj1 hj2 => hz j (by omega) (by omega)
      have : locationFlagTraj G e φ.flagged k + (e + g) = (locationFlagTraj G e φ.flagged k +
          locationFlagTraj G e φ.flagged (j0 + 1)) + (locationFlagTraj G e φ.flagged j0 + e) +
              a • M j0 := by
        change _ = _ + ((G j0).out _ _) + _ + _
        rw [hout]
        f2_abel
      rw [this]
      exact V.add_mem (V.add_mem h (hpre j0 le_rfl)) (V.smul_mem a (hMV j0 hj0m'))
    have hsyng : syn Mm (e + g) = syn Mm g := by
      rw [syn_add, syn_eq_zero_of_dual hMV he, zero_add]
    have hgl : e + g + g + l ∈ V := by
      rwa [show e + g + g + l = e + l by f2_abel]
    cases hst : flagStop G m e φ.flagged with
    | none =>
      have hnt := flagStop_eq_none hst j0 hj0m'
      have hf0 : (G j0).flag (φ.flagged j0) = 0 := by
        by_contra h
        exact hnt (Or.inr h)
      have hw : Symp.weight g ≤ 1 := (hg0 hf0).trans hone
      have hc : flagCore G B m δ e φ = locationFlagTraj G e φ.flagged m := by
        simp only [flagCore, hst]
      rw [hc]
      refine ⟨g, hw.trans (by omega), ?_⟩
      have : locationFlagTraj G e φ.flagged m + g + l =
          (locationFlagTraj G e φ.flagged m + (e + g)) + (e + l) := by f2_abel
      rw [this]
      exact V.add_mem (hpost m (by omega) le_rfl) hel
    | some j =>
      obtain ⟨hj, ht, hmin⟩ := flagStop_eq_some hst
      have hjj0 : j0 ≤ j := by
        by_contra hlt
        push Not at hlt
        have hc := trig_clean hV hMV hG (hlt.trans hj0m') (hz j (by omega) (by omega))
          (hpre j hlt.le)
        exact hc.1.1 ht ((Symp.mem_dual'.1 he) _ (hMV j (by omega)))
      have hx := hpost (j + 1) (by omega) (by omega)
      by_cases hfl : (G j0).flag (φ.flagged j0) = 0
      · have hw : Symp.weight g ≤ 1 := (hg0 hfl).trans hone
        have ho : flagInfo G φ.flagged j = none := by
          rcases Nat.eq_or_lt_of_le hjj0 with rfl | hlt
          · simp [flagInfo, hfl]
          · have hc := trig_clean hV hMV hG hj (hz j hj (by omega)) (hpost j hlt (by omega))
            simp [flagInfo, hc.2]
        exact (hfin hst h2 hx hgl ho (hδ0 g hw) hsyng).mono (Nat.zero_le _)
      · have hjeq : j = j0 := by
          by_contra hne
          exact hmin j0 (lt_of_le_of_ne hjj0 (Ne.symm hne)) (Or.inr hfl)
        subst hjeq
        have ho : flagInfo G φ.flagged j = some j := by
          simp [flagInfo, hfl]
        exact (hfin hst h2 hx hgl ho (hδF j hj g (hgH hfl)) hsyng).mono (Nat.zero_le _)

/-- **Flag error correction satisfies ECCP for one fault** (Chao–Reichardt; Gottesman,
Definition 10.18 with `t = 1`). -/
theorem locationFlagEC_isECCP (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hG : ∀ j, (G j).IsFlagStep (M j) (H j)) (hB : ∀ j, (B j).IsMeasStep (M j) 0)
    {δ : Option ℕ → (Fin m → F2) → Symp ι F2}
    (hδ0 : ∀ g, Symp.weight g ≤ 1 → g + δ none (syn (fun j : Fin m => M j) g) ∈ V)
    (hδF : ∀ j < m, ∀ g ∈ H j, g + δ (some j) (syn (fun j : Fin m => M j) g) ∈ V) :
    (locationFlagEC G B m δ).IsECCP V 1 := fun _ _ _ φ hl hd hs =>
  (flagEC_decodes hV hMV hG hB hδ0 hδF φ hl hd hs).mono hs

/-- **Without faults, flag error correction returns every input to the code space** (ECRP with
`t = 0`), for a decoder whose correction has the syndrome it is given. -/
theorem locationFlagEC_isECRP_zero (hV : V ≤ Symp.dual V) (hMV : ∀ j < m, M j ∈ V)
    (hspan : ∀ x, syn (fun j : Fin m => M j) x = 0 → x ∈ Symp.dual V)
    (hG : ∀ j, (G j).IsFlagStep (M j) (H j)) (hB : ∀ j, (B j).IsMeasStep (M j) 0)
    {δ : Option ℕ → (Fin m → F2) → Symp ι F2}
    (hδ : ∀ x, syn (fun j : Fin m => M j) (δ none (syn (fun j : Fin m => M j) x)) =
      syn (fun j : Fin m => M j) x) :
    (locationFlagEC G B m δ).IsECRP V 0 := by
  intro e φ hφ
  set Mm : Fin m → Symp ι F2 := fun j => M j with hMm
  have hfa : (locationFlagEC G B m δ).faults φ = (∑ j ∈ range m, (G j).faults (φ.flagged j)) +
      roundFaults B m φ.bare + Symp.weight φ.corr := rfl
  have hφ0 : (locationFlagEC G B m δ).faults φ = 0 := Nat.le_zero.1 hφ
  rw [hfa] at hφ0
  have hc0 : φ.corr = 0 := Symp.weight_eq_zero.1 (by omega)
  have h2 : roundFaults B m φ.bare = 0 := by omega
  have hz : ∀ j < m, (G j).faults (φ.flagged j) = 0 := fun j hj =>
    (Finset.sum_eq_zero_iff.1 (by omega : (∑ j ∈ range m, (G j).faults (φ.flagged j)) = 0)) j
      (Finset.mem_range.2 hj)
  have htr : ∀ k ≤ m, locationFlagTraj G e φ.flagged k + e ∈ V := fun k hk =>
    flagTraj_clean (k₀ := 0) hMV hG e φ.flagged k (Nat.zero_le _) hk fun j _ hj => hz j (by omega)
  refine ⟨0, by simp, ?_⟩
  change flagCore G B m δ e φ + φ.corr + 0 ∈ Symp.dual V
  rw [hc0, add_zero, add_zero]
  refine hspan _ ?_
  cases hst : flagStop G m e φ.flagged with
  | none =>
    have hnt := flagStop_eq_none hst
    have hsyn : syn Mm e = 0 := by
      funext j
      have hc := trig_clean hV hMV hG j.isLt (hz j j.isLt) (htr j j.isLt.le)
      by_contra hne
      exact hnt j j.isLt (hc.1.2 hne)
    have hc : flagCore G B m δ e φ = locationFlagTraj G e φ.flagged m := by
      simp only [flagCore, hst]
    rw [hc, syn_eq_of_add_mem hV hMV (htr m le_rfl), hsyn]
  | some j =>
    obtain ⟨hj, -, -⟩ := flagStop_eq_some hst
    have hfl := (trig_clean hV hMV hG hj (hz j hj) (htr j hj.le)).2
    obtain ⟨hb, ht⟩ := round_clean hV hMV hB (locationFlagTraj G e φ.flagged (j + 1)) φ.bare h2
    have hx := htr (j + 1) hj
    have hsyn : roundBits B m (locationFlagTraj G e φ.flagged (j + 1)) φ.bare = syn Mm e := by
      rw [hb, syn_eq_of_add_mem hV hMV hx]
    have ho : flagInfo G φ.flagged j = none := by
      simp [flagInfo, hfl]
    have hc : flagCore G B m δ e φ = roundTraj B (locationFlagTraj G e φ.flagged (j + 1)) φ.bare m +
        δ none (syn Mm e) := by
      simp only [flagCore, hst, ho, hsyn]
    have hre : roundTraj B (locationFlagTraj G e φ.flagged (j + 1)) φ.bare m + e ∈ V := by
      have : roundTraj B (locationFlagTraj G e φ.flagged (j + 1)) φ.bare m + e =
          (roundTraj B (locationFlagTraj G e φ.flagged (j + 1)) φ.bare m +
            locationFlagTraj G e φ.flagged (j + 1)) +
                (locationFlagTraj G e φ.flagged (j + 1) + e) := by f2_abel
      rw [this]
      exact V.add_mem ht hx
    rw [hc, syn_add, syn_eq_of_add_mem hV hMV hre, hδ, f2_add_self]

end FlagEC

end PauliFrame
