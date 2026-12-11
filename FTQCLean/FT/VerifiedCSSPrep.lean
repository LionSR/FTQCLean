/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CatPreparation
import FTQCLean.Codes.Quantum.Small

/-!
# Verification of CSS codewords by comparison (Figures 13.1–13.3)

This file formalizes Gottesman's Section 13.1.2 in the Pauli-frame model of
`FTQCLean.FT.FrameGadgets`: encoded CSS stabilizer states (`|0̄⟩`, `|+̄⟩`) prepared by
non-fault-tolerant encoders and verified by comparing them with other copies through transversal
`CNOT`s and transversal measurements, with post-selection. It proves that the hierarchical
(two-level) verification of Figure 13.2 satisfies PPP and PCP for every CSS code and every `t`,
and that the optimized verification of Figure 13.3 does so for `t = 1` for every CSS code whose
`Z`-type checks form a perfect code of covering radius one, in particular for the Steane code.
With these ancillas Steane error correction (Theorem 12.5) and Steane measurement are fault
tolerant with no hypothesis on the ancillas beyond the exactness of a fault-free encoder.

## The fault model

The Pauli-frame model with stochastic Pauli faults, as in `FTQCLean.FT.FTPreparation`. A CSS-type
stabilizer state has stabilizer space `PauliFrame.cssHat A B`: `X` part in `A`, `Z` part in `B`
(`zeroHat C = cssHat C_X C_X^⊥`, `plusHat C = cssHat C_Z^⊥ C_Z`). A non-fault-tolerant encoder is an
arbitrary `PrepGadget`, exact when it has no fault (`E.out φ ∈ cssHat A B` when `E.faults φ = 0`):
with faults its output is arbitrary (a single fault can cause many errors).

A *comparison* of the kept block `K` with another copy `a` is a transversal `CNOT` followed by
the transversal measurement of `a`; its faults are the Pauli faults after the `CNOT`s (control
part `ctrl`, target part `tgt`) and the flips of the measurement outcomes. Measurement records
are flips relative to the ideal record, which is a random element of `B` (`X`-basis) or of `A`
(`Z`-basis); the comparison accepts when the record lies in `B` (resp. `A`), which does not
depend on the ideal record.

* The **phase comparison** (`PauliFrame.phaseOut`, `PauliFrame.phaseRec`) has `a` as control
  and `K` as target and measures `a` in the `X` basis: `Z` errors of `K` are copied to `a` and
  detected, `X` errors of `a` are copied to `K`.
* The **bit-flip comparison** (`PauliFrame.bitOut`, `PauliFrame.bitRec`) has `K` as control and
  `a` as target and measures `a` in the `Z` basis: `X` errors of `K` are copied to `a` and
  detected, `Z` errors of `a` are copied to `K`.

## Main results

* **Figure 13.2, two-level verification** (`PauliFrame.twoLevelPrep_decodes`): `(t + 1)²` copies
  from a non-fault-tolerant encoder; in each of `t + 1` groups the first copy is compared for
  phase errors with the other `t`, and the `t + 1` survivors are compared for bit flips with the
  first one; the state is kept when every comparison accepts. With `s ≤ t` faults in an accepted
  branch the output is at most `s` errors away from the target, for every CSS code and every
  `t`; the faults of the encoders do not count at all (only those of the comparisons, each of
  which touches one qubit).
* `PauliFrame.twoLevelPrep_isPPP`, `PauliFrame.twoLevelPrep_isPCP`: PPP and PCP for `|0̄⟩` and
  `|+̄⟩`; `PauliFrame.twoLevelPrep_accepts`: a fault-free branch is accepted.
* `PauliFrame.steaneEC_twoLevel_isFTEC`, `PauliFrame.steaneMeas_twoLevel_isNDMCP`: Theorem 12.5
  with two-level verified ancillas.
* **Figure 13.3** (`PauliFrame.fig133_decodes`): for `t = 1` a single bit-flip comparison of two
  copies suffices when every `Z` frame is within one error of `B` (the Hamming code is perfect:
  "every state passes a 1-filter for phase errors").
* `PauliFrame.steane_fig133_zero_isPPP`, `PauliFrame.steane_fig133_zero_isPCP`,
  `PauliFrame.steane_fig133_plus_isPPP`, `PauliFrame.steane_fig133_plus_isPCP`,
  `PauliFrame.steane_steaneEC_fig133_isFTEC`: the `|0̄⟩` of the Steane code verified as in
  Figure 13.3, and `|+̄⟩` obtained from it by a transversal Hadamard (as in Section 14.5.3), make
  Steane EC for the 7-qubit code fault tolerant for `t = 1`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 13.1.2 (Figures 13.1–13.3, pp. 227–229), Section 13.1.3, Section 14.5.3 (the
`|+⟩` ancillas "are created by making a `|0⟩` and performing the transversal Hadamard gate"),
Theorem 12.5.
-/

open Finset

namespace PauliFrame

/-! ### CSS-type stabilizer states and errors supported on a set -/

section Near

variable {ι : Type*}

/-- The stabilizer space of a CSS-type stabilizer state: `X` part in `A`, `Z` part in `B`. -/
def cssHat (A B : Submodule F2 (ι → F2)) : Submodule F2 (Symp ι F2) :=
  A.comap Symp.x ⊓ B.comap Symp.z

theorem mem_cssHat {A B : Submodule F2 (ι → F2)} {v : Symp ι F2} :
    v ∈ cssHat A B ↔ Symp.x v ∈ A ∧ Symp.z v ∈ B :=
  Iff.rfl

theorem zeroHat_eq_cssHat [Fintype ι] (C : CSSCode ι) : zeroHat C = cssHat C.C_X C.C_X.dual :=
  rfl

theorem plusHat_eq_cssHat [Fintype ι] (C : CSSCode ι) : plusHat C = cssHat C.C_Z.dual C.C_Z :=
  rfl

/-- A word vanishing outside `U`. -/
def Off (U : Finset ι) (w : ι → F2) : Prop :=
  ∀ i ∉ U, w i = 0

/-- A word that differs from an element of `S` by a word vanishing outside `U`. -/
def Near (S : Submodule F2 (ι → F2)) (U : Finset ι) (w : ι → F2) : Prop :=
  ∃ s ∈ S, Off U (w + s)

variable {S : Submodule F2 (ι → F2)} {U : Finset ι} {w w' : ι → F2}

theorem Off.add (h : Off U w) (h' : Off U w') : Off U (w + w') := fun i hi => by
  rw [Pi.add_apply, h i hi, h' i hi, add_zero]

theorem Off.mono {U' : Finset ι} (h : Off U w) (hU : U ⊆ U') : Off U' w :=
  fun i hi => h i fun hiU => hi (hU hiU)

theorem near_of_mem (hw : w ∈ S) : Near S U w :=
  ⟨w, hw, fun i _ => by rw [f2_add_self]; rfl⟩

theorem Near.add (h : Near S U w) (h' : Near S U w') : Near S U (w + w') := by
  obtain ⟨s, hs, ho⟩ := h
  obtain ⟨s', hs', ho'⟩ := h'
  refine ⟨s + s', S.add_mem hs hs', ?_⟩
  have : w + w' + (s + s') = (w + s) + (w' + s') := by f2_abel
  rw [this]
  exact ho.add ho'

theorem Near.add_off (h : Near S U w) (h' : Off U w') : Near S U (w + w') := by
  obtain ⟨s, hs, ho⟩ := h
  refine ⟨s, hs, ?_⟩
  have : w + w' + s = (w + s) + w' := by f2_abel
  rw [this]
  exact ho.add h'

theorem Near.add_mem (h : Near S U w) {s : ι → F2} (hs : s ∈ S) : Near S U (w + s) :=
  h.add (near_of_mem hs)

theorem Near.of_add_mem {s : ι → F2} (h : w + s ∈ S) (hs : s ∈ S) : Near S U w := by
  have : w = (w + s) + s := by f2_abel
  rw [this]
  exact (near_of_mem h).add_mem hs

theorem Near.of_add_mem_add_off {s o : ι → F2} (h : w + s + o ∈ S) (hs : s ∈ S) (ho : Off U o) :
    Near S U w := by
  have : w = (w + s + o) + s + o := by f2_abel
  rw [this]
  exact ((near_of_mem h).add_mem hs).add_off ho

/-- **Frames close to a CSS-type stabilizer state.** If the `X` part of `v` is in `A` and its `Z`
part is in `B` up to words vanishing outside `U`, the frame is at most `|U|` errors away from the
state. -/
theorem decodes_cssHat_of_near [Fintype ι] {A B : Submodule F2 (ι → F2)} {v : Symp ι F2}
    (hx : Near A U (Symp.x v)) (hz : Near B U (Symp.z v)) : Decodes (cssHat A B) U.card v 0 := by
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨b, hb, hbz⟩ := hz
  refine ⟨Symp.mk (Symp.x v + a) (Symp.z v + b), weight_mk_le_card U fun i hi =>
    ⟨hax i hi, hbz i hi⟩, ?_⟩
  rw [add_zero, mem_cssHat]
  simp only [map_add, Symp.x_mk, Symp.z_mk]
  constructor
  · rw [show Symp.x v + (Symp.x v + a) = a by f2_abel]; exact ha
  · rw [show Symp.z v + (Symp.z v + b) = b by f2_abel]; exact hb

theorem x_off_of_support_subset [Fintype ι] {v : Symp ι F2} (h : Symp.support v ⊆ U) :
    Off U (Symp.x v) := fun i hi => by
  by_contra hne
  exact hi (h (Symp.mem_support.2 (Or.inl hne)))

theorem z_off_of_support_subset [Fintype ι] {v : Symp ι F2} (h : Symp.support v ⊆ U) :
    Off U (Symp.z v) := fun i hi => by
  by_contra hne
  exact hi (h (Symp.mem_support.2 (Or.inr hne)))

end Near

/-! ### Comparisons -/

section Compare

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The faults of a comparison: the Pauli faults after the transversal `CNOT` on the control and
the target block, and the flips of the transversal measurement. -/
structure CompareFaults (ι : Type*) [Fintype ι] where
  /-- The faults on the control block after the transversal `CNOT`. -/
  ctrl : Symp ι F2
  /-- The faults on the target block after the transversal `CNOT`. -/
  tgt : Symp ι F2
  /-- The flips of the transversal measurement. -/
  flip : ι → F2

/-- The number of faulty locations of a comparison: the faulty `CNOT`s and measurements. -/
def CompareFaults.count (ψ : CompareFaults ι) : ℕ :=
  gateCount ψ.ctrl ψ.tgt + hammingNorm ψ.flip

/-- The qubits touched by the faults of a comparison. -/
def CompareFaults.supp (ψ : CompareFaults ι) : Finset ι :=
  Symp.support ψ.ctrl ∪ Symp.support ψ.tgt ∪ univ.filter fun i => ψ.flip i ≠ 0

/-- The fault-free comparison. -/
def CompareFaults.none : CompareFaults ι := ⟨0, 0, 0⟩

theorem CompareFaults.card_supp_le (ψ : CompareFaults ι) : ψ.supp.card ≤ ψ.count :=
  (Finset.card_union_le _ _).trans le_rfl

theorem CompareFaults.supp_eq_empty {ψ : CompareFaults ι} (h : ψ.count = 0) : ψ.supp = ∅ := by
  have := ψ.card_supp_le
  exact Finset.card_eq_zero.1 (by omega)

theorem CompareFaults.ctrl_eq_zero {ψ : CompareFaults ι} (h : ψ.count = 0) : ψ.ctrl = 0 := by
  have h1 : (Symp.support ψ.ctrl ∪ Symp.support ψ.tgt).card = 0 := by
    unfold CompareFaults.count gateCount at h; omega
  rw [Finset.card_eq_zero, Finset.union_eq_empty] at h1
  exact Symp.support_eq_empty.1 h1.1

theorem CompareFaults.tgt_eq_zero {ψ : CompareFaults ι} (h : ψ.count = 0) : ψ.tgt = 0 := by
  have h1 : (Symp.support ψ.ctrl ∪ Symp.support ψ.tgt).card = 0 := by
    unfold CompareFaults.count gateCount at h; omega
  rw [Finset.card_eq_zero, Finset.union_eq_empty] at h1
  exact Symp.support_eq_empty.1 h1.2

theorem CompareFaults.flip_eq_zero {ψ : CompareFaults ι} (h : ψ.count = 0) : ψ.flip = 0 := by
  have h1 : hammingNorm ψ.flip = 0 := by unfold CompareFaults.count at h; omega
  exact hammingNorm_eq_zero.1 h1

theorem CompareFaults.count_none : (CompareFaults.none : CompareFaults ι).count = 0 := by
  simp [CompareFaults.count, CompareFaults.none, gateCount]

variable {U : Finset ι}

theorem CompareFaults.off_x_ctrl (ψ : CompareFaults ι) (h : ψ.supp ⊆ U) :
    Off U (Symp.x ψ.ctrl) :=
  x_off_of_support_subset ((Finset.subset_union_left.trans Finset.subset_union_left).trans h)

theorem CompareFaults.off_z_ctrl (ψ : CompareFaults ι) (h : ψ.supp ⊆ U) :
    Off U (Symp.z ψ.ctrl) :=
  z_off_of_support_subset ((Finset.subset_union_left.trans Finset.subset_union_left).trans h)

theorem CompareFaults.off_x_tgt (ψ : CompareFaults ι) (h : ψ.supp ⊆ U) :
    Off U (Symp.x ψ.tgt) :=
  x_off_of_support_subset ((Finset.subset_union_right.trans Finset.subset_union_left).trans h)

theorem CompareFaults.off_z_tgt (ψ : CompareFaults ι) (h : ψ.supp ⊆ U) :
    Off U (Symp.z ψ.tgt) :=
  z_off_of_support_subset ((Finset.subset_union_right.trans Finset.subset_union_left).trans h)

theorem CompareFaults.off_flip (ψ : CompareFaults ι) (h : ψ.supp ⊆ U) : Off U ψ.flip :=
  fun i hi => by
    by_contra hne
    exact hi (h (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)))

/-- The kept block after a **phase comparison** with the copy `a`: transversal `CNOT` with `a` as
control and the kept block `k` as target, then the faults on the target. -/
def phaseOut (k a : Symp ι F2) (ψ : CompareFaults ι) : Symp ι F2 :=
  (cnotFrame a k).2 + ψ.tgt

/-- The `X`-basis record of the copy `a` after a phase comparison, relative to the ideal
record: the `Z` errors of both blocks and the measurement flips. -/
def phaseRec (k a : Symp ι F2) (ψ : CompareFaults ι) : ι → F2 :=
  Symp.z ((cnotFrame a k).1 + ψ.ctrl) + ψ.flip

/-- The kept block after a **bit-flip comparison** with the copy `a`: transversal `CNOT` with the
kept block `k` as control and `a` as target, then the faults on the control. -/
def bitOut (k a : Symp ι F2) (ψ : CompareFaults ι) : Symp ι F2 :=
  (cnotFrame k a).1 + ψ.ctrl

/-- The `Z`-basis record of the copy `a` after a bit-flip comparison, relative to the ideal
record: the `X` errors of both blocks and the measurement flips. -/
def bitRec (k a : Symp ι F2) (ψ : CompareFaults ι) : ι → F2 :=
  Symp.x ((cnotFrame k a).2 + ψ.tgt) + ψ.flip

omit [DecidableEq ι] in
theorem x_phaseOut (k a : Symp ι F2) (ψ : CompareFaults ι) :
    Symp.x (phaseOut k a ψ) = Symp.x k + Symp.x a + Symp.x ψ.tgt := by
  simp [phaseOut, cnotFrame, add_assoc]

omit [DecidableEq ι] in
theorem z_phaseOut (k a : Symp ι F2) (ψ : CompareFaults ι) :
    Symp.z (phaseOut k a ψ) = Symp.z k + Symp.z ψ.tgt := by
  simp [phaseOut, cnotFrame]

omit [DecidableEq ι] in
theorem phaseRec_eq (k a : Symp ι F2) (ψ : CompareFaults ι) :
    phaseRec k a ψ = Symp.z a + Symp.z k + Symp.z ψ.ctrl + ψ.flip := by
  simp [phaseRec, cnotFrame]

omit [DecidableEq ι] in
theorem x_bitOut (k a : Symp ι F2) (ψ : CompareFaults ι) :
    Symp.x (bitOut k a ψ) = Symp.x k + Symp.x ψ.ctrl := by
  simp [bitOut, cnotFrame]

omit [DecidableEq ι] in
theorem z_bitOut (k a : Symp ι F2) (ψ : CompareFaults ι) :
    Symp.z (bitOut k a ψ) = Symp.z k + Symp.z a + Symp.z ψ.ctrl := by
  simp [bitOut, cnotFrame, add_assoc]

omit [DecidableEq ι] in
theorem bitRec_eq (k a : Symp ι F2) (ψ : CompareFaults ι) :
    bitRec k a ψ = Symp.x a + Symp.x k + Symp.x ψ.tgt + ψ.flip := by
  simp [bitRec, cnotFrame]

end Compare

/-! ### Figure 13.2: two-level verification -/

section TwoLevel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Submodule F2 (ι → F2)}

/-- The frames of the kept block of a group during its phase comparisons with the copies
`a 0, a 1, …`. -/
def groupTraj (k₀ : Symp ι F2) (a : ℕ → Symp ι F2) (ψ : ℕ → CompareFaults ι) : ℕ → Symp ι F2
  | 0 => k₀
  | i + 1 => phaseOut (groupTraj k₀ a ψ i) (a i) (ψ i)

/-- The frames of the finally kept block during its bit-flip comparisons with the survivors
`a 0, a 1, …` of the other groups. -/
def keepTraj (k₀ : Symp ι F2) (a : ℕ → Symp ι F2) (ψ : ℕ → CompareFaults ι) : ℕ → Symp ι F2
  | 0 => k₀
  | i + 1 => bitOut (keepTraj k₀ a ψ i) (a i) (ψ i)

/-- With at most `t` faults spread over `t + 1` parts, one of the parts is fault-free. -/
theorem exists_eq_zero_of_sum_range_le {t : ℕ} {f : ℕ → ℕ}
    (h : ∑ i ∈ range (t + 1), f i ≤ t) : ∃ i ≤ t, f i = 0 := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ i ∈ range (t + 1), 1 ≤ f i := fun i hi =>
    Nat.one_le_iff_ne_zero.2 (hcon i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  have h2 := Finset.sum_le_sum h1
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h2
  omega

/-- Faults on the kept block after the comparisons keep its `Z` part near `B`. -/
theorem near_z_groupTraj_of_le {k₀ : Symp ι F2} {a : ℕ → Symp ι F2} {ψ : ℕ → CompareFaults ι}
    {U : Finset ι} {t : ℕ} (hU : ∀ i < t, (ψ i).supp ⊆ U) {j : ℕ} (hj : j ≤ t)
    (h : Near B U (Symp.z (groupTraj k₀ a ψ j))) : Near B U (Symp.z (groupTraj k₀ a ψ t)) := by
  have key : ∀ d, j + d ≤ t → Near B U (Symp.z (groupTraj k₀ a ψ (j + d))) := by
    intro d
    induction d with
    | zero => exact fun _ => h
    | succ d ih =>
      intro hd
      rw [← add_assoc, groupTraj, z_phaseOut]
      exact (ih (by omega)).add_off ((ψ (j + d)).off_z_tgt (hU _ (by omega)))
  have := key (t - j) (by omega)
  rwa [Nat.add_sub_cancel' hj] at this

/-- **One group of Figure 13.2 removes phase errors.** If the kept copy or one of the compared
copies is exact and every phase comparison accepts, the `Z` part of the survivor is in `B` up to
the qubits touched by the faults of the comparisons: a faithful comparison with an exact copy
certifies the `Z` part of the kept copy, and later comparisons only add their own faults. -/
theorem near_z_groupTraj {k₀ : Symp ι F2} {a : ℕ → Symp ι F2} {ψ : ℕ → CompareFaults ι}
    {U : Finset ι} {t : ℕ} (hU : ∀ i < t, (ψ i).supp ⊆ U)
    (hacc : ∀ i < t, phaseRec (groupTraj k₀ a ψ i) (a i) (ψ i) ∈ B)
    (hgood : k₀ ∈ cssHat A B ∨ ∃ i < t, a i ∈ cssHat A B) :
    Near B U (Symp.z (groupTraj k₀ a ψ t)) := by
  rcases hgood with hk | ⟨i, hi, ha⟩
  · exact near_z_groupTraj_of_le hU (Nat.zero_le t) (near_of_mem (mem_cssHat.1 hk).2)
  · refine near_z_groupTraj_of_le hU hi.le ?_
    have h := hacc i hi
    rw [phaseRec_eq] at h
    refine Near.of_add_mem_add_off (s := Symp.z (a i)) (o := Symp.z (ψ i).ctrl + (ψ i).flip)
      ?_ (mem_cssHat.1 ha).2 (((ψ i).off_z_ctrl (hU i hi)).add ((ψ i).off_flip (hU i hi)))
    convert h using 1
    f2_abel

/-- A group without faults keeps an exact copy. -/
theorem groupTraj_mem {k₀ : Symp ι F2} {a : ℕ → Symp ι F2} {ψ : ℕ → CompareFaults ι} {t : ℕ}
    (hk : k₀ ∈ cssHat A B) (ha : ∀ i < t, a i ∈ cssHat A B)
    (hψ : ∀ i < t, (ψ i).count = 0) : groupTraj k₀ a ψ t ∈ cssHat A B := by
  have key : ∀ m ≤ t, groupTraj k₀ a ψ m ∈ cssHat A B := by
    intro m
    induction m with
    | zero => exact fun _ => hk
    | succ m ih =>
      intro hm
      obtain ⟨hx, hz⟩ := mem_cssHat.1 (ih (by omega))
      obtain ⟨hax, -⟩ := mem_cssHat.1 (ha m (by omega))
      have ht := CompareFaults.tgt_eq_zero (hψ m (by omega))
      rw [groupTraj, mem_cssHat, x_phaseOut, z_phaseOut]
      simp only [ht, map_zero, add_zero]
      exact ⟨A.add_mem hx hax, hz⟩
  exact key t le_rfl

/-- **The second level of Figure 13.2 removes bit flips.** If the kept survivor or one of the
compared survivors is exact and every bit-flip comparison accepts, the `X` part of the output is
in `A` up to the qubits touched by the faults of the comparisons. -/
theorem near_x_keepTraj {k₀ : Symp ι F2} {a : ℕ → Symp ι F2} {ψ : ℕ → CompareFaults ι}
    {U : Finset ι} {t : ℕ} (hU : ∀ g < t, (ψ g).supp ⊆ U)
    (hacc : ∀ g < t, bitRec (keepTraj k₀ a ψ g) (a g) (ψ g) ∈ A)
    (hgood : k₀ ∈ cssHat A B ∨ ∃ g < t, a g ∈ cssHat A B) :
    Near A U (Symp.x (keepTraj k₀ a ψ t)) := by
  have prop : ∀ j ≤ t, Near A U (Symp.x (keepTraj k₀ a ψ j)) →
      Near A U (Symp.x (keepTraj k₀ a ψ t)) := by
    intro j hj h
    have key : ∀ d, j + d ≤ t → Near A U (Symp.x (keepTraj k₀ a ψ (j + d))) := by
      intro d
      induction d with
      | zero => exact fun _ => h
      | succ d ih =>
        intro hd
        rw [← add_assoc, keepTraj, x_bitOut]
        exact (ih (by omega)).add_off ((ψ (j + d)).off_x_ctrl (hU _ (by omega)))
    have := key (t - j) (by omega)
    rwa [Nat.add_sub_cancel' hj] at this
  rcases hgood with hk | ⟨g, hg, ha⟩
  · exact prop 0 (Nat.zero_le t) (near_of_mem (mem_cssHat.1 hk).1)
  · refine prop g hg.le ?_
    have h := hacc g hg
    rw [bitRec_eq] at h
    refine Near.of_add_mem_add_off (s := Symp.x (a g)) (o := Symp.x (ψ g).tgt + (ψ g).flip)
      ?_ (mem_cssHat.1 ha).1 (((ψ g).off_x_tgt (hU g hg)).add ((ψ g).off_flip (hU g hg)))
    convert h using 1
    f2_abel

/-- The `Z` errors of the compared survivors propagate into the kept block; if each of them is
near `B`, so is the output. -/
theorem near_z_keepTraj {k₀ : Symp ι F2} {a : ℕ → Symp ι F2} {ψ : ℕ → CompareFaults ι}
    {U : Finset ι} {t : ℕ} (hU : ∀ g < t, (ψ g).supp ⊆ U) (h0 : Near B U (Symp.z k₀))
    (ha : ∀ g < t, Near B U (Symp.z (a g))) : Near B U (Symp.z (keepTraj k₀ a ψ t)) := by
  have key : ∀ m ≤ t, Near B U (Symp.z (keepTraj k₀ a ψ m)) := by
    intro m
    induction m with
    | zero => exact fun _ => h0
    | succ m ih =>
      intro hm
      rw [keepTraj, z_bitOut]
      exact ((ih (by omega)).add (ha m (by omega))).add_off ((ψ m).off_z_ctrl (hU m (by omega)))
  exact key t le_rfl

/-- A branch of the two-level verification: the encoder branches (`enc g 0` is the kept copy of
group `g`, `enc g (i + 1)` its `i`-th compared copy), the faults of the phase comparisons
(`phase g i`) and those of the bit-flip comparisons of the kept survivor with the survivor of
group `g + 1` (`bit g`). -/
structure TwoLevelFaults (ι Φe : Type*) [Fintype ι] where
  /-- The encoder branches. -/
  enc : ℕ → ℕ → Φe
  /-- The faults of the phase comparisons. -/
  phase : ℕ → ℕ → CompareFaults ι
  /-- The faults of the bit-flip comparisons. -/
  bit : ℕ → CompareFaults ι

variable {Φe : Type*}

/-- The frame of the survivor of group `g`. -/
def survivor (E : PrepGadget ι Φe) (t : ℕ) (φ : TwoLevelFaults ι Φe) (g : ℕ) : Symp ι F2 :=
  groupTraj (E.out (φ.enc g 0)) (fun i => E.out (φ.enc g (i + 1))) (φ.phase g) t

/-- The verification accepts: every phase comparison reports a record in `B` and every bit-flip
comparison a record in `A`. -/
def TwoLevelFaults.Accepted (E : PrepGadget ι Φe) (A B : Submodule F2 (ι → F2)) (t : ℕ)
    (φ : TwoLevelFaults ι Φe) : Prop :=
  (∀ g ≤ t, ∀ i < t, phaseRec (groupTraj (E.out (φ.enc g 0)) (fun i => E.out (φ.enc g (i + 1)))
      (φ.phase g) i) (E.out (φ.enc g (i + 1))) (φ.phase g i) ∈ B) ∧
    ∀ g < t, bitRec (keepTraj (survivor E t φ 0) (fun g => survivor E t φ (g + 1)) φ.bit g)
      (survivor E t φ (g + 1)) (φ.bit g) ∈ A

/-- The faults of group `g`: its `t + 1` encoders and its `t` phase comparisons. -/
def TwoLevelFaults.groupFaults (E : PrepGadget ι Φe) (t : ℕ) (φ : TwoLevelFaults ι Φe)
    (g : ℕ) : ℕ :=
  ∑ i ∈ range (t + 1), E.faults (φ.enc g i) + ∑ i ∈ range t, (φ.phase g i).count

/-- The qubits touched by the faults of all the comparisons. -/
def TwoLevelFaults.supp (t : ℕ) (φ : TwoLevelFaults ι Φe) : Finset ι :=
  ((range (t + 1)).biUnion fun g => (range t).biUnion fun i => (φ.phase g i).supp) ∪
    (range t).biUnion fun g => (φ.bit g).supp

/-- **The two-level verified preparation of Figure 13.2** of the CSS-type stabilizer state
`cssHat A B` from a non-fault-tolerant encoder `E`: `(t + 1)²` encoded copies in `t + 1` groups,
`t` phase comparisons per group and `t` bit-flip comparisons of the survivors, post-selected on
acceptance. -/
def twoLevelPrep (E : PrepGadget ι Φe) (A B : Submodule F2 (ι → F2)) (t : ℕ) :
    PrepGadget ι {φ : TwoLevelFaults ι Φe // φ.Accepted E A B t} where
  out φ := keepTraj (survivor E t φ.val 0) (fun g => survivor E t φ.val (g + 1)) φ.val.bit t
  faults φ := ∑ g ∈ range (t + 1), φ.val.groupFaults E t g + ∑ g ∈ range t, (φ.val.bit g).count

theorem TwoLevelFaults.card_supp_le (E : PrepGadget ι Φe) (t : ℕ) (φ : TwoLevelFaults ι Φe) :
    (φ.supp t).card ≤
      ∑ g ∈ range (t + 1), φ.groupFaults E t g + ∑ g ∈ range t, (φ.bit g).count := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun g _ => ?_)
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum fun i _ => (φ.phase g i).card_supp_le).trans ?_
    exact Nat.le_add_left _ _
  · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun g _ => (φ.bit g).card_supp_le)

/-- **Figure 13.2 (Gottesman, Section 13.1.2).** Let the encoder be exact when it has no fault.
If an accepted branch of the two-level verification has `s ≤ t` faults, its output is at most `s`
errors away from the target `cssHat A B`.

Proof: in each group one of the `t + 1` encoders is exact, so the survivor has its `Z` part in `B`
up to the qubits touched by its comparisons (`near_z_groupTraj`); one of the `t + 1` groups has no
fault at all, so its survivor is exact and certifies the `X` part of the output
(`near_x_keepTraj`); the `Z` errors of the survivors propagate into the output but are near `B`
(`near_z_keepTraj`). The total error is supported on the qubits touched by faulty comparisons. -/
theorem twoLevelPrep_decodes {E : PrepGadget ι Φe} {t : ℕ}
    (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ cssHat A B) (φ : {φ : TwoLevelFaults ι Φe //
      φ.Accepted E A B t}) (hφ : (twoLevelPrep E A B t).faults φ ≤ t) :
    Decodes (cssHat A B) ((twoLevelPrep E A B t).faults φ) ((twoLevelPrep E A B t).out φ) 0 := by
  obtain ⟨φ, hP, hBit⟩ := φ
  change ∑ g ∈ range (t + 1), φ.groupFaults E t g + ∑ g ∈ range t, (φ.bit g).count ≤ t at hφ
  change Decodes _ (∑ g ∈ range (t + 1), φ.groupFaults E t g + ∑ g ∈ range t, (φ.bit g).count)
    (keepTraj (survivor E t φ 0) (fun g => survivor E t φ (g + 1)) φ.bit t) 0
  set U := φ.supp t
  have hsuppP : ∀ g ≤ t, ∀ i < t, (φ.phase g i).supp ⊆ U := fun g hg i hi =>
    ((Finset.subset_biUnion_of_mem (fun i => (φ.phase g i).supp) (Finset.mem_range.2 hi)).trans
      (Finset.subset_biUnion_of_mem (fun g => (range t).biUnion fun i => (φ.phase g i).supp)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hg)))).trans Finset.subset_union_left
  have hsuppB : ∀ g < t, (φ.bit g).supp ⊆ U := fun g hg =>
    (Finset.subset_biUnion_of_mem (fun g => (φ.bit g).supp) (Finset.mem_range.2 hg)).trans
      Finset.subset_union_right
  have hgroup : ∀ g ≤ t, φ.groupFaults E t g ≤ t := fun g hg => by
    have := Finset.single_le_sum (f := fun g => φ.groupFaults E t g) (s := range (t + 1))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show g < t + 1 by omega))
    omega
  -- every survivor has its `Z` part near `B`
  have hzsurv : ∀ g ≤ t, Near B U (Symp.z (survivor E t φ g)) := by
    intro g hg
    have henc : ∑ i ∈ range (t + 1), E.faults (φ.enc g i) ≤ t := by
      have := hgroup g hg
      unfold TwoLevelFaults.groupFaults at this
      omega
    obtain ⟨i, hi, hi0⟩ := exists_eq_zero_of_sum_range_le henc
    refine near_z_groupTraj (A := A) (hsuppP g hg) (hP g hg) ?_
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact Or.inl (hE _ hi0)
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_lt hipos
      exact Or.inr ⟨i', by omega, hE _ (by simpa using hi0)⟩
  -- some group has no fault: its survivor is exact
  obtain ⟨g₀, hg₀, hg₀0⟩ := exists_eq_zero_of_sum_range_le (t := t)
    (f := fun g => φ.groupFaults E t g) (by omega)
  have hexact : survivor E t φ g₀ ∈ cssHat A B := by
    have h0 : ∑ i ∈ range (t + 1), E.faults (φ.enc g₀ i) = 0 ∧
        ∑ i ∈ range t, (φ.phase g₀ i).count = 0 := by
      have : φ.groupFaults E t g₀ = 0 := hg₀0
      unfold TwoLevelFaults.groupFaults at this
      omega
    have he : ∀ i ≤ t, E.faults (φ.enc g₀ i) = 0 := fun i hi =>
      Finset.sum_eq_zero_iff.1 h0.1 i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    exact groupTraj_mem (hE _ (he 0 (Nat.zero_le _))) (fun i hi => hE _ (he (i + 1) hi))
      fun i hi => Finset.sum_eq_zero_iff.1 h0.2 i (Finset.mem_range.2 hi)
  have hx : Near A U (Symp.x (keepTraj (survivor E t φ 0) (fun g => survivor E t φ (g + 1))
      φ.bit t)) := by
    refine near_x_keepTraj (B := B) hsuppB hBit ?_
    rcases Nat.eq_zero_or_pos g₀ with rfl | hpos
    · exact Or.inl hexact
    · obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_lt hpos
      exact Or.inr ⟨g', by omega, by simpa using hexact⟩
  have hz : Near B U (Symp.z (keepTraj (survivor E t φ 0) (fun g => survivor E t φ (g + 1))
      φ.bit t)) :=
    near_z_keepTraj hsuppB (hzsurv 0 (Nat.zero_le _)) fun g hg => hzsurv (g + 1) (by omega)
  exact (decodes_cssHat_of_near hx hz).mono (φ.card_supp_le E t)

end TwoLevel

/-! ### PPP, PCP and fault-tolerant Steane error correction with two-level ancillas -/

section Consequences

variable {ι : Type*} [Fintype ι] {Φ : Type*}

/-- A preparation gadget whose output, with `s ≤ t` faults, is at most `s` errors away from the
target `T` (PPP and PCP at once, in the form used by the cat-state and Steane gadgets). -/
def PrepGadget.IsFaultBounded (G : PrepGadget ι Φ) (T : Submodule F2 (Symp ι F2)) (t : ℕ) :
    Prop :=
  ∀ φ, G.faults φ ≤ t → Decodes T (G.faults φ) (G.out φ) 0

theorem PrepGadget.IsFaultBounded.isPPP {G : PrepGadget ι Φ} {T V : Submodule F2 (Symp ι F2)}
    {t : ℕ} (h : G.IsFaultBounded T t) (hT : T ≤ Symp.dual V) : G.IsPPP V t :=
  fun φ hφ => passesFilter_of_decodes hT (h φ hφ)

theorem PrepGadget.IsFaultBounded.isPCP {G : PrepGadget ι Φ} {T : Submodule F2 (Symp ι F2)}
    {t : ℕ} (h : G.IsFaultBounded T t) : G.IsPCP T t :=
  fun φ hφ => (h φ hφ).mono hφ

variable [DecidableEq ι] {A B : Submodule F2 (ι → F2)} {Φe : Type*}

theorem twoLevelPrep_isFaultBounded {E : PrepGadget ι Φe} {t : ℕ}
    (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ cssHat A B) :
    (twoLevelPrep E A B t).IsFaultBounded (cssHat A B) t :=
  twoLevelPrep_decodes hE

/-- **PPP for the two-level verified state** (Definition 10.13). -/
theorem twoLevelPrep_isPPP {E : PrepGadget ι Φe} {t : ℕ} {V : Submodule F2 (Symp ι F2)}
    (hT : cssHat A B ≤ Symp.dual V) (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ cssHat A B) :
    (twoLevelPrep E A B t).IsPPP V t :=
  (twoLevelPrep_isFaultBounded hE).isPPP hT

/-- **PCP for the two-level verified state** (Definition 10.14). -/
theorem twoLevelPrep_isPCP {E : PrepGadget ι Φe} {t : ℕ}
    (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ cssHat A B) :
    (twoLevelPrep E A B t).IsPCP (cssHat A B) t :=
  (twoLevelPrep_isFaultBounded hE).isPCP

omit [DecidableEq ι] in
theorem keepTraj_mem {k₀ : Symp ι F2} {a : ℕ → Symp ι F2} {t : ℕ}
    (hk : k₀ ∈ cssHat A B) (ha : ∀ i < t, a i ∈ cssHat A B) :
    keepTraj k₀ a (fun _ => CompareFaults.none) t ∈ cssHat A B := by
  have key : ∀ m ≤ t, keepTraj k₀ a (fun _ => CompareFaults.none) m ∈ cssHat A B := by
    intro m
    induction m with
    | zero => exact fun _ => hk
    | succ m ih =>
      intro hm
      obtain ⟨hx, hz⟩ := mem_cssHat.1 (ih (by omega))
      obtain ⟨-, haz⟩ := mem_cssHat.1 (ha m (by omega))
      rw [keepTraj, mem_cssHat, x_bitOut, z_bitOut]
      simp only [CompareFaults.none, map_zero, add_zero]
      exact ⟨hx, B.add_mem hz haz⟩
  exact key t le_rfl

/-- The fault-free branch built from a fault-free encoder branch. -/
def TwoLevelFaults.none (φ₀ : Φe) : TwoLevelFaults ι Φe :=
  ⟨fun _ _ => φ₀, fun _ _ => CompareFaults.none, fun _ => CompareFaults.none⟩

/-- **The verification does not reject a fault-free preparation**: if the encoder has a
fault-free branch, the branch of Figure 13.2 in which nothing fails is accepted and has no
faults. -/
theorem twoLevelPrep_accepts {E : PrepGadget ι Φe} {t : ℕ}
    (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ cssHat A B) {φ₀ : Φe} (h₀ : E.faults φ₀ = 0) :
    ∃ h : (TwoLevelFaults.none φ₀ : TwoLevelFaults ι Φe).Accepted E A B t,
      (twoLevelPrep E A B t).faults ⟨TwoLevelFaults.none φ₀, h⟩ = 0 := by
  have hk := hE φ₀ h₀
  have hgrp : ∀ m, groupTraj (E.out φ₀) (fun _ => E.out φ₀) (fun _ => CompareFaults.none) m ∈
      cssHat A B := fun m =>
    groupTraj_mem hk (fun _ _ => hk) fun _ _ => CompareFaults.count_none
  have hsurv : ∀ g, survivor E t (TwoLevelFaults.none φ₀) g ∈ cssHat A B := fun _ => hgrp t
  refine ⟨⟨fun g _ i _ => ?_, fun g _ => ?_⟩, ?_⟩
  · change phaseRec (groupTraj (E.out φ₀) (fun _ => E.out φ₀) (fun _ => CompareFaults.none) i)
      (E.out φ₀) CompareFaults.none ∈ B
    rw [phaseRec_eq]
    simp only [CompareFaults.none, map_zero, add_zero]
    exact B.add_mem (mem_cssHat.1 hk).2 (mem_cssHat.1 (hgrp i)).2
  · change bitRec (keepTraj (survivor E t (TwoLevelFaults.none φ₀) 0)
      (fun g => survivor E t (TwoLevelFaults.none φ₀) (g + 1)) (fun _ => CompareFaults.none) g)
      (survivor E t (TwoLevelFaults.none φ₀) (g + 1)) CompareFaults.none ∈ A
    rw [bitRec_eq]
    simp only [CompareFaults.none, map_zero, add_zero]
    exact A.add_mem (mem_cssHat.1 (hsurv _)).1
      (mem_cssHat.1 (keepTraj_mem (hsurv 0) fun _ _ => hsurv _)).1
  · change ∑ g ∈ range (t + 1), (∑ i ∈ range (t + 1), E.faults φ₀ +
      ∑ i ∈ range t, CompareFaults.count (ι := ι) CompareFaults.none) +
      ∑ g ∈ range t, CompareFaults.count (ι := ι) CompareFaults.none = 0
    simp [h₀, CompareFaults.count_none]

variable {ρX ρZ ρ Φ0 Φp : Type*} (C : CSSCode ι)

/-- **Theorem 12.5 with two-level verified ancillas.** For every CSS code of distance at least
`2 t + 1` and bounded syndrome decoders, Steane error correction with ancillas `|0̄⟩` and `|+̄⟩`
from non-fault-tolerant encoders (exact when fault-free), verified as in Figure 13.2, is a
fault-tolerant EC gadget. -/
theorem steaneEC_twoLevel_isFTEC {HX : Matrix ρX ι F2} {HZ : Matrix ρZ ι F2} {t : ℕ}
    {δX : (ρX → F2) → ι → F2} {δZ : (ρZ → F2) → ι → F2} {E0 : PrepGadget ι Φ0}
    {Ep : PrepGadget ι Φp} (hHX : LinearCode.ofCheck HX = C.C_X.dual)
    (hHZ : LinearCode.ofCheck HZ = C.C_Z.dual) (hd : C.toStabCode.DistGE (2 * t + 1))
    (hδX : IsWordDecoder HX t δX) (hδZ : IsWordDecoder HZ t δZ)
    (hE0 : ∀ φ, E0.faults φ = 0 → E0.out φ ∈ zeroHat C)
    (hEp : ∀ φ, Ep.faults φ = 0 → Ep.out φ ∈ plusHat C) :
    (steaneEC C HX HZ δX δZ (twoLevelPrep E0 C.C_X C.C_X.dual t)
      (twoLevelPrep Ep C.C_Z.dual C.C_Z t)).IsFTEC C.toStabCode.hat t :=
  steaneEC_isFTEC hHX hHZ hd hδX hδZ (twoLevelPrep_isPPP (zeroHat_le_dual C) hE0)
    (twoLevelPrep_isPCP hE0) (twoLevelPrep_isPPP (plusHat_le_dual C) hEp) (twoLevelPrep_isPCP hEp)

/-- **Theorem 12.5, Steane measurement, with a two-level verified ancilla.** -/
theorem steaneMeas_twoLevel_isNDMCP {H : Matrix ρ ι F2} {t : ℕ} {δ : (ρ → F2) → ι → F2}
    {E0 : PrepGadget ι Φ0} (hH : LinearCode.ofCheck H = C.C_Z.dual)
    (hd : C.toStabCode.DistGE (2 * t + 1)) (hδ : IsWordDecoder H t δ)
    (hE0 : ∀ φ, E0.faults φ = 0 → E0.out φ ∈ zeroHat C) :
    (steaneMeas C H δ (twoLevelPrep E0 C.C_X C.C_X.dual t)).IsNDMCP C.toStabCode.hat
      (zeroHat C) t (transversalZIdeal C) :=
  steaneMeas_isNDMCP hH hd hδ (twoLevelPrep_isPPP (zeroHat_le_dual C) hE0)
    (twoLevelPrep_isPCP hE0)

end Consequences

/-! ### Figure 13.3: the optimized verification for perfect codes -/

section Fig133

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Submodule F2 (ι → F2)} {Φe : Type*}

/-- A branch of Figure 13.3: the branches of the two encoders and the faults of the bit-flip
comparison of the kept copy with the other. -/
structure Fig133Faults (ι Φe : Type*) [Fintype ι] where
  /-- The branch of the encoder of the kept copy. -/
  kept : Φe
  /-- The branch of the encoder of the compared copy. -/
  anc : Φe
  /-- The faults of the comparison. -/
  cmp : CompareFaults ι

/-- **The verification of Figure 13.3**: two encoded copies from a non-fault-tolerant encoder,
one bit-flip comparison (transversal `CNOT` from the kept copy to the other, transversal `Z`
measurement of the other), kept when the record lies in `A`. -/
def fig133Prep (E : PrepGadget ι Φe) (A : Submodule F2 (ι → F2)) :
    PrepGadget ι {φ : Fig133Faults ι Φe // bitRec (E.out φ.kept) (E.out φ.anc) φ.cmp ∈ A} where
  out φ := bitOut (E.out φ.val.kept) (E.out φ.val.anc) φ.val.cmp
  faults φ := E.faults φ.val.kept + E.faults φ.val.anc + φ.val.cmp.count

/-- **Figure 13.3 (Gottesman, Section 13.1.2).** If every `Z` frame is within one error of `B`
(for `|0̄⟩` of the Steane code, `B` is the perfect Hamming code: "every state passes a 1-filter for
phase errors"), a single bit-flip comparison of two copies gives a preparation with PPP and PCP
for `t = 1`: with at most one fault an accepted output is at most as many errors away from the
target as there are faults. -/
theorem fig133_decodes {E : PrepGadget ι Φe} (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ cssHat A B)
    (hcov : ∀ z : ι → F2, ∃ b ∈ B, hammingNorm (z + b) ≤ 1) :
    (fig133Prep E A).IsFaultBounded (cssHat A B) 1 := by
  rintro ⟨⟨φk, φa, ψ⟩, hacc⟩ hφ
  change E.faults φk + E.faults φa + ψ.count ≤ 1 at hφ
  change Decodes _ (E.faults φk + E.faults φa + ψ.count) (bitOut (E.out φk) (E.out φa) ψ) 0
  change bitRec (E.out φk) (E.out φa) ψ ∈ A at hacc
  set k := E.out φk
  set a := E.out φa
  by_cases hc : ψ.count = 0
  · -- the comparison is faithful: the kept copy has no bit flips
    have hctrl := CompareFaults.ctrl_eq_zero hc
    have htgt := CompareFaults.tgt_eq_zero hc
    have hflip := CompareFaults.flip_eq_zero hc
    rw [bitRec_eq, htgt, hflip, map_zero, add_zero, add_zero] at hacc
    have hxk : Symp.x k ∈ A := by
      by_cases hk0 : E.faults φk = 0
      · exact (mem_cssHat.1 (hE _ hk0)).1
      · have ha0 : E.faults φa = 0 := by omega
        have := A.add_mem hacc (mem_cssHat.1 (hE _ ha0)).1
        rwa [show Symp.x a + Symp.x k + Symp.x a = Symp.x k by f2_abel] at this
    have hxo : Symp.x (bitOut k a ψ) = Symp.x k := by rw [x_bitOut, hctrl, map_zero, add_zero]
    by_cases h0 : E.faults φk + E.faults φa = 0
    · -- no fault at all
      refine ⟨0, by simp, ?_⟩
      rw [add_zero, add_zero, mem_cssHat, hxo, z_bitOut, hctrl, map_zero, add_zero]
      exact ⟨hxk, B.add_mem (mem_cssHat.1 (hE _ (by omega))).2
        (mem_cssHat.1 (hE _ (by omega))).2⟩
    · -- one encoder fault: the `Z` part is within one error of `B`
      obtain ⟨b, hb, hw⟩ := hcov (Symp.z (bitOut k a ψ))
      refine ⟨Symp.mk 0 (Symp.z (bitOut k a ψ) + b), ?_, ?_⟩
      · refine (weight_le_card_of_forall (univ.filter fun i =>
          (Symp.z (bitOut k a ψ) + b) i ≠ 0) fun i hi => ?_).trans (hw.trans (by omega))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        exact ⟨rfl, hi⟩
      · rw [add_zero, mem_cssHat]
        simp only [map_add, Symp.x_mk, Symp.z_mk, add_zero, hxo]
        refine ⟨hxk, ?_⟩
        rw [show Symp.z (bitOut k a ψ) + (Symp.z (bitOut k a ψ) + b) = b by f2_abel]
        exact hb
  · -- the comparison is faulty, so both encoders are exact
    have hk := hE φk (by omega)
    have ha := hE φa (by omega)
    have hU : ψ.supp ⊆ ψ.supp := subset_rfl
    have hx : Near A ψ.supp (Symp.x (bitOut k a ψ)) := by
      rw [x_bitOut]
      exact (near_of_mem (mem_cssHat.1 hk).1).add_off (ψ.off_x_ctrl hU)
    have hz : Near B ψ.supp (Symp.z (bitOut k a ψ)) := by
      rw [z_bitOut]
      exact ((near_of_mem (B.add_mem (mem_cssHat.1 hk).2 (mem_cssHat.1 ha).2))).add_off
        (ψ.off_z_ctrl hU)
    exact (decodes_cssHat_of_near hx hz).mono (ψ.card_supp_le.trans (Nat.le_add_left _ _))

omit [DecidableEq ι] in
/-- Figure 13.3 does not reject a fault-free preparation. -/
theorem fig133Prep_accepts {E : PrepGadget ι Φe}
    (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ cssHat A B) {φ₀ : Φe} (h₀ : E.faults φ₀ = 0) :
    bitRec (E.out φ₀) (E.out φ₀) CompareFaults.none ∈ A := by
  rw [bitRec_eq]
  simp only [CompareFaults.none, map_zero, add_zero]
  exact A.add_mem (mem_cssHat.1 (hE φ₀ h₀)).1 (mem_cssHat.1 (hE φ₀ h₀)).1

/-- The transversal Hadamard on frames: it exchanges the `X` and `Z` parts. -/
def hswap (v : Symp ι F2) : Symp ι F2 :=
  Symp.mk (Symp.z v) (Symp.x v)

omit [Fintype ι] [DecidableEq ι] in
theorem hswap_add (u v : Symp ι F2) : hswap (u + v) = hswap u + hswap v := by
  simp [hswap]

omit [DecidableEq ι] in
theorem weight_hswap (v : Symp ι F2) : Symp.weight (hswap v) = Symp.weight v := by
  unfold Symp.weight
  congr 1
  ext i
  simp only [Symp.mem_support, hswap, Symp.mk_inl, Symp.mk_inr, Symp.x_apply, Symp.z_apply]
  exact or_comm

/-- A preparation followed by a transversal Hadamard and its faults. -/
def hadamardPrep (G : PrepGadget ι Φe) : PrepGadget ι (Φe × Symp ι F2) where
  out φ := hswap (G.out φ.1) + φ.2
  faults φ := G.faults φ.1 + Symp.weight φ.2

omit [DecidableEq ι] in
/-- **The transversal Hadamard maps a verified `cssHat A B` state to a verified `cssHat B A`
state** (for the Steane code, `|0̄⟩` to `|+̄⟩`, as in Section 14.5.3). -/
theorem hadamardPrep_isFaultBounded {G : PrepGadget ι Φe} {t : ℕ}
    (hG : G.IsFaultBounded (cssHat A B) t) : (hadamardPrep G).IsFaultBounded (cssHat B A) t := by
  rintro ⟨φ, g⟩ hφ
  change G.faults φ + Symp.weight g ≤ t at hφ
  obtain ⟨f, hf, hm⟩ := hG φ (by omega)
  refine ⟨hswap f + g, ?_, ?_⟩
  · change Symp.weight (hswap f + g) ≤ G.faults φ + Symp.weight g
    refine (Symp.weight_add_le _ _).trans ?_
    rw [weight_hswap]
    omega
  change hswap (G.out φ) + g + (hswap f + g) + 0 ∈ cssHat B A
  rw [add_zero] at hm
  rw [show hswap (G.out φ) + g + (hswap f + g) + 0 = hswap (G.out φ + f) by
    rw [hswap_add]; f2_abel]
  obtain ⟨hx, hz⟩ := mem_cssHat.1 hm
  exact mem_cssHat.2 ⟨hz, hx⟩

end Fig133

/-! ### The Steane code -/

section Steane

/-- Every word is within one error of the `[7, 4, 3]` Hamming code (it is perfect). -/
theorem hamming743_covering (z : Fin 7 → F2) :
    ∃ b ∈ Hamming743.code, hammingNorm (z + b) ≤ 1 := by
  have hd : ((2 * 1 + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (Hamming743.code : Set (Fin 7 → F2)) := by
    rw [Hamming743.minDist_code]
    rfl
  obtain ⟨b, hb, hdist⟩ :=
    (ClassicalCode.isPerfect_iff_forall_exists hd).1 Hamming743.isPerfect_code z
  refine ⟨b, hb, ?_⟩
  rw [hammingDist_eq_hammingNorm] at hdist
  convert hdist using 2
  rw [f2_neg, add_comm]

/-- The `Z` part of every frame is within one error of `C_X^⊥` for the Steane code. -/
theorem steane_covering (z : Fin 7 → F2) :
    ∃ b ∈ Steane713.css.C_X.dual, hammingNorm (z + b) ≤ 1 := by
  have : Steane713.css.C_X.dual = Hamming743.code := LinearCode.dual_dual _
  rw [this]
  exact hamming743_covering z

variable {Φe : Type*}

/-- **Figure 13.3 for the Steane code**: the verified `|0̄⟩` satisfies PPP and PCP for `t = 1`. -/
theorem steane_fig133_zero_isFaultBounded {E : PrepGadget (Fin 7) Φe}
    (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ zeroHat Steane713.css) :
    (fig133Prep E Steane713.css.C_X).IsFaultBounded (zeroHat Steane713.css) 1 :=
  fig133_decodes hE steane_covering

theorem steane_fig133_zero_isPPP {E : PrepGadget (Fin 7) Φe}
    (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ zeroHat Steane713.css) :
    (fig133Prep E Steane713.css.C_X).IsPPP Steane713.code.hat 1 :=
  (steane_fig133_zero_isFaultBounded hE).isPPP (zeroHat_le_dual _)

theorem steane_fig133_zero_isPCP {E : PrepGadget (Fin 7) Φe}
    (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ zeroHat Steane713.css) :
    (fig133Prep E Steane713.css.C_X).IsPCP (zeroHat Steane713.css) 1 :=
  (steane_fig133_zero_isFaultBounded hE).isPCP

/-- The `|+̄⟩` of the Steane code: the verified `|0̄⟩` of Figure 13.3 followed by a transversal
Hadamard (Section 14.5.3). -/
theorem steane_fig133_plus_isFaultBounded {E : PrepGadget (Fin 7) Φe}
    (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ zeroHat Steane713.css) :
    (hadamardPrep (fig133Prep E Steane713.css.C_X)).IsFaultBounded (plusHat Steane713.css) 1 :=
  hadamardPrep_isFaultBounded (steane_fig133_zero_isFaultBounded hE)

theorem steane_fig133_plus_isPPP {E : PrepGadget (Fin 7) Φe}
    (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ zeroHat Steane713.css) :
    (hadamardPrep (fig133Prep E Steane713.css.C_X)).IsPPP Steane713.code.hat 1 :=
  (steane_fig133_plus_isFaultBounded hE).isPPP (plusHat_le_dual _)

theorem steane_fig133_plus_isPCP {E : PrepGadget (Fin 7) Φe}
    (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ zeroHat Steane713.css) :
    (hadamardPrep (fig133Prep E Steane713.css.C_X)).IsPCP (plusHat Steane713.css) 1 :=
  (steane_fig133_plus_isFaultBounded hE).isPCP

variable {ρX ρZ : Type*}

/-- **Steane EC for the 7-qubit code with the ancillas of Figure 13.3 is fault tolerant**
(`t = 1`; the EC gadget of Section 14.5.3): `|0̄⟩` from two non-fault-tolerant encodings checked
against each other, `|+̄⟩` from such a `|0̄⟩` and a transversal Hadamard. The only hypotheses are
the exactness of a fault-free encoder and the syndrome decoders. -/
theorem steane_steaneEC_fig133_isFTEC {HX : Matrix ρX (Fin 7) F2} {HZ : Matrix ρZ (Fin 7) F2}
    {δX : (ρX → F2) → Fin 7 → F2} {δZ : (ρZ → F2) → Fin 7 → F2} {E : PrepGadget (Fin 7) Φe}
    (hHX : LinearCode.ofCheck HX = Steane713.css.C_X.dual)
    (hHZ : LinearCode.ofCheck HZ = Steane713.css.C_Z.dual)
    (hδX : IsWordDecoder HX 1 δX) (hδZ : IsWordDecoder HZ 1 δZ)
    (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ zeroHat Steane713.css) :
    (steaneEC Steane713.css HX HZ δX δZ (fig133Prep E Steane713.css.C_X)
      (hadamardPrep (fig133Prep E Steane713.css.C_X))).IsFTEC Steane713.code.hat 1 :=
  steaneEC_isFTEC hHX hHZ Steane713.distGE_code hδX hδZ (steane_fig133_zero_isPPP hE)
    (steane_fig133_zero_isPCP hE) (steane_fig133_plus_isPPP hE) (steane_fig133_plus_isPCP hE)

end Steane

end PauliFrame
