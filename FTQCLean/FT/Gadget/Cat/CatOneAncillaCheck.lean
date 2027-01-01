/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.Cat.CatPreparation

/-!
# A cat state checked by a single extra ancilla (Figure 14.9)

Gottesman, Section 14.5.3, p. 263: "The cat state can be checked using a single extra ancilla
qubit to make sure that a single fault doesn't produce two bit flip errors in it." Figure 14.9
builds the 7-qubit cat state from the middle qubit `3`, prepared in `|+⟩`, in both directions:
`CNOT (3 → 2)`, then `CNOT (2 → 1)` and `CNOT (3 → 4)`, then `CNOT (1 → 0)` and `CNOT (4 → 5)`,
then `CNOT (5 → 6)`. One extra ancilla then checks the parity `Z_0 Z_6` of the two end qubits
(Figure 12.4), and the state is kept only when the check reports even parity.

A bit flip on a qubit spreads to the qubits further out on its branch, so a single fault in the
encoder flips a set of qubits that, up to the flip of all of them (a stabilizer of the cat state),
is a final segment of one branch; it flips two or more qubits only if it reaches the end of that
branch, and the two ends lie on different branches. So the check catches every single fault that
would leave two or more bit flips. Without the check a single fault can leave three of them.

The model is the Pauli-frame model of `FTQCLean.FT.Gadget.Cat.CatPreparation`. The preparation of
`|+⟩` (drawn as `|0⟩` followed by `H`) is one location: a fault in either is a single-qubit Pauli
after it. A fault on a qubit while it waits equals a fault after the location that last touched
it, so waits add nothing to the single-fault analysis. The check of `Z_0 Z_6` is placed after the
whole encoder; in the figure its first `CNOT` runs alongside `CNOT (5 → 6)`, on other qubits.

## Main statements

* `PauliFrame.cnotEnc`: an encoder made of a sequence of `CNOT`s, with a Pauli fault after every
  preparation and every gate.
* `PauliFrame.fig149Run_mem_catHat`: the encoder of Figure 14.9 maps the stabilizer space of
  `|0⟩^{⊗ 3} |+⟩ |0⟩^{⊗ 3}` into that of the cat state, so it prepares the cat state.
* `PauliFrame.fig149Enc_single_fault_not_decodes`: without the check, a single fault leaves the
  cat state three errors away from `|0…0⟩ + |1…1⟩`.
* `PauliFrame.fig149Cat_decodes`, `PauliFrame.fig149Cat_isPPP`, `PauliFrame.fig149Cat_isPCP`:
  with the check, an accepted branch with at most one fault is at most that many errors away
  from the cat state.
* `PauliFrame.exists_hammingNorm_le_of_decodes_catHat`: the converse of
  `PauliFrame.decodes_catHat_of_le` for the `X` part.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Section 14.5.3, Figure 14.9 (pp. 263–264); Figures 12.3 and 12.4 for the gadgets.
-/

open Finset

namespace PauliFrame

/-- A frame at most `s` errors away from the cat state has its `X` part within `s` of a constant
word: the converse of `decodes_catHat_of_le` for the bit flips. -/
theorem exists_hammingNorm_le_of_decodes_catHat {κ : Type*} [Fintype κ] {v : Symp κ F2}
    {s : ℕ} (h : Decodes (catHat κ) s v 0) :
    ∃ c : F2, hammingNorm (Symp.x v + fun _ => c) ≤ s := by
  classical
  obtain ⟨f, hf, hc, -⟩ := h
  by_cases hκ : IsEmpty κ
  · exact ⟨0, by simp [hammingNorm]⟩
  obtain ⟨k₀⟩ := not_isEmpty_iff.1 hκ
  refine ⟨Symp.x (v + f + 0) k₀, le_trans (le_of_eq (congrArg hammingNorm ?_))
    ((Symp.hammingNorm_x_le_weight f).trans hf)⟩
  funext k
  have h := hc k k₀
  simp only [add_zero, map_add, Pi.add_apply] at h ⊢
  rw [← h]
  f2_abel

/-! ### Encoders made of `CNOT`s -/

section CnotEncoder

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℕ}

/-- The faults of an encoder made of `m` `CNOT`s on the qubits `κ`: a single-qubit Pauli fault
after the preparation of each qubit and a two-qubit Pauli fault (control part, target part)
after each `CNOT`. As in `ChainFaults`, a qubit is prepared just before the first gate that
touches it, so the fault after its preparation may be placed at the beginning. -/
structure CnotFaults (κ : Type*) (m : ℕ) where
  /-- The fault after the preparation of each qubit. -/
  prep : κ → F2 × F2
  /-- The fault after each `CNOT`: control part and target part. -/
  gate : Fin m → (F2 × F2) × (F2 × F2)

/-- The frames of the encoder with the `CNOT`s `g 0, g 1, …, g (m - 1)` (control, target) after
`k` gates. -/
def cnotEncFrame (g : Fin m → κ × κ) (φ : CnotFaults κ m) : ℕ → Symp κ F2
  | 0 => Symp.mk (fun k => (φ.prep k).1) (fun k => (φ.prep k).2)
  | k + 1 =>
    if h : k < m then
      cnot (g ⟨k, h⟩).1 (g ⟨k, h⟩).2 (cnotEncFrame g φ k) + pt (g ⟨k, h⟩).1 (φ.gate ⟨k, h⟩).1 +
        pt (g ⟨k, h⟩).2 (φ.gate ⟨k, h⟩).2
    else cnotEncFrame g φ k

/-- **An encoder made of `CNOT`s** as a preparation gadget: the output frame and the number of
faulty locations (preparations and `CNOT`s). The chain of Figure 12.3a (`chainEnc`) is the case
of the gates `(k, k + 1)`. -/
def cnotEnc (g : Fin m → κ × κ) : PrepGadget κ (CnotFaults κ m) where
  out φ := cnotEncFrame g φ m
  faults φ := #{k | φ.prep k ≠ 0} + #{k | φ.gate k ≠ 0}

omit [Fintype κ] in
theorem cnotEncFrame_zero_faults (g : Fin m → κ × κ) (k : ℕ) :
    cnotEncFrame g ⟨0, 0⟩ k = 0 := by
  induction k with
  | zero => exact Symp.ext_xz (funext fun _ => rfl) (funext fun _ => rfl)
  | succ k ih =>
    rw [cnotEncFrame]
    split_ifs
    · simp [ih]
    · exact ih

/-- A fault-free encoder output is the ideal output (frame `0`). -/
theorem cnotEnc_out_of_faults_eq_zero (g : Fin m → κ × κ) {φ : CnotFaults κ m}
    (h : (cnotEnc g).faults φ = 0) : (cnotEnc g).out φ = 0 := by
  have h' : #{k | φ.prep k ≠ 0} + #{k | φ.gate k ≠ 0} = 0 := by exact h
  have hp : φ.prep = 0 := funext fun k => by
    by_contra hk
    have : 0 < #{k | φ.prep k ≠ 0} :=
      Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
    omega
  have hg : φ.gate = 0 := funext fun k => by
    by_contra hk
    have : 0 < #{k | φ.gate k ≠ 0} :=
      Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
    omega
  obtain ⟨prep, gate⟩ := φ
  simp only at hp hg
  subst hp hg
  exact cnotEncFrame_zero_faults g m

/-- A function with at most one nonzero value is a `Pi.single`. -/
theorem eq_single_of_card_ne_zero_le_one {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Zero β] [DecidableEq β] (f : α → β) (h : #{a | f a ≠ 0} ≤ 1) :
    ∃ a, f = Pi.single a (f a) := by
  by_cases hf : ∃ a, f a ≠ 0
  · obtain ⟨a, ha⟩ := hf
    refine ⟨a, funext fun b => ?_⟩
    by_cases hb : b = a
    · subst hb
      simp
    · rw [Pi.single_eq_of_ne hb]
      by_contra hb'
      exact hb (Finset.card_le_one.1 h b (by simpa using hb') a (by simpa using ha))
  · push Not at hf
    obtain ⟨a⟩ := ‹Nonempty α›
    exact ⟨a, funext fun b => by rw [hf b, hf a, Pi.single_zero, Pi.zero_apply]⟩

/-- A branch with at most one fault has its fault after one preparation or after one gate. -/
theorem cnotFaults_eq_of_faults_le_one [Nonempty κ] (hm : 0 < m) (g : Fin m → κ × κ)
    {φ : CnotFaults κ m} (h : (cnotEnc g).faults φ ≤ 1) :
    (∃ k a, φ = ⟨Pi.single k a, 0⟩) ∨ ∃ j p, φ = ⟨0, Pi.single j p⟩ := by
  have h' : #{k | φ.prep k ≠ 0} + #{k | φ.gate k ≠ 0} ≤ 1 := by exact h
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨prep, gate⟩ := φ
  simp only at h'
  by_cases hg : #{k | gate k ≠ 0} = 0
  · left
    obtain ⟨k, hk⟩ := eq_single_of_card_ne_zero_le_one prep (by omega)
    refine ⟨k, prep k, ?_⟩
    rw [← hk]
    congr
    funext j
    by_contra hj
    exact hg.not_gt (Finset.card_pos.2 ⟨j, by simpa using hj⟩)
  · right
    obtain ⟨j, hj⟩ := eq_single_of_card_ne_zero_le_one gate (by omega)
    refine ⟨j, gate j, ?_⟩
    rw [← hj]
    congr
    funext k
    by_contra hk
    have : 0 < #{k | prep k ≠ 0} := Finset.card_pos.2 ⟨k, by simpa using hk⟩
    omega

end CnotEncoder

/-! ### Figure 14.9 -/

section Figure149

/-- **The `CNOT`s of the cat-state encoder of Figure 14.9**, in time order (control, target):
the cat grows from the middle qubit `3` towards both ends. -/
def fig149Gates : Fin 6 → Fin 7 × Fin 7 :=
  ![(3, 2), (2, 1), (3, 4), (1, 0), (4, 5), (5, 6)]

/-- **The non-fault-tolerant cat-state encoder of Figure 14.9**: qubit `3` is prepared in `|+⟩`,
the others in `|0⟩`, followed by the `CNOT`s `fig149Gates`. -/
abbrev fig149Enc : PrepGadget (Fin 7) (CnotFaults (Fin 7) 6) := cnotEnc fig149Gates

/-- The encoder of Figure 14.9 on stabilizer frames of the input with `X` only on the middle
qubit and no `Z` on it, checked over all such frames. -/
theorem fig149Run_mem_catHat_aux : ∀ (a : F2) (b : Fin 7 → F2), b 3 = 0 →
    let w := cnotEncFrame fig149Gates ⟨fun k => ((Pi.single 3 a : Fin 7 → F2) k, b k), 0⟩ 6
    (∀ k k', Symp.x w k = Symp.x w k') ∧ ∑ k, Symp.z w k = 0 := by
  decide +kernel

/-- **Figure 14.9 prepares the cat state.** Without faults, the `CNOT`s of Figure 14.9 map the
stabilizer space of `|0⟩^{⊗ 3} |+⟩ |0⟩^{⊗ 3}` (`X` on qubit `3`, `Z` on the others) into the
stabilizer space of `|0…0⟩ + |1…1⟩`. -/
theorem fig149Run_mem_catHat (v : Symp (Fin 7) F2) (hx : ∀ i, i ≠ 3 → Symp.x v i = 0)
    (hz : Symp.z v 3 = 0) :
    cnotEncFrame fig149Gates ⟨fun k => (Symp.x v k, Symp.z v k), 0⟩ 6 ∈ catHat (Fin 7) := by
  have hv : (fun k => (Symp.x v k, Symp.z v k)) =
      fun k => ((Pi.single (3 : Fin 7) (Symp.x v 3) : Fin 7 → F2) k, Symp.z v k) := by
    funext k
    by_cases hk : k = 3
    · subst hk
      simp
    · simp [hk, hx k hk]
  rw [hv]
  exact fig149Run_mem_catHat_aux _ _ hz

/-- The single faults of the encoder of Figure 14.9 after a preparation: whenever the end qubits
`0` and `6` carry the same bit flip, the bit flips are within one of a constant word. -/
theorem fig149_prep_fault : ∀ (k : Fin 7) (a : F2 × F2),
    let e := cnotEncFrame fig149Gates ⟨Pi.single k a, 0⟩ 6
    Symp.x e 0 = Symp.x e 6 → ∃ c : F2, hammingNorm (Symp.x e + fun _ => c) ≤ 1 := by
  decide +kernel

/-- The single faults of the encoder of Figure 14.9 after a `CNOT`: whenever the end qubits `0`
and `6` carry the same bit flip, the bit flips are within one of a constant word. -/
theorem fig149_gate_fault : ∀ (j : Fin 6) (p : (F2 × F2) × (F2 × F2)),
    let e := cnotEncFrame fig149Gates ⟨0, Pi.single j p⟩ 6
    Symp.x e 0 = Symp.x e 6 → ∃ c : F2, hammingNorm (Symp.x e + fun _ => c) ≤ 1 := by
  decide +kernel

/-- The encoder of Figure 14.9 with at most one fault whose end qubits agree is within that many
errors of the cat state. -/
theorem fig149Enc_decodes {φ : CnotFaults (Fin 7) 6} (hφ : fig149Enc.faults φ ≤ 1)
    (h06 : Symp.x (fig149Enc.out φ) 0 = Symp.x (fig149Enc.out φ) 6) :
    Decodes (catHat (Fin 7)) (fig149Enc.faults φ) (fig149Enc.out φ) 0 := by
  rcases Nat.eq_zero_or_pos (fig149Enc.faults φ) with h0 | h1
  · rw [h0, cnotEnc_out_of_faults_eq_zero fig149Gates h0]
    exact decodes_catHat_of_mem (catHat _).zero_mem 0
  obtain ⟨c, hc⟩ : ∃ c : F2, hammingNorm (Symp.x (fig149Enc.out φ) + fun _ => c) ≤ 1 := by
    rcases cnotFaults_eq_of_faults_le_one (by norm_num) fig149Gates hφ with
      ⟨k, a, rfl⟩ | ⟨j, p, rfl⟩
    · exact fig149_prep_fault k a h06
    · exact fig149_gate_fault j p h06
  exact decodes_catHat_of_le (hc.trans h1) h1

/-- The branch of the encoder with a bit flip after the preparation of qubit `2`. -/
def fig149Flip : CnotFaults (Fin 7) 6 := ⟨Pi.single 2 (1, 0), 0⟩

/-- **Without the check a single fault leaves three bit flips.** A bit flip on qubit `2` just
after its preparation spreads to the qubits `1` and `0`, which leaves the cat state three errors
away from `|0…0⟩ + |1…1⟩`. -/
theorem fig149Enc_single_fault_not_decodes :
    fig149Enc.faults fig149Flip = 1 ∧
      ¬ Decodes (catHat (Fin 7)) 2 (fig149Enc.out fig149Flip) 0 := by
  refine ⟨by decide +kernel, fun h => ?_⟩
  obtain ⟨c, hc⟩ := exists_hammingNorm_le_of_decodes_catHat h
  have : ∀ c : F2, 2 < hammingNorm (Symp.x (fig149Enc.out fig149Flip) + fun _ => c) := by
    decide +kernel
  exact absurd hc (not_le.2 (this c))

/-- **The checked cat preparation of Figure 14.9**: the encoder `fig149Enc` followed by one
parity check of `Z_0 Z_6` through one extra ancilla (Figure 12.4), keeping the state only when
the check reports even parity. -/
abbrev fig149Cat :
    PrepGadget (Fin 7)
      {φ : DetectFaults (CnotFaults (Fin 7) 6) (fun _ => ParityFaults) //
        φ.Accepted fig149Enc (fun _ => parityCheck 0 6) 1 1} :=
  detectPrep fig149Enc (fun _ => parityCheck 0 6) 1 1

/-- **One extra ancilla suffices** (Gottesman, Section 14.5.3, Figure 14.9): if an accepted
branch of the checked cat preparation of Figure 14.9 has at most one fault, the cat state is at
most that many errors away from `|0…0⟩ + |1…1⟩`. In particular a single fault never leaves two bit
flips on an accepted cat state. -/
theorem fig149Cat_decodes (φ) (hφ : fig149Cat.faults φ ≤ 1) :
    Decodes (catHat (Fin 7)) (fig149Cat.faults φ) (fig149Cat.out φ) 0 := by
  set e := fig149Enc.out φ.val.enc
  set ψ : ParityFaults := φ.val.rounds 0 0
  have hout : fig149Cat.out φ = (parityCheck 0 6).out e ψ := rfl
  have hfaults : fig149Cat.faults φ = fig149Enc.faults φ.val.enc + ψ.count := by
    simp [detectPrep, roundFaults, parityCheck, ψ]
  have hacc : (parityCheck 0 6).bit e ψ = 0 := congrFun (φ.property 0 one_pos) 0
  rw [hout, hfaults]
  rw [hfaults] at hφ
  rcases Nat.eq_zero_or_pos ψ.count with hc | hc
  · obtain ⟨hp, h1c, h1a, h2c, h2a, hm⟩ := ParityFaults.eq_zero_of_count_eq_zero hc
    have hout' : (parityCheck 0 6).out e ψ = e := by
      rw [parityCheck_out, hp, h1c, h1a, h2c]
      simp [Prod.mk_zero_zero]
    rw [parityCheck_bit, hp, h1a, h2a, hm] at hacc
    simp only [show (6 : Fin 7) ≠ 0 by decide, ite_false, Prod.fst_zero, add_zero] at hacc
    rw [hout', hc, add_zero]
    refine fig149Enc_decodes (by omega) ?_
    rw [add_eq_zero_iff_eq_neg, ZMod.neg_eq_self_mod_two] at hacc
    exact hacc
  · have he : e = 0 :=
      cnotEnc_out_of_faults_eq_zero fig149Gates (show fig149Enc.faults φ.val.enc = 0 by omega)
    obtain ⟨a, ha⟩ := (parityCheck_isMeasStep 0 6 ψ.count e ψ le_rfl).decodes
      (decodes_catHat_of_mem (by rw [he]; exact (catHat _).zero_mem) 0)
    obtain ⟨f, hf, hm⟩ := ha
    have hcount : (parityCheck (0 : Fin 7) 6).faults ψ = ψ.count := rfl
    have hf' : Symp.weight f ≤ fig149Enc.faults φ.val.enc + ψ.count := by
      rw [show fig149Enc.faults φ.val.enc = 0 by omega]
      rw [hcount] at hf
      exact hf
    refine ⟨f, hf', ?_⟩
    have hmem := (catHat (Fin 7)).add_mem hm ((catHat _).smul_mem a (zz_mem_catHat 0 6))
    have : (parityCheck 0 6).out e ψ + f + 0 =
        (parityCheck 0 6).out e ψ + f + (0 + a • zz 0 6) + a • zz 0 6 := by f2_abel
    rw [this]
    exact hmem

/-- **PPP for the checked cat preparation of Figure 14.9** (Definition 10.13, for the cat state
as a code, one fault). -/
theorem fig149Cat_isPPP : fig149Cat.IsPPP (catHat (Fin 7)) 1 :=
  fun φ hφ => (fig149Cat_decodes φ hφ).passesFilter catHat_le_dual (Submodule.zero_mem _)

/-- **PCP for the checked cat preparation of Figure 14.9** (Definition 10.14, one fault). -/
theorem fig149Cat_isPCP : fig149Cat.IsPCP (catHat (Fin 7)) 1 :=
  fun φ hφ => (fig149Cat_decodes φ hφ).mono hφ

end Figure149

end PauliFrame
