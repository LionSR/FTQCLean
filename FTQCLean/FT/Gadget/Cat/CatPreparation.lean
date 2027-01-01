/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.FTPreparation

/-!
# Construction and verification of cat states

This file formalizes Gottesman's Section 12.1.3 in the Pauli-frame model of
`FTQCLean.FT.Gadget.FrameGadgets`: the standard non-fault-tolerant circuit for the `w`-qubit cat
state (Figure 12.3a), the high-weight error that a single fault in it can cause (Figure 12.3b), the
parity check of two cat qubits through an ancilla (Figure 12.4) with its fault analysis, and the
verified cat preparation obtained by repeating the parity checks. The verified preparation
discharges the cat-state hypothesis of the cat-state measurement of
`FTQCLean.FT.Gadget.FTMeasurement` (Theorem 12.1), for every `t`.

## The fault model

The Pauli-frame model with stochastic Pauli faults (Gottesman, Theorem 10.1 and Corollary 10.2):
a frame is a Pauli operator relative to the ideal state at the same point of the circuit, a
fault at a location is an arbitrary Pauli operator on its qubits just after the location (for a
measurement, a flip of the outcome), and Clifford gates act on frames by conjugation. The `CNOT`
gate acts by `PauliFrame.cnot`: `X` spreads from control to target, `Z` from target to control.
The number of faults of a branch is the number of locations with a nontrivial fault.

The cat state `|0…0⟩ + |1…1⟩` has stabilizer space `PauliFrame.catHat`: the `X` part is constant
and the `Z` part has even weight. A frame `v` is at most `s` errors away from the cat state
(`Decodes (catHat κ) s v 0`) when its `X` part is within `s` of a constant word and, if its `Z`
part has odd weight, `s ≥ 1` (`PauliFrame.decodes_catHat_of_le`): `Z` errors on a cat state are
degenerate, so a single `Z` is as bad as any number of them (Gottesman, p. 197).

## Main results

* **Figure 12.3a** (`PauliFrame.chainRun_mem_catHat_iff`): the chain of `CNOT`s
  `(0 → 1), (1 → 2), …, (n - 1 → n)` maps exactly the stabilizer space of `|+⟩ |0⟩^{⊗ n}`
  (`PauliFrame.initHat`) onto that of the cat state, so it prepares the `(n + 1)`-qubit cat state.
  The fault-free encoder output is exact (`PauliFrame.chainEnc_out_of_faults_eq_zero`).
* **Figure 12.3b** (`PauliFrame.chainEnc_single_fault_not_decodes`): on `2 m` qubits a single
  bit-flip fault in the middle of the chain leaves the cat state with an error that is not within
  `m - 1` errors of the cat state (`|0…01…1⟩ + |1…10…0⟩`, e.g. `|0011⟩ + |1100⟩` for `m = 2`).
* **Figure 12.4** (`PauliFrame.parityCheck_isMeasStep`): the parity check of cat qubits `i` and
  `j` through one ancilla and two `CNOT`s is a measurement step for `Z_i Z_j` (Claim 12.4): its
  faults add to the cat only `Z_i Z_j` and an error of weight at most the number of faults (a
  bit flip and a propagated phase on two cat qubits are degenerate with a single `Y`), and a
  fault-free check reports the parity `x_i + x_j` of the incoming frame.
* **Section 12.1.3, verification** (`PauliFrame.catDetect_decodes`): an encoder that is exact
  when fault-free, followed by `t` rounds of parity checks of the adjacent pairs, keeping the
  state only when every check reports even parity: with `s ≤ t` faults in an accepted branch the
  cat state is at most `s` errors away from the ideal cat state.
* `PauliFrame.verifiedCat`, `PauliFrame.verifiedCat_decodes`, `PauliFrame.verifiedCat_isPPP`,
  `PauliFrame.verifiedCat_isPCP`: the concrete verified cat preparation (Figure 12.3a followed by
  `t` rounds of Figure 12.4 checks); `PauliFrame.verifiedCatNone_accepted`: the fault-free branch
  is accepted, so the post-selection is not vacuous.
* **Equation (12.6) and Theorem 12.1 without an ideal cat state**
  (`PauliFrame.catRepeatedMeas_verifiedCat_isMCP`): the repeated cat-state measurement with
  verified cat states built by the circuits above satisfies the MCP; no hypothesis on the cat
  states remains.

The book notes that for `t = 1` one round of checks suffices ("any single fault in the circuit
originally constructing the cat state will be picked up by the checks"); this is the case
`t = 1` of `PauliFrame.catDetect_decodes`, and in general `t` rounds suffice (the encoder is
one of the `t + 1` parts of the circuit, one of which is fault-free).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 12.1.3 (Figures 12.3 and 12.4, equation (12.6), pp. 196–197), Section 12.1.4,
Theorem 12.1, Claim 12.4, Section 13.1.1 (verification by error detection).
-/

open Finset

namespace PauliFrame

/-- Close an identity of commutative-ring expressions over `F2`: normalize with `ring_nf`, reduce
the numerals modulo two, and normalize again. -/
macro "f2_ring" : tactic =>
  `(tactic| first | ring1 | (ring_nf; (try simp only [f2_two, f2_three, f2_four, mul_zero,
    mul_one, add_zero, zero_add]); (try ring_nf); done))

/-! ### Frames near the cat state -/

section CatFrames

variable {κ : Type*} [Fintype κ]

/-- The stabilizer space of the cat state is isotropic. -/
theorem catHat_le_dual : catHat κ ≤ Symp.dual (catHat κ) := by
  intro v hv
  rw [Symp.mem_dual]
  intro u hu
  obtain ⟨hux, huz⟩ := hu
  obtain ⟨hvx, hvz⟩ := hv
  rw [Symp.form_eq_add]
  by_cases hκ : IsEmpty κ
  · simp [dotProduct, Finset.univ_eq_empty]
  rw [not_isEmpty_iff] at hκ
  obtain ⟨k₀⟩ := hκ
  have hu' : Symp.x u = fun _ => Symp.x u k₀ := funext fun k => hux k k₀
  have hv' : Symp.x v = fun _ => Symp.x v k₀ := funext fun k => hvx k k₀
  rw [hu', hv']
  simp only [dotProduct, ← Finset.mul_sum, huz, hvz, mul_zero, add_zero]

/-- The parity check `Z_i Z_j` of two cat qubits. -/
def zz [DecidableEq κ] (i j : κ) : Symp κ F2 :=
  Symp.mk 0 (Pi.single i 1 + Pi.single j 1)

theorem zz_mem_catHat [DecidableEq κ] (i j : κ) : zz i j ∈ catHat κ := by
  refine ⟨fun _ _ => rfl, ?_⟩
  simp only [zz, Symp.z_mk, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
    Finset.mem_univ, ite_true]
  exact ZModModule.add_self 1

/-- The commutation bit of a frame with `Z_i Z_j` is the parity of its `X` part on `i` and
`j`. -/
theorem form_zz [DecidableEq κ] (e : Symp κ F2) (i j : κ) :
    Symp.form e (zz i j) = Symp.x e i + Symp.x e j := by
  rw [Symp.form_eq_add]
  simp [zz, dotProduct_add, dotProduct_single]

/-- **Distance to the cat state.** A frame whose `X` part is within `s` of a constant word is at
most `s ≥ 1` errors away from the cat state: an odd number of `Z` errors is absorbed by one of the
`X` errors (turning it into a `Y`) or costs one extra error (Gottesman, p. 197). -/
theorem decodes_catHat_of_le {v : Symp κ F2} {c : F2} {s : ℕ}
    (hs : hammingNorm (Symp.x v + fun _ => c) ≤ s) (h1 : 1 ≤ s) :
    Decodes (catHat κ) s v 0 := by
  set a : κ → F2 := Symp.x v + fun _ => c with ha
  have hxa : Symp.x v + a = fun _ => c := by rw [ha]; f2_abel
  by_cases hz : ∑ k, Symp.z v k = 0
  · refine ⟨Symp.mk a 0, ?_, ?_⟩
    · refine (weight_le_card_of_forall (univ.filter fun k => a k ≠ 0) fun k hk => ?_).trans hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
      exact ⟨hk, rfl⟩
    · rw [add_zero]
      refine ⟨fun k k' => ?_, ?_⟩
      · simp only [map_add, Symp.x_mk, hxa]
      · simpa only [map_add, Symp.z_mk, Pi.add_apply, Pi.zero_apply, add_zero] using hz
  · have hz1 : ∑ k, Symp.z v k = 1 := (F2.eq_zero_or_eq_one _).resolve_left hz
    obtain ⟨k₀, -⟩ : ∃ k : κ, k ∈ (univ : Finset κ) := by
      by_contra hne
      push Not at hne
      exact hz (by rw [Finset.univ_eq_empty_iff.2 ⟨fun k => hne k (mem_univ k)⟩]; simp)
    -- the extra `Z` sits on an `X` error if there is one
    obtain ⟨k, hk⟩ : ∃ k : κ, a = 0 ∨ a k ≠ 0 := by
      by_cases ha0 : a = 0
      · exact ⟨k₀, Or.inl ha0⟩
      · obtain ⟨k, hk⟩ := Function.ne_iff.1 ha0
        exact ⟨k, Or.inr hk⟩
    classical
    refine ⟨Symp.mk a (Pi.single k 1), ?_, ?_⟩
    · rcases hk with ha0 | hak
      · refine (weight_le_card_of_forall {k} fun k' hk' => ?_).trans (by simpa using h1)
        rw [Finset.mem_singleton] at hk'
        simp [ha0, hk']
      · refine (weight_le_card_of_forall (univ.filter fun k => a k ≠ 0) fun k' hk' => ?_).trans hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk'
        have hkk : k' ≠ k := fun h => hak (h ▸ hk')
        exact ⟨hk', by simp [hkk]⟩
    · rw [add_zero]
      refine ⟨fun k k' => ?_, ?_⟩
      · simp only [map_add, Symp.x_mk, hxa]
      · simp only [map_add, Symp.z_mk, Pi.add_apply, Finset.sum_add_distrib, hz1,
          Finset.sum_pi_single', Finset.mem_univ, ite_true]
        rfl

/-- A frame in the cat stabilizer space is `0` errors away from the cat state. -/
theorem decodes_catHat_of_mem {v : Symp κ F2} (hv : v ∈ catHat κ) (s : ℕ) :
    Decodes (catHat κ) s v 0 :=
  ⟨0, by simp, by simpa using hv⟩

end CatFrames

/-! ### Clifford gates on frames -/

section Gates

variable {α : Type*} [DecidableEq α]

/-- The action of `CNOT` with control `c` and target `t` on Pauli frames (conjugation): `X` on
the control is copied to the target and `Z` on the target is copied to the control. -/
def cnot (c t : α) (v : Symp α F2) : Symp α F2 :=
  Symp.mk (Symp.x v + Pi.single t (Symp.x v c)) (Symp.z v + Pi.single c (Symp.z v t))

theorem x_cnot (c t : α) (v : Symp α F2) (k : α) :
    Symp.x (cnot c t v) k = Symp.x v k + if k = t then Symp.x v c else 0 := by
  simp [cnot, Pi.single_apply]

theorem z_cnot (c t : α) (v : Symp α F2) (k : α) :
    Symp.z (cnot c t v) k = Symp.z v k + if k = c then Symp.z v t else 0 := by
  simp [cnot, Pi.single_apply]

@[simp] theorem cnot_zero (c t : α) : cnot c t (0 : Symp α F2) = 0 := by
  simp [cnot]

/-- A single-qubit Pauli operator `(x, z)` on qubit `i`. -/
def pt (i : α) (a : F2 × F2) : Symp α F2 :=
  Symp.mk (Pi.single i a.1) (Pi.single i a.2)

@[simp] theorem pt_zero (i : α) : pt i (0 : F2 × F2) = 0 := by
  simp [pt]

theorem x_pt (i : α) (a : F2 × F2) (k : α) :
    Symp.x (pt i a) k = if k = i then a.1 else 0 := by
  simp [pt, Pi.single_apply]

theorem z_pt (i : α) (a : F2 × F2) (k : α) :
    Symp.z (pt i a) k = if k = i then a.2 else 0 := by
  simp [pt, Pi.single_apply]

theorem pt_add (i : α) (a b : F2 × F2) : pt i (a + b) = pt i a + pt i b := by
  simp [pt, Pi.single_add]

theorem weight_pt_le [Fintype α] (i : α) (a : F2 × F2) : Symp.weight (pt i a) ≤ 1 := by
  refine (weight_le_card_of_forall {i} fun k hk => ?_).trans (by simp)
  rw [Finset.mem_singleton] at hk
  exact ⟨by simp [pt, hk], by simp [pt, hk]⟩

end Gates

/-! ### Figure 12.4: checking the parity of two cat qubits -/

section Parity

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The faults of the parity check of Figure 12.4: the Pauli fault after the preparation of the
ancilla in `|0⟩`, the two-qubit Pauli faults after the two `CNOT`s (cat part and ancilla part),
and the flip of the `Z`-basis measurement of the ancilla. Single-qubit Paulis are pairs
`(x, z)`. -/
structure ParityFaults where
  /-- The fault after the ancilla preparation. -/
  prep : F2 × F2
  /-- The cat part of the fault after the first `CNOT`. -/
  cnot₁Cat : F2 × F2
  /-- The ancilla part of the fault after the first `CNOT`. -/
  cnot₁Anc : F2 × F2
  /-- The cat part of the fault after the second `CNOT`. -/
  cnot₂Cat : F2 × F2
  /-- The ancilla part of the fault after the second `CNOT`. -/
  cnot₂Anc : F2 × F2
  /-- The flip of the ancilla measurement. -/
  meas : F2

/-- The number of faulty locations of a parity check (at most `4`). -/
def ParityFaults.count (φ : ParityFaults) : ℕ :=
  (if φ.prep = 0 then 0 else 1) + (if φ.cnot₁Cat = 0 ∧ φ.cnot₁Anc = 0 then 0 else 1) +
    (if φ.cnot₂Cat = 0 ∧ φ.cnot₂Anc = 0 then 0 else 1) + (if φ.meas = 0 then 0 else 1)

/-- A cat frame placed in the joint system of the cat and the ancilla `none`. -/
def embedCat (e : Symp κ F2) : Symp (Option κ) F2 :=
  Symp.mk (fun o => o.elim 0 (Symp.x e)) (fun o => o.elim 0 (Symp.z e))

/-- The cat part of a joint frame. -/
def restrictCat (v : Symp (Option κ) F2) : Symp κ F2 :=
  Symp.mk (fun k => Symp.x v (some k)) (fun k => Symp.z v (some k))

/-- The joint frame of the cat and the ancilla after the parity check of Figure 12.4 on the cat
qubits `i` and `j`: the ancilla is prepared in `|0⟩` (fault `prep`), then `CNOT (i → anc)`
(fault `cnot₁`), then `CNOT (j → anc)` (fault `cnot₂`). -/
def parityFrame (i j : κ) (e : Symp κ F2) (φ : ParityFaults) : Symp (Option κ) F2 :=
  cnot (some j) none
      (cnot (some i) none (embedCat e + pt none φ.prep) + pt (some i) φ.cnot₁Cat +
        pt none φ.cnot₁Anc) +
    pt (some j) φ.cnot₂Cat + pt none φ.cnot₂Anc

/-- **The parity check of Figure 12.4** as a measurement step on the cat: the output frame is
the cat part of the joint frame, and the reported bit is the `X` part of the ancilla (its
`Z`-basis outcome relative to the ideal outcome `0`) flipped by the measurement fault. -/
def parityCheck (i j : κ) : StepGadget κ ParityFaults where
  out e φ := restrictCat (parityFrame i j e φ)
  bit e φ := Symp.x (parityFrame i j e φ) none + φ.meas
  faults φ := φ.count

/-- The cat frame after the parity check, in closed form: `Z_i Z_j` to the power of the phase
errors reaching the ancilla before the second `CNOT`, and one single-qubit error per faulty
`CNOT` (Gottesman, p. 197: a bit flip on cat qubit `i` together with a phase propagated to cat
qubit `j` is degenerate with a single-qubit `Y` error). -/
theorem parityCheck_out (i j : κ) (e : Symp κ F2) (φ : ParityFaults) :
    (parityCheck i j).out e φ = e + (φ.prep.2 + φ.cnot₁Anc.2) • zz i j +
      (pt i (φ.cnot₁Cat + (0, φ.cnot₁Anc.2)) + pt j φ.cnot₂Cat) := by
  apply Symp.ext_xz <;> funext k
  · simp only [parityCheck, restrictCat, parityFrame, Symp.x_mk, map_add, Pi.add_apply,
      x_cnot, embedCat, x_pt, map_smul, zz, smul_zero,
      Option.elim, reduceCtorEq, ite_false, add_zero]
    simp only [Option.some.injEq, Prod.fst_add]
    split_ifs <;> simp only [Symp.x_apply, add_zero] <;> f2_ring
  · simp only [parityCheck, restrictCat, parityFrame, Symp.z_mk, map_add, Pi.add_apply,
      z_cnot, embedCat, z_pt, map_smul, zz, Pi.smul_apply, Option.elim, reduceCtorEq,
      ite_false, add_zero, Option.some.injEq, Pi.single_apply, smul_eq_mul, Prod.snd_add,
      x_cnot, Symp.x_mk]
    split_ifs <;> f2_ring

/-- The reported bit of the parity check in closed form. -/
theorem parityCheck_bit (i j : κ) (e : Symp κ F2) (φ : ParityFaults) :
    (parityCheck i j).bit e φ = Symp.x e i + Symp.x e j +
      ((if j = i then φ.cnot₁Cat.1 else 0) + φ.prep.1 + φ.cnot₁Anc.1 + φ.cnot₂Anc.1 + φ.meas) := by
  simp only [parityCheck, parityFrame, map_add, Pi.add_apply, x_cnot, embedCat, x_pt,
    Symp.x_mk, Option.elim, reduceCtorEq, ite_false, ite_true, add_zero, Option.some.injEq]
  split_ifs <;> f2_ring

theorem ParityFaults.eq_zero_of_count_eq_zero {φ : ParityFaults} (h : φ.count = 0) :
    φ.prep = 0 ∧ φ.cnot₁Cat = 0 ∧ φ.cnot₁Anc = 0 ∧ φ.cnot₂Cat = 0 ∧ φ.cnot₂Anc = 0 ∧
      φ.meas = 0 := by
  unfold ParityFaults.count at h
  split_ifs at h with h1 h2 h3 h4; simp_all

/-- The single-qubit errors left by the faulty `CNOT`s weigh at most the number of faults. -/
theorem weight_parity_le (i j : κ) (φ : ParityFaults) :
    Symp.weight (pt i (φ.cnot₁Cat + (0, φ.cnot₁Anc.2)) + pt j φ.cnot₂Cat) ≤ φ.count := by
  refine (Symp.weight_add_le _ _).trans ?_
  have h1 : Symp.weight (pt i (φ.cnot₁Cat + (0, φ.cnot₁Anc.2))) ≤
      if φ.cnot₁Cat = 0 ∧ φ.cnot₁Anc = 0 then 0 else 1 := by
    split_ifs with h
    · simp [h.1, h.2, show ((0 : F2), (0 : F2)) = 0 from rfl]
    · exact weight_pt_le _ _
  have h2 : Symp.weight (pt j φ.cnot₂Cat) ≤
      if φ.cnot₂Cat = 0 ∧ φ.cnot₂Anc = 0 then 0 else 1 := by
    split_ifs with h
    · simp [h.1]
    · exact weight_pt_le _ _
  unfold ParityFaults.count
  omega

/-- **Figure 12.4 is a measurement step for `Z_i Z_j`** (Claim 12.4 for the parity check;
Gottesman, p. 197): for any number of faults, the cat frame changes by a power of `Z_i Z_j` and an
error of weight at most the number of faults (a single fault adds at most one bit flip to the
cat), and a fault-free check reports the parity `x_i + x_j` of the incoming frame. -/
theorem parityCheck_isMeasStep (i j : κ) (t : ℕ) :
    (parityCheck i j).IsMeasStep (zz i j) t := by
  intro e φ _
  refine ⟨⟨φ.prep.2 + φ.cnot₁Anc.2, _, weight_parity_le i j φ, parityCheck_out i j e φ⟩, ?_⟩
  intro h0
  obtain ⟨hp, h1c, h1a, -, h2a, hm⟩ := ParityFaults.eq_zero_of_count_eq_zero h0
  rw [parityCheck_bit, form_zz, hp, h1c, h1a, h2a, hm]
  simp

end Parity

/-! ### Section 12.1.3: verification by repeated parity checks -/

section Verify

variable {n : ℕ}

/-- The lower cat qubit of the `j`-th adjacent parity check, `j` for `j < n` (clamped to `n`
beyond, where it is never used). -/
def chainLo (n j : ℕ) : Fin (n + 1) := ⟨min j n, by omega⟩

/-- The upper cat qubit of the `j`-th adjacent parity check, `j + 1` for `j < n`. -/
def chainHi (n j : ℕ) : Fin (n + 1) := ⟨min (j + 1) n, by omega⟩

/-- The parity check `Z_j Z_{j+1}` of two adjacent qubits of an `(n + 1)`-qubit cat state. -/
def chainZZ (n j : ℕ) : Symp (Fin (n + 1)) F2 := zz (chainLo n j) (chainHi n j)

theorem chainZZ_mem_catHat (n j : ℕ) : chainZZ n j ∈ catHat (Fin (n + 1)) :=
  zz_mem_catHat _ _

/-- **The adjacent parity checks detect every non-constant bit-flip pattern**: a frame with
trivial syndrome for all checks `Z_j Z_{j+1}` has a constant `X` part. -/
theorem x_eq_of_syn_eq_zero {v : Symp (Fin (n + 1)) F2}
    (h : syn (fun j : Fin n => chainZZ n j) v = 0) (i : Fin (n + 1)) :
    Symp.x v i = Symp.x v 0 := by
  have hstep : ∀ k (hk : k < n), Symp.x v ⟨k + 1, by omega⟩ = Symp.x v ⟨k, by omega⟩ := by
    intro k hk
    have hk' := congrFun h ⟨k, hk⟩
    rw [syn_apply, Pi.zero_apply, chainZZ, form_zz] at hk'
    have hlo : chainLo n k = ⟨k, by omega⟩ := Fin.ext (by simp only [chainLo]; omega)
    have hhi : chainHi n k = ⟨k + 1, by omega⟩ := Fin.ext (by simp only [chainHi]; omega)
    rw [hlo, hhi] at hk'
    calc Symp.x v ⟨k + 1, by omega⟩
        = Symp.x v ⟨k + 1, by omega⟩ + (Symp.x v ⟨k, by omega⟩ + Symp.x v ⟨k + 1, by omega⟩) := by
          rw [hk', add_zero]
      _ = Symp.x v ⟨k, by omega⟩ := by f2_abel
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => rfl
  | succ k ih => rw [hstep k (by omega)]; exact ih (by omega)

/-- **Section 12.1.3, verified cat preparation.** An encoder for the `(n + 1)`-qubit cat state
that is exact when it has no fault, followed by `t` rounds of parity checks of the adjacent pairs
(each check a measurement step for its `Z_j Z_{j+1}`, for instance the check of Figure 12.4,
`PauliFrame.parityCheck_isMeasStep`); the state is kept only when every check reports even
parity (`PauliFrame.detectPrep`). If an accepted branch has `s ≤ t` faults in total, the cat state
is at most `s` errors away from the ideal cat state.

Proof: one of the `t + 1` parts (the encoder and the rounds) is fault-free. If it is the
encoder, its output is exact and each later fault adds at most one error. If it is a round, that
round measures the parities of the incoming frame faithfully, so the incoming `X` part is
constant; later faults add at most one bit flip each, and the `Z` part of a cat frame costs at
most one error, already paid for by the encoder fault. -/
theorem catDetect_decodes {t : ℕ} {Φe : Type*} {Ψ : ℕ → Type*} {E : PrepGadget (Fin (n + 1)) Φe}
    {G : (j : ℕ) → StepGadget (Fin (n + 1)) (Ψ j)} (hG : ∀ j, (G j).IsMeasStep (chainZZ n j) t)
    (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ catHat (Fin (n + 1)))
    (φ : {φ : DetectFaults Φe Ψ // φ.Accepted E G n t})
    (hφ : (detectPrep E G n t).faults φ ≤ t) :
    Decodes (catHat (Fin (n + 1))) ((detectPrep E G n t).faults φ)
      ((detectPrep E G n t).out φ) 0 := by
  have hφ' : E.faults φ.val.enc + ∑ i ∈ range t, roundFaults G n (φ.val.rounds i) ≤ t := hφ
  change Decodes _ (E.faults φ.val.enc + ∑ i ∈ range t, roundFaults G n (φ.val.rounds i))
    (shorTraj G n (E.out φ.val.enc) φ.val.rounds t) 0
  have hMV : ∀ j < n, chainZZ n j ∈ catHat (Fin (n + 1)) := fun j _ => chainZZ_mem_catHat n j
  set e₀ := E.out φ.val.enc
  set ψ := φ.val.rounds
  have hψt : ∀ i < t, roundFaults G n (ψ i) ≤ t := fun i hi =>
    le_trans (Finset.single_le_sum (f := fun i => roundFaults G n (ψ i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)) (by omega)
  have hIco : ∀ j, ∑ k ∈ Ico j t, roundFaults G n (ψ k) ≤ ∑ i ∈ range t, roundFaults G n (ψ i) :=
    fun j => Finset.sum_le_sum_of_subset fun k hk =>
      Finset.mem_range.2 (Finset.mem_Ico.1 hk).2
  by_cases hE0 : E.faults φ.val.enc = 0
  · -- the encoder is fault-free: its output is exact
    obtain ⟨g, hg, hm⟩ := shorTraj_spec hMV hG e₀ ψ hψt 0 t (Nat.zero_le _) le_rfl
    refine ⟨g, hg.trans ((hIco 0).trans (Nat.le_add_left _ _)), ?_⟩
    have : shorTraj G n e₀ ψ t + g + 0 = (shorTraj G n e₀ ψ t + shorTraj G n e₀ ψ 0 + g) + e₀ := by
      change _ = (shorTraj G n e₀ ψ t + e₀ + g) + e₀
      f2_abel
    rw [this]
    exact (catHat _).add_mem hm (hE _ hE0)
  · -- some round is fault-free; it certifies that its input has a constant `X` part
    obtain ⟨j, hj, hfj⟩ := (exists_zero_of_sum_le _ _ hφ').resolve_left hE0
    have hsyn := roundBits_eq_syn catHat_le_dual hMV hG (shorTraj G n e₀ ψ j) (ψ j) hfj
    have hacc : shorSynd G n e₀ ψ j = 0 := φ.property j hj
    rw [shorSynd] at hacc
    rw [hacc] at hsyn
    have hconst := x_eq_of_syn_eq_zero hsyn.symm
    obtain ⟨g, hg, hm⟩ := shorTraj_spec hMV hG e₀ ψ hψt j t hj.le le_rfl
    set T := shorTraj G n e₀ ψ
    refine decodes_catHat_of_le (c := Symp.x (T j) 0 + Symp.x (T t + T j + g) 0) ?_ (by omega)
    have hx : Symp.x (T t) + (fun _ => Symp.x (T j) 0 + Symp.x (T t + T j + g) 0) = Symp.x g := by
      funext i
      have h1 := hm.1 i 0
      have h2 := hconst i
      simp only [map_add, Pi.add_apply] at h1 ⊢
      rw [← h1, ← h2]
      f2_abel
    rw [hx]
    exact (Symp.hammingNorm_x_le_weight g).trans (hg.trans ((hIco j).trans (Nat.le_add_left _ _)))

end Verify

/-! ### Figure 12.3: the chain of `CNOT`s -/

section Chain

variable {n : ℕ}

/-- Step `k` of the chain: `CNOT (k → k + 1)` for `k < n`, nothing afterwards. -/
def chainStep (n k : ℕ) (v : Symp (Fin (n + 1)) F2) : Symp (Fin (n + 1)) F2 :=
  if _ : k < n then cnot (⟨k, by omega⟩ : Fin (n + 1)) ⟨k + 1, by omega⟩ v else v

/-- The first `k` steps of the chain of `CNOT`s `(0 → 1), (1 → 2), …, (n - 1 → n)` of
Figure 12.3a, acting on a frame. -/
def chainRun (n : ℕ) : ℕ → Symp (Fin (n + 1)) F2 → Symp (Fin (n + 1)) F2
  | 0, v => v
  | k + 1, v => chainStep n k (chainRun n k v)

@[simp] theorem chainStep_zero (k : ℕ) : chainStep n k 0 = 0 := by
  unfold chainStep
  split_ifs <;> simp

@[simp] theorem chainRun_zero (k : ℕ) : chainRun n k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [chainRun, ih]

theorem chainRun_succ_of_lt {k : ℕ} (hk : k < n) (v : Symp (Fin (n + 1)) F2) :
    chainRun n (k + 1) v = cnot (⟨k, by omega⟩ : Fin (n + 1)) ⟨k + 1, by omega⟩ (chainRun n k v) :=
  dite_eq_left hk

/-- A prefix sum up to `k + 1` splits off its last term. -/
theorem sum_filter_le_succ (f : Fin (n + 1) → F2) {k : ℕ} (hk : k + 1 ≤ n) :
    ∑ j ∈ univ.filter (fun j : Fin (n + 1) => j.val ≤ k + 1), f j =
      f ⟨k + 1, by omega⟩ + ∑ j ∈ univ.filter (fun j : Fin (n + 1) => j.val ≤ k), f j := by
  have hins : univ.filter (fun j : Fin (n + 1) => j.val ≤ k + 1) =
      insert ⟨k + 1, by omega⟩ (univ.filter fun j : Fin (n + 1) => j.val ≤ k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hins, Finset.sum_insert]
  simp

/-- **The `X` part after `k` steps of the chain**: bit flips on the qubits `0, …, k` are copied
down the chain, so the `X` part of qubit `i ≤ k` is the prefix sum up to `i`. -/
theorem x_chainRun {k : ℕ} (hk : k ≤ n) (v : Symp (Fin (n + 1)) F2) (i : Fin (n + 1)) :
    Symp.x (chainRun n k v) i = if i.val ≤ k then
      ∑ j ∈ univ.filter (fun j : Fin (n + 1) => j.val ≤ i.val), Symp.x v j else Symp.x v i := by
  induction k generalizing i with
  | zero =>
    have hsum : ∀ i : Fin (n + 1), i.val = 0 →
        ∑ j ∈ univ.filter (fun j : Fin (n + 1) => j.val ≤ i.val), Symp.x v j = Symp.x v i := by
      intro i hi
      rw [Finset.sum_eq_single i]
      · intro j hj hji
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact absurd (Fin.ext (by omega)) hji
      · intro h
        simp at h
    split_ifs with h
    · exact (hsum i (by omega)).symm
    · rfl
  | succ k ih =>
    rw [chainRun_succ_of_lt (by omega), x_cnot]
    by_cases hik : i.val ≤ k
    · have hne : i ≠ ⟨k + 1, by omega⟩ := fun h => by rw [h] at hik; simp at hik
      rw [ite_eq_right hne, add_zero, ih (by omega), ite_eq_left hik, ite_eq_left (by omega)]
    · by_cases hik' : i.val = k + 1
      · have hi : i = ⟨k + 1, by omega⟩ := Fin.ext hik'
        rw [ite_eq_left hi, ih (by omega), ite_eq_right hik, ih (by omega), ite_eq_left (le_refl k),
          ite_eq_left (by omega), hik', sum_filter_le_succ _ (by omega)]
        rw [hi]
      · have hne : i ≠ ⟨k + 1, by omega⟩ := fun h => hik' (by rw [h])
        rw [ite_eq_right hne, add_zero, ih (by omega), ite_eq_right hik, ite_eq_right (by omega)]

/-- **The `Z` part after `k` steps of the chain**: a phase error on qubit `i + 1 ≤ k` is copied
to qubit `i` by the `CNOT (i → i + 1)`. -/
theorem z_chainRun {k : ℕ} (hk : k ≤ n) (v : Symp (Fin (n + 1)) F2) (i : Fin (n + 1)) :
    Symp.z (chainRun n k v) i =
      Symp.z v i + if h : i.val < k then Symp.z v ⟨i.val + 1, by omega⟩ else 0 := by
  induction k generalizing i with
  | zero => simp [chainRun]
  | succ k ih =>
    rw [chainRun_succ_of_lt (by omega), z_cnot]
    by_cases hik : i.val < k
    · have hne : i ≠ ⟨k, by omega⟩ := fun h => by rw [h] at hik; simp at hik
      rw [ite_eq_right hne, add_zero, ih (by omega), dite_eq_left hik, dite_eq_left (by omega)]
    · by_cases hik' : i.val = k
      · have hi : i = ⟨k, by omega⟩ := Fin.ext hik'
        rw [ite_eq_left hi, ih (by omega), dite_eq_right hik, ih (by omega),
          dite_eq_right (by simp), dite_eq_left (by omega)]
        simp only [add_zero, hik']
      · have hne : i ≠ ⟨k, by omega⟩ := fun h => hik' (by rw [h])
        rw [ite_eq_right hne, add_zero, ih (by omega), dite_eq_right hik, dite_eq_right (by omega)]

/-- The `Z` parts of the output of the full chain telescope: their sum is the `Z` part of qubit
`0` of the input. -/
theorem sum_z_chainRun (v : Symp (Fin (n + 1)) F2) :
    ∑ i, Symp.z (chainRun n n v) i = Symp.z v 0 := by
  simp_rw [z_chainRun le_rfl]
  rw [Fin.sum_univ_castSucc]
  have hc : ∀ i : Fin n, Symp.z v (Fin.castSucc i) +
      (if h : (Fin.castSucc i).val < n then Symp.z v ⟨(Fin.castSucc i).val + 1, by omega⟩
        else 0) = Symp.z v (Fin.castSucc i) + Symp.z v i.succ := fun i => by
    rw [dite_eq_left (by simp)]
    rfl
  simp_rw [hc]
  rw [dite_eq_right (by simp), add_zero, Finset.sum_add_distrib]
  have h1 := Fin.sum_univ_castSucc (fun i => Symp.z v i)
  have h2 := Fin.sum_univ_succ (fun i => Symp.z v i)
  calc (∑ i : Fin n, Symp.z v (Fin.castSucc i)) + (∑ i : Fin n, Symp.z v i.succ) +
        Symp.z v (Fin.last n)
      = (∑ i, Symp.z v i) + ∑ i : Fin n, Symp.z v i.succ := by rw [h1]; f2_abel
    _ = Symp.z v 0 := by rw [h2]; f2_abel

/-- The stabilizer space of the input `|+⟩ ⊗ |0⟩^{⊗ n}` of Figure 12.3a: `X` on qubit `0` and `Z`
on the qubits `1, …, n`. -/
def initHat (n : ℕ) : Submodule F2 (Symp (Fin (n + 1)) F2) where
  carrier := {v | (∀ i : Fin (n + 1), i ≠ 0 → Symp.x v i = 0) ∧ Symp.z v 0 = 0}
  add_mem' {a b} ha hb := ⟨fun i hi => by rw [map_add, Pi.add_apply, ha.1 i hi, hb.1 i hi,
    add_zero], by rw [map_add, Pi.add_apply, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, rfl⟩
  smul_mem' c a ha := ⟨fun i hi => by rw [map_smul, Pi.smul_apply, ha.1 i hi, smul_zero],
    by rw [map_smul, Pi.smul_apply, ha.2, smul_zero]⟩

/-- **Figure 12.3a prepares the cat state.** The chain of `CNOT`s maps a Pauli operator into the
stabilizer space of the cat state exactly when it lies in the stabilizer space of
`|+⟩ ⊗ |0⟩^{⊗ n}`: since the chain is invertible, it maps the stabilizer of `|+⟩ |0…0⟩` onto that
of `|0…0⟩ + |1…1⟩` (`X_0 ↦ X^{⊗ (n + 1)}` and `Z_i ↦ Z_{i - 1} Z_i`). -/
theorem chainRun_mem_catHat_iff (v : Symp (Fin (n + 1)) F2) :
    chainRun n n v ∈ catHat (Fin (n + 1)) ↔ v ∈ initHat n := by
  have hx : ∀ i : Fin (n + 1), Symp.x (chainRun n n v) i =
      ∑ j ∈ univ.filter (fun j : Fin (n + 1) => j.val ≤ i.val), Symp.x v j := fun i => by
    rw [x_chainRun le_rfl, ite_eq_left (by omega)]
  constructor
  · rintro ⟨hc, hz⟩
    refine ⟨fun i hi => ?_, by rw [← sum_z_chainRun]; exact hz⟩
    obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := Nat.exists_eq_succ_of_ne_zero (by
      intro h; exact hi (Fin.ext h))
    have h1 := hc i ⟨k, by omega⟩
    rw [hx, hx, hk, sum_filter_le_succ _ (by omega)] at h1
    have hi' : i = ⟨k + 1, by omega⟩ := Fin.ext hk
    rw [hi']
    calc Symp.x v ⟨k + 1, by omega⟩
        = Symp.x v ⟨k + 1, by omega⟩ +
            ∑ j ∈ univ.filter (fun j : Fin (n + 1) => j.val ≤ k), Symp.x v j +
            ∑ j ∈ univ.filter (fun j : Fin (n + 1) => j.val ≤ k), Symp.x v j := by f2_abel
      _ = 0 := by rw [h1]; exact ZModModule.add_self _
  · rintro ⟨hx0, hz0⟩
    have hpre : ∀ i : Fin (n + 1), Symp.x (chainRun n n v) i = Symp.x v 0 := fun i => by
      rw [hx, Finset.sum_eq_single 0]
      · intro j _ hj
        exact hx0 j hj
      · intro h
        simp at h
    exact ⟨fun i i' => by rw [hpre, hpre], by rw [sum_z_chainRun, hz0]⟩

/-- The faults of the encoder of Figure 12.3a: a single-qubit Pauli fault after the preparation
of each qubit (`|+⟩` for qubit `0`, `|0⟩` otherwise) and a two-qubit Pauli fault (control part,
target part) after each `CNOT`. The preparation of qubit `k + 1` happens just before the
`CNOT (k → k + 1)`; since the earlier `CNOT`s do not touch it, its fault may be placed at the
beginning. -/
structure ChainFaults (n : ℕ) where
  /-- The fault after the preparation of each qubit. -/
  prep : Fin (n + 1) → F2 × F2
  /-- The fault after `CNOT (k → k + 1)`: control part and target part. -/
  gate : Fin n → (F2 × F2) × (F2 × F2)

/-- The fault after step `k` of the chain as a frame. -/
def gateFault (n k : ℕ) (φ : ChainFaults n) : Symp (Fin (n + 1)) F2 :=
  if h : k < n then pt (⟨k, by omega⟩ : Fin (n + 1)) (φ.gate ⟨k, h⟩).1 +
    pt (⟨k + 1, by omega⟩ : Fin (n + 1)) (φ.gate ⟨k, h⟩).2 else 0

/-- The frames of the encoder of Figure 12.3a after `k` steps. -/
def chainFrame (φ : ChainFaults n) : ℕ → Symp (Fin (n + 1)) F2
  | 0 => ∑ k, pt k (φ.prep k)
  | k + 1 => chainStep n k (chainFrame φ k) + gateFault n k φ

/-- **The non-fault-tolerant cat-state encoder of Figure 12.3a** as a preparation gadget: the
output frame and the number of faulty locations (preparations and `CNOT`s). -/
def chainEnc (n : ℕ) : PrepGadget (Fin (n + 1)) (ChainFaults n) where
  out φ := chainFrame φ n
  faults φ := #{k | φ.prep k ≠ 0} + #{k | φ.gate k ≠ 0}

theorem chainFrame_eq_chainRun {φ : ChainFaults n} (hg : φ.gate = 0) (k : ℕ) :
    chainFrame φ k = chainRun n k (chainFrame φ 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h0 : gateFault n k φ = 0 := by
      unfold gateFault
      split_ifs
      · simp [hg]
      · rfl
    change chainStep n k (chainFrame φ k) + gateFault n k φ = _
    rw [ih, h0, add_zero]
    rfl

/-- **A fault-free encoder prepares the cat state exactly.** -/
theorem chainEnc_out_of_faults_eq_zero {φ : ChainFaults n} (h : (chainEnc n).faults φ = 0) :
    (chainEnc n).out φ = 0 := by
  have h' : #{k | φ.prep k ≠ 0} + #{k | φ.gate k ≠ 0} = 0 := h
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
  change chainFrame φ n = 0
  rw [chainFrame_eq_chainRun hg, chainFrame, hp]
  simp

theorem chainEnc_mem_catHat {φ : ChainFaults n} (h : (chainEnc n).faults φ = 0) :
    (chainEnc n).out φ ∈ catHat (Fin (n + 1)) := by
  rw [chainEnc_out_of_faults_eq_zero h]
  exact (catHat _).zero_mem

/-- The branch of Figure 12.3b: a single bit flip after the preparation of qubit `m`. -/
def midFlip (n m : ℕ) : ChainFaults n where
  prep k := if k.val = m then (1, 0) else 0
  gate := 0

theorem chainEnc_faults_midFlip {m : ℕ} (hm : m ≤ n) : (chainEnc n).faults (midFlip n m) = 1 := by
  change #{k | (midFlip n m).prep k ≠ 0} + #{k | (midFlip n m).gate k ≠ 0} = 1
  have h1 : (univ.filter fun k : Fin (n + 1) => (midFlip n m).prep k ≠ 0) = {⟨m, by omega⟩} := by
    ext k
    rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
    simp only [Finset.mem_univ, true_and, midFlip]
    by_cases h : k.val = m
    · simp only [h, ite_true, ne_eq, iff_true]
      exact fun h' => by simpa using congrArg Prod.fst h'
    · simp [h]
  rw [h1]
  simp [midFlip]

/-- The output of Figure 12.3b: bit flips on all the qubits `m, …, n`. -/
theorem x_chainEnc_midFlip {m : ℕ} (hm : m ≤ n) (i : Fin (n + 1)) :
    Symp.x ((chainEnc n).out (midFlip n m)) i = if m ≤ i.val then 1 else 0 := by
  change Symp.x (chainFrame (midFlip n m) n) i = _
  rw [chainFrame_eq_chainRun rfl, x_chainRun le_rfl, ite_eq_left (by omega)]
  have h0 : chainFrame (midFlip n m) 0 = pt (⟨m, by omega⟩ : Fin (n + 1)) (1, 0) := by
    rw [chainFrame, Finset.sum_eq_single ⟨m, by omega⟩]
    · simp [midFlip]
    · intro k _ hk
      have : k.val ≠ m := fun h => hk (Fin.ext h)
      simp [midFlip, this]
    · simp
  rw [h0]
  simp only [x_pt]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Figure 12.3b: one fault, many errors.** On `2 m` qubits, a single bit flip in the middle
of the chain (on qubit `m`, before its `CNOT`) produces `|0…01…1⟩ + |1…10…0⟩`, which is not within
`m - 1` errors of the cat state: a single fault in the encoder can cause `m` errors. -/
theorem chainEnc_single_fault_not_decodes {m : ℕ} (hm : 1 ≤ m) (hn : n + 1 = 2 * m) :
    (chainEnc n).faults (midFlip n m) = 1 ∧
      ¬ Decodes (catHat (Fin (n + 1))) (m - 1) ((chainEnc n).out (midFlip n m)) 0 := by
  refine ⟨chainEnc_faults_midFlip (by omega), ?_⟩
  rintro ⟨f, hf, hc, -⟩
  set v := (chainEnc n).out (midFlip n m)
  have hxf : ∀ i, Symp.x f i = (if m ≤ i.val then 1 else 0) + Symp.x (v + f + 0) 0 := by
    intro i
    have h := hc i 0
    simp only [add_zero, map_add, Pi.add_apply] at h ⊢
    rw [← h, x_chainEnc_midFlip (by omega)]
    f2_abel
  have hcard : hammingNorm (Symp.x f) = m := by
    rcases F2.eq_zero_or_eq_one (Symp.x (v + f + 0) 0) with h0 | h1
    · have : Symp.x f = fun i : Fin (n + 1) => if m ≤ i.val then 1 else 0 := by
        funext i; rw [hxf, h0, add_zero]
      rw [this, hammingNorm]
      have hfilt : (univ.filter fun i : Fin (n + 1) => (if m ≤ i.val then (1 : F2) else 0) ≠ 0) =
          univ.filter fun i : Fin (n + 1) => ¬ (i : ℕ) < m := by
        ext i; simp
      rw [hfilt, Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
        Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin]
      omega
    · have : Symp.x f = fun i : Fin (n + 1) => if (i : ℕ) < m then 1 else 0 := by
        funext i
        rw [hxf, h1]
        by_cases h : m ≤ i.val
        · simp [h, show ¬ (i : ℕ) < m by omega]; rfl
        · simp [h, show (i : ℕ) < m by omega]
      rw [this, hammingNorm]
      have hfilt : (univ.filter fun i : Fin (n + 1) => (if (i : ℕ) < m then (1 : F2) else 0) ≠ 0) =
          univ.filter fun i : Fin (n + 1) => (i : ℕ) < m := by
        ext i; simp
      rw [hfilt, Fin.card_filter_val_lt]
      omega
  have := (Symp.hammingNorm_x_le_weight f).trans hf
  omega

end Chain

/-! ### The verified cat preparation and Theorem 12.1 -/

section Verified

variable {n : ℕ}

/-- The fault-free branch of a parity check. -/
def ParityFaults.none : ParityFaults := ⟨0, 0, 0, 0, 0, 0⟩

/-- The parity checks of the verification: check `j` is Figure 12.4 on the qubits `j` and
`j + 1`. -/
def chainChecks (n j : ℕ) : StepGadget (Fin (n + 1)) ParityFaults :=
  parityCheck (chainLo n j) (chainHi n j)

/-- **The verified cat preparation of Section 12.1.3**: the encoder of Figure 12.3a followed by
`t` rounds of the `n` adjacent parity checks of Figure 12.4, keeping the state only when every
check reports even parity. A branch lists the faults of all the locations (the `n + 1`
preparations and `n` `CNOT`s of the encoder, and `4 n` locations per round) and is restricted to
the accepted ones. -/
abbrev verifiedCat (n t : ℕ) :
    PrepGadget (Fin (n + 1))
      {φ : DetectFaults (ChainFaults n) (fun _ => ParityFaults) //
        φ.Accepted (chainEnc n) (chainChecks n) n t} :=
  detectPrep (chainEnc n) (chainChecks n) n t

/-- **The verified cat state is close to the cat state**: with `s ≤ t` faults, an accepted cat
state is at most `s` errors away from `|0…0⟩ + |1…1⟩` (equation (12.6) for the cat part). -/
theorem verifiedCat_decodes {t : ℕ} (φ) (hφ : (verifiedCat n t).faults φ ≤ t) :
    Decodes (catHat (Fin (n + 1))) ((verifiedCat n t).faults φ) ((verifiedCat n t).out φ) 0 :=
  catDetect_decodes (fun _ => parityCheck_isMeasStep _ _ t) (fun _ h => chainEnc_mem_catHat h)
    φ hφ

/-- **PPP for the verified cat state** (Definition 10.13, for the cat state as a code). -/
theorem verifiedCat_isPPP (t : ℕ) : (verifiedCat n t).IsPPP (catHat (Fin (n + 1))) t :=
  fun φ hφ => (verifiedCat_decodes φ hφ).passesFilter catHat_le_dual (Submodule.zero_mem _)

/-- **PCP for the verified cat state** (Definition 10.14). -/
theorem verifiedCat_isPCP (t : ℕ) : (verifiedCat n t).IsPCP (catHat (Fin (n + 1))) t :=
  fun φ hφ => (verifiedCat_decodes φ hφ).mono hφ

theorem parityCheck_out_none (i j : Fin (n + 1)) (e : Symp (Fin (n + 1)) F2) :
    (parityCheck i j).out e ParityFaults.none = e := by
  rw [parityCheck_out]
  simp [ParityFaults.none, show ((0 : F2), (0 : F2)) = 0 from rfl]

theorem parityCheck_bit_none (i j : Fin (n + 1)) (e : Symp (Fin (n + 1)) F2) :
    (parityCheck i j).bit e ParityFaults.none = Symp.x e i + Symp.x e j := by
  rw [parityCheck_bit]
  simp [ParityFaults.none]

/-- The fault-free branch of the whole preparation. -/
def verifiedCatNone (n : ℕ) : DetectFaults (ChainFaults n) (fun _ => ParityFaults) :=
  ⟨⟨0, 0⟩, fun _ _ => ParityFaults.none⟩

theorem shorTraj_verifiedCatNone (i : ℕ) :
    shorTraj (chainChecks n) n ((chainEnc n).out (verifiedCatNone n).enc)
      (verifiedCatNone n).rounds i = 0 := by
  have henc : (chainEnc n).out (verifiedCatNone n).enc = 0 :=
    chainEnc_out_of_faults_eq_zero (by simp [chainEnc, verifiedCatNone])
  have hround : ∀ k, roundTraj (chainChecks n) 0 (fun _ => ParityFaults.none) k = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (chainChecks n k).out (roundTraj (chainChecks n) 0 _ k) ParityFaults.none = 0
      rw [ih, chainChecks, parityCheck_out_none]
  induction i with
  | zero => exact henc
  | succ i ih =>
    change roundTraj (chainChecks n) (shorTraj _ _ _ _ i) _ n = 0
    rw [ih]
    exact hround n

/-- **The verification does not reject a fault-free preparation**: the fault-free branch is
accepted, and it has no faults. -/
theorem verifiedCatNone_accepted (t : ℕ) :
    (verifiedCatNone n).Accepted (chainEnc n) (chainChecks n) n t := by
  intro i _
  funext j
  change (chainChecks n j).bit (roundTraj (chainChecks n) _ _ j) ParityFaults.none = 0
  have hr : ∀ k, roundTraj (chainChecks n)
      (shorTraj (chainChecks n) n ((chainEnc n).out (verifiedCatNone n).enc)
        (verifiedCatNone n).rounds i) ((verifiedCatNone n).rounds i) k = 0 := by
    intro k
    induction k with
    | zero => exact shorTraj_verifiedCatNone i
    | succ k ih =>
      change (chainChecks n k).out (roundTraj (chainChecks n) _ _ k) ParityFaults.none = 0
      rw [ih, chainChecks, parityCheck_out_none]
  rw [hr, chainChecks, parityCheck_bit_none]
  simp

theorem verifiedCat_faults_none (t : ℕ) :
    (verifiedCat n t).faults ⟨verifiedCatNone n, verifiedCatNone_accepted t⟩ = 0 := by
  change (chainEnc n).faults _ + ∑ i ∈ range t, roundFaults (chainChecks n) n _ = 0
  have h1 : (chainEnc n).faults (verifiedCatNone n).enc = 0 := by
    simp [chainEnc, verifiedCatNone]
  rw [h1, zero_add]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  change ParityFaults.count ParityFaults.none = 0
  simp [ParityFaults.count, ParityFaults.none]

/-- **Theorem 12.1 with verified cat states (equation (12.6)).** On a code of distance at least
`2 t + 1`, the cat-state measurement of a logical Pauli operator, repeated `2 t + 1` times with
interleaved fault-tolerant EC gadgets and a majority vote, satisfies the MCP when every cat state
is built by the circuit of Figure 12.3a and verified by `t` rounds of the parity checks of
Figure 12.4. No hypothesis on the cat states remains. -/
theorem catRepeatedMeas_verifiedCat_isMCP {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Submodule F2 (Symp ι F2)} {Φ : Type*} (hV : V ≤ Symp.dual V) {t : ℕ}
    (hd : DistGE V (2 * t + 1)) (C : CatCircuit ι (Fin (n + 1)))
    (hP : C.pauli ∈ Symp.dual V) {E : ECGadget ι Φ} (hE : E.IsFTEC V t) :
    (repeatedMeas (C.gadget (verifiedCat n t)) E t).IsMCP V t
      (fun _ l => Symp.form l C.pauli) :=
  catRepeatedMeas_isMCP hV hd C hP (fun φ hφ => verifiedCat_decodes φ hφ) hE

end Verified

end PauliFrame
