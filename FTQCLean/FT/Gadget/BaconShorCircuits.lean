/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.MultiBlock
import FTQCLean.FT.Gadget.BaconShorExRec

/-!
# Bacon–Shor gate gadgets and a one-level threshold for Bacon–Shor circuits

Gottesman, Section 18.3 (the fault-tolerance benefit of subsystem codes, Aliferis–Cross),
continued from `FTQCLean.FT.Gadget.BaconShorExRec`, which treats the two-round gauge-check EC gadget
of the `[[9, 1, 3]]` Bacon–Shor code and a memory. Here the code gets transversal gate, preparation
and measurement gadgets, and circuits of these gadgets on any number of blocks get a one-level
threshold.

## The model

The Pauli-frame model of `FTQCLean.FT.Gadget.FrameGadgets` for the subsystem code with stabilizer
space `S = baconShor33.stab.hat` and gauge space `G = baconShor33.gaugeHat`, as in
`FTQCLean.FT.Gadget.BaconShorExRec`: filters (GPP, PPP) are those of `S`, and decoding (GCP, PCP,
MCP) is modulo `G`, since gauge operators act trivially on the logical qubit. The gadget properties
are the library's own definitions (`GateGadget.IsGPP`, `GateGadget.IsGCP`, `PairGadget.IsGPP`,
`PairGadget.IsGCP`, `PrepGadget.IsPPP`, `PrepGadget.IsPCP`, `MeasGadget.IsMCP`) instantiated with
`S` or `G`. Every gadget is a transversal physical operation followed by arbitrary Pauli faults
at its faulty locations (`oneGadgetLoc`, `cnotGadgetLoc`, `measZLoc`, `measXLoc` record where the
faults sit).

* **Logical Hadamard** (`hadFrame`, `oneGadget hadFrame`): transversal `H` followed by the
  relabelling `(i, j) ↦ (j, i)`, which exchanges the row parities (`X̄`-type) and the column
  parities (`Z̄`-type).
* **Logical `CNOT`** (`cnotGadget`): nine transversal `CNOT`s between two blocks, acting on pairs
  of frames by the library's `cnotFrame`; a faulty `CNOT` outputs an arbitrary two-qubit Pauli.
* **Logical Paulis and waits** (`oneGadget (AddMonoidHom.id _)`): they do not change frames.
* **Preparations** (`prepGadget`): `|0⟩^⊗9` and `|+⟩^⊗9`. These are not code states: `|0⟩^⊗9` is
  not fixed by the X-type stabilizers (and dually), so it is `|0̄⟩` only up to a random stabilizer
  syndrome, which the following EC absorbs. The frame model does not see this distinction;
  `FTQCLean.FT.Tower.Codes.BaconShor.Tower` prepares a cat state on each line instead.
* **Measurements** (`measZ`, `measX`): transversal measurement and the majority of the three row
  (column) parities, each a representative of `Z̄` (`X̄`).

## Circuits

A `Circuit m n` acts on `m` blocks with `n` logical operations (`Op.cnot`, `Op.had`, `Op.pauli`);
each block is prepared and finally measured in the `Z̄` or `X̄` basis. Its fault-tolerant
simulation applies, at every step, the gadget of the operation and waits on the other blocks, and
then the gauge-check EC gadget `ecGadget` on **every** block (Gottesman's `FT(C)`, in which waits
are locations too). `frame C F k` is the frame of every block after the EC gadgets of the step
`k`, and `flip C F b` the outcome flip of the final measurement of the block `b`. The locations
are `Loc m n`; a run `F : Faults m n` is confined to the fault path `Φ` (`Confined`) when every
faulty location lies in `Φ` (a fault on the target block of a `CNOT` sits at the `CNOT`, a
location of the control block). The exRecs (`exRec C x`, indexed by `XR m n`) are those of the
preparation of every block, of every step and block (the leading EC gadgets, the gates and the
trailing EC gadgets of the one or two blocks of the operation containing the block), and of the
measurement of every block; each has at most `402` locations (`card_exRec_le`).

## Main statements

* Gadget properties modulo the gauge group: `hadGadget_isGPP`, `hadGadget_isGCP`,
  `pauliGadget_isGPP`, `pauliGadget_isGCP`, `cnotGadget_isGPP`, `cnotGadget_isGCP` (for every
  `t`), with the exact error counts `oneGadget_decodes`, `cnotGadget_decodes`;
  `prepGadget_isPPP`, `prepGadget_isPCP` (decoding to the trivial logical frame modulo `G`);
  `measZ_isMCP`, `measX_isMCP` (`t = 1`).
* `frame_decodes`, `flip_eq_zero_of_good` (**Theorem 14.2** for Bacon–Shor circuits, one level):
  if every exRec contains at most one location of the fault path, every block stays within its
  last EC gadget's faults of the ideal state modulo the gauge group, and every measured logical
  bit is the ideal one.
* `fails_prob_le` (**the one-level threshold**): under local stochastic noise of rate `p`
  (`IsLocalStochastic`, Gottesman Section 14.1, eq. (14.29)) and arbitrary Pauli faults on every
  fault path, some measured logical bit is wrong with probability at most
  `80601 (n + 2) m p² = (n + 2) m (402 choose 2) p²`;
  `fails_prob_lt`: below `p = 1/80601` this is smaller than `(n + 2) m p`;
  `fails_prob_le_independent`: the instance for independent noise, with
  `Faults.zero_confined` showing that the confinement hypothesis is satisfiable.

## What is not proved

* **Gate set.** The logical operations are `CNOT`, the Hadamard (with the lattice transposition)
  and Paulis: the Clifford operations whose transversal implementations are Bacon–Shor
  automorphisms. The phase gate `S̄` is not transversal for this code and would need a
  `|+i⟩` injection or teleportation gadget, which is not treated, so this is not the full
  Clifford group. Preparations are of `|0̄⟩` and `|+̄⟩`, measurements of `Z̄` and `X̄`.
* **One level only.** The threshold statement is the one-level (pseudo-threshold) bound.
  Concatenation is not proved: the gadgets here are frame maps with fault counts, not circuits of
  elementary locations that a next level could replace, as for the stabilizer-code protocols of
  `FTQCLean.FT.Gadget.GenericThreshold`. Neither is the generic level reduction (Lemma 14.5,
  `LevelReduction`) of `FTQCLean.FT.ExRec.Simulation` and
  `FTQCLean.FT.ExRec.MultiBlockSimulation` transplanted to subsystem codes: those use one
  isotropic stabilizer space for filters and decoding. Here the comparison with the ideal circuit
  is direct, through the trivial logical frame, and the bound is a union bound over exRecs.
* **Counting.** The exRec of a `CNOT` step is listed once for each of its two blocks, and the
  nine gate locations of the target block of a `CNOT` are never faulty; both only loosen the
  constant. EC gadgets are applied to idle blocks at every step.
* As in `FTQCLean.FT.Gadget.BaconShorExRec`, the model is the Pauli frame with `t = 1`; the
  Hilbert-space lift is by linearity (Gottesman, Theorem 10.1, Corollary 10.2) and is not redone.

## References

* P. Aliferis, A. W. Cross, *Subsystem fault tolerance with the Bacon–Shor code*, Phys. Rev.
  Lett. 98, 220502 (2007).
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
  Definitions 10.10–10.15, Theorem 10.1, Section 14.1, Theorem 14.2, Section 18.3 (a section
  title only in the draft).
-/

open Finset SubsystemCode PauliFrame BaconShorExtraction BaconShorExRec

namespace BaconShorCircuits

/-- The qubits of one `[[9, 1, 3]]` Bacon–Shor block, on a `3 × 3` lattice. -/
abbrev Q := Fin 3 × Fin 3

set_option hygiene false in
/-- The stabilizer space of the `[[9, 1, 3]]` Bacon–Shor code. -/
local notation "𝒮" => baconShor33.stab.hat

set_option hygiene false in
/-- The gauge space of the `[[9, 1, 3]]` Bacon–Shor code. -/
local notation "𝒢" => baconShor33.gaugeHat

/-! ### Transversal operations on Pauli frames -/

section Frames

/-- **The logical Hadamard** of the Bacon–Shor code on Pauli frames: transversal `H` (exchanging
the `X` and `Z` parts on every qubit) followed by the relabelling `(i, j) ↦ (j, i)` of the
lattice, which exchanges rows and columns. -/
def hadFrame : Symp Q F2 →+ Symp Q F2 where
  toFun e := Symp.mk (fun q => Symp.z e q.swap) (fun q => Symp.x e q.swap)
  map_zero' := by
    funext k
    cases k <;> rfl
  map_add' e e' := by
    funext k
    cases k <;> rfl

theorem rowPar_hadFrame (e : Symp Q F2) : rowPar (hadFrame e) = colPar e := by
  funext i
  simp [rowPar, colPar, hadFrame, baconShorRowSum, baconShorColSum]

theorem colPar_hadFrame (e : Symp Q F2) : colPar (hadFrame e) = rowPar e := by
  funext j
  simp [rowPar, colPar, hadFrame, baconShorRowSum, baconShorColSum]

theorem weight_hadFrame (e : Symp Q F2) : Symp.weight (hadFrame e) = Symp.weight e := by
  rw [Symp.weight_eq_sum, Symp.weight_eq_sum]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun q => ?_
  simp only [hadFrame, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Symp.mk_inl, Symp.mk_inr,
    Symp.z_apply, Symp.x_apply, Equiv.prodComm_apply]
  exact if_congr or_comm rfl rfl

theorem rowPar_cnotFrame_fst (u v : Symp Q F2) : rowPar (cnotFrame u v).1 = rowPar u := by
  simp [rowPar, cnotFrame]

theorem colPar_cnotFrame_fst (u v : Symp Q F2) :
    colPar (cnotFrame u v).1 = colPar u + colPar v := by
  simp [colPar, cnotFrame]

theorem rowPar_cnotFrame_snd (u v : Symp Q F2) :
    rowPar (cnotFrame u v).2 = rowPar v + rowPar u := by
  simp [rowPar, cnotFrame]

theorem colPar_cnotFrame_snd (u v : Symp Q F2) : colPar (cnotFrame u v).2 = colPar v := by
  simp [colPar, cnotFrame]

theorem hadFrame_mem_gaugeHat {v : Symp Q F2} (hv : v ∈ 𝒢) : hadFrame v ∈ 𝒢 := by
  rw [mem_gaugeHat_iff] at hv ⊢
  rw [rowPar_hadFrame, colPar_hadFrame]
  exact ⟨hv.2, hv.1⟩

theorem hadFrame_mem_dual {v : Symp Q F2} (hv : v ∈ Symp.dual 𝒮) : hadFrame v ∈ Symp.dual 𝒮 := by
  rw [mem_dual_hat_iff] at hv ⊢
  rw [rowPar_hadFrame, colPar_hadFrame]
  exact ⟨hv.2, hv.1⟩

theorem cnotFrame_mem_gaugeHat {u v : Symp Q F2} (hu : u ∈ 𝒢) (hv : v ∈ 𝒢) :
    (cnotFrame u v).1 ∈ 𝒢 ∧ (cnotFrame u v).2 ∈ 𝒢 := by
  rw [mem_gaugeHat_iff] at hu hv ⊢
  rw [mem_gaugeHat_iff, rowPar_cnotFrame_fst, colPar_cnotFrame_fst, rowPar_cnotFrame_snd,
    colPar_cnotFrame_snd, hu.1, hu.2, hv.1, hv.2]
  simp

theorem cnotFrame_mem_dual {u v : Symp Q F2} (hu : u ∈ Symp.dual 𝒮) (hv : v ∈ Symp.dual 𝒮) :
    (cnotFrame u v).1 ∈ Symp.dual 𝒮 ∧ (cnotFrame u v).2 ∈ Symp.dual 𝒮 := by
  rw [mem_dual_hat_iff] at hu hv ⊢
  rw [mem_dual_hat_iff, rowPar_cnotFrame_fst, colPar_cnotFrame_fst, rowPar_cnotFrame_snd,
    colPar_cnotFrame_snd]
  refine ⟨⟨hu.1, fun j => ?_⟩, ⟨fun i => ?_, hv.2⟩⟩
  · simp only [Pi.add_apply]
    rw [hu.2 j, hv.2 j]
  · simp only [Pi.add_apply]
    rw [hu.1 i, hv.1 i]

theorem weight_cnotFrame_fst_le (u v : Symp Q F2) :
    Symp.weight (cnotFrame u v).1 ≤ Symp.weight u + Symp.weight v :=
  (Symp.weight_add_le _ _).trans (Nat.add_le_add_left (weight_mk_zero_z_le v) _)

theorem weight_cnotFrame_snd_le (u v : Symp Q F2) :
    Symp.weight (cnotFrame u v).2 ≤ Symp.weight u + Symp.weight v :=
  (Symp.weight_add_le _ _).trans (by
    have := weight_mk_x_zero_le u
    omega)

end Frames

/-! ### Gate, preparation and measurement gadgets -/

section Gadgets

/-- **A transversal one-block gate gadget**: the transversal gate, acting on Pauli frames by `w`,
followed by arbitrary Pauli faults `φ` at its nine locations (one per qubit). The faulty locations
are the qubits on which `φ` is not trivial. -/
def oneGadget (w : Symp Q F2 →+ Symp Q F2) : GateGadget Q (Symp Q F2) where
  out e φ := w e + φ
  faults φ := Symp.weight φ

/-- The faults of a one-block gadget sit at the qubits it acts on. -/
def oneGadgetLoc (w : Symp Q F2 →+ Symp Q F2) : Located (oneGadget w).faults Q where
  supp φ := Symp.support φ
  faults_le _ := le_rfl

variable {w : Symp Q F2 →+ Symp Q F2}

/-- A transversal operation that keeps the gauge group and does not increase weights keeps the
decoding count modulo the gauge group. -/
theorem decodes_map (hw : ∀ v ∈ 𝒢, w v ∈ 𝒢) (hwt : ∀ f, Symp.weight (w f) ≤ Symp.weight f)
    {r : ℕ} {e l : Symp Q F2} (h : Decodes 𝒢 r e l) : Decodes 𝒢 r (w e) (w l) := by
  obtain ⟨f, hf, hm⟩ := h
  refine ⟨w f, (hwt f).trans hf, ?_⟩
  have h' := hw _ hm
  rwa [map_add, map_add] at h'

/-- **GCP of a transversal one-block gadget, with the exact error count, modulo the gauge
group**: an input `r` errors away from the logical frame `l` leaves a gadget with `s` faults
`r + s` errors away from `w l`. -/
theorem oneGadget_decodes (hw : ∀ v ∈ 𝒢, w v ∈ 𝒢)
    (hwt : ∀ f, Symp.weight (w f) ≤ Symp.weight f) {r : ℕ} {e l φ : Symp Q F2}
    (h : Decodes 𝒢 r e l) :
    Decodes 𝒢 (r + (oneGadget w).faults φ) ((oneGadget w).out e φ) (w l) :=
  (decodes_map hw hwt h).add_weight le_rfl

/-- **GPP of a transversal one-block gadget** (filters of the stabilizer). -/
theorem oneGadget_passesFilter (hw : ∀ v ∈ Symp.dual 𝒮, w v ∈ Symp.dual 𝒮)
    (hwt : ∀ f, Symp.weight (w f) ≤ Symp.weight f) {r : ℕ} {e φ : Symp Q F2}
    (h : PassesFilter 𝒮 r e) :
    PassesFilter 𝒮 (r + (oneGadget w).faults φ) ((oneGadget w).out e φ) := by
  obtain ⟨f, hf, hm⟩ := h
  refine ⟨w f + φ, (Symp.weight_add_le _ _).trans (Nat.add_le_add ((hwt f).trans hf) le_rfl), ?_⟩
  have h' := hw _ hm
  rw [map_add] at h'
  change w e + φ + (w f + φ) ∈ Symp.dual 𝒮
  convert h' using 1
  f2_abel

theorem oneGadget_isGPP (hw : ∀ v ∈ Symp.dual 𝒮, w v ∈ Symp.dual 𝒮)
    (hwt : ∀ f, Symp.weight (w f) ≤ Symp.weight f) (t : ℕ) : (oneGadget w).IsGPP 𝒮 t :=
  fun _ _ _ h _ => oneGadget_passesFilter hw hwt h

theorem oneGadget_isGCP (hw : ∀ v ∈ 𝒢, w v ∈ 𝒢)
    (hwt : ∀ f, Symp.weight (w f) ≤ Symp.weight f) (t : ℕ) : (oneGadget w).IsGCP 𝒢 t w :=
  fun _ _ _ _ _ h hrs => (oneGadget_decodes hw hwt h).mono hrs

/-- **The transversal logical Hadamard gadget satisfies GPP and GCP** for every `t`, with the
filters of the stabilizer and decoding modulo the gauge group. -/
theorem hadGadget_isGPP (t : ℕ) : (oneGadget hadFrame).IsGPP 𝒮 t :=
  oneGadget_isGPP (fun _ => hadFrame_mem_dual) (fun f => (weight_hadFrame f).le) t

theorem hadGadget_isGCP (t : ℕ) : (oneGadget hadFrame).IsGCP 𝒢 t hadFrame :=
  oneGadget_isGCP (fun _ => hadFrame_mem_gaugeHat) (fun f => (weight_hadFrame f).le) t

/-- **The transversal Pauli (or wait) gadget satisfies GPP and GCP**: a logical Pauli does not
change the Pauli frame. -/
theorem pauliGadget_isGPP (t : ℕ) : (oneGadget (AddMonoidHom.id _)).IsGPP 𝒮 t :=
  oneGadget_isGPP (fun v h => by rwa [AddMonoidHom.id_apply])
    (fun f => by rw [AddMonoidHom.id_apply]) t

theorem pauliGadget_isGCP (t : ℕ) :
    (oneGadget (AddMonoidHom.id _)).IsGCP 𝒢 t (AddMonoidHom.id _) :=
  oneGadget_isGCP (fun v h => by rwa [AddMonoidHom.id_apply])
    (fun f => by rw [AddMonoidHom.id_apply]) t

/-- **The transversal `CNOT` gadget** between two Bacon–Shor blocks: the nine `CNOT`s acting on
the pair of frames by `cnotFrame`, followed by arbitrary Pauli faults; the faulty `CNOT` at the
qubit `q` outputs an arbitrary two-qubit Pauli on the qubit `q` of both blocks. -/
def cnotGadget : PairGadget Q (Symp Q F2 × Symp Q F2) where
  out e φ := cnotFrame e.1 e.2 + φ
  faults φ := #(Symp.support φ.1 ∪ Symp.support φ.2)

/-- The faults of the transversal `CNOT` gadget sit at its nine `CNOT`s. -/
def cnotGadgetLoc : Located cnotGadget.faults Q where
  supp φ := Symp.support φ.1 ∪ Symp.support φ.2
  faults_le _ := le_rfl

theorem weight_fst_le_faults (φ : Symp Q F2 × Symp Q F2) :
    Symp.weight φ.1 ≤ cnotGadget.faults φ := by
  change #(Symp.support φ.1) ≤ #(Symp.support φ.1 ∪ Symp.support φ.2)
  exact card_le_card subset_union_left

theorem weight_snd_le_faults (φ : Symp Q F2 × Symp Q F2) :
    Symp.weight φ.2 ≤ cnotGadget.faults φ := by
  change #(Symp.support φ.2) ≤ #(Symp.support φ.1 ∪ Symp.support φ.2)
  exact card_le_card subset_union_right

/-- **The transversal `CNOT` on frames, modulo the gauge group**: inputs `r₁` and `r₂` errors
away from `l₁` and `l₂` give outputs `r₁ + r₂` errors away from `cnotFrame l₁ l₂`. -/
theorem decodes_cnotFrame {r₁ r₂ : ℕ} {u v l₁ l₂ : Symp Q F2} (h₁ : Decodes 𝒢 r₁ u l₁)
    (h₂ : Decodes 𝒢 r₂ v l₂) :
    Decodes 𝒢 (r₁ + r₂) (cnotFrame u v).1 (cnotFrame l₁ l₂).1 ∧
      Decodes 𝒢 (r₁ + r₂) (cnotFrame u v).2 (cnotFrame l₁ l₂).2 := by
  obtain ⟨f₁, hf₁, hm₁⟩ := h₁
  obtain ⟨f₂, hf₂, hm₂⟩ := h₂
  have hmem := cnotFrame_mem_gaugeHat hm₁ hm₂
  rw [cnotFrame_add, cnotFrame_add] at hmem
  exact ⟨⟨(cnotFrame f₁ f₂).1, (weight_cnotFrame_fst_le f₁ f₂).trans (Nat.add_le_add hf₁ hf₂),
    hmem.1⟩, ⟨(cnotFrame f₁ f₂).2, (weight_cnotFrame_snd_le f₁ f₂).trans
      (Nat.add_le_add hf₁ hf₂), hmem.2⟩⟩

/-- **GCP of the transversal `CNOT`, with the exact error count, modulo the gauge group**: inputs
`r₁` and `r₂` errors away from `l.1` and `l.2` leave a gadget with `s` faults with both outputs
`r₁ + r₂ + s` errors away from the corresponding component of `cnotFrame l.1 l.2`. -/
theorem cnotGadget_decodes {r₁ r₂ : ℕ} {e l φ : Symp Q F2 × Symp Q F2}
    (h₁ : Decodes 𝒢 r₁ e.1 l.1) (h₂ : Decodes 𝒢 r₂ e.2 l.2) :
    Decodes 𝒢 (r₁ + r₂ + cnotGadget.faults φ) (cnotGadget.out e φ).1 (cnotFrame l.1 l.2).1 ∧
      Decodes 𝒢 (r₁ + r₂ + cnotGadget.faults φ) (cnotGadget.out e φ).2
        (cnotFrame l.1 l.2).2 :=
  ⟨(decodes_cnotFrame h₁ h₂).1.add_weight (weight_fst_le_faults φ),
    (decodes_cnotFrame h₁ h₂).2.add_weight (weight_snd_le_faults φ)⟩

/-- **GPP of the transversal `CNOT`** (filters of the stabilizer). -/
theorem cnotGadget_isGPP (t : ℕ) : cnotGadget.IsGPP 𝒮 t := by
  intro r₁ r₂ e φ h₁ h₂ _
  obtain ⟨f₁, hf₁, hm₁⟩ := h₁
  obtain ⟨f₂, hf₂, hm₂⟩ := h₂
  have hmem := cnotFrame_mem_dual hm₁ hm₂
  rw [cnotFrame_add] at hmem
  refine ⟨⟨(cnotFrame f₁ f₂).1 + φ.1, (Symp.weight_add_le _ _).trans ?_, ?_⟩,
    ⟨(cnotFrame f₁ f₂).2 + φ.2, (Symp.weight_add_le _ _).trans ?_, ?_⟩⟩
  · have := weight_cnotFrame_fst_le f₁ f₂
    have := weight_fst_le_faults φ
    omega
  · convert hmem.1 using 1
    simp only [cnotGadget, Prod.fst_add]
    f2_abel
  · have := weight_cnotFrame_snd_le f₁ f₂
    have := weight_snd_le_faults φ
    omega
  · convert hmem.2 using 1
    simp only [cnotGadget, Prod.snd_add]
    f2_abel

/-- **GCP of the transversal `CNOT`** modulo the gauge group, for the logical `CNOT` acting on
pairs of logical frames by `cnotFrame`. -/
theorem cnotGadget_isGCP (t : ℕ) :
    cnotGadget.IsGCP 𝒢 t fun l => cnotFrame l.1 l.2 := by
  intro r₁ r₂ e l φ _ _ h₁ h₂ hrs
  have h := cnotGadget_decodes (φ := φ) h₁ h₂
  exact ⟨h.1.mono hrs, h.2.mono hrs⟩

/-- **The transversal preparation gadget**: all nine qubits in `|0⟩` (for `|0̄⟩`) or in `|+⟩` (for
`|+̄⟩`). These product states are logical `|0̄⟩`/`|+̄⟩` only up to a random syndrome of the other
stabilizer type, which the frame model does not track. In the frame model the output frame is the
Pauli fault `φ` of the nine preparation locations. -/
def prepGadget : PrepGadget Q (Symp Q F2) where
  out φ := φ
  faults φ := Symp.weight φ

/-- **PPP of the transversal preparation** (filters of the stabilizer). -/
theorem prepGadget_isPPP (t : ℕ) : prepGadget.IsPPP 𝒮 t :=
  fun φ _ => ⟨φ, le_rfl, by
    change φ + φ ∈ Symp.dual 𝒮
    rw [ZModModule.add_self]
    exact zero_mem _⟩

/-- **PCP of the transversal preparation, modulo the gauge group**: with at most `t` faults, the
output decodes to the trivial logical frame, so a fortiori to every target stabilizer space
containing the gauge group (such as the one of `|0̄⟩`, generated by the gauge group and `Z̄`). -/
theorem prepGadget_isPCP (t : ℕ) : prepGadget.IsPCP 𝒢 t :=
  fun _ h => decodes_of_weight_le h

/-- The majority of three bits. -/
def maj (a : Fin 3 → F2) : F2 :=
  a 0 * a 1 + a 1 * a 2 + a 0 * a 2

theorem maj_add_single :
    ∀ (c a : F2) (k : Fin 3), maj (fun i => c + (Pi.single k a : Fin 3 → F2) i) = c := by
  decide

theorem maj_const : ∀ c : F2, maj (fun _ => c) = c := by
  decide

/-- The flips of a word with at most one nonzero letter leave the majority of the row sums
unchanged. -/
theorem maj_add_sum_eq {u : Q → F2} (hu : #(univ.filter fun q => u q ≠ 0) ≤ 1)
    (sum : (Q → F2) →ₗ[F2] (Fin 3 → F2)) (hsum : ∀ (q : Q) (a : F2), ∃ k,
      sum (Pi.single q a) = Pi.single k a) (c : F2) :
    maj (fun i => c + sum u i) = c := by
  by_cases h : ∃ q, u q ≠ 0
  · obtain ⟨q, hq⟩ := h
    have hu' : u = Pi.single q (u q) := by
      funext q'
      by_cases hq' : q' = q
      · subst hq'
        simp
      · rw [Pi.single_eq_of_ne hq']
        by_contra hne
        exact hq' (card_le_one.1 hu q' (by simpa using hne) q (by simpa using hq))
    obtain ⟨k, hk⟩ := hsum q (u q)
    rw [hu', hk]
    exact maj_add_single c (u q) k
  · push Not at h
    have : u = 0 := funext h
    rw [this, map_zero]
    simpa using maj_const c

/-- A frame `f` together with classical flips `m` changes at most `wt f + #m` bits. -/
theorem card_filter_add_le (a m : Q → F2) (f : Symp Q F2) (ha : ∀ q, a q ≠ 0 → q ∈ Symp.support f) :
    #(univ.filter fun q => a q + m q ≠ 0) ≤ Symp.weight f + #(univ.filter fun q => m q ≠ 0) := by
  refine (card_le_card fun q hq => ?_).trans (card_union_le _ _)
  rw [mem_filter] at hq
  rw [mem_union, mem_filter]
  by_contra hn
  push Not at hn
  have h1 : a q = 0 := by
    by_contra h0
    exact hn.1 (ha q h0)
  exact hq.2 (by rw [h1, hn.2 (mem_univ _), add_zero])

/-- **The transversal `Z̄` measurement gadget**: measure the nine qubits in the `Z` basis, with
the classical flips `m` at the faulty measurement locations, and output the majority of the three
row parities (each row parity is a representative of `Z̄`). In the frame model the outcome is
the flip of the logical bit with respect to the ideal outcome. -/
def measZ : MeasGadget Q Unit (Q → F2) F2 where
  outcome _ e m := maj (baconShorRowSum 3 3 (Symp.x e + m))
  faults m := #(univ.filter fun q => m q ≠ 0)

/-- **The transversal `X̄` measurement gadget**: measure the nine qubits in the `X` basis and
output the majority of the three column parities (each a representative of `X̄`). -/
def measX : MeasGadget Q Unit (Q → F2) F2 where
  outcome _ e m := maj (baconShorColSum 3 3 (Symp.z e + m))
  faults m := #(univ.filter fun q => m q ≠ 0)

/-- The faults of a transversal measurement sit at the nine qubits. -/
def measZLoc : Located measZ.faults Q where
  supp m := univ.filter fun q => m q ≠ 0
  faults_le _ := le_rfl

/-- The faults of a transversal measurement sit at the nine qubits. -/
def measXLoc : Located measX.faults Q where
  supp m := univ.filter fun q => m q ≠ 0
  faults_le _ := le_rfl

theorem f2_aux : ∀ a b c c₀ s : F2, a + b + c = 0 → c = c₀ → a + s = c₀ + (b + s) := by
  decide

/-- **MCP of the transversal `Z̄` measurement, modulo the gauge group** (`t = 1`): if the input
is `r` errors away from the logical frame `l` and `r + s ≤ 1`, the outcome is the flip
`rowPar l 0` of `Z̄` by `l`. -/
theorem measZ_isMCP : measZ.IsMCP 𝒢 1 fun _ l => rowPar l 0 := by
  intro _ r e l m hl h hrs
  obtain ⟨f, hf, hm⟩ := h
  have hl' := (mem_dual_hat_iff.1 (dual_gaugeHat_le baconShor33 hl)).1
  have hg := (mem_gaugeHat_iff.1 hm).1
  rw [rowPar_add, rowPar_add] at hg
  have key : baconShorRowSum 3 3 (Symp.x e + m) =
      fun i => rowPar l 0 + baconShorRowSum 3 3 (Symp.x f + m) i := by
    funext i
    rw [map_add, map_add]
    exact f2_aux _ _ _ _ _ (congrFun hg i) (hl' i)
  change maj (baconShorRowSum 3 3 (Symp.x e + m)) = _
  rw [key]
  refine maj_add_sum_eq ?_ _ (fun q a => ⟨q.1, rowSum_single q a⟩) _
  refine (card_filter_add_le _ m f fun q hq => ?_).trans (by change _ + measZ.faults m ≤ 1; omega)
  exact Symp.mem_support.2 (Or.inl hq)

/-- **MCP of the transversal `X̄` measurement, modulo the gauge group** (`t = 1`). -/
theorem measX_isMCP : measX.IsMCP 𝒢 1 fun _ l => colPar l 0 := by
  intro _ r e l m hl h hrs
  obtain ⟨f, hf, hm⟩ := h
  have hl' := (mem_dual_hat_iff.1 (dual_gaugeHat_le baconShor33 hl)).2
  have hg := (mem_gaugeHat_iff.1 hm).2
  rw [colPar_add, colPar_add] at hg
  have key : baconShorColSum 3 3 (Symp.z e + m) =
      fun j => colPar l 0 + baconShorColSum 3 3 (Symp.z f + m) j := by
    funext j
    rw [map_add, map_add]
    exact f2_aux _ _ _ _ _ (congrFun hg j) (hl' j)
  change maj (baconShorColSum 3 3 (Symp.z e + m)) = _
  rw [key]
  refine maj_add_sum_eq ?_ _ (fun q a => ⟨q.2, colSum_single q a⟩) _
  refine (card_filter_add_le _ m f fun q hq => ?_).trans (by change _ + measX.faults m ≤ 1; omega)
  exact Symp.mem_support.2 (Or.inr hq)

end Gadgets

/-! ### Circuits on several Bacon–Shor blocks -/

section Circuits

/-- The logical operations of a circuit on `m` Bacon–Shor blocks. -/
inductive Op (m : ℕ)
  /-- The logical `CNOT` from the block `i` to the block `j`. -/
  | cnot (i j : Fin m) (h : i ≠ j)
  /-- The logical Hadamard on the block `i`. -/
  | had (i : Fin m)
  /-- A logical Pauli operator on the block `i`, or a wait: it does not change Pauli frames. -/
  | pauli (i : Fin m)

namespace Op

variable {m : ℕ}

/-- The action of the transversal implementation of an operation on the frames of all blocks
(the blocks it does not act on wait). -/
def act : Op m → (Fin m → Symp Q F2) → Fin m → Symp Q F2
  | cnot i j _, e, b =>
    if b = i then (cnotFrame (e i) (e j)).1 else if b = j then (cnotFrame (e i) (e j)).2 else e b
  | had i, e, b => if b = i then hadFrame (e b) else e b
  | pauli _, e, b => e b

/-- The block owning the physical locations whose faults can hit the block `b`: the control
block for the target of a `CNOT` (the faulty `CNOT` gate sits there), the block itself
otherwise. -/
def owner : Op m → Fin m → Fin m
  | cnot i j _, b => if b = j then i else b
  | had _, b => b
  | pauli _, b => b

/-- The blocks of the exRec of the operation containing the block `b`: both blocks of a `CNOT`
acting on `b`, the block `b` alone otherwise. -/
def grp : Op m → Fin m → Finset (Fin m)
  | cnot i j _, b => if b = i ∨ b = j then {i, j} else {b}
  | had _, b => {b}
  | pauli _, b => {b}

theorem mem_grp_self (o : Op m) (b : Fin m) : b ∈ o.grp b := by
  cases o with
  | cnot i j h =>
    simp only [grp]
    split_ifs with hb
    · rcases hb with rfl | rfl <;> simp
    · simp
  | had i => simp [grp]
  | pauli i => simp [grp]

theorem owner_mem_grp (o : Op m) (b : Fin m) : o.owner b ∈ o.grp b := by
  cases o with
  | cnot i j h =>
    simp only [owner, grp]
    by_cases hbj : b = j
    · simp [hbj]
    · rw [ite_eq_right hbj]
      split_ifs with hb
      · rcases hb with rfl | rfl <;> simp_all
      · simp
  | had i => simp [owner, grp]
  | pauli i => simp [owner, grp]

theorem card_grp_le (o : Op m) (b : Fin m) : #(o.grp b) ≤ 2 := by
  cases o with
  | cnot i j h =>
    simp only [grp]
    split_ifs
    · exact card_insert_le _ _
    · simp
  | had i => simp [grp]
  | pauli i => simp [grp]

/-- **One step of a circuit, modulo the gauge group**: if every block is `r b` errors away from
the trivial logical frame, then after the transversal operation the block `b` is at most
`∑_{b' ∈ grp b} r b'` errors away from it. -/
theorem act_decodes (o : Op m) {e : Fin m → Symp Q F2} {r : Fin m → ℕ}
    (he : ∀ b, Decodes 𝒢 (r b) (e b) 0) (b : Fin m) :
    Decodes 𝒢 (∑ b' ∈ o.grp b, r b') (o.act e b) 0 := by
  cases o with
  | cnot i j h =>
    have hc := decodes_cnotFrame (he i) (he j)
    have h0 : cnotFrame (0 : Symp Q F2) 0 = 0 := by simp [cnotFrame]
    rw [h0] at hc
    simp only [act, grp]
    by_cases hbi : b = i
    · rw [ite_eq_left hbi, ite_eq_left (Or.inl hbi), sum_pair h]
      exact hc.1
    · by_cases hbj : b = j
      · rw [ite_eq_right hbi, ite_eq_left hbj, ite_eq_left (Or.inr hbj), sum_pair h]
        exact hc.2
      · rw [ite_eq_right hbi, ite_eq_right hbj, ite_eq_right (by tauto), sum_singleton]
        exact he b
  | had i =>
    simp only [act, grp, sum_singleton]
    split_ifs
    · simpa using decodes_map (fun _ => hadFrame_mem_gaugeHat) (fun f => (weight_hadFrame f).le)
        (he b)
    · exact he b
  | pauli i =>
    simp only [act, grp, sum_singleton]
    exact he b

end Op

/-- **A circuit on `m` Bacon–Shor blocks** with `n` logical operations: every block is prepared
(in `|0̄⟩` or `|+̄⟩`; in the Pauli-frame model the basis does not enter), the operations `op s`
are applied in order (the blocks an operation does not act on wait), and every block is measured,
in the `Z̄` basis when `measZ b` holds and in the `X̄` basis otherwise. -/
structure Circuit (m n : ℕ) where
  /-- The logical operations. -/
  op : Fin n → Op m
  /-- The basis of the final measurement of every block. -/
  measZ : Fin m → Bool

/-- The physical locations of the fault-tolerant simulation of a circuit: the nine preparation
locations of every block, the `96` locations of every EC gadget (one on every block after the
preparation and after every step), the nine gate or wait locations of every block at every step
(for a `CNOT` the locations of the control block are its nine `CNOT` gates, those of the target
block are not used), and the nine measurement locations of every block. -/
abbrev Loc (m n : ℕ) :=
  (Fin m × Q) ⊕ ((Fin (n + 1) × Fin m) × ECLoc) ⊕ ((Fin n × Fin m) × Q) ⊕ (Fin m × Q)

set_option synthInstance.maxSize 1024 in
instance (m n : ℕ) : DecidableEq (Loc m n) := inferInstance

set_option synthInstance.maxSize 1024 in
instance (m n : ℕ) : Fintype (Loc m n) := inferInstance

/-- The Pauli faults of a run of the fault-tolerant simulation: at the preparations, in the EC
gadgets, after the transversal gates (and waits), and the classical flips of the measurements. -/
structure Faults (m n : ℕ) where
  /-- The Pauli fault of the preparation of every block. -/
  prep : Fin m → Symp Q F2
  /-- The faults of the EC gadget of every block after the preparations (`k = 0`) and after the
  step `k - 1`. -/
  ec : Fin (n + 1) → Fin m → Branch
  /-- The Pauli fault on every block after every step. -/
  gate : Fin n → Fin m → Symp Q F2
  /-- The flips of the measurement of every block. -/
  meas : Fin m → Q → F2

variable {m n : ℕ} (C : Circuit m n) (F : Faults m n)

/-- The Pauli frames of the blocks after the EC gadgets of the step `k` (`k = 0`: after the
preparations). -/
def frame : ℕ → Fin m → Symp Q F2
  | 0 => fun b => ecGadget.out (F.prep b) (F.ec 0 b)
  | k + 1 =>
    if h : k < n then fun b =>
      ecGadget.out ((C.op ⟨k, h⟩).act (frame k) b + F.gate ⟨k, h⟩ b) (F.ec ⟨k + 1, by omega⟩ b)
    else 0

/-- The outcome flip of the final measurement of the block `b`: the decoded logical outcome
relative to the ideal one on the same branch. -/
def flip (b : Fin m) : F2 :=
  if C.measZ b then measZ.outcome () (frame C F n b) (F.meas b)
  else measX.outcome () (frame C F n b) (F.meas b)

/-- The faults are confined to the fault path `Φ`: every faulty location lies in `Φ`. A fault
on the target block of a `CNOT` sits at the `CNOT` gate, a location of the control block. -/
def Confined (Φ : Finset (Loc m n)) : Prop :=
  (∀ b q, q ∈ Symp.support (F.prep b) → (Sum.inl (b, q) : Loc m n) ∈ Φ) ∧
  (∀ k b r c j, (branchRound (F.ec k b) r c).IsFaulty j →
    (Sum.inr (Sum.inl ((k, b), (r, (c, j)))) : Loc m n) ∈ Φ) ∧
  (∀ s b q, q ∈ Symp.support (F.gate s b) →
    (Sum.inr (Sum.inr (Sum.inl ((s, (C.op s).owner b), q))) : Loc m n) ∈ Φ) ∧
  (∀ b q, F.meas b q ≠ 0 → (Sum.inr (Sum.inr (Sum.inr (b, q))) : Loc m n) ∈ Φ)

/-! #### Locations of the gadgets and of the exRecs -/

variable {C F}

/-- The preparation locations of the block `b`. -/
def prepL (b : Fin m) : Finset (Loc m n) :=
  univ.map ⟨fun q => Sum.inl (b, q), fun _ _ h => by simpa using h⟩

/-- The locations of the EC gadget of the block `b` at the step `k`. -/
def ecL (k : Fin (n + 1)) (b : Fin m) : Finset (Loc m n) :=
  univ.map ⟨fun a => Sum.inr (Sum.inl ((k, b), a)), fun _ _ h => by simpa using h⟩

/-- The gate (or wait) locations of the block `b` at the step `s`. -/
def gateL (s : Fin n) (b : Fin m) : Finset (Loc m n) :=
  univ.map ⟨fun q => Sum.inr (Sum.inr (Sum.inl ((s, b), q))), fun _ _ h => by simpa using h⟩

/-- The measurement locations of the block `b`. -/
def measL (b : Fin m) : Finset (Loc m n) :=
  univ.map ⟨fun q => Sum.inr (Sum.inr (Sum.inr (b, q))), fun _ _ h => by simpa using h⟩

/-- The locations of the gadgets of the block `b` in the exRec of the step `s`: the leading EC,
the gate and the trailing EC. -/
def blockL (s : Fin n) (b : Fin m) : Finset (Loc m n) :=
  ecL s.castSucc b ∪ gateL s b ∪ ecL s.succ b

/-- The exRecs of the fault-tolerant simulation: one for the preparation of every block (the
preparation and the trailing EC), one for every step and every block (the leading ECs, the
gates and the trailing ECs of the blocks of `grp`, so that a `CNOT` exRec is listed twice), and
one for the measurement of every block (the leading EC and the measurement). -/
abbrev XR (m n : ℕ) := Fin m ⊕ (Fin n × Fin m) ⊕ Fin m

variable (C) in
/-- The locations of an exRec. -/
def exRec : XR m n → Finset (Loc m n)
  | .inl b => prepL b ∪ ecL 0 b
  | .inr (.inl (s, b)) => ((C.op s).grp b).biUnion (blockL s)
  | .inr (.inr b) => ecL (Fin.last n) b ∪ measL b

theorem card_prepL (b : Fin m) : #(prepL (n := n) b) = 9 := by
  simp [prepL]

theorem card_ecL (k : Fin (n + 1)) (b : Fin m) : #(ecL k b) = 96 := by
  simp [ecL]

theorem card_gateL (s : Fin n) (b : Fin m) : #(gateL s b) = 9 := by
  simp [gateL]

theorem card_measL (b : Fin m) : #(measL (n := n) b) = 9 := by
  simp [measL]

/-- **Every exRec has at most `402` locations**: two blocks with two EC gadgets of `96`
locations and nine gate locations each. -/
theorem card_exRec_le (x : XR m n) : #(exRec C x) ≤ 402 := by
  rcases x with b | ⟨s, b⟩ | b
  · refine (card_union_le _ _).trans ?_
    rw [card_prepL, card_ecL]
    omega
  · refine (card_biUnion_le_card_mul _ _ 201 fun b' _ => ?_).trans ?_
    · refine (card_union_le _ _).trans ?_
      refine (Nat.add_le_add_right (card_union_le _ _) _).trans ?_
      rw [card_ecL, card_ecL, card_gateL]
    · have := Op.card_grp_le (C.op s) b
      omega
  · refine (card_union_le _ _).trans ?_
    rw [card_ecL, card_measL]
    omega

/-! #### Counting faults -/

theorem card_le_card_inter_map {α : Type*} [Fintype α] (A : Finset α) (emb : α ↪ Loc m n)
    {Φ : Finset (Loc m n)} (h : ∀ a ∈ A, emb a ∈ Φ) : #A ≤ #(Φ ∩ univ.map emb) :=
  card_le_card_of_injOn emb (fun a ha => mem_inter.2 ⟨h a ha, mem_map_of_mem _ (mem_univ _)⟩)
    emb.injective.injOn

theorem card_inter_map {α : Type*} [Fintype α] (emb : α ↪ Loc m n) (Φ : Finset (Loc m n)) :
    #(Φ ∩ univ.map emb) = ∑ a, if emb a ∈ Φ then 1 else 0 := by
  rw [inter_comm, ← filter_mem_eq_inter, card_filter, sum_map]

variable {Φ : Finset (Loc m n)}

theorem weight_prep_le (hF : Confined C F Φ) (b : Fin m) :
    Symp.weight (F.prep b) ≤ #(Φ ∩ prepL b) :=
  card_le_card_inter_map _ _ fun q hq => hF.1 b q hq

theorem weight_gate_le (hF : Confined C F Φ) (s : Fin n) (b : Fin m) :
    Symp.weight (F.gate s b) ≤ #(Φ ∩ gateL s ((C.op s).owner b)) :=
  card_le_card_inter_map _ _ fun q hq => hF.2.2.1 s b q hq

theorem meas_faults_le (hF : Confined C F Φ) (b : Fin m) :
    measZ.faults (F.meas b) ≤ #(Φ ∩ measL b) :=
  card_le_card_inter_map (univ.filter fun q => F.meas b q ≠ 0) _
    fun q hq => hF.2.2.2 b q (mem_filter.1 hq).2

theorem ec_faults_le (hF : Confined C F Φ) (k : Fin (n + 1)) (b : Fin m) :
    ecGadget.faults (F.ec k b) ≤ #(Φ ∩ ecL k b) := by
  have hr : ∀ r : Fin 2, roundFaults (branchRound (F.ec k b) r) ≤
      ∑ cj : Fin 12 × Fin 4,
        if (Sum.inr (Sum.inl ((k, b), (r, cj))) : Loc m n) ∈ Φ then 1 else 0 := by
    intro r
    rw [← card_filter]
    exact faultCount_roundOf_le bs3Round fun c j h => by
      simpa using hF.2.1 k b r c j h
  rw [ecL, card_inter_map, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h0 := hr 0
  have h1 := hr 1
  simp only [branchRound, Fin.isValue, ↓reduceIte, one_ne_zero] at h0 h1
  exact Nat.add_le_add h0 h1

/-! #### Disjoint pieces of an exRec -/

theorem card_inter_union_of_disjoint {P P' : Finset (Loc m n)} (h : Disjoint P P')
    (Φ : Finset (Loc m n)) : #(Φ ∩ (P ∪ P')) = #(Φ ∩ P) + #(Φ ∩ P') := by
  rw [inter_union_distrib_left]
  exact card_union_of_disjoint (h.mono inter_subset_right inter_subset_right)

theorem disjoint_prepL_ecL (b b' : Fin m) (k : Fin (n + 1)) : Disjoint (prepL b) (ecL k b') := by
  rw [disjoint_left]
  intro x hx hx'
  simp only [prepL, ecL, mem_map, mem_univ, true_and] at hx hx'
  obtain ⟨q, rfl⟩ := hx
  obtain ⟨a, ha⟩ := hx'
  simp at ha

theorem disjoint_ecL_ecL {k k' : Fin (n + 1)} {b b' : Fin m} (h : k ≠ k' ∨ b ≠ b') :
    Disjoint (ecL k b) (ecL k' b') := by
  rw [disjoint_left]
  intro x hx hx'
  simp only [ecL, mem_map, mem_univ, true_and] at hx hx'
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨a', ha⟩ := hx'
  change (Sum.inr (Sum.inl ((k', b'), a')) : Loc m n) = Sum.inr (Sum.inl ((k, b), a)) at ha
  simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at ha
  obtain ⟨⟨rfl, rfl⟩, -⟩ := ha
  simp at h

theorem disjoint_ecL_gateL (k : Fin (n + 1)) (b : Fin m) (s : Fin n) (b' : Fin m) :
    Disjoint (ecL k b) (gateL s b') := by
  rw [disjoint_left]
  intro x hx hx'
  simp only [ecL, gateL, mem_map, mem_univ, true_and] at hx hx'
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨q, hq⟩ := hx'
  change (Sum.inr (Sum.inr (Sum.inl ((s, b'), q))) : Loc m n) = Sum.inr (Sum.inl ((k, b), a))
    at hq
  simp at hq

theorem disjoint_ecL_measL (k : Fin (n + 1)) (b b' : Fin m) : Disjoint (ecL k b) (measL b') := by
  rw [disjoint_left]
  intro x hx hx'
  simp only [ecL, measL, mem_map, mem_univ, true_and] at hx hx'
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨q, hq⟩ := hx'
  change (Sum.inr (Sum.inr (Sum.inr (b', q))) : Loc m n) = Sum.inr (Sum.inl ((k, b), a)) at hq
  simp at hq

/-- The faulty locations of the preparation exRec of the block `b`. -/
theorem prep_count (b : Fin m) (Φ : Finset (Loc m n)) :
    #(Φ ∩ prepL b) + #(Φ ∩ ecL 0 b) ≤ #(Φ ∩ exRec C (.inl b)) :=
  (card_inter_union_of_disjoint (disjoint_prepL_ecL b b 0) Φ).symm.le

/-- The faulty locations of the measurement exRec of the block `b`. -/
theorem meas_count (b : Fin m) (Φ : Finset (Loc m n)) :
    #(Φ ∩ ecL (Fin.last n) b) + #(Φ ∩ measL b) ≤ #(Φ ∩ exRec C (.inr (.inr b))) :=
  (card_inter_union_of_disjoint (disjoint_ecL_measL (Fin.last n) b b) Φ).symm.le

/-- The faulty locations of the exRec of the step `s` containing the block `b`: the leading EC
gadgets of the blocks of `grp b`, the gate locations owning the faults of `b`, and the trailing EC
gadget of `b` are disjoint parts of it. -/
theorem step_count (s : Fin n) (b : Fin m) (Φ : Finset (Loc m n)) :
    ∑ b' ∈ (C.op s).grp b, #(Φ ∩ ecL s.castSucc b') + #(Φ ∩ gateL s ((C.op s).owner b)) +
      #(Φ ∩ ecL s.succ b) ≤ #(Φ ∩ exRec C (.inr (.inl (s, b)))) := by
  have hP1 : #(Φ ∩ ((C.op s).grp b).biUnion (ecL s.castSucc)) =
      ∑ b' ∈ (C.op s).grp b, #(Φ ∩ ecL s.castSucc b') := by
    rw [inter_biUnion, card_biUnion]
    intro b₁ _ b₂ _ h
    exact (disjoint_ecL_ecL (Or.inr h)).mono inter_subset_right inter_subset_right
  have d12 : Disjoint (((C.op s).grp b).biUnion (ecL s.castSucc)) (gateL s ((C.op s).owner b)) :=
    (disjoint_biUnion_left _ _ _).2 fun _ _ => disjoint_ecL_gateL _ _ _ _
  have d3 : Disjoint (((C.op s).grp b).biUnion (ecL s.castSucc) ∪ gateL s ((C.op s).owner b))
      (ecL s.succ b) :=
    disjoint_union_left.2 ⟨(disjoint_biUnion_left _ _ _).2 fun _ _ =>
      disjoint_ecL_ecL (Or.inl Fin.castSucc_lt_succ.ne), (disjoint_ecL_gateL _ _ _ _).symm⟩
  have hsub : ((C.op s).grp b).biUnion (ecL s.castSucc) ∪ gateL s ((C.op s).owner b) ∪
      ecL s.succ b ⊆ exRec C (.inr (.inl (s, b))) := by
    refine union_subset (union_subset ?_ ?_) ?_
    · exact biUnion_mono fun b' _ x hx => by simp [blockL, hx]
    · intro x hx
      exact mem_biUnion.2 ⟨_, Op.owner_mem_grp _ _, by simp [blockL, hx]⟩
    · intro x hx
      exact mem_biUnion.2 ⟨b, Op.mem_grp_self _ _, by simp [blockL, hx]⟩
  rw [← hP1, ← card_inter_union_of_disjoint d12, ← card_inter_union_of_disjoint d3]
  exact card_le_card (inter_subset_inter subset_rfl hsub)

/-! #### Good exRecs give the ideal outcome -/

/-- **The invariant of one level of fault tolerance** (Gottesman, Theorem 10.1 / Theorem 14.2,
modulo the gauge group): if every exRec contains at most one location of the fault path, then
after the EC gadgets of every step every block is at most as many errors away from the ideal
state (the trivial logical frame, modulo the gauge group) as its last EC gadget has faults. -/
theorem frame_decodes (hF : Confined C F Φ) (hgood : ∀ x, #(Φ ∩ exRec C x) ≤ 1)
    (k : Fin (n + 1)) (b : Fin m) :
    Decodes 𝒢 (ecGadget.faults (F.ec k b)) (frame C F k b) 0 := by
  induction k using Fin.induction generalizing b with
  | zero =>
    have h1 := weight_prep_le hF b
    have h2 := ec_faults_le hF 0 b
    have h3 := (prep_count (C := C) b Φ).trans (hgood (.inl b))
    rw [Fin.val_zero]
    exact ecGadget_decodes (Symp.dual _).zero_mem (decodes_of_weight_le le_rfl) (by omega)
  | succ i ih =>
    have hframe : frame C F (i.succ : ℕ) b =
        ecGadget.out ((C.op i).act (frame C F i) b + F.gate i b) (F.ec i.succ b) := by
      rw [Fin.val_succ, frame, dite_eq_left i.isLt]
      rfl
    rw [hframe]
    have hact := (C.op i).act_decodes (r := fun b' => ecGadget.faults (F.ec i.castSucc b'))
      (e := frame C F i) (fun b' => ih b') b
    have hsum : ∑ b' ∈ (C.op i).grp b, ecGadget.faults (F.ec i.castSucc b') ≤
        ∑ b' ∈ (C.op i).grp b, #(Φ ∩ ecL i.castSucc b') :=
      sum_le_sum fun b' _ => ec_faults_le hF _ b'
    have h2 := weight_gate_le hF i b
    have h3 := ec_faults_le hF i.succ b
    have h4 := (step_count (C := C) i b Φ).trans (hgood _)
    exact ecGadget_decodes (Symp.dual _).zero_mem (hact.add_weight le_rfl) (by omega)

/-- **Theorem 14.2 for Bacon–Shor circuits** (one level, in the Pauli-frame model): if every
exRec of the fault-tolerant simulation contains at most one location of the fault path, every
measured logical bit is the ideal one. -/
theorem flip_eq_zero_of_good (hF : Confined C F Φ) (hgood : ∀ x, #(Φ ∩ exRec C x) ≤ 1)
    (b : Fin m) : flip C F b = 0 := by
  have hd := frame_decodes hF hgood (Fin.last n) b
  rw [Fin.val_last] at hd
  have h1 := ec_faults_le hF (Fin.last n) b
  have h2 := meas_faults_le hF b
  have h3 := (meas_count (C := C) b Φ).trans (hgood (.inr (.inr b)))
  have hrs : ecGadget.faults (F.ec (Fin.last n) b) + measZ.faults (F.meas b) ≤ 1 := by omega
  unfold flip
  split_ifs
  · rw [measZ_isMCP () _ _ 0 _ (Symp.dual _).zero_mem hd hrs]
    simp [rowPar]
  · rw [measX_isMCP () _ _ 0 _ (Symp.dual _).zero_mem hd hrs]
    simp [colPar]

/-! #### The one-level threshold -/

/-- **The one-level threshold for Bacon–Shor circuits** (Aliferis–Cross; Gottesman, Section 18.3
with Theorem 14.2 and eq. (14.29)). Simulate a circuit of `n` logical operations (`CNOT`,
Hadamard, Paulis and waits) on `m` blocks of the `[[9, 1, 3]]` Bacon–Shor code with transversal
preparations, gates and measurements and the two-round gauge-check EC gadget on every block after
every step, under local stochastic noise of rate `p` on the locations, with arbitrary Pauli
faults at the faulty locations. The probability that some measured logical bit differs from the
ideal one is at most `(n + 2) m (402 choose 2) p² = 80601 (n + 2) m p²`. -/
theorem fails_prob_le {w : Finset (Loc m n) → ℝ} {p : ℝ} (hw : IsLocalStochastic w fun _ ↦ p)
    (adv : Finset (Loc m n) → Faults m n) (hadv : ∀ Φ, Confined C (adv Φ) Φ) :
    ∑ Φ with ∃ b, flip C (adv Φ) b ≠ 0, w Φ ≤ (n + 2) * m * 80601 * p ^ 2 := by
  have hu := sum_filter_le_sum_sum hw.nonneg (fun Φ ↦ ∃ b, flip C (adv Φ) b ≠ 0)
    (fun (x : XR m n) Φ => 1 < #(Φ ∩ exRec C x)) fun Φ hΦ => by
      by_contra hne
      push Not at hne
      obtain ⟨b, hb⟩ := hΦ
      exact hb (flip_eq_zero_of_good (hadv Φ) hne b)
  refine hu.trans ?_
  have hk : ∀ x : XR m n, ∑ Φ with 1 < #(Φ ∩ exRec C x), w Φ ≤ 80601 * p ^ 2 := by
    intro x
    refine (hw.sum_card_inter_le (exRec C x) 1 (q := p) fun _ _ => le_rfl).trans ?_
    have hc : (#(exRec C x)).choose (1 + 1) ≤ 80601 := by
      calc (#(exRec C x)).choose 2 ≤ (402 : ℕ).choose 2 :=
            Nat.choose_le_choose 2 (card_exRec_le x)
        _ = 80601 := by rw [Nat.choose_two_right]
    have hc' : ((#(exRec C x)).choose (1 + 1) : ℝ) ≤ 80601 := by exact_mod_cast hc
    exact mul_le_mul_of_nonneg_right hc' (by simpa using sq_nonneg p)
  calc ∑ x : XR m n, ∑ Φ with 1 < #(Φ ∩ exRec C x), w Φ ≤ ∑ _x : XR m n, 80601 * p ^ 2 :=
        sum_le_sum fun x _ => hk x
    _ = (n + 2) * m * 80601 * p ^ 2 := by
      simp only [sum_const, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring

/-- **The pseudo-threshold**: below `p = 1/80601` the encoded circuit fails with probability
smaller than `(n + 2) m p`, the union bound for the `(n + 2) m` locations of the logical circuit
(a preparation, a gate or wait at every step and a measurement for every block). -/
theorem fails_prob_lt (hm : 0 < m) {w : Finset (Loc m n) → ℝ} {p : ℝ} (hp : 0 < p)
    (hth : 80601 * p < 1) (hw : IsLocalStochastic w fun _ ↦ p)
    (adv : Finset (Loc m n) → Faults m n) (hadv : ∀ Φ, Confined C (adv Φ) Φ) :
    ∑ Φ with ∃ b, flip C (adv Φ) b ≠ 0, w Φ < (n + 2) * m * p := by
  refine (fails_prob_le hw adv hadv).trans_lt ?_
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have : ((n : ℝ) + 2) * m * 80601 * p ^ 2 = ((n + 2) * m * p) * (80601 * p) := by ring
  rw [this]
  calc ((n : ℝ) + 2) * m * p * (80601 * p) < (n + 2) * m * p * 1 :=
        mul_lt_mul_of_pos_left hth (by positivity)
    _ = (n + 2) * m * p := mul_one _

/-- The fault-free run. -/
def Faults.zero (m n : ℕ) : Faults m n :=
  ⟨fun _ => 0, fun _ _ => (0, 0), fun _ _ => 0, fun _ _ => 0⟩

/-- The confinement hypothesis is satisfiable: the fault-free run is confined to every fault
path. -/
theorem Faults.zero_confined (Φ : Finset (Loc m n)) : Confined C (Faults.zero m n) Φ := by
  refine ⟨fun b q hq => ?_, fun k b r c j h => ?_, fun s b q hq => ?_, fun b q hq => ?_⟩
  · simp [Faults.zero] at hq
  · exfalso
    have h0 : branchRound ((Faults.zero m n).ec k b) r c = 0 := by
      unfold branchRound Faults.zero
      split_ifs <;> rfl
    rw [h0] at h
    revert h
    fin_cases j <;> decide
  · simp [Faults.zero] at hq
  · exact absurd rfl hq

/-- **A concrete instance**: under independent noise of rate `p ∈ [0, 1]` on every location
(`faultWeight`), and for any adversary confined to the fault paths, every Bacon–Shor circuit of
`n` steps on `m` blocks fails with probability at most `80601 (n + 2) m p²`. -/
theorem fails_prob_le_independent {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (adv : Finset (Loc m n) → Faults m n) (hadv : ∀ Φ, Confined C (adv Φ) Φ) :
    ∑ Φ with ∃ b, flip C (adv Φ) b ≠ 0, faultWeight (fun _ ↦ p) Φ ≤
      (n + 2) * m * 80601 * p ^ 2 :=
  fails_prob_le (isLocalStochastic_faultWeight (fun _ ↦ hp0) fun _ ↦ hp1) adv hadv

end Circuits

end BaconShorCircuits
