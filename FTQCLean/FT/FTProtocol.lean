/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FTPreparation
import FTQCLean.FT.HierarchyTeleportation
import FTQCLean.FT.Universality

/-!
# Fault-tolerant gate gadgets by teleportation and fault-tolerant protocols

This file proves Gottesman's Theorems 13.2 and 13.3 in the Pauli-frame model of
`FTQCLean.FT.FrameGadgets`: every logical Clifford gate of every stabilizer code has a
fault-tolerant gate gadget (gate teleportation through a Shor-verified ancilla), and every
stabilizer code with a logical qubit admits a fault-tolerant protocol (Definition 10.5) for the
universal gate set Clifford + `T`.

## The fault model

The Pauli-frame model with stochastic Pauli faults, as in `FTQCLean.FT.FTErrorCorrection`. A
gate gadget is a `PauliFrame.GateGadget`: the output frame as a function of the input frame and
of the branch, and the number of faults of the branch. Its properties are the frame versions of
the Gate Error Propagation Property and the Gate Correctness Property (Definitions 10.10 and
10.11): a logical Clifford gate acts on logical Pauli frames by an additive map `w`
(`PauliFrame.cliffordAction`), and the GCP says that an input at most `r` errors away from the
logical frame `l` leaves the gadget within the correction radius of `w l`.

Two-block states use pairs of frames; the doubled code on `ι ⊕ ι` (`PauliFrame.blk₁`,
`PauliFrame.blk₂`) lets the Shor-verified preparation of Theorem 13.1 produce them.

A non-Clifford gate does not map Pauli frames to Pauli frames, so the frame model can only
describe its fault tolerance in two parts: the frame part (the Bell record decodes to the logical
Bell outcome of the decoded input, and the output block carries only the errors of the ancilla
and of the Clifford correction; `PauliFrame.magicTeleport`), and the exact logical identity of
Protocol 13.1 in Hilbert space (`HierarchyTeleportation.clifford_correction_of_mem_three`), which
says that the Clifford correction `U P U†` for the decoded outcome `P` turns the teleported state
into `U |ψ⟩`. The magic-state ancilla `(I ⊗ U)|Φ̄⟩` is described in the `U`-conjugated frame, in
which it has the frame description of the encoded Bell pair (Lemma 13.5;
`HierarchyTeleportation.magic_preparation_deterministic`).

## Main definitions

* `PauliFrame.GateGadget`, `PauliFrame.GateGadget.IsGPP`, `PauliFrame.GateGadget.IsGCP`,
  `PauliFrame.GateGadget.IsFTGate`: frame-model gate gadgets (Definitions 10.9–10.11).
* `PauliFrame.storage`: the storage gadget of transversal wait locations.
* `PauliFrame.bellHatMap V w`: the stabilizer space of `(I ⊗ Ū)|Φ̄⟩` for a logical Clifford `Ū`
  with frame action `w`.
* `PauliFrame.cliffordTeleport`: the gate-teleportation gadget of Theorem 13.2 (Protocol 13.1 with
  a transversal Bell measurement, as in Knill error correction).
* `PauliFrame.logLift`, `PauliFrame.logCoords`, `PauliFrame.cliffordAction`: logical Pauli frames
  of a
  stabilizer code with a logical frame, and the frame action of a logical Clifford gate.
* `PauliFrame.FTProtocol`: **Definition 10.5**, a fault-tolerant protocol for a stabilizer code.

## Main statements

* `PauliFrame.storage_isFTGate`: storage satisfies GPP and GCP.
* `PauliFrame.cliffordTeleport_isFTGate` (**Theorem 13.2**, abstract form): gate teleportation
  through an ancilla satisfying PPP and PCP for `(I ⊗ Ū)|Φ̄⟩` is a fault-tolerant gate gadget for
  `Ū`; its output carries only the errors of the ancilla and of the correction.
* `PauliFrame.isPairStateHat_bellHatMap_cliffordAction`: `(I ⊗ Ū)|Φ̄⟩` is a stabilizer state of the
  doubled code for every logical Clifford `Ū`.
* `PauliFrame.cliffordGadget_isFTGate` (**Theorem 13.2**): for every stabilizer code of distance
  at least `2 t + 1` and every logical Clifford gate, gate teleportation through a Shor-verified
  ancilla is a fault-tolerant gate gadget.
* `PauliFrame.magicTeleport`: the frame part of the fault tolerance of magic-state injection
  (Protocol 13.1 for a `C_3` gate with a Clifford correction gadget).
* `PauliFrame.exists_ftProtocol` (**Theorem 13.3**): every stabilizer code of distance at least
  `2 t + 1` with a logical qubit has a fault-tolerant protocol, assembled from Shor-verified
  preparation (Theorem 13.1), Knill measurement (Theorem 12.6), Shor error correction
  (Theorem 12.3), storage, Clifford gadgets by teleportation (Theorem 13.2) and `T` by magic-state
  injection; `PauliFrame.logicalGates_universal` shows that its logical gate set (all Clifford
  gates and `T`) is universal, and `PauliFrame.FTProtocol.magic_correction_gadget` that every
  correction needed by `T` injection is one of its Clifford gadgets
  (`PauliFrame.FTProtocol.magic_injection` gives the fault tolerance of the injection).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5 and 10.9–10.11, Protocol 13.1, Theorems 13.2 and 13.3,
Lemma 13.5.
-/

open Finset

namespace PauliFrame

/-! ### Gate gadgets in the frame model -/

section GateGadget

variable {ι : Type*} [Fintype ι] {Φ : Type*}

/-- A gate gadget for one code block in the Pauli-frame model (Gottesman, Definition 10.9): the
output frame as a function of the input frame and of the branch, and the number of faults. -/
structure GateGadget (ι Φ : Type*) [Fintype ι] where
  /-- The Pauli frame of the output block. -/
  out : Symp ι F2 → Φ → Symp ι F2
  /-- The number of faulty locations. -/
  faults : Φ → ℕ

/-- **Gate Error Propagation Property** (GPP, Gottesman, Definition 10.10): an input passing the
`r`-filter leaves a gadget with `s` faults passing the `(r + s)`-filter when `r + s ≤ t`. -/
def GateGadget.IsGPP (G : GateGadget ι Φ) (V : Submodule F2 (Symp ι F2)) (t : ℕ) : Prop :=
  ∀ (r : ℕ) (e : Symp ι F2) (φ : Φ), PassesFilter V r e → r + G.faults φ ≤ t →
    PassesFilter V (r + G.faults φ) (G.out e φ)

/-- **Gate Correctness Property** (GCP, Gottesman, Definition 10.11) for a logical gate acting on
logical Pauli frames by `w`: an input at most `r` errors away from the logical frame `l` leaves a
gadget with `s` faults, `r + s ≤ t`, decoding to `w l`. -/
def GateGadget.IsGCP (G : GateGadget ι Φ) (V : Submodule F2 (Symp ι F2)) (t : ℕ)
    (w : Symp ι F2 → Symp ι F2) : Prop :=
  ∀ (r : ℕ) (e l : Symp ι F2) (φ : Φ), l ∈ Symp.dual V → Decodes V r e l →
    r + G.faults φ ≤ t → Decodes V t (G.out e φ) (w l)

/-- A fault-tolerant gate gadget: GPP and GCP. -/
structure GateGadget.IsFTGate (G : GateGadget ι Φ) (V : Submodule F2 (Symp ι F2)) (t : ℕ)
    (w : Symp ι F2 → Symp ι F2) : Prop where
  gpp : G.IsGPP V t
  gcp : G.IsGCP V t w

/-- GPP and GCP together give an exact error count when the logical action keeps the normalizer:
the output is at most `r + s` errors away from `w l`. -/
theorem GateGadget.IsFTGate.decodes {G : GateGadget ι Φ} {V : Submodule F2 (Symp ι F2)} {t : ℕ}
    {w : Symp ι F2 → Symp ι F2} (hG : G.IsFTGate V t w) (hV : V ≤ Symp.dual V)
    (hd : DistGE V (2 * t + 1)) (hw : ∀ n ∈ Symp.dual V, w n ∈ Symp.dual V) {r : ℕ}
    {e l : Symp ι F2} {φ : Φ} (hl : l ∈ Symp.dual V) (h : Decodes V r e l)
    (hrs : r + G.faults φ ≤ t) : Decodes V (r + G.faults φ) (G.out e φ) (w l) :=
  (hG.gcp r e l φ hl h hrs).sharpen hV hd (hw l hl) hrs
    (hG.gpp r e φ (h.passesFilter hV hl) hrs)

/-- The **storage gadget** (Gottesman, Theorem 13.3, proof): transversal wait locations; a branch
is the Pauli error of the waits, and its faults are the qubits it acts on. -/
def storage (ι : Type*) [Fintype ι] : GateGadget ι (Symp ι F2) where
  out e φ := e + φ
  faults φ := Symp.weight φ

/-- Storage satisfies GPP and GCP for the identity gate. -/
theorem storage_isFTGate (V : Submodule F2 (Symp ι F2)) (t : ℕ) :
    (storage ι).IsFTGate V t id :=
  ⟨fun _ _ φ h _ => h.add_weight (le_refl (Symp.weight φ)),
    fun _ _ _ φ _ h hrs => (h.add_weight (le_refl (Symp.weight φ))).mono hrs⟩

end GateGadget

/-! ### Two-block stabilizer states -/

section TwoBlock

variable {ι : Type*} [Fintype ι] {Φb : Type*} {V : Submodule F2 (Symp ι F2)}

/-- The stabilizer space of `(I ⊗ Ū)|Φ̄⟩` for a logical Clifford `Ū` acting on logical frames by
`w`: pairs of normalizer elements `(p, q)` with `w p + q ∈ V`. For `w = id` it is the encoded
Bell pair `bellHat V`. -/
def bellHatMap (V : Submodule F2 (Symp ι F2)) (w : Symp ι F2 →+ Symp ι F2) :
    Submodule F2 (Symp ι F2 × Symp ι F2) where
  carrier := {p | p.1 ∈ Symp.dual V ∧ p.2 ∈ Symp.dual V ∧ w p.1 + p.2 ∈ V}
  add_mem' {p q} hp hq := by
    refine ⟨(Symp.dual V).add_mem hp.1 hq.1, (Symp.dual V).add_mem hp.2.1 hq.2.1, ?_⟩
    have e : w (p + q).1 + (p + q).2 = (w p.1 + p.2) + (w q.1 + q.2) := by
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      abel
    rw [e]
    exact V.add_mem hp.2.2 hq.2.2
  zero_mem' := ⟨(Symp.dual V).zero_mem, (Symp.dual V).zero_mem, by simp⟩
  smul_mem' c p hp := by
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · simp only [zero_smul]
      exact ⟨(Symp.dual V).zero_mem, (Symp.dual V).zero_mem, by simp⟩
    · simpa using hp

theorem mem_bellHatMap {w : Symp ι F2 →+ Symp ι F2} {p : Symp ι F2 × Symp ι F2} :
    p ∈ bellHatMap V w ↔ p.1 ∈ Symp.dual V ∧ p.2 ∈ Symp.dual V ∧ w p.1 + p.2 ∈ V :=
  Iff.rfl

/-- For the identity the target is the encoded Bell pair. -/
theorem bellHatMap_id :
    bellHatMap V (AddMonoidHom.id _) = bellHat V := by
  ext p
  rfl

/-- **PPP + PCP for a two-block stabilizer state.** If a two-block preparation satisfies PPP and
PCP for a target `T₂` of pairs of normalizer elements containing `V × V`, then with `s ≤ t` faults
each block is at most `s` errors away from the target. -/
theorem TwoPrepGadget.exists_decomp {G : TwoPrepGadget ι Φb}
    {T₂ : Submodule F2 (Symp ι F2 × Symp ι F2)} {t : ℕ}
    (hN : ∀ p ∈ T₂, p.1 ∈ Symp.dual V ∧ p.2 ∈ Symp.dual V)
    (hVV : ∀ v v', v ∈ V → v' ∈ V → (v, v') ∈ T₂) (hd : DistGE V (2 * t + 1))
    (hP : G.IsPPP V t) (hC : G.IsPCP T₂ t) (φ : Φb) (hφ : G.faults φ ≤ t) :
    ∃ f₁ f₂ : Symp ι F2, Symp.weight f₁ ≤ G.faults φ ∧ Symp.weight f₂ ≤ G.faults φ ∧
      ((G.out φ).1 + f₁, (G.out φ).2 + f₂) ∈ T₂ := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hb⟩ := hC φ hφ
  obtain ⟨⟨g₁, hg₁, hm₁⟩, ⟨g₂, hg₂, hm₂⟩⟩ := hP φ hφ
  have hbN := hN _ hb
  have hfg : ∀ (a f g : Symp ι F2), a + f ∈ Symp.dual V → a + g ∈ Symp.dual V →
      Symp.weight f ≤ t → Symp.weight g ≤ G.faults φ → f + g ∈ V := by
    intro a f g haf hag hf hg
    refine hd _ ?_ (lt_of_le_of_lt ((Symp.weight_add_le _ _).trans (Nat.add_le_add hf hg))
      (by omega))
    have : f + g = (a + f) + (a + g) := by f2_abel
    rw [this]
    exact (Symp.dual V).add_mem haf hag
  have h₁ := hfg _ _ _ hbN.1 hm₁ hf₁ hg₁
  have h₂ := hfg _ _ _ hbN.2 hm₂ hf₂ hg₂
  refine ⟨g₁, g₂, hg₁, hg₂, ?_⟩
  have : ((G.out φ).1 + g₁, (G.out φ).2 + g₂) =
      ((G.out φ).1 + f₁, (G.out φ).2 + f₂) + (f₁ + g₁, f₂ + g₂) := by
    ext1 <;> simp only [Prod.fst_add, Prod.snd_add] <;> f2_abel
  rw [this]
  exact T₂.add_mem hb (hVV _ _ h₁ h₂)

end TwoBlock

/-! ### Theorem 13.2: Clifford gates by teleportation -/

section Teleport

variable {ι κ Φb : Type*} [Fintype ι] [DecidableEq ι] {V : Submodule F2 (Symp ι F2)}

/-- The branch of a gate-teleportation gadget: the branch of the ancilla preparation, the faults
of the transversal Bell measurement of the data and the first ancilla block, the faults of the
Pauli correction on the second block, and the ideal Bell record `ρ₀ ∈ N(S)`. -/
structure TeleportFaults (V : Submodule F2 (Symp ι F2)) (Φb : Type*) where
  /-- The branch of the ancilla preparation. -/
  bell : Φb
  /-- The faults of the transversal Bell measurement. -/
  meas : BellFaults ι
  /-- The faults of the correction. -/
  corr : Symp ι F2
  /-- The ideal Bell record. -/
  ρ₀ : Symp.dual V

/-- The Bell record of a gate-teleportation branch. -/
def teleportRecord (Gb : TwoPrepGadget ι Φb) (e : Symp ι F2) (φ : TeleportFaults V Φb) :
    Symp ι F2 :=
  (φ.ρ₀ : Symp ι F2) + bellRecord e (Gb.out φ.bell).1 φ.meas

/-- **The gate-teleportation gadget of Theorem 13.2** (Protocol 13.1 at the encoded level, with a
transversal Bell measurement as in Knill EC): the data is teleported into the second block of an
ancilla in the state `(I ⊗ Ū)|Φ̄⟩`; the Bell record is decoded with the generators `M` and the
decoder `δ`, and the correction `Ū P Ū†` for the decoded Pauli `P`, a logical Pauli operator with
frame `w P`, is applied transversally. The output frame is relative to the ideal run. For
`w = id` this is Knill error correction (`cliffordTeleport_id`). -/
def cliffordTeleport (V : Submodule F2 (Symp ι F2)) (M : κ → Symp ι F2)
    (δ : (κ → F2) → Symp ι F2) (w : Symp ι F2 →+ Symp ι F2) (Gb : TwoPrepGadget ι Φb) :
    GateGadget ι (TeleportFaults V Φb) where
  out e φ :=
    (Gb.out φ.bell).2 + w (teleportRecord Gb e φ + δ (syn M (teleportRecord Gb e φ))) +
      w ((φ.ρ₀ : Symp ι F2) + δ (syn M φ.ρ₀)) + φ.corr
  faults φ := Gb.faults φ.bell + φ.meas.count + Symp.weight φ.corr

/-- With the identity, gate teleportation is Knill error correction. -/
theorem cliffordTeleport_id (M : κ → Symp ι F2) (δ : (κ → F2) → Symp ι F2)
    (Gb : TwoPrepGadget ι Φb) (e : Symp ι F2) (φ : TeleportFaults V Φb) :
    (cliffordTeleport V M δ (AddMonoidHom.id _) Gb).out e φ =
      (knillEC V M δ Gb).out e ⟨φ.bell, φ.meas, φ.corr, φ.ρ₀⟩ :=
  rfl

/-- The additive map `w` is the action on frames of a logical operation: it keeps the stabilizer
and the normalizer. -/
structure IsFrameAction (V : Submodule F2 (Symp ι F2)) (w : Symp ι F2 →+ Symp ι F2) : Prop where
  map_mem : ∀ v ∈ V, w v ∈ V
  map_dual : ∀ n ∈ Symp.dual V, w n ∈ Symp.dual V

variable {M : κ → Symp ι F2} {t : ℕ} {δ : (κ → F2) → Symp ι F2} {w : Symp ι F2 →+ Symp ι F2}
  {Gb : TwoPrepGadget ι Φb}

/-- **Theorem 13.2, the error count.** Let the generators `M` span `V` (distance at least
`2 t + 1`), `δ` be a syndrome decoder, `w` a frame action, and the ancilla satisfy PPP and PCP for
`(I ⊗ Ū)|Φ̄⟩`. Then with `s₁` ancilla faults, `s₂` Bell-measurement faults and `s₃` correction
faults, `r + s ≤ t`, the output is at most `s₁ + s₃` errors away from `w l`, where `l` is the
logical frame of the input: the gadget implements `Ū` and also corrects the input errors. -/
theorem cliffordTeleport_decodes (hV : V ≤ Symp.dual V) (hM : Submodule.span F2 (Set.range M) = V)
    (hd : DistGE V (2 * t + 1)) (hδ : IsSympDecoder M t δ) (hw : IsFrameAction V w)
    (hGP : Gb.IsPPP V t) (hGC : Gb.IsPCP (bellHatMap V w) t) {r : ℕ}
    {e l : Symp ι F2} (φ : TeleportFaults V Φb) (hl : l ∈ Symp.dual V) (hdec : Decodes V r e l)
    (hrs : r + (cliffordTeleport V M δ w Gb).faults φ ≤ t) :
    Decodes V (Gb.faults φ.bell + Symp.weight φ.corr) ((cliffordTeleport V M δ w Gb).out e φ)
      (w l) := by
  change r + (Gb.faults φ.bell + φ.meas.count + Symp.weight φ.corr) ≤ t at hrs
  obtain ⟨f₁, f₂, hf₁, hf₂, hb⟩ := Gb.exists_decomp (T₂ := bellHatMap V w)
    (fun p hp => ⟨hp.1, hp.2.1⟩)
    (fun v v' hv hv' => ⟨hV hv, hV hv', V.add_mem (hw.map_mem v hv) hv'⟩) hd hGP hGC φ.bell
    (by omega)
  obtain ⟨f, hf, hm⟩ := hdec
  obtain ⟨hb₁, -, hb₁₂⟩ := hb
  have hgb := weight_bellFaults_le φ.meas
  have hδ0 := hδ.zero_mem hM hd
  dsimp only [cliffordTeleport, teleportRecord, bellRecord]
  rw [syn_eq_zero_of_mem_dual (generators_mem hM) φ.ρ₀.property]
  generalize (Gb.out φ.bell).1 = a₁ at hb₁ hb₁₂ ⊢
  generalize (Gb.out φ.bell).2 = a₂ at hb₁₂ ⊢
  generalize Symp.mk (Symp.x φ.meas.gateAnc + φ.meas.flipX)
    (Symp.z φ.meas.gateData + φ.meas.flipZ) = gb at hgb ⊢
  have hn : (φ.ρ₀ : Symp ι F2) + l + (e + f + l) + (a₁ + f₁) ∈ Symp.dual V :=
    (Symp.dual V).add_mem
      ((Symp.dual V).add_mem ((Symp.dual V).add_mem φ.ρ₀.property hl) (hV hm)) hb₁
  have hsyn : syn M ((φ.ρ₀ : Symp ι F2) + (e + a₁ + gb)) = syn M (f + f₁ + gb) := by
    have : (φ.ρ₀ : Symp ι F2) + (e + a₁ + gb) =
        ((φ.ρ₀ : Symp ι F2) + l + (e + f + l) + (a₁ + f₁)) + (f + f₁ + gb) := by f2_abel
    rw [this, syn_add, syn_eq_zero_of_mem_dual (generators_mem hM) hn, zero_add]
  rw [hsyn]
  have hwt : Symp.weight (f + f₁ + gb) ≤ t := by
    have := Symp.weight_add_le (f + f₁) gb
    have := Symp.weight_add_le f f₁
    unfold BellFaults.count at hgb hrs
    omega
  have hcorr := hδ.add_mem hM hd hwt
  generalize δ (syn M (f + f₁ + gb)) = D at hcorr ⊢
  refine ⟨f₂ + φ.corr, Symp.weight_add_le _ _ |>.trans (Nat.add_le_add_right hf₂ _), ?_⟩
  have key : a₂ + w ((φ.ρ₀ : Symp ι F2) + (e + a₁ + gb) + D) + w ((φ.ρ₀ : Symp ι F2) + δ 0) +
      φ.corr + (f₂ + φ.corr) + w l =
      (w (a₁ + f₁) + (a₂ + f₂)) + w ((e + f + l) + ((f + f₁ + gb) + D)) + w (δ 0) := by
    simp only [map_add]
    f2_abel
  rw [key]
  exact V.add_mem (V.add_mem hb₁₂ (hw.map_mem _ (V.add_mem hm hcorr))) (hw.map_mem _ hδ0)

/-- **Theorem 13.2, GPP part.** Whatever the input, with `s ≤ t` faults the output of the
teleportation gadget passes the `(s₁ + s₃)`-filter. -/
theorem cliffordTeleport_passesFilter (hV : V ≤ Symp.dual V)
    (hM : Submodule.span F2 (Set.range M) = V) (hd : DistGE V (2 * t + 1))
    (hδ : IsSympDecoder M t δ) (hw : IsFrameAction V w) (hGP : Gb.IsPPP V t)
    (hGC : Gb.IsPCP (bellHatMap V w) t) (e : Symp ι F2) (φ : TeleportFaults V Φb)
    (hφ : (cliffordTeleport V M δ w Gb).faults φ ≤ t) :
    PassesFilter V (Gb.faults φ.bell + Symp.weight φ.corr)
      ((cliffordTeleport V M δ w Gb).out e φ) := by
  change Gb.faults φ.bell + φ.meas.count + Symp.weight φ.corr ≤ t at hφ
  obtain ⟨f₁, f₂, hf₁, hf₂, hb⟩ := Gb.exists_decomp (T₂ := bellHatMap V w)
    (fun p hp => ⟨hp.1, hp.2.1⟩)
    (fun v v' hv hv' => ⟨hV hv, hV hv', V.add_mem (hw.map_mem v hv) hv'⟩) hd hGP hGC φ.bell
    (by omega)
  have hρ : (φ.ρ₀ : Symp ι F2) + δ (syn M φ.ρ₀) ∈ Symp.dual V := by
    rw [syn_eq_zero_of_mem_dual (generators_mem hM) φ.ρ₀.property]
    exact (Symp.dual V).add_mem φ.ρ₀.property (hV (hδ.zero_mem hM hd))
  refine ⟨f₂ + φ.corr, Symp.weight_add_le _ _ |>.trans (Nat.add_le_add_right hf₂ _), ?_⟩
  change (Gb.out φ.bell).2 + w (teleportRecord Gb e φ + δ (syn M (teleportRecord Gb e φ))) +
      w ((φ.ρ₀ : Symp ι F2) + δ (syn M φ.ρ₀)) + φ.corr + (f₂ + φ.corr) ∈ Symp.dual V
  have h1 := hw.map_dual _ (hδ.add_mem_dual hM (teleportRecord Gb e φ))
  have h2 := hw.map_dual _ hρ
  generalize w (teleportRecord Gb e φ + δ (syn M (teleportRecord Gb e φ))) = A at h1 ⊢
  generalize w ((φ.ρ₀ : Symp ι F2) + δ (syn M φ.ρ₀)) = B at h2 ⊢
  have : (Gb.out φ.bell).2 + A + B + φ.corr + (f₂ + φ.corr) =
      ((Gb.out φ.bell).2 + f₂) + A + B := by f2_abel
  rw [this]
  exact (Symp.dual V).add_mem ((Symp.dual V).add_mem hb.2.1 h1) h2

/-- **Theorem 13.2 (abstract form).** Gate teleportation through an ancilla satisfying PPP and PCP
for `(I ⊗ Ū)|Φ̄⟩` is a fault-tolerant gate gadget for `Ū`: GPP and GCP. -/
theorem cliffordTeleport_isFTGate (hV : V ≤ Symp.dual V)
    (hM : Submodule.span F2 (Set.range M) = V) (hd : DistGE V (2 * t + 1))
    (hδ : IsSympDecoder M t δ) (hw : IsFrameAction V w) (hGP : Gb.IsPPP V t)
    (hGC : Gb.IsPCP (bellHatMap V w) t) :
    (cliffordTeleport V M δ w Gb).IsFTGate V t w := by
  refine ⟨fun r e φ _ hrs => ?_, fun r e l φ hl hdec hrs => ?_⟩
  · refine (cliffordTeleport_passesFilter hV hM hd hδ hw hGP hGC e φ (by omega)).mono ?_
    change Gb.faults φ.bell + Symp.weight φ.corr ≤
      r + (Gb.faults φ.bell + φ.meas.count + Symp.weight φ.corr)
    omega
  · refine (cliffordTeleport_decodes hV hM hd hδ hw hGP hGC φ hl hdec hrs).mono ?_
    change r + (Gb.faults φ.bell + φ.meas.count + Symp.weight φ.corr) ≤ t at hrs
    omega

/-- **Magic-state injection, the frame part** (Protocol 13.1 for a gate `U ∈ C_3`, Theorem 13.3).
The ancilla `(I ⊗ Ū)|Φ̄⟩` is prepared with PPP and PCP in the `U`-conjugated frame, where its
stabilizer space is that of the encoded Bell pair. With `s₁` ancilla faults, `s₂` faults of the
transversal Bell measurement and `s₃` faults of a fault-tolerant Clifford correction gadget `Cg`
(acting on frames by `wc`), `r + s₁ + s₂ + s₃ ≤ t`:

* the decoded Bell record is the logical Bell outcome `ρ₀ + l + ℓ₁` of the decoded data and
  ancilla (it differs from it by an element of `V`): the correction is chosen correctly;
* Bob's block, before the correction, is at most `s₁` errors away from its decoded logical state
  (logical frame `ℓ₂ ≡ ℓ₁`), independently of the `r` input errors and of the `s₂`
  measurement faults;
* after the correction gadget it is at most `s₁ + s₃` errors away from `wc ℓ₂`.

The decoded logical state after the correction is `U |ψ⟩` by the exact identity of Protocol 13.1
(`HierarchyTeleportation.clifford_correction_of_mem_three`). -/
theorem magicTeleport (hV : V ≤ Symp.dual V) (hM : Submodule.span F2 (Set.range M) = V)
    (hd : DistGE V (2 * t + 1)) (hδ : IsSympDecoder M t δ) (hGP : Gb.IsPPP V t)
    (hGC : Gb.IsPCP (bellHat V) t) {Φc : Type*} {Cg : GateGadget ι Φc}
    {wc : Symp ι F2 →+ Symp ι F2} (hCg : Cg.IsFTGate V t wc) (hwc : IsFrameAction V wc)
    {r : ℕ} {e l : Symp ι F2} (hl : l ∈ Symp.dual V) (hdec : Decodes V r e l) (φb : Φb)
    (g : BellFaults ι) (ρ₀ : Symp.dual V) (ψ : Φc)
    (hrs : r + (Gb.faults φb + g.count + Cg.faults ψ) ≤ t) :
    ∃ ℓ₁ ℓ₂ : Symp ι F2, ℓ₁ ∈ Symp.dual V ∧ ℓ₁ + ℓ₂ ∈ V ∧
      ((ρ₀ : Symp ι F2) + bellRecord e (Gb.out φb).1 g +
          δ (syn M ((ρ₀ : Symp ι F2) + bellRecord e (Gb.out φb).1 g))) +
        ((ρ₀ : Symp ι F2) + l + ℓ₁) ∈ V ∧
      Decodes V (Gb.faults φb) (Gb.out φb).2 ℓ₂ ∧
      Decodes V (Gb.faults φb + Cg.faults ψ) (Cg.out (Gb.out φb).2 ψ) (wc ℓ₂) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hb⟩ := Gb.exists_decomp (T₂ := bellHat V)
    (fun p hp => ⟨hp.1, hp.2.1⟩)
    (fun v v' hv hv' => ⟨hV hv, hV hv', V.add_mem hv hv'⟩) hd hGP hGC φb (by omega)
  obtain ⟨hb₁, hb₂, hb₁₂⟩ := hb
  obtain ⟨f, hf, hm⟩ := hdec
  have hgb := weight_bellFaults_le g
  set a₁ := (Gb.out φb).1
  set a₂ := (Gb.out φb).2
  set gb := Symp.mk (Symp.x g.gateAnc + g.flipX) (Symp.z g.gateData + g.flipZ)
  have hdec₂ : Decodes V (Gb.faults φb) a₂ (a₂ + f₂) :=
    ⟨f₂, hf₂, by rw [show a₂ + f₂ + (a₂ + f₂) = 0 by f2_abel]; exact V.zero_mem⟩
  refine ⟨a₁ + f₁, a₂ + f₂, hb₁, hb₁₂, ?_, hdec₂, ?_⟩
  · have hn : (ρ₀ : Symp ι F2) + l + (e + f + l) + (a₁ + f₁) ∈ Symp.dual V :=
      (Symp.dual V).add_mem
        ((Symp.dual V).add_mem ((Symp.dual V).add_mem ρ₀.property hl) (hV hm)) hb₁
    have hrec : (ρ₀ : Symp ι F2) + bellRecord e a₁ g =
        ((ρ₀ : Symp ι F2) + l + (e + f + l) + (a₁ + f₁)) + (f + f₁ + gb) := by
      have hbr : bellRecord e a₁ g = e + a₁ + gb := rfl
      rw [hbr]
      f2_abel
    have hsyn : syn M ((ρ₀ : Symp ι F2) + bellRecord e a₁ g) = syn M (f + f₁ + gb) := by
      rw [hrec, syn_add, syn_eq_zero_of_mem_dual (generators_mem hM) hn, zero_add]
    have hwt : Symp.weight (f + f₁ + gb) ≤ t := by
      have := Symp.weight_add_le (f + f₁) gb
      have := Symp.weight_add_le f f₁
      unfold BellFaults.count at hgb hrs
      omega
    have hcorr := hδ.add_mem hM hd hwt
    rw [hsyn, hrec]
    have : (ρ₀ : Symp ι F2) + l + (e + f + l) + (a₁ + f₁) + (f + f₁ + gb) +
        δ (syn M (f + f₁ + gb)) + ((ρ₀ : Symp ι F2) + l + (a₁ + f₁)) =
        (e + f + l) + ((f + f₁ + gb) + δ (syn M (f + f₁ + gb))) := by f2_abel
    rw [this]
    exact V.add_mem hm hcorr
  · exact hCg.decodes hV hd hwc.map_dual hb₂ hdec₂ (by omega)

end Teleport

/-! ### Logical Pauli frames and the frame action of logical Clifford gates -/

section Logical

variable {ι lam : Type*} [Fintype ι] [Fintype lam] [DecidableEq lam] {S : StabCode ι}
  (L : S.LogicalFrame lam)

/-- The frame of the logical Pauli operator with symplectic vector `a`. -/
noncomputable def logLift : Symp lam F2 →+ Symp ι F2 where
  toFun a := (L.toHom (GenPauli.ofSymp a : Pauli lam)).toSymp
  map_zero' := by
    rw [show (GenPauli.ofSymp 0 : Pauli lam) = 1 from GenPauli.ext rfl rfl rfl, map_one,
      GenPauli.toSymp_one]
  map_add' a b := by
    rw [GenPauli.ofSymp_add, map_mul, map_mul, L.toHom_scalar, GenPauli.toSymp_mul,
      GenPauli.toSymp_mul, GenPauli.toSymp_scalar, zero_add]

theorem toSymp_toHom (P : Pauli lam) : (L.toHom P).toSymp = logLift L P.toSymp := by
  conv_lhs => rw [GenPauli.eq_scalar_mul_ofSymp P]
  rw [map_mul, L.toHom_scalar, GenPauli.toSymp_mul, GenPauli.toSymp_scalar, zero_add]
  rfl

theorem logLift_mem_dual (a : Symp lam F2) : logLift L a ∈ Symp.dual S.hat :=
  StabCode.mem_normalizer_iff_toSymp.1 (L.toHom_mem_normalizer _)

/-- Logical frames have the commutation relations of the logical operators. -/
theorem form_logLift (a b : Symp lam F2) :
    Symp.form (logLift L a) (logLift L b) = Symp.form a b := by
  have := L.form_toHom (GenPauli.ofSymp a) (GenPauli.ofSymp b)
  rwa [GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp] at this

/-- The logical coordinates of a frame: its commutation bits with the logical operators. -/
noncomputable def logCoords : Symp ι F2 →+ Symp lam F2 where
  toFun v :=
    Symp.mk (fun j => Symp.form v (L.zbar j).toSymp) (fun j => Symp.form v (L.xbar j).toSymp)
  map_zero' := by
    funext s
    rcases s with j | j <;> simp
  map_add' v v' := by
    funext s
    rcases s with j | j <;> simp [map_add]

theorem logCoords_logLift (a : Symp lam F2) : logCoords L (logLift L a) = a := by
  classical
  funext s
  rcases s with j | j
  · change Symp.form (logLift L a) (L.zbar j).toSymp = a (Sum.inl j)
    rw [← L.toHom_Z j, toSymp_toHom, form_logLift, GenPauli.Z_def, GenPauli.toSymp_ofZ,
      Symp.form_apply]
    simp [F2.module_neg_eq]
  · change Symp.form (logLift L a) (L.xbar j).toSymp = a (Sum.inr j)
    rw [← L.toHom_X j, toSymp_toHom, form_logLift, GenPauli.X_def, GenPauli.toSymp_ofX,
      Symp.form_apply]
    simp

omit [DecidableEq lam] in
/-- Stabilizer elements have trivial logical coordinates. -/
theorem logCoords_eq_zero {v : Symp ι F2} (hv : v ∈ S.hat) : logCoords L v = 0 := by
  funext s
  rcases s with j | j
  · exact StabCode.mem_normalizer_iff_toSymp.1 (L.zbar_mem j) v hv
  · exact StabCode.mem_normalizer_iff_toSymp.1 (L.xbar_mem j) v hv

/-- **The decomposition of the normalizer** (Gottesman, Theorem 3.11): every element of `N(S)` is
its logical part plus an element of the stabilizer. -/
theorem add_logLift_mem {n : Symp ι F2} (hn : n ∈ Symp.dual S.hat) :
    n + logLift L (logCoords L n) ∈ S.hat := by
  have hN : (GenPauli.ofSymp n : Pauli ι) ∈ S.normalizer := by
    rw [StabCode.mem_normalizer_iff_toSymp, GenPauli.toSymp_ofSymp]
    exact hn
  obtain ⟨P, hP, -⟩ := L.existsUnique_toHom_inv_mul_mem hN
  have h1 : n + logLift L P.toSymp ∈ S.hat := by
    have := StabCode.toSymp_mem_hat hP
    rwa [GenPauli.toSymp_mul, GenPauli.toSymp_inv, GenPauli.toSymp_ofSymp, toSymp_toHom,
      F2.module_neg_eq,
      add_comm] at this
  have h2 : logCoords L n = P.toSymp := by
    have h := congrArg (logCoords L)
      (show n = (n + logLift L P.toSymp) + logLift L P.toSymp by f2_abel)
    rwa [map_add, logCoords_eq_zero L h1, zero_add, logCoords_logLift] at h
  rw [h2]
  exact h1

omit [DecidableEq lam] in
/-- On the normalizer the symplectic form is that of the logical coordinates. -/
theorem form_eq_form_logCoords {p q : Symp ι F2} (hp : p ∈ Symp.dual S.hat)
    (hq : q ∈ Symp.dual S.hat) : Symp.form p q = Symp.form (logCoords L p) (logCoords L q) := by
  classical
  have hu := add_logLift_mem L hp
  have hu' := add_logLift_mem L hq
  have hl := logLift_mem_dual L (logCoords L p)
  have hl' := logLift_mem_dual L (logCoords L q)
  have hiso : S.hat ≤ Symp.dual S.hat := S.hat_le_dual
  have hc : ∀ x y : Symp ι F2, x + y + y = x := fun x y => by f2_abel
  have e : Symp.form p q = Symp.form ((p + logLift L (logCoords L p)) + logLift L (logCoords L p))
      ((q + logLift L (logCoords L q)) + logLift L (logCoords L q)) := by rw [hc, hc]
  rw [e]
  generalize p + logLift L (logCoords L p) = u at hu ⊢
  generalize q + logLift L (logCoords L q) = u' at hu' ⊢
  simp only [map_add, LinearMap.add_apply]
  rw [hiso hu' _ hu, hl' _ hu, Symp.form_comm (logLift L (logCoords L p)), hl _ hu', form_logLift]
  simp

/-- The frame action of a logical operation `σ` on logical frames: take the logical coordinates,
apply `σ`, and return the logical frame. -/
noncomputable def logicalAction (σ : Symp lam F2 →+ Symp lam F2) : Symp ι F2 →+ Symp ι F2 :=
  (logLift L).comp (σ.comp (logCoords L))

theorem logicalAction_apply (σ : Symp lam F2 →+ Symp lam F2) (v : Symp ι F2) :
    logicalAction L σ v = logLift L (σ (logCoords L v)) := rfl

theorem isFrameAction_logicalAction (σ : Symp lam F2 →+ Symp lam F2) :
    IsFrameAction S.hat (logicalAction L σ) := by
  refine ⟨fun v hv => ?_, fun _ _ => logLift_mem_dual L _⟩
  rw [logicalAction_apply, logCoords_eq_zero L hv, map_zero, map_zero]
  exact S.hat.zero_mem

omit [DecidableEq lam] in
theorem toSymp_pauliAut (φ : PauliAut lam) (P : Pauli lam) :
    (φ P).toSymp = φ.sympImage P.toSymp := by
  conv_lhs => rw [GenPauli.eq_scalar_mul_ofSymp P]
  rw [map_mul, PauliAut.apply_scalar, GenPauli.toSymp_mul, GenPauli.toSymp_scalar, zero_add]
  rfl

omit [DecidableEq lam] in
theorem form_sympImage (φ : PauliAut lam) (a b : Symp lam F2) :
    Symp.form (φ.sympImage a) (φ.sympImage b) = Symp.form a b := by
  rw [PauliAut.sympImage_apply, PauliAut.sympImage_apply, PauliAut.form_toSymp_apply,
    GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp]

omit [DecidableEq lam] in
theorem sympImage_inv_apply (φ : PauliAut lam) (a : Symp lam F2) :
    (φ⁻¹).sympImage (φ.sympImage a) = a := by
  rw [PauliAut.sympImage_apply φ, ← toSymp_pauliAut, PauliAut.inv_apply_apply,
    GenPauli.toSymp_ofSymp]

omit [DecidableEq lam] in
theorem sympImage_apply_inv (φ : PauliAut lam) (a : Symp lam F2) :
    φ.sympImage ((φ⁻¹).sympImage a) = a := by
  have := sympImage_inv_apply (φ⁻¹) a
  rwa [inv_inv] at this

/-- **The frame action of a logical Clifford gate** `C` on the logical qubits: it sends the frame
of a logical Pauli `P̄` to the frame of `C̄ P̄ C̄†` (`cliffordAction_toHom`). -/
noncomputable def cliffordAction (C : Clifford lam) : Symp ι F2 →+ Symp ι F2 :=
  logicalAction L (Clifford.conjAut C).sympImage

/-- The frame action of `C` is the conjugation action of the logical gate on logical Paulis. -/
theorem cliffordAction_toHom (C : Clifford lam) (P : Pauli lam) :
    cliffordAction L C (L.toHom P).toSymp = (L.toHom (Clifford.conjAut C P)).toSymp := by
  rw [cliffordAction, logicalAction_apply, toSymp_toHom, logCoords_logLift, toSymp_toHom,
    toSymp_pauliAut]

theorem isFrameAction_cliffordAction (C : Clifford lam) :
    IsFrameAction S.hat (cliffordAction L C) :=
  isFrameAction_logicalAction L _

/-- The stabilizer space of the encoded `|0̄…0̄⟩`: normalizer elements whose logical part is of `Z`
type. -/
noncomputable def zeroLogHat : Submodule F2 (Symp ι F2) where
  carrier := {n | n ∈ Symp.dual S.hat ∧ Symp.x (logCoords L n) = 0}
  add_mem' {a b} ha hb := ⟨(Symp.dual S.hat).add_mem ha.1 hb.1, by
    rw [map_add, map_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨(Symp.dual S.hat).zero_mem, by rw [map_zero, map_zero]⟩
  smul_mem' c a ha := by
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · rw [zero_smul]
      exact ⟨(Symp.dual S.hat).zero_mem, by rw [map_zero, map_zero]⟩
    · rwa [one_smul]

omit [DecidableEq lam] in
theorem hat_le_zeroLogHat : S.hat ≤ zeroLogHat L := fun _ hv =>
  ⟨S.hat_le_dual hv, by rw [logCoords_eq_zero L hv, map_zero]⟩

omit [DecidableEq lam] in
theorem zeroLogHat_le_dual : zeroLogHat L ≤ Symp.dual S.hat := fun _ hv => hv.1

omit [DecidableEq lam] in
/-- The encoded `|0̄…0̄⟩` of any stabilizer code is a stabilizer state. -/
theorem isStateHat_zeroLogHat : IsStateHat (zeroLogHat L) := by
  classical
  refine ⟨fun u hu v hv => ?_, fun p hp => ⟨?_, ?_⟩⟩
  · rw [form_eq_form_logCoords L hv.1 hu.1, Symp.form_eq_add, hu.2, hv.2]
    simp
  · intro v hv
    exact Symp.form_comm v p ▸ hp v (hat_le_zeroLogHat L hv)
  · have hpN : p ∈ Symp.dual S.hat := fun v hv => by
      rw [Symp.form_comm]
      exact Symp.form_comm v p ▸ hp v (hat_le_zeroLogHat L hv)
    funext j
    have hmem : logLift L (Symp.mk 0 (Pi.single j 1)) ∈ zeroLogHat L :=
      ⟨logLift_mem_dual L _, by rw [logCoords_logLift, Symp.x_mk]⟩
    have h := hp _ hmem
    rw [Symp.form_comm, form_eq_form_logCoords L hpN (logLift_mem_dual L _), logCoords_logLift,
      Symp.form_eq_add] at h
    simpa [single_dotProduct] using h

omit [DecidableEq lam] in
/-- The logical `Z̄_j` lies in the stabilizer of `|0̄…0̄⟩`. -/
theorem zbar_mem_zeroLogHat (j : lam) : (L.zbar j).toSymp ∈ zeroLogHat L := by
  classical
  refine ⟨StabCode.mem_normalizer_iff_toSymp.1 (L.zbar_mem j), ?_⟩
  rw [← L.toHom_Z j, toSymp_toHom, logCoords_logLift, GenPauli.Z_def, GenPauli.toSymp_ofZ,
    Symp.x_mk]

omit [DecidableEq lam] in
/-- The logical `Z̄_j` is a nontrivial logical operator. -/
theorem zbar_notMem_hat (j : lam) : (L.zbar j).toSymp ∉ S.hat := by
  classical
  rw [← L.toHom_Z j, L.toSymp_toHom_mem_hat_iff, GenPauli.Z_def, GenPauli.toSymp_ofZ]
  intro h
  have := congrFun (Symp.mk_eq_zero.1 h).2 j
  simp at this

end Logical

/-! ### The doubled code -/

section Doubled

variable {ι : Type*} [Fintype ι]

/-- The first block of a frame of the doubled code on `ι ⊕ ι`. -/
def blk₁ : Symp (ι ⊕ ι) F2 →ₗ[F2] Symp ι F2 := LinearMap.funLeft F2 F2 (Sum.map Sum.inl Sum.inl)

/-- The second block of a frame of the doubled code on `ι ⊕ ι`. -/
def blk₂ : Symp (ι ⊕ ι) F2 →ₗ[F2] Symp ι F2 := LinearMap.funLeft F2 F2 (Sum.map Sum.inr Sum.inr)

/-- The frame of the doubled code with the given blocks. -/
def unblk (u v : Symp ι F2) : Symp (ι ⊕ ι) F2 :=
  Symp.mk (Sum.elim (Symp.x u) (Symp.x v)) (Sum.elim (Symp.z u) (Symp.z v))

omit [Fintype ι] in
theorem blk₁_unblk (u v : Symp ι F2) : blk₁ (unblk u v) = u := by
  funext s
  rcases s with i | i <;> rfl

omit [Fintype ι] in
theorem blk₂_unblk (u v : Symp ι F2) : blk₂ (unblk u v) = v := by
  funext s
  rcases s with i | i <;> rfl

/-- The symplectic form of the doubled code is the sum of the forms of the blocks. -/
theorem form_blk (v v' : Symp (ι ⊕ ι) F2) :
    Symp.form v v' = Symp.form (blk₁ v) (blk₁ v') + Symp.form (blk₂ v) (blk₂ v') := by
  simp only [Symp.form_eq_add, dotProduct, Fintype.sum_sum_type, Symp.x_apply, Symp.z_apply,
    blk₁, blk₂, LinearMap.funLeft_apply, Sum.map_inl, Sum.map_inr]
  abel

theorem weight_blk₁_le (v : Symp (ι ⊕ ι) F2) : Symp.weight (blk₁ v) ≤ Symp.weight v := by
  classical
  refine Finset.card_le_card_of_injOn Sum.inl (fun i hi => ?_) Sum.inl_injective.injOn
  simp only [Finset.mem_coe, Symp.mem_support] at hi ⊢
  exact hi

theorem weight_blk₂_le (v : Symp (ι ⊕ ι) F2) : Symp.weight (blk₂ v) ≤ Symp.weight v := by
  classical
  refine Finset.card_le_card_of_injOn Sum.inr (fun i hi => ?_) Sum.inr_injective.injOn
  simp only [Finset.mem_coe, Symp.mem_support] at hi ⊢
  exact hi

/-- A two-block target as a stabilizer space of the doubled code. -/
def pairHat (T₂ : Submodule F2 (Symp ι F2 × Symp ι F2)) : Submodule F2 (Symp (ι ⊕ ι) F2) :=
  T₂.comap (blk₁.prod blk₂)

omit [Fintype ι] in
theorem mem_pairHat {T₂ : Submodule F2 (Symp ι F2 × Symp ι F2)} {v : Symp (ι ⊕ ι) F2} :
    v ∈ pairHat T₂ ↔ (blk₁ v, blk₂ v) ∈ T₂ := Iff.rfl

/-- A two-block stabilizer state: a Lagrangian subspace for the sum of the forms of the blocks. -/
structure IsPairStateHat (T₂ : Submodule F2 (Symp ι F2 × Symp ι F2)) : Prop where
  iso : ∀ p ∈ T₂, ∀ q ∈ T₂, Symp.form p.1 q.1 + Symp.form p.2 q.2 = 0
  coiso : ∀ p : Symp ι F2 × Symp ι F2,
    (∀ q ∈ T₂, Symp.form q.1 p.1 + Symp.form q.2 p.2 = 0) → p ∈ T₂

/-- A two-block stabilizer state is a stabilizer state of the doubled code. -/
theorem isStateHat_pairHat {T₂ : Submodule F2 (Symp ι F2 × Symp ι F2)} (h : IsPairStateHat T₂) :
    IsStateHat (pairHat T₂) := by
  refine ⟨fun u hu v hv => ?_, fun v hv => mem_pairHat.2 (h.coiso _ fun q hq => ?_)⟩
  · rw [form_blk]
    exact h.iso (blk₁ v, blk₂ v) (mem_pairHat.1 hv) (blk₁ u, blk₂ u) (mem_pairHat.1 hu)
  · have hmem : unblk q.1 q.2 ∈ pairHat T₂ := by
      rw [mem_pairHat, blk₁_unblk, blk₂_unblk]
      exact hq
    have := hv _ hmem
    rwa [form_blk, blk₁_unblk, blk₂_unblk] at this

variable {Φ : Type*}

/-- A two-block preparation gadget from a preparation gadget of the doubled code. -/
def twoOfPrep (P : PrepGadget (ι ⊕ ι) Φ) : TwoPrepGadget ι Φ where
  out φ := (blk₁ (P.out φ), blk₂ (P.out φ))
  faults := P.faults

/-- A doubled-code preparation with frames at most `s` errors away from a two-block target of
normalizer pairs gives a two-block preparation with PPP and PCP. -/
theorem twoOfPrep_isPPP_isPCP {V : Submodule F2 (Symp ι F2)}
    {T₂ : Submodule F2 (Symp ι F2 × Symp ι F2)}
    (hN : ∀ p ∈ T₂, p.1 ∈ Symp.dual V ∧ p.2 ∈ Symp.dual V) (P : PrepGadget (ι ⊕ ι) Φ) {t : ℕ}
    (h : ∀ φ, P.faults φ ≤ t → Decodes (pairHat T₂) (P.faults φ) (P.out φ) 0) :
    (twoOfPrep P).IsPPP V t ∧ (twoOfPrep P).IsPCP T₂ t := by
  refine ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩
  · obtain ⟨f, hf, hm⟩ := h φ hφ
    rw [add_zero, mem_pairHat, map_add, map_add] at hm
    have hNm := hN _ hm
    exact ⟨⟨blk₁ f, (weight_blk₁_le f).trans hf, hNm.1⟩,
      ⟨blk₂ f, (weight_blk₂_le f).trans hf, hNm.2⟩⟩
  · obtain ⟨f, hf, hm⟩ := h φ hφ
    rw [add_zero, mem_pairHat, map_add, map_add] at hm
    exact ⟨blk₁ f, blk₂ f, ((weight_blk₁_le f).trans hf).trans hφ,
      ((weight_blk₂_le f).trans hf).trans hφ, hm⟩

end Doubled

/-! ### Standard Shor-verified preparation -/

section StdPrep

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The branch type of the standard Shor-verified preparation on the qubits `κ`. -/
abbrev StdPrepFaults (κ : Type*) [Fintype κ] : Type _ :=
  Symp κ F2 × ShorFaults κ (fun _ => Symp κ F2 × CatFaults κ)

/-- **The standard Shor-verified preparation** of the stabilizer state `T` (Theorem 13.1): an
arbitrary encoder (an ideal encoder followed by arbitrary errors), then Shor EC for a generating
family of `T` with cat-state measurements, the minimum-weight decoder and `(t + 1)²` rounds. -/
noncomputable def stdShorPrep (T : Submodule F2 (Symp κ F2)) (t : ℕ) :
    PrepGadget κ (StdPrepFaults κ) :=
  shorPrep (PrepGadget.idealWithError κ)
    (fun j => (CatCircuit.full ((exists_generators T).choose_spec.choose j)).gadget
      (PrepGadget.idealWithError κ))
    (exists_generators T).choose
    (minWeightSympDecoder fun j : Fin (exists_generators T).choose =>
      (exists_generators T).choose_spec.choose j) t ((t + 1) * (t + 1))

/-- The standard Shor-verified preparation of a stabilizer state is at most as many errors away
from it as it has faults. -/
theorem stdShorPrep_decodes {T : Submodule F2 (Symp κ F2)} (hT : IsStateHat T) (t : ℕ)
    (φ : StdPrepFaults κ) (hφ : (stdShorPrep T t).faults φ ≤ t) :
    Decodes T ((stdShorPrep T t).faults φ) ((stdShorPrep T t).out φ) 0 := by
  set m := (exists_generators T).choose
  set M := (exists_generators T).choose_spec.choose
  have hM : Submodule.span F2 (Set.range fun j : Fin m => M j) = T :=
    (exists_generators T).choose_spec.choose_spec
  have hG : ∀ j, ((CatCircuit.full (M j)).gadget (PrepGadget.idealWithError κ)).IsMeasStep
      (M j) t := fun j => by
    have h := (CatCircuit.full (M j)).gadget_isMeasStep (Gc := PrepGadget.idealWithError κ)
      (t := t) (fun φ _ => PrepGadget.idealWithError_decodes _ φ)
    rwa [CatCircuit.full_pauli] at h
  have hφ' : (PrepGadget.idealWithError κ).faults φ.1 +
      (shorEC (fun j => (CatCircuit.full (M j)).gadget (PrepGadget.idealWithError κ)) m
        (minWeightSympDecoder fun j : Fin m => M j) t ((t + 1) * (t + 1))).faults φ.2 ≤ t := hφ
  exact (shorPrep_decodes hT hM le_rfl hG (isSympDecoder_minWeightSympDecoder _ t) _ φ
    (by omega)).mono (Nat.le_add_left _ _)

theorem stdShorPrep_isPPP_isPCP {T V : Submodule F2 (Symp κ F2)} (hT : IsStateHat T)
    (hTV : T ≤ Symp.dual V) (t : ℕ) :
    (stdShorPrep T t).IsPPP V t ∧ (stdShorPrep T t).IsPCP T t :=
  ⟨fun φ hφ => passesFilter_of_decodes hTV (stdShorPrep_decodes hT t φ hφ),
    fun φ hφ => (stdShorPrep_decodes hT t φ hφ).mono hφ⟩

end StdPrep

/-! ### Theorem 13.2 for every logical Clifford gate -/

section CliffordGadget

variable {ι lam : Type*} [Fintype ι] [Fintype lam] [DecidableEq lam]
  {S : StabCode ι} (L : S.LogicalFrame lam)

/-- **`(I ⊗ C̄)|Φ̄⟩` is a stabilizer state of the doubled code** for every logical Clifford gate `C`
of every stabilizer code. -/
theorem isPairStateHat_bellHatMap_cliffordAction (C : Clifford lam) :
    IsPairStateHat (bellHatMap S.hat (cliffordAction L C)) := by
  set φ := Clifford.conjAut C
  have hiso : S.hat ≤ Symp.dual S.hat := S.hat_le_dual
  refine ⟨fun p hp q hq => ?_, fun p hp => ?_⟩
  · -- isotropic
    obtain ⟨hp₁, hp₂, hp₁₂⟩ := hp
    obtain ⟨hq₁, hq₂, hq₁₂⟩ := hq
    rw [form_eq_form_logCoords L hp₁ hq₁, form_eq_form_logCoords L hp₂ hq₂]
    have hcp : logCoords L p.2 = φ.sympImage (logCoords L p.1) := by
      have h := congrArg (logCoords L) (show p.2 = (cliffordAction L C p.1 + p.2) +
        cliffordAction L C p.1 by f2_abel)
      rwa [map_add, logCoords_eq_zero L hp₁₂, zero_add, cliffordAction, logicalAction_apply,
        logCoords_logLift] at h
    have hcq : logCoords L q.2 = φ.sympImage (logCoords L q.1) := by
      have h := congrArg (logCoords L) (show q.2 = (cliffordAction L C q.1 + q.2) +
        cliffordAction L C q.1 by f2_abel)
      rwa [map_add, logCoords_eq_zero L hq₁₂, zero_add, cliffordAction, logicalAction_apply,
        logCoords_logLift] at h
    rw [hcp, hcq, form_sympImage, f2_add_self]
  · -- coisotropic
    have hp₁ : p.1 ∈ Symp.dual S.hat := fun v hv => by
      have := hp (v, 0) ⟨hiso hv, (Symp.dual S.hat).zero_mem, by
        rw [add_zero]; exact (isFrameAction_cliffordAction L C).map_mem v hv⟩
      simpa using this
    have hp₂ : p.2 ∈ Symp.dual S.hat := fun v hv => by
      have := hp (0, v) ⟨(Symp.dual S.hat).zero_mem, hiso hv, by rw [map_zero, zero_add]; exact hv⟩
      simpa using this
    refine ⟨hp₁, hp₂, ?_⟩
    have hkey : logCoords L p.1 + (φ⁻¹).sympImage (logCoords L p.2) = 0 := by
      refine Symp.form_nondegenerate.1 _ fun a => ?_
      have hmem :
          (logLift L a, logLift L (φ.sympImage a)) ∈ bellHatMap S.hat (cliffordAction L C) :=
        ⟨logLift_mem_dual L a, logLift_mem_dual L _, by
          rw [cliffordAction, logicalAction_apply, logCoords_logLift, f2_add_self]
          exact S.hat.zero_mem⟩
      have h := hp _ hmem
      rw [Symp.form_comm (logLift L a), Symp.form_comm (logLift L (φ.sympImage a)),
        form_eq_form_logCoords L hp₁ (logLift_mem_dual L a),
        form_eq_form_logCoords L hp₂ (logLift_mem_dual L _), logCoords_logLift,
        logCoords_logLift] at h
      rw [map_add, LinearMap.add_apply]
      have h2 : Symp.form (logCoords L p.2) (φ.sympImage a) =
          Symp.form ((φ⁻¹).sympImage (logCoords L p.2)) a := by
        conv_lhs => rw [← sympImage_apply_inv φ (logCoords L p.2)]
        rw [form_sympImage]
      rw [← h2]
      exact h
    have hσ : φ.sympImage (logCoords L p.1) = logCoords L p.2 := by
      have h := congrArg φ.sympImage hkey
      rwa [map_add, sympImage_apply_inv, map_zero, add_eq_zero_iff_eq_neg, F2.module_neg_eq] at h
    have h := add_logLift_mem L hp₂
    rw [cliffordAction, logicalAction_apply]
    change logLift L (φ.sympImage (logCoords L p.1)) + p.2 ∈ S.hat
    rw [hσ, add_comm]
    exact h

/-- The teleportation gadget for the logical Clifford gate `C` with a Shor-verified ancilla. -/
noncomputable def cliffordGadget [DecidableEq ι] (t : ℕ) (C : Clifford lam) :
    GateGadget ι (TeleportFaults S.hat (StdPrepFaults (ι ⊕ ι))) :=
  cliffordTeleport S.hat (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
    (cliffordAction L C)
    (twoOfPrep (stdShorPrep (pairHat (bellHatMap S.hat (cliffordAction L C))) t))

/-- **Theorem 13.2.** For every stabilizer code of distance at least `2 t + 1` with a logical frame
and every logical Clifford gate `C`, gate teleportation through a Shor-verified ancilla
`(I ⊗ C̄)|Φ̄⟩` is a fault-tolerant gate gadget for `C`. -/
theorem cliffordGadget_isFTGate [DecidableEq ι] {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (C : Clifford lam) :
    (cliffordGadget L t C).IsFTGate S.hat t (cliffordAction L C) := by
  have hT := isStateHat_pairHat (isPairStateHat_bellHatMap_cliffordAction L C)
  obtain ⟨hP, hC⟩ := twoOfPrep_isPPP_isPCP (V := S.hat)
    (T₂ := bellHatMap S.hat (cliffordAction L C))
    (fun p hp => ⟨hp.1, hp.2.1⟩) _ (stdShorPrep_decodes hT t)
  exact cliffordTeleport_isFTGate S.hat_le_dual (span_range_subtype_val S.hat)
    (StabCode.distGE_iff_frame.1 hd) (isSympDecoder_minWeightSympDecoder _ t)
    (isFrameAction_cliffordAction L C) hP hC

/-- The identity gate acts on the Bell pair as the identity: the ancilla for `C = 1` is the
encoded Bell pair. -/
theorem bellHatMap_cliffordAction_one :
    bellHatMap S.hat (cliffordAction L 1) = bellHat S.hat := by
  ext p
  rw [mem_bellHatMap]
  change _ ↔ p.1 ∈ Symp.dual S.hat ∧ p.2 ∈ Symp.dual S.hat ∧ p.1 + p.2 ∈ S.hat
  refine and_congr_right fun hp₁ => and_congr_right fun _ => ?_
  have hid : cliffordAction L 1 p.1 = logLift L (logCoords L p.1) := by
    rw [cliffordAction, logicalAction_apply, map_one]
    rfl
  rw [hid]
  have h := add_logLift_mem L hp₁
  constructor
  · intro h'
    have : p.1 + p.2 =
        (p.1 + logLift L (logCoords L p.1)) + (logLift L (logCoords L p.1) + p.2) := by f2_abel
    rw [this]
    exact S.hat.add_mem h h'
  · intro h'
    have : logLift L (logCoords L p.1) + p.2 =
        (p.1 + logLift L (logCoords L p.1)) + (p.1 + p.2) := by f2_abel
    rw [this]
    exact S.hat.add_mem h h'

end CliffordGadget

/-! ### Definition 10.5 and Theorem 13.3 -/

section Protocol

variable {ι lam : Type} [Fintype ι] [Fintype lam] [DecidableEq lam]

/-- The logical `T` gate on the logical qubit `j`, as a unitary. -/
noncomputable def tUnitary (j : lam) : Matrix.unitaryGroup (lam → F2) ℂ :=
  ⟨Clifford.tGate j, Clifford.tGate_mem_unitaryGroup j⟩

/-- The logical gate set of the protocols below: every Clifford gate and the `T` gate on every
logical qubit. -/
noncomputable def logicalGates (lam : Type) [Fintype lam] [DecidableEq lam] :
    Set (Matrix.unitaryGroup (lam → F2) ℂ) :=
  (Clifford lam : Set (Matrix.unitaryGroup (lam → F2) ℂ)) ∪ Set.range tUnitary

/-- The gates `H`, `T`, `CNOT` generating the `Clifford + T` group lie in the logical gate set. -/
theorem cliffordTSubgroup_le_closure_logicalGates :
    Universality.cliffordTSubgroup lam ≤ Subgroup.closure (logicalGates lam) := by
  rw [Universality.cliffordTSubgroup, Subgroup.closure_le]
  rintro U ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨c, t, h, rfl⟩)
  · exact Subgroup.subset_closure (Or.inl (Clifford.hadamard_mem_clifford j))
  · exact Subgroup.subset_closure (Or.inr ⟨j, rfl⟩)
  · exact Subgroup.subset_closure (Or.inl (Clifford.cnot_mem_clifford' h))

open scoped Matrix.Norms.L2Operator in
/-- **The logical gate set is universal** (Section 13.2.3): every unitary of determinant one is
approximated to any accuracy by a product of logical Clifford gates and `T` gates. -/
theorem logicalGates_universal (U : Matrix.specialUnitaryGroup (lam → F2) ℂ) {ε : ℝ}
    (hε : 0 < ε) : ∃ W ∈ Subgroup.closure (logicalGates lam), ‖W.val - U.val‖ < ε := by
  obtain ⟨W, hW, -, hWU⟩ := Universality.exists_cliffordT_approx_specialUnitary U hε
  exact ⟨W, cliffordTSubgroup_le_closure_logicalGates hW, hWU⟩

/-- **Definition 10.5: a fault-tolerant protocol** for the stabilizer code `S` with logical frame
`L`, correcting `t` errors, in the Pauli-frame model. It consists of

* a preparation gadget for the encoded stabilizer state with stabilizer space `prepTarget`,
  satisfying PPP and PCP;
* a measurement gadget for a nontrivial logical Pauli operator `measOp`, satisfying the MCP;
* an error-correction gadget satisfying ECRP and ECCP;
* a storage gadget satisfying GPP and GCP for the identity;
* gate gadgets for a universal set of gates (`logicalGates_universal`): a gadget satisfying GPP
  and GCP for every logical Clifford gate, and, for the `T` gate on every logical qubit, the
  ingredients of magic-state injection: a preparation of the magic state `(I ⊗ T̄)|Φ̄⟩` with PPP and
  PCP in the `T`-conjugated frame and a decoder for the transversal Bell measurement; the
  correction gadgets are the Clifford gadgets (`FTProtocol.magic_correction_gadget`) and the
  injection is fault tolerant by `PauliFrame.magicTeleport`. -/
structure FTProtocol (S : StabCode ι) (L : S.LogicalFrame lam) (t : ℕ) where
  /-- Branches of the preparation gadget. -/
  Φp : Type
  /-- The preparation gadget. -/
  prep : PrepGadget ι Φp
  /-- The stabilizer space of the prepared logical state. -/
  prepTarget : Submodule F2 (Symp ι F2)
  prepTarget_isStateHat : IsStateHat prepTarget
  hat_le_prepTarget : S.hat ≤ prepTarget
  prepTarget_le_dual : prepTarget ≤ Symp.dual S.hat
  prep_ppp : prep.IsPPP S.hat t
  prep_pcp : prep.IsPCP prepTarget t
  /-- The measured logical Pauli operator. -/
  measOp : Symp ι F2
  measOp_mem : measOp ∈ Symp.dual S.hat
  measOp_notMem : measOp ∉ S.hat
  /-- Branches of the measurement gadget. -/
  Φm : Type
  /-- The measurement gadget; its randomness is the ideal record `ρ₀ ∈ N(S)`. -/
  meas : MeasGadget ι (Symp.dual S.hat) Φm F2
  meas_mcp : meas.IsMCP S.hat t fun ρ₀ l => Symp.form ((ρ₀ : Symp ι F2) + l) measOp
  /-- Branches of the error-correction gadget. -/
  Φe : Type
  /-- The error-correction gadget. -/
  ec : ECGadget ι Φe
  ec_ftec : ec.IsFTEC S.hat t
  /-- Branches of the storage gadget. -/
  Φs : Type
  /-- The storage gadget. -/
  storage : GateGadget ι Φs
  storage_ft : storage.IsFTGate S.hat t id
  /-- Branches of the Clifford gate gadgets. -/
  Φc : Type
  /-- The gate gadget of every logical Clifford gate. -/
  clifford : Clifford lam → GateGadget ι Φc
  clifford_ft : ∀ C, (clifford C).IsFTGate S.hat t (cliffordAction L C)
  /-- Branches of the magic-state preparations. -/
  Φμ : Type
  /-- The preparation of the magic state `(I ⊗ T̄_j)|Φ̄⟩`, described in the `T̄_j`-conjugated
  frame. -/
  magic : lam → TwoPrepGadget ι Φμ
  magic_ppp : ∀ j, (magic j).IsPPP S.hat t
  magic_pcp : ∀ j, (magic j).IsPCP (bellHat S.hat) t
  /-- The decoder of the transversal Bell measurement. -/
  bellDecoder : (S.hat → F2) → Symp ι F2
  bellDecoder_spec : IsSympDecoder (Subtype.val : S.hat → Symp ι F2) t bellDecoder

variable {S : StabCode ι} {L : S.LogicalFrame lam} {t : ℕ}

/-- **Every correction of `T` injection is a Clifford gate of the protocol** (Protocol 13.1 with
`T ∈ C_3`): for every Bell outcome `P` the correction `T̄ P̄ T̄†` is a logical Clifford gate, which
the protocol implements fault-tolerantly. -/
theorem FTProtocol.magic_correction_gadget (Pr : FTProtocol S L t) (j : lam) (P : Pauli lam) :
    ∃ C : Clifford lam, (C : Matrix.unitaryGroup (lam → F2) ℂ) =
        HierarchyTeleportation.teleportCorr (tUnitary j) P ∧
      (Pr.clifford C).IsFTGate S.hat t (cliffordAction L C) :=
  ⟨⟨_, HierarchyTeleportation.teleportCorr_mem_clifford (Clifford.tGate_mem_hierarchy_three j) P⟩,
    rfl, Pr.clifford_ft _⟩

/-- **Magic-state injection in a fault-tolerant protocol** (Theorem 13.3, the `T` gadget): with
the magic-state preparation and Bell decoder of the protocol and any of its Clifford gadgets as
correction, the frame part of `PauliFrame.magicTeleport` holds. -/
theorem FTProtocol.magic_injection [DecidableEq ι] (Pr : FTProtocol S L t)
    (hd : S.DistGE (2 * t + 1)) (j : lam)
    (C : Clifford lam) {r : ℕ} {e l : Symp ι F2} (hl : l ∈ Symp.dual S.hat)
    (hdec : Decodes S.hat r e l) (φb : Pr.Φμ) (g : BellFaults ι) (ρ₀ : Symp.dual S.hat) (ψ : Pr.Φc)
    (hrs : r + ((Pr.magic j).faults φb + g.count + (Pr.clifford C).faults ψ) ≤ t) :
    ∃ ℓ₁ ℓ₂ : Symp ι F2, ℓ₁ ∈ Symp.dual S.hat ∧ ℓ₁ + ℓ₂ ∈ S.hat ∧
      ((ρ₀ : Symp ι F2) + bellRecord e ((Pr.magic j).out φb).1 g +
          Pr.bellDecoder (syn Subtype.val ((ρ₀ : Symp ι F2) +
            bellRecord e ((Pr.magic j).out φb).1 g))) + ((ρ₀ : Symp ι F2) + l + ℓ₁) ∈ S.hat ∧
      Decodes S.hat ((Pr.magic j).faults φb) ((Pr.magic j).out φb).2 ℓ₂ ∧
      Decodes S.hat ((Pr.magic j).faults φb + (Pr.clifford C).faults ψ)
        ((Pr.clifford C).out ((Pr.magic j).out φb).2 ψ) (cliffordAction L C ℓ₂) :=
  magicTeleport S.hat_le_dual (span_range_subtype_val S.hat) (StabCode.distGE_iff_frame.1 hd)
    Pr.bellDecoder_spec (Pr.magic_ppp j) (Pr.magic_pcp j) (Pr.clifford_ft C)
    (isFrameAction_cliffordAction L C) hl hdec φb g ρ₀ ψ hrs

/-- **Theorem 13.3: every stabilizer code has a fault-tolerant protocol.** For every stabilizer
code of distance at least `2 t + 1` and every logical frame with at least one logical qubit there
is a fault-tolerant protocol for the universal gate set of all Clifford gates and `T`:
preparation of `|0̄…0̄⟩` by Shor verification (Theorem 13.1), Knill measurement of a logical `Z̄`
with a Shor-verified ancilla (Theorem 12.6), Shor error correction with cat-state measurements
(Theorem 12.3), transversal storage, Clifford gates by teleportation through Shor-verified
ancillas (Theorem 13.2), and `T` by magic-state injection with a Shor-verified magic state in the
`T̄`-conjugated frame (Lemma 13.5) and the minimum-weight decoder. -/
theorem exists_ftProtocol (S : StabCode ι) (L : S.LogicalFrame lam) [Nonempty lam] {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) : Nonempty (FTProtocol S L t) := by
  classical
  obtain ⟨j₀⟩ := (inferInstance : Nonempty lam)
  obtain ⟨m, M, hM⟩ := exists_generators S.hat
  have hZ := isStateHat_zeroLogHat L
  have hPrep := stdShorPrep_isPPP_isPCP hZ (zeroLogHat_le_dual L) t (V := S.hat)
  have hP : (L.zbar j₀).toSymp ∈ Symp.dual (zeroLogHat L) :=
    hZ.le_dual (zbar_mem_zeroLogHat L j₀)
  have hMeas : (knillMeas S.hat (Subtype.val : S.hat → Symp ι F2)
      (minWeightSympDecoder Subtype.val) (L.zbar j₀).toSymp
      (stdShorPrep (zeroLogHat L) t)).IsMCP S.hat t
        (fun ρ₀ l => Symp.form ((ρ₀ : Symp ι F2) + l) (L.zbar j₀).toSymp) :=
    knillMeas_isMCP S.hat_le_dual (span_range_subtype_val S.hat)
      (StabCode.distGE_iff_frame.1 hd) (isSympDecoder_minWeightSympDecoder _ t)
      (hat_le_zeroLogHat L) (zeroLogHat_le_dual L) hP hPrep.1 hPrep.2
  have hEC := shorEC_fullCat_isFTEC S hM hd
  have hBell := isStateHat_pairHat (isPairStateHat_bellHatMap_cliffordAction L 1)
  have hMagic := twoOfPrep_isPPP_isPCP (V := S.hat)
    (T₂ := bellHatMap S.hat (cliffordAction L 1)) (fun p hp => ⟨hp.1, hp.2.1⟩) _
    (stdShorPrep_decodes hBell t)
  have hMagicC : (twoOfPrep (stdShorPrep (pairHat (bellHatMap S.hat (cliffordAction L 1))) t)).IsPCP
      (bellHat S.hat) t := fun φ hφ => by
    obtain ⟨f₁, f₂, h₁, h₂, hm⟩ := hMagic.2 φ hφ
    exact ⟨f₁, f₂, h₁, h₂, (bellHatMap_cliffordAction_one L).le hm⟩
  refine ⟨⟨StdPrepFaults ι, stdShorPrep (zeroLogHat L) t, zeroLogHat L, hZ, hat_le_zeroLogHat L,
    zeroLogHat_le_dual L, hPrep.1, hPrep.2, (L.zbar j₀).toSymp,
    zeroLogHat_le_dual L (zbar_mem_zeroLogHat L j₀), zbar_notMem_hat L j₀,
    KnillMeasFaults ι (StdPrepFaults ι), knillMeas S.hat (Subtype.val : S.hat → Symp ι F2)
      (minWeightSympDecoder Subtype.val) (L.zbar j₀).toSymp (stdShorPrep (zeroLogHat L) t),
    ?_, ShorFaults ι (fun _ => Symp ι F2 × CatFaults ι),
    shorEC (fun j => (CatCircuit.full (M j)).gadget (PrepGadget.idealWithError ι)) m
      (minWeightSympDecoder fun j : Fin m => M j) t ((t + 1) * (t + 1)), ?_,
    Symp ι F2, storage ι, ?_, TeleportFaults S.hat (StdPrepFaults (ι ⊕ ι)), cliffordGadget L t,
    ?_, StdPrepFaults (ι ⊕ ι),
    fun _ => twoOfPrep (stdShorPrep (pairHat (bellHatMap S.hat (cliffordAction L 1))) t),
    ?_, ?_, minWeightSympDecoder Subtype.val, ?_⟩⟩
  · exact hMeas
  · exact hEC
  · exact storage_isFTGate S.hat t
  · exact cliffordGadget_isFTGate L hd
  · exact fun _ => hMagic.1
  · exact fun _ => hMagicC
  · exact isSympDecoder_minWeightSympDecoder _ t

end Protocol

end PauliFrame
