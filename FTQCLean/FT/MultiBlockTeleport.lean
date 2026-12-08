/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Located

/-!
# Clifford gates across several code blocks by gate teleportation

This file proves Gottesman's Theorem 13.2 for a logical Clifford gate acting on the encoded qubits
of `m` code blocks of an arbitrary stabilizer code, in the Pauli-frame model of
`FTQCLean.FT.FrameGadgets`. The gadget is Protocol 13.1 at the encoded level as in Figure 13.5:
a Shor-verified ancilla of `2 m` code blocks in the state `(I ⊗ Ū)|Φ̄⟩^{⊗ m}`, a transversal Bell
measurement of every data block with its partner ancilla block, and a transversal Pauli
correction `Ū P Ū†` on the other `m` ancilla blocks. For `m = 2` this is a two-block gate gadget
in the sense of `FTQCLean.FT.ExRec.MultiBlock` (`PauliFrame.PairGadget`), so every logical
two-block Clifford gate (for instance the logical `CNOT` between two blocks) has a fault-tolerant
gadget for *every* stabilizer code, CSS or not; this gives the multi-block protocol of
Theorem 13.3 for every stabilizer code (`PauliFrame.stdMBProtocol`) and one level of the
threshold theorem for its multi-block circuits.

## The model

* **Frames of `m` blocks.** A frame of `m` code blocks on the qubits `ι` is a frame on the
  qubits `Fin m × ι`; `PauliFrame.blkSlice b` extracts block `b` and `PauliFrame.blkGlue`
  assembles blocks. The stabilizer space of the `m` blocks is `PauliFrame.blockHat V m`
  (every block in `V`); its normalizer is that of the blocks (`PauliFrame.dual_blockHat`) and its
  distance is that of one block (`PauliFrame.distGE_blockHat`). A frame of the `m` blocks is at
  most `∑ b, r b` errors away from a logical frame when block `b` is at most `r b` errors away
  (`PauliFrame.decodes_blockHat`), and each block of a frame at most `s` errors away is at most
  `s` errors away (`PauliFrame.Decodes.toBlk`). These are the multi-block filters of
  Definitions 10.10 and 10.11: the GPP and GCP for `m` blocks bound the errors of every output
  block by the total number of input errors and faults.
* **Logical coordinates.** `PauliFrame.LogicalCoords V lam` packages the frame-level content of a
  logical frame: an additive lift of logical frames to the normalizer and the logical coordinates
  of normalizer elements, with the decomposition of Theorem 3.11 and the commutation relations.
  Every `StabCode.LogicalFrame` gives one (`PauliFrame.LogicalCoords.ofFrame`), and the `m`-block
  version is built blockwise (`PauliFrame.LogicalCoords.blocks`). A logical Clifford gate on the
  `m · k` logical qubits acts on frames by `PauliFrame.blockCliffordAction`.

## Main definitions

* `PauliFrame.blkSlice`, `PauliFrame.blkGlue`, `PauliFrame.blockHat`: frames of `m` blocks.
* `PauliFrame.LogicalCoords`, `PauliFrame.LogicalCoords.action`: logical coordinates and the
  frame action of a symplectic map of the logical frames.
* `PauliFrame.blockCliffordGadget`: the gadget of Figure 13.5 for `m` blocks.
* `PauliFrame.GateGadget.toPair`, `PauliFrame.pairActOf`: a gadget on two blocks as a
  `PairGadget`.
* `PauliFrame.pairCliffordGadget`: the two-block gadget of Figure 13.5.
* `PauliFrame.stdMBProtocol`: the multi-block protocol of Theorem 13.3 for every stabilizer code,
  with every logical two-block Clifford gate by teleportation.

## Main statements

* `PauliFrame.LogicalCoords.isPairStateHat_bellHatMap`: `(I ⊗ Ū)|Φ̄⟩` is a stabilizer state for
  every symplectic logical action (the general form of
  `PauliFrame.isPairStateHat_bellHatMap_cliffordAction`).
* `PauliFrame.blockCliffordGadget_isFTGate` (**Theorem 13.2 across `m` blocks**): for every
  stabilizer code of distance at least `2 t + 1`, every `m` and every logical Clifford gate `C` on
  the logical qubits of `m` blocks, the teleportation gadget with a Shor-verified `2 m`-block
  ancilla satisfies GPP and GCP.
* `PauliFrame.blockCliffordGadget_decodes`, `PauliFrame.blockCliffordGadget_passesFilter`: the
  same in `m`-block form: if block `b` of the input is at most `r b` errors away from its logical
  frame and `∑ b, r b + s ≤ t`, then every output block is at most `s₁ + s₃` errors away (ancilla
  and correction faults) from its block of the logical frame `C̄ l C̄†`.
* `PauliFrame.blockCliffordAction_lift`: the gadget implements `C`: it maps the frame of the
  logical Pauli `P` to that of `C P C†`.
* `PauliFrame.GateGadget.IsFTGate.toPair`, `PauliFrame.isPairFrameAction_pairActOf`: a
  fault-tolerant gadget on the two-block code is a fault-tolerant two-block gadget.
* `PauliFrame.pairCliffordGadget_isFTGate` (**Figure 13.5**): every logical two-block Clifford
  gate of every stabilizer code has a fault-tolerant two-block gadget; in particular the logical
  `CNOT` (`PauliFrame.pairCliffordGadget_cnot_isFTGate`).
* `PauliFrame.stdMBProtocol_statDist_out_le_thresholdRate` (**Theorem 13.3 with inter-block
  gates for every stabilizer code**, one level of the threshold theorem): for every circuit on `m`
  blocks of logical one-block and two-block Clifford gates with deterministic ideal outcomes.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Protocol 13.1, Figure 13.5, Theorems 13.2 and 13.3, Definitions 10.10 and 10.11.
-/

open Finset

namespace PauliFrame

/-! ### Frames of `m` code blocks -/

section Blocks

variable {m : ℕ} {ι : Type*}

/-- Block `b` of a frame of `m` code blocks. -/
def blkSlice (b : Fin m) : Symp (Fin m × ι) F2 →ₗ[F2] Symp ι F2 :=
  LinearMap.funLeft F2 F2 (Sum.map (Prod.mk b) (Prod.mk b))

theorem blkSlice_apply (b : Fin m) (v : Symp (Fin m × ι) F2) (s : ι ⊕ ι) :
    blkSlice b v s = v (Sum.map (Prod.mk b) (Prod.mk b) s) := rfl

/-- The frame of `m` blocks with the given blocks. -/
def blkGlue (u : Fin m → Symp ι F2) : Symp (Fin m × ι) F2 :=
  Sum.elim (fun p => u p.1 (Sum.inl p.2)) (fun p => u p.1 (Sum.inr p.2))

@[simp]
theorem blkSlice_blkGlue (u : Fin m → Symp ι F2) (b : Fin m) : blkSlice b (blkGlue u) = u b := by
  funext s
  rcases s with i | i <;> rfl

theorem blkGlue_blkSlice (v : Symp (Fin m × ι) F2) : blkGlue (fun b => blkSlice b v) = v := by
  funext s
  rcases s with ⟨b, i⟩ | ⟨b, i⟩ <;> rfl

theorem blk_ext {v w : Symp (Fin m × ι) F2} (h : ∀ b, blkSlice b v = blkSlice b w) : v = w := by
  rw [← blkGlue_blkSlice v, ← blkGlue_blkSlice w]
  exact congrArg blkGlue (funext h)

@[simp]
theorem blkGlue_zero : blkGlue (fun _ : Fin m => (0 : Symp ι F2)) = 0 := by
  funext s
  rcases s with ⟨b, i⟩ | ⟨b, i⟩ <;> rfl

theorem blkGlue_add (u u' : Fin m → Symp ι F2) :
    blkGlue (fun b => u b + u' b) = blkGlue u + blkGlue u' := by
  funext s
  rcases s with ⟨b, i⟩ | ⟨b, i⟩ <;> rfl

variable [Fintype ι]

/-- The symplectic form of `m` blocks is the sum of the forms of the blocks. -/
theorem form_eq_sum_blkSlice (v w : Symp (Fin m × ι) F2) :
    Symp.form v w = ∑ b, Symp.form (blkSlice b v) (blkSlice b w) := by
  simp only [Symp.form_eq_add, dotProduct, Fintype.sum_prod_type, Symp.x_apply, Symp.z_apply,
    blkSlice, LinearMap.funLeft_apply, Sum.map_inl, Sum.map_inr, Finset.sum_add_distrib]

/-- The weight of a frame of `m` blocks is the sum of the weights of the blocks. -/
theorem weight_eq_sum_blkSlice (v : Symp (Fin m × ι) F2) :
    Symp.weight v = ∑ b, Symp.weight (blkSlice b v) := by
  simp only [Symp.weight_eq_sum, Fintype.sum_prod_type]
  rfl

theorem weight_blkSlice_le (v : Symp (Fin m × ι) F2) (b : Fin m) :
    Symp.weight (blkSlice b v) ≤ Symp.weight v := by
  rw [weight_eq_sum_blkSlice v]
  exact Finset.single_le_sum (f := fun b => Symp.weight (blkSlice b v))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)

theorem weight_blkGlue (u : Fin m → Symp ι F2) :
    Symp.weight (blkGlue u) = ∑ b, Symp.weight (u b) := by
  rw [weight_eq_sum_blkSlice]
  simp

/-- The stabilizer space of `m` blocks of the code `V`: every block lies in `V`. -/
def blockHat (V : Submodule F2 (Symp ι F2)) (m : ℕ) : Submodule F2 (Symp (Fin m × ι) F2) where
  carrier := {v | ∀ b, blkSlice b v ∈ V}
  add_mem' {v w} hv hw b := by
    rw [map_add]
    exact V.add_mem (hv b) (hw b)
  zero_mem' b := by
    rw [map_zero]
    exact V.zero_mem
  smul_mem' c v hv b := by
    rw [map_smul]
    exact V.smul_mem c (hv b)

variable {V : Submodule F2 (Symp ι F2)}

omit [Fintype ι] in
theorem mem_blockHat {v : Symp (Fin m × ι) F2} : v ∈ blockHat V m ↔ ∀ b, blkSlice b v ∈ V :=
  Iff.rfl

omit [Fintype ι] in
theorem blkGlue_mem_blockHat {u : Fin m → Symp ι F2} : blkGlue u ∈ blockHat V m ↔ ∀ b, u b ∈ V := by
  simp only [mem_blockHat, blkSlice_blkGlue]

/-- **The normalizer of `m` blocks** consists of the frames whose blocks lie in the normalizer. -/
theorem dual_blockHat : Symp.dual (blockHat V m) = blockHat (Symp.dual V) m := by
  classical
  ext w
  constructor
  · intro hw b u hu
    have hmem : blkGlue (Pi.single b u) ∈ blockHat V m := by
      rw [blkGlue_mem_blockHat]
      intro b'
      by_cases h : b' = b
      · subst h
        simpa using hu
      · simp [h]
    have h := hw _ hmem
    rw [form_eq_sum_blkSlice, Finset.sum_eq_single b] at h
    · simpa using h
    · intro b' _ hb'
      simp [hb']
    · simp
  · intro hw v hv
    rw [form_eq_sum_blkSlice]
    exact Finset.sum_eq_zero fun b _ => hw b _ (hv b)

theorem blockHat_le_dual (hV : V ≤ Symp.dual V) : blockHat V m ≤ Symp.dual (blockHat V m) := by
  rw [dual_blockHat]
  exact fun v hv b => hV (hv b)

/-- **`m` blocks have the distance of one block.** -/
theorem distGE_blockHat {d : ℕ} (hd : DistGE V d) : DistGE (blockHat V m) d := by
  intro v hv hw b
  rw [dual_blockHat] at hv
  exact hd _ (hv b) (lt_of_le_of_lt (weight_blkSlice_le v b) hw)

/-- Each block of a frame at most `s` errors away from a logical frame of the `m` blocks is at
most `s` errors away from its block of the logical frame. -/
theorem Decodes.toBlk {s : ℕ} {e l : Symp (Fin m × ι) F2} (h : Decodes (blockHat V m) s e l)
    (b : Fin m) : Decodes V s (blkSlice b e) (blkSlice b l) := by
  obtain ⟨f, hf, hm⟩ := h
  refine ⟨blkSlice b f, (weight_blkSlice_le f b).trans hf, ?_⟩
  have := hm b
  rwa [map_add, map_add] at this

/-- If block `b` is at most `r b` errors away from its logical frame, the `m` blocks are at most
`∑ b, r b` errors away from the logical frame. -/
theorem decodes_blockHat {r : Fin m → ℕ} {e l : Symp (Fin m × ι) F2}
    (h : ∀ b, Decodes V (r b) (blkSlice b e) (blkSlice b l)) :
    Decodes (blockHat V m) (∑ b, r b) e l := by
  choose f hf hm using h
  refine ⟨blkGlue f, ?_, fun b => ?_⟩
  · rw [weight_blkGlue]
    exact Finset.sum_le_sum fun b _ => hf b
  · rw [map_add, map_add, blkSlice_blkGlue]
    exact hm b

theorem PassesFilter.toBlk {s : ℕ} {e : Symp (Fin m × ι) F2}
    (h : PassesFilter (blockHat V m) s e) (b : Fin m) : PassesFilter V s (blkSlice b e) := by
  obtain ⟨f, hf, hm⟩ := h
  rw [dual_blockHat] at hm
  refine ⟨blkSlice b f, (weight_blkSlice_le f b).trans hf, ?_⟩
  have := hm b
  rwa [map_add] at this

theorem passesFilter_blockHat {r : Fin m → ℕ} {e : Symp (Fin m × ι) F2}
    (h : ∀ b, PassesFilter V (r b) (blkSlice b e)) : PassesFilter (blockHat V m) (∑ b, r b) e := by
  choose f hf hm using h
  refine ⟨blkGlue f, ?_, ?_⟩
  · rw [weight_blkGlue]
    exact Finset.sum_le_sum fun b _ => hf b
  · rw [dual_blockHat]
    intro b
    rw [map_add, blkSlice_blkGlue]
    exact hm b

end Blocks

/-! ### Logical coordinates -/

section LogicalCoords

variable {ι lam : Type*} [Fintype ι] [Fintype lam]

/-- **Logical coordinates of a code at the level of frames** (Gottesman, Theorem 3.11): an
additive lift of the frames of the logical qubits `lam` to the normalizer, and the logical
coordinates of frames, such that every normalizer element is the lift of its coordinates up to
the stabilizer, stabilizers have no coordinates, and the lift keeps the commutation relations. -/
structure LogicalCoords (V : Submodule F2 (Symp ι F2)) (lam : Type*) [Fintype lam] where
  /-- The frame of the logical Pauli operator with symplectic vector `a`. -/
  lift : Symp lam F2 →+ Symp ι F2
  /-- The logical coordinates of a frame. -/
  coords : Symp ι F2 →+ Symp lam F2
  lift_mem_dual : ∀ a, lift a ∈ Symp.dual V
  coords_lift : ∀ a, coords (lift a) = a
  coords_eq_zero : ∀ v ∈ V, coords v = 0
  add_lift_mem : ∀ n ∈ Symp.dual V, n + lift (coords n) ∈ V
  form_lift : ∀ a b, Symp.form (lift a) (lift b) = Symp.form a b

/-- The logical coordinates of a logical frame of a stabilizer code. -/
noncomputable def LogicalCoords.ofFrame [DecidableEq lam] {S : StabCode ι}
    (L : S.LogicalFrame lam) : LogicalCoords S.hat lam :=
  ⟨logLift L, logCoords L, logLift_mem_dual L, logCoords_logLift L,
    fun _ hv => logCoords_eq_zero L hv, fun _ hn => add_logLift_mem L hn, form_logLift L⟩

variable {V : Submodule F2 (Symp ι F2)} (Λ : LogicalCoords V lam)

/-- On the normalizer the symplectic form is that of the logical coordinates. -/
theorem LogicalCoords.form_eq (hV : V ≤ Symp.dual V) {p q : Symp ι F2} (hp : p ∈ Symp.dual V)
    (hq : q ∈ Symp.dual V) : Symp.form p q = Symp.form (Λ.coords p) (Λ.coords q) := by
  have hu := Λ.add_lift_mem p hp
  have hu' := Λ.add_lift_mem q hq
  have hl := Λ.lift_mem_dual (Λ.coords p)
  have hl' := Λ.lift_mem_dual (Λ.coords q)
  have hc : ∀ x y : Symp ι F2, x + y + y = x := fun x y => by f2_abel
  have e : Symp.form p q = Symp.form ((p + Λ.lift (Λ.coords p)) + Λ.lift (Λ.coords p))
      ((q + Λ.lift (Λ.coords q)) + Λ.lift (Λ.coords q)) := by rw [hc, hc]
  rw [e]
  generalize p + Λ.lift (Λ.coords p) = u at hu ⊢
  generalize q + Λ.lift (Λ.coords q) = u' at hu' ⊢
  simp only [map_add, LinearMap.add_apply]
  rw [hV hu' _ hu, hl' _ hu, Symp.form_comm (Λ.lift (Λ.coords p)), hl _ hu', Λ.form_lift]
  simp

/-- The frame action of a map `σ` of the logical frames: take the logical coordinates, apply `σ`
and lift. -/
def LogicalCoords.action (σ : Symp lam F2 →+ Symp lam F2) : Symp ι F2 →+ Symp ι F2 :=
  Λ.lift.comp (σ.comp Λ.coords)

theorem LogicalCoords.action_apply (σ : Symp lam F2 →+ Symp lam F2) (v : Symp ι F2) :
    Λ.action σ v = Λ.lift (σ (Λ.coords v)) := rfl

theorem LogicalCoords.action_lift (σ : Symp lam F2 →+ Symp lam F2) (a : Symp lam F2) :
    Λ.action σ (Λ.lift a) = Λ.lift (σ a) := by
  rw [Λ.action_apply, Λ.coords_lift]

theorem LogicalCoords.isFrameAction_action (σ : Symp lam F2 →+ Symp lam F2) :
    IsFrameAction V (Λ.action σ) := by
  refine ⟨fun v hv => ?_, fun _ _ => Λ.lift_mem_dual _⟩
  rw [Λ.action_apply, Λ.coords_eq_zero v hv, map_zero, map_zero]
  exact V.zero_mem

/-- **`(I ⊗ Ū)|Φ̄⟩` is a stabilizer state** for every logical operation `Ū` whose action on the
logical frames is symplectic (keeps the commutation relations) and surjective: its stabilizer
space `bellHatMap V w` is Lagrangian for the sum of the forms of the two halves. -/
theorem LogicalCoords.isPairStateHat_bellHatMap (hV : V ≤ Symp.dual V)
    {σ σ' : Symp lam F2 →+ Symp lam F2} (hσ : ∀ a b, Symp.form (σ a) (σ b) = Symp.form a b)
    (hσσ' : ∀ a, σ (σ' a) = a) : IsPairStateHat (bellHatMap V (Λ.action σ)) := by
  have hw := Λ.isFrameAction_action σ
  refine ⟨fun p hp q hq => ?_, fun p hp => ?_⟩
  · obtain ⟨hp₁, hp₂, hp₁₂⟩ := hp
    obtain ⟨hq₁, hq₂, hq₁₂⟩ := hq
    rw [Λ.form_eq hV hp₁ hq₁, Λ.form_eq hV hp₂ hq₂]
    have hcp : Λ.coords p.2 = σ (Λ.coords p.1) := by
      have h := congrArg Λ.coords
        (show p.2 = (Λ.action σ p.1 + p.2) + Λ.action σ p.1 by f2_abel)
      rwa [map_add, Λ.coords_eq_zero _ hp₁₂, zero_add, Λ.action_apply, Λ.coords_lift] at h
    have hcq : Λ.coords q.2 = σ (Λ.coords q.1) := by
      have h := congrArg Λ.coords
        (show q.2 = (Λ.action σ q.1 + q.2) + Λ.action σ q.1 by f2_abel)
      rwa [map_add, Λ.coords_eq_zero _ hq₁₂, zero_add, Λ.action_apply, Λ.coords_lift] at h
    rw [hcp, hcq, hσ, f2_add_self]
  · have hp₁ : p.1 ∈ Symp.dual V := fun v hv => by
      have := hp (v, 0) ⟨hV hv, (Symp.dual V).zero_mem, by
        rw [add_zero]; exact hw.map_mem v hv⟩
      simpa using this
    have hp₂ : p.2 ∈ Symp.dual V := fun v hv => by
      have := hp (0, v) ⟨(Symp.dual V).zero_mem, hV hv, by rw [map_zero, zero_add]; exact hv⟩
      simpa using this
    refine ⟨hp₁, hp₂, ?_⟩
    have hkey : Λ.coords p.1 + σ' (Λ.coords p.2) = 0 := by
      refine Symp.form_nondegenerate.1 _ fun a => ?_
      have hmem : (Λ.lift a, Λ.lift (σ a)) ∈ bellHatMap V (Λ.action σ) :=
        ⟨Λ.lift_mem_dual a, Λ.lift_mem_dual _, by
          rw [Λ.action_lift, f2_add_self]
          exact V.zero_mem⟩
      have h := hp _ hmem
      rw [Symp.form_comm (Λ.lift a), Symp.form_comm (Λ.lift (σ a)),
        Λ.form_eq hV hp₁ (Λ.lift_mem_dual a), Λ.form_eq hV hp₂ (Λ.lift_mem_dual _),
        Λ.coords_lift, Λ.coords_lift] at h
      rw [map_add, LinearMap.add_apply]
      have h2 : Symp.form (Λ.coords p.2) (σ a) = Symp.form (σ' (Λ.coords p.2)) a := by
        conv_lhs => rw [← hσσ' (Λ.coords p.2)]
        rw [hσ]
      rw [← h2]
      exact h
    have hσp : σ (Λ.coords p.1) = Λ.coords p.2 := by
      have h := congrArg σ hkey
      rwa [map_add, hσσ', map_zero, add_eq_zero_iff_eq_neg, f2_neg] at h
    have h := Λ.add_lift_mem _ hp₂
    rw [Λ.action_apply, hσp, add_comm]
    exact h

/-- **Logical coordinates of `m` blocks**, block by block. -/
def LogicalCoords.blocks (m : ℕ) : LogicalCoords (blockHat V m) (Fin m × lam) where
  lift :=
    { toFun := fun a => blkGlue fun b => Λ.lift (blkSlice b a)
      map_zero' := by simp
      map_add' := fun a a' => by simp only [map_add]; exact blkGlue_add _ _ }
  coords :=
    { toFun := fun v => blkGlue fun b => Λ.coords (blkSlice b v)
      map_zero' := by simp
      map_add' := fun v v' => by simp only [map_add]; exact blkGlue_add _ _ }
  lift_mem_dual a := by
    rw [dual_blockHat]
    intro b
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, blkSlice_blkGlue]
    exact Λ.lift_mem_dual _
  coords_lift a := blk_ext fun b => by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, blkSlice_blkGlue, Λ.coords_lift]
  coords_eq_zero v hv := blk_ext fun b => by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, blkSlice_blkGlue, Λ.coords_eq_zero _ (hv b),
      map_zero]
  add_lift_mem n hn b := by
    rw [dual_blockHat] at hn
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, blkSlice_blkGlue]
    exact Λ.add_lift_mem _ (hn b)
  form_lift a a' := by
    rw [form_eq_sum_blkSlice, form_eq_sum_blkSlice]
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, blkSlice_blkGlue, Λ.form_lift]

theorem LogicalCoords.blkSlice_blocks_lift (m : ℕ) (a : Symp (Fin m × lam) F2) (b : Fin m) :
    blkSlice b ((Λ.blocks m).lift a) = Λ.lift (blkSlice b a) :=
  blkSlice_blkGlue (fun b => Λ.lift (blkSlice b a)) b

theorem LogicalCoords.blkSlice_blocks_coords (m : ℕ) (v : Symp (Fin m × ι) F2) (b : Fin m) :
    blkSlice b ((Λ.blocks m).coords v) = Λ.coords (blkSlice b v) :=
  blkSlice_blkGlue (fun b => Λ.coords (blkSlice b v)) b

end LogicalCoords

/-! ### Theorem 13.2 across `m` code blocks -/

section BlockClifford

variable {ι lam : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {S : StabCode ι} (L : S.LogicalFrame lam)

/-- **The frame action of a logical Clifford gate `C` on the logical qubits of `m` blocks**
(Gottesman, Theorem 13.2, "if `U` is intended to interact qubits encoded in `m` separate blocks"):
`C` acts on the `m · k` logical qubits `Fin m × lam`. -/
noncomputable def blockCliffordAction (m : ℕ) (C : Clifford (Fin m × lam)) :
    Symp (Fin m × ι) F2 →+ Symp (Fin m × ι) F2 :=
  ((LogicalCoords.ofFrame L).blocks m).action (Clifford.conjAut C).sympImage

omit [DecidableEq ι] in
theorem isFrameAction_blockCliffordAction (m : ℕ) (C : Clifford (Fin m × lam)) :
    IsFrameAction (blockHat S.hat m) (blockCliffordAction L m C) :=
  ((LogicalCoords.ofFrame L).blocks m).isFrameAction_action _

omit [DecidableEq ι] in
/-- **The gadget implements `C`**: it maps the frame of the logical Pauli operator `P` of the `m`
blocks to the frame of `C P C†`. -/
theorem blockCliffordAction_lift (m : ℕ) (C : Clifford (Fin m × lam)) (P : Pauli (Fin m × lam)) :
    blockCliffordAction L m C (((LogicalCoords.ofFrame L).blocks m).lift P.toSymp) =
      ((LogicalCoords.ofFrame L).blocks m).lift (Clifford.conjAut C P).toSymp := by
  rw [blockCliffordAction, LogicalCoords.action_lift, toSymp_pauliAut]

omit [DecidableEq ι] in
/-- Block `b` of the frame of a logical Pauli operator of the `m` blocks is the frame of the
logical operator of block `b` (`L.toHom` of the restriction of the logical Pauli to block `b`). -/
theorem blkSlice_blocks_lift_ofFrame (m : ℕ) (a : Symp (Fin m × lam) F2) (b : Fin m) :
    blkSlice b (((LogicalCoords.ofFrame L).blocks m).lift a) =
      (L.toHom (GenPauli.ofSymp (blkSlice b a) : Pauli lam)).toSymp := by
  rw [LogicalCoords.blkSlice_blocks_lift, toSymp_toHom, GenPauli.toSymp_ofSymp]
  rfl

omit [DecidableEq ι] in
/-- **The ancilla `(I ⊗ C̄)|Φ̄⟩^{⊗ m}` of Figure 13.5 is a stabilizer state** of the `2 m`
blocks. -/
theorem isPairStateHat_blockClifford (m : ℕ) (C : Clifford (Fin m × lam)) :
    IsPairStateHat (bellHatMap (blockHat S.hat m) (blockCliffordAction L m C)) :=
  ((LogicalCoords.ofFrame L).blocks m).isPairStateHat_bellHatMap (blockHat_le_dual S.hat_le_dual)
    (form_sympImage _) (sympImage_apply_inv _)

/-- **The gadget of Figure 13.5 for `m` blocks** (Theorem 13.2): a Shor-verified ancilla of `2 m`
blocks in the state `(I ⊗ C̄)|Φ̄⟩^{⊗ m}`, the transversal Bell measurement of every data block
with its partner ancilla block, decoding of the Bell record of the `m` blocks, and the transversal
correction `C̄ P̄ C̄†` on the other `m` ancilla blocks. -/
noncomputable def blockCliffordGadget (m t : ℕ) (C : Clifford (Fin m × lam)) :
    GateGadget (Fin m × ι)
      (TeleportFaults (blockHat S.hat m) (StdPrepFaults ((Fin m × ι) ⊕ (Fin m × ι)))) :=
  cliffordTeleport (blockHat S.hat m) (Subtype.val : blockHat S.hat m → Symp (Fin m × ι) F2)
    (minWeightSympDecoder Subtype.val) (blockCliffordAction L m C)
    (twoOfPrep (stdShorPrep (pairHat (bellHatMap (blockHat S.hat m) (blockCliffordAction L m C)))
      t))

variable {t : ℕ}

theorem blockClifford_anc_isPPP_isPCP (m : ℕ) (C : Clifford (Fin m × lam)) :
    (twoOfPrep (stdShorPrep (pairHat (bellHatMap (blockHat S.hat m) (blockCliffordAction L m C)))
      t)).IsPPP (blockHat S.hat m) t ∧
    (twoOfPrep (stdShorPrep (pairHat (bellHatMap (blockHat S.hat m) (blockCliffordAction L m C)))
      t)).IsPCP (bellHatMap (blockHat S.hat m) (blockCliffordAction L m C)) t :=
  twoOfPrep_isPPP_isPCP (V := blockHat S.hat m)
    (T₂ := bellHatMap (blockHat S.hat m) (blockCliffordAction L m C)) (fun _ hp => ⟨hp.1, hp.2.1⟩)
    _
    (stdShorPrep_decodes (isStateHat_pairHat (isPairStateHat_blockClifford L m C)) t)

/-- **Theorem 13.2 across `m` blocks.** For every stabilizer code of distance at least `2 t + 1`,
every `m` and every logical Clifford gate `C` on the logical qubits of `m` blocks, the
teleportation gadget of Figure 13.5 satisfies GPP and GCP on the `m` blocks. -/
theorem blockCliffordGadget_isFTGate (hd : S.DistGE (2 * t + 1)) (m : ℕ)
    (C : Clifford (Fin m × lam)) :
    (blockCliffordGadget L m t C).IsFTGate (blockHat S.hat m) t (blockCliffordAction L m C) :=
  cliffordTeleport_isFTGate (blockHat_le_dual S.hat_le_dual) (span_range_subtype_val _)
    (distGE_blockHat (StabCode.distGE_iff_frame.1 hd)) (isSympDecoder_minWeightSympDecoder _ t)
    (isFrameAction_blockCliffordAction L m C) (blockClifford_anc_isPPP_isPCP L m C).1
    (blockClifford_anc_isPPP_isPCP L m C).2

/-- **Theorem 13.2 across `m` blocks, the GCP in block form.** If block `b` of the input is at
most `r b` errors away from its logical frame `l_b`, and the input errors and the faults of the
gadget number at most `t` in total, then every output block is at most `s₁ + s₃` errors away
(the faults of the ancilla and of the correction; the input errors and the Bell-measurement
faults are corrected) from its block of the logical frame `C̄ l C̄†`. -/
theorem blockCliffordGadget_decodes (hd : S.DistGE (2 * t + 1)) (m : ℕ)
    (C : Clifford (Fin m × lam)) {r : Fin m → ℕ} {e l : Symp (Fin m × ι) F2}
    (φ : TeleportFaults (blockHat S.hat m) (StdPrepFaults ((Fin m × ι) ⊕ (Fin m × ι))))
    (hl : ∀ b, blkSlice b l ∈ Symp.dual S.hat)
    (hdec : ∀ b, Decodes S.hat (r b) (blkSlice b e) (blkSlice b l))
    (hrs : ∑ b, r b + (blockCliffordGadget L m t C).faults φ ≤ t) (b : Fin m) :
    Decodes S.hat ((stdShorPrep (pairHat (bellHatMap (blockHat S.hat m)
        (blockCliffordAction L m C))) t).faults φ.bell + Symp.weight φ.corr)
      (blkSlice b ((blockCliffordGadget L m t C).out e φ))
      (blkSlice b (blockCliffordAction L m C l)) := by
  have hl' : l ∈ Symp.dual (blockHat S.hat m) := by
    rw [dual_blockHat]
    exact hl
  exact (cliffordTeleport_decodes (blockHat_le_dual S.hat_le_dual) (span_range_subtype_val _)
    (distGE_blockHat (StabCode.distGE_iff_frame.1 hd)) (isSympDecoder_minWeightSympDecoder _ t)
    (isFrameAction_blockCliffordAction L m C) (blockClifford_anc_isPPP_isPCP L m C).1
    (blockClifford_anc_isPPP_isPCP L m C).2 φ hl' (decodes_blockHat hdec) hrs).toBlk b

/-- **Theorem 13.2 across `m` blocks, the GPP in block form.** Whatever the input, with at most `t`
faults every output block passes the `(s₁ + s₃)`-filter. -/
theorem blockCliffordGadget_passesFilter (hd : S.DistGE (2 * t + 1)) (m : ℕ)
    (C : Clifford (Fin m × lam)) (e : Symp (Fin m × ι) F2)
    (φ : TeleportFaults (blockHat S.hat m) (StdPrepFaults ((Fin m × ι) ⊕ (Fin m × ι))))
    (hφ : (blockCliffordGadget L m t C).faults φ ≤ t) (b : Fin m) :
    PassesFilter S.hat ((stdShorPrep (pairHat (bellHatMap (blockHat S.hat m)
        (blockCliffordAction L m C))) t).faults φ.bell + Symp.weight φ.corr)
      (blkSlice b ((blockCliffordGadget L m t C).out e φ)) :=
  (cliffordTeleport_passesFilter (blockHat_le_dual S.hat_le_dual) (span_range_subtype_val _)
    (distGE_blockHat (StabCode.distGE_iff_frame.1 hd)) (isSympDecoder_minWeightSympDecoder _ t)
    (isFrameAction_blockCliffordAction L m C) (blockClifford_anc_isPPP_isPCP L m C).1
    (blockClifford_anc_isPPP_isPCP L m C).2 e φ hφ).toBlk b

end BlockClifford

/-! ### Two-block gadgets: Figure 13.5 -/

section Pair

variable {ι : Type*} [Fintype ι] {Φ : Type*}

/-- The frame of two blocks with the given blocks. -/
def blkPair (u v : Symp ι F2) : Symp (Fin 2 × ι) F2 :=
  blkGlue ![u, v]

omit [Fintype ι] in
@[simp]
theorem blkSlice_zero_blkPair (u v : Symp ι F2) : blkSlice 0 (blkPair u v) = u := by
  simp [blkPair]

omit [Fintype ι] in
@[simp]
theorem blkSlice_one_blkPair (u v : Symp ι F2) : blkSlice 1 (blkPair u v) = v := by
  simp [blkPair]

omit [Fintype ι] in
theorem blkPair_add (u v u' v' : Symp ι F2) :
    blkPair (u + u') (v + v') = blkPair u v + blkPair u' v' :=
  blk_ext fun b => by fin_cases b <;> simp

omit [Fintype ι] in
theorem blkPair_zero : blkPair (0 : Symp ι F2) 0 = 0 :=
  blk_ext fun b => by fin_cases b <;> simp

/-- A gadget on the qubits of two code blocks as a two-block gate gadget. -/
def GateGadget.toPair (G : GateGadget (Fin 2 × ι) Φ) : PairGadget ι Φ where
  out e φ := (blkSlice 0 (G.out (blkPair e.1 e.2) φ), blkSlice 1 (G.out (blkPair e.1 e.2) φ))
  faults := G.faults

omit [Fintype ι] in
/-- A frame action on two blocks as an additive map on pairs of frames. -/
def pairActOf (w : Symp (Fin 2 × ι) F2 →+ Symp (Fin 2 × ι) F2) :
    Symp ι F2 × Symp ι F2 →+ Symp ι F2 × Symp ι F2 where
  toFun e := (blkSlice 0 (w (blkPair e.1 e.2)), blkSlice 1 (w (blkPair e.1 e.2)))
  map_zero' := by
    simp only [Prod.fst_zero, Prod.snd_zero, blkPair_zero, map_zero, Prod.mk_zero_zero]
  map_add' e e' := by
    simp only [Prod.fst_add, Prod.snd_add, blkPair_add, map_add, Prod.mk_add_mk]

variable {V : Submodule F2 (Symp ι F2)}

omit [Fintype ι] in
theorem blkPair_mem_blockHat {u v : Symp ι F2} (hu : u ∈ V) (hv : v ∈ V) :
    blkPair u v ∈ blockHat V 2 := fun b => by
  fin_cases b
  · simpa using hu
  · simpa using hv

/-- A frame action on the two-block code is a two-block frame action. -/
theorem isPairFrameAction_pairActOf {w : Symp (Fin 2 × ι) F2 →+ Symp (Fin 2 × ι) F2}
    (hw : IsFrameAction (blockHat V 2) w) : IsPairFrameAction V (pairActOf w) := by
  refine ⟨fun v h₁ h₂ => ?_, fun v h₁ h₂ => ?_⟩
  · have h := hw.map_mem _ (blkPair_mem_blockHat h₁ h₂)
    exact ⟨h 0, h 1⟩
  · have hmem : blkPair v.1 v.2 ∈ Symp.dual (blockHat V 2) := by
      rw [dual_blockHat]
      exact blkPair_mem_blockHat h₁ h₂
    have h := hw.map_dual _ hmem
    rw [dual_blockHat] at h
    exact ⟨h 0, h 1⟩

theorem decodes_blkPair {r₁ r₂ : ℕ} {e l : Symp ι F2 × Symp ι F2} (h₁ : Decodes V r₁ e.1 l.1)
    (h₂ : Decodes V r₂ e.2 l.2) :
    Decodes (blockHat V 2) (r₁ + r₂) (blkPair e.1 e.2) (blkPair l.1 l.2) := by
  have h := decodes_blockHat (V := V) (r := ![r₁, r₂]) (e := blkPair e.1 e.2)
    (l := blkPair l.1 l.2) fun b => by
      fin_cases b
      · simpa using h₁
      · simpa using h₂
  simpa [Fin.sum_univ_two] using h

theorem passesFilter_blkPair {r₁ r₂ : ℕ} {e : Symp ι F2 × Symp ι F2}
    (h₁ : PassesFilter V r₁ e.1) (h₂ : PassesFilter V r₂ e.2) :
    PassesFilter (blockHat V 2) (r₁ + r₂) (blkPair e.1 e.2) := by
  have h := passesFilter_blockHat (V := V) (r := ![r₁, r₂]) (e := blkPair e.1 e.2) fun b => by
    fin_cases b
    · simpa using h₁
    · simpa using h₂
  simpa [Fin.sum_univ_two] using h

/-- **A fault-tolerant gadget on the two-block code is a fault-tolerant two-block gadget**: GPP
and GCP on the qubits `Fin 2 × ι` give the two-block GPP and GCP of
`FTQCLean.FT.ExRec.MultiBlock`. -/
theorem GateGadget.IsFTGate.toPair {G : GateGadget (Fin 2 × ι) Φ} {t : ℕ}
    {w : Symp (Fin 2 × ι) F2 →+ Symp (Fin 2 × ι) F2} (hG : G.IsFTGate (blockHat V 2) t w) :
    G.toPair.IsFTGate V t (pairActOf w) := by
  refine ⟨fun r₁ r₂ e φ h₁ h₂ hrs => ?_, fun r₁ r₂ e l φ hl₁ hl₂ h₁ h₂ hrs => ?_⟩
  · have h := hG.gpp (r₁ + r₂) (blkPair e.1 e.2) φ (passesFilter_blkPair h₁ h₂) hrs
    exact ⟨h.toBlk 0, h.toBlk 1⟩
  · have hl : blkPair l.1 l.2 ∈ Symp.dual (blockHat V 2) := by
      rw [dual_blockHat]
      exact blkPair_mem_blockHat hl₁ hl₂
    have h := hG.gcp (r₁ + r₂) (blkPair e.1 e.2) (blkPair l.1 l.2) φ hl (decodes_blkPair h₁ h₂)
      hrs
    exact ⟨h.toBlk 0, h.toBlk 1⟩

end Pair

section PairClifford

variable {ι lam : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {S : StabCode ι} (L : S.LogicalFrame lam)

/-- **The two-block gadget of Figure 13.5** for a logical Clifford gate `C` on the logical qubits
of two blocks of any stabilizer code. -/
noncomputable def pairCliffordGadget (t : ℕ) (C : Clifford (Fin 2 × lam)) :
    PairGadget ι (TeleportFaults (blockHat S.hat 2) (StdPrepFaults ((Fin 2 × ι) ⊕ (Fin 2 × ι)))) :=
  (blockCliffordGadget L 2 t C).toPair

/-- The action of a logical two-block Clifford gate on pairs of frames. -/
noncomputable def pairCliffordAction (C : Clifford (Fin 2 × lam)) :
    Symp ι F2 × Symp ι F2 →+ Symp ι F2 × Symp ι F2 :=
  pairActOf (blockCliffordAction L 2 C)

omit [DecidableEq ι] in
theorem isPairFrameAction_pairCliffordAction (C : Clifford (Fin 2 × lam)) :
    IsPairFrameAction S.hat (pairCliffordAction L C) :=
  isPairFrameAction_pairActOf (isFrameAction_blockCliffordAction L 2 C)

/-- **Figure 13.5 (Theorem 13.2 for two blocks).** For every stabilizer code of distance at least
`2 t + 1` and every logical Clifford gate on the logical qubits of two blocks, the two-block
teleportation gadget satisfies the two-block GPP and GCP. -/
theorem pairCliffordGadget_isFTGate {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (C : Clifford (Fin 2 × lam)) :
    (pairCliffordGadget L t C).IsFTGate S.hat t (pairCliffordAction L C) :=
  (blockCliffordGadget_isFTGate L hd 2 C).toPair

/-- The logical `CNOT` from the logical qubit `j` of the first block to the logical qubit `j` of
the second block. -/
noncomputable def pairCNOT (j : lam) : Clifford (Fin 2 × lam) :=
  ⟨⟨Clifford.cnot ((0 : Fin 2), j) ((1 : Fin 2), j),
    Clifford.cnot_mem_unitaryGroup (by simp)⟩, GateTeleportation.cnot_mem_clifford (by simp)⟩

/-- **The logical `CNOT` between two blocks of every stabilizer code** has a fault-tolerant
two-block gadget (CSS or not; for CSS codes the transversal `CNOT` is an alternative,
`PauliFrame.transversalCNOT_isFTGate`). -/
theorem pairCliffordGadget_cnot_isFTGate {t : ℕ} (hd : S.DistGE (2 * t + 1)) (j : lam) :
    (pairCliffordGadget L t (pairCNOT j)).IsFTGate S.hat t (pairCliffordAction L (pairCNOT j)) :=
  pairCliffordGadget_isFTGate L hd _

end PairClifford

/-! ### Theorem 13.3 with two-block gates for every stabilizer code -/

section StdMB

variable {ι lam : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

omit [DecidableEq ι] in
/-- A bound on the number of generators of the ancilla states of all two-block Clifford gadgets:
the largest number of generators used by the Shor-verified preparation of `(I ⊗ Ū)|Φ̄⟩^{⊗ 2}`,
over all (finitely many) additive maps as frame actions. -/
noncomputable def pairGenBound (S : StabCode ι) : ℕ :=
  sSup (Set.range fun w : Symp (Fin 2 × ι) F2 →+ Symp (Fin 2 × ι) F2 =>
    stdGenCount (pairHat (bellHatMap (blockHat S.hat 2) w)))

omit [DecidableEq ι] in
theorem stdGenCount_le_pairGenBound (S : StabCode ι)
    (w : Symp (Fin 2 × ι) F2 →+ Symp (Fin 2 × ι) F2) :
    stdGenCount (pairHat (bellHatMap (blockHat S.hat 2) w)) ≤ pairGenBound S :=
  le_csSup (Set.finite_range _).bddAbove ⟨w, rfl⟩

/-- The locations of a gadget on two blocks are those of the gadget as a two-block gadget. -/
def GateGadget.toPairLocated {Φ Lg : Type} {G : GateGadget (Fin 2 × ι) Φ}
    (loc : Located G.faults Lg) : Located G.toPair.faults Lg :=
  ⟨loc.supp, loc.faults_le⟩

variable (S : StabCode ι) (L : S.LogicalFrame lam) {t : ℕ} (hd : S.DistGE (2 * t + 1)) (j₀ : lam)

/-- **The multi-block protocol of Theorem 13.3 for every stabilizer code**: the protocol of
Theorem 13.3 with its constructed locations for the preparation, measurement, EC and one-block
gates, and every logical two-block Clifford gate by teleportation (Figure 13.5) with its
constructed locations. -/
noncomputable def stdMBProtocol :
    MBProtocol ι S.hat t (FTProtocol.GateLabel lam) (Clifford (Fin 2 × lam))
      (StdLe ι ((t + 1) * (t + 1)) (ecGenCount S))
      (StdLp ι ((t + 1) * (t + 1)) (zeroGenCount L))
      (StdLm ι ((t + 1) * (t + 1)) (zeroGenCount L))
      (fun _ => StdLg ι ((t + 1) * (t + 1)) (cliffGenBound S))
      (fun _ => StdLg (Fin 2 × ι) ((t + 1) * (t + 1)) (pairGenBound S)) where
  toLocatedProtocol := (stdProtocol S L hd j₀).toLocated hd (stdLocations S L hd j₀)
  Φ₂ _ := TeleportFaults (blockHat S.hat 2) (StdPrepFaults ((Fin 2 × ι) ⊕ (Fin 2 × ι)))
  gate₂ C := pairCliffordGadget L t C
  act₂ C := pairCliffordAction L C
  act₂_frame C := isPairFrameAction_pairCliffordAction L C
  gate₂_ft C := pairCliffordGadget_isFTGate L hd C
  gate₂Loc C := GateGadget.toPairLocated (teleportLocated (blockHat S.hat 2) _ _ _
    (twoOfPrepLocated (stdShorPrepLocated _ t
      (stdGenCount_le_pairGenBound S (blockCliffordAction L 2 C)))))

/-- The size of the largest exRec of the multi-block protocol, two-block Clifford exRecs (four EC
gadgets and a two-block teleportation gadget) included. -/
noncomputable def stdMBExRecSize (t : ℕ) : ℕ :=
  max (stdExRecSize S L t)
    (4 * Fintype.card (StdLe ι ((t + 1) * (t + 1)) (ecGenCount S)) +
      Fintype.card (StdLg (Fin 2 × ι) ((t + 1) * (t + 1)) (pairGenBound S)))

omit [DecidableEq ι] in
set_option synthInstance.maxSize 2000 in
theorem exRecSizeLE_stdMB :
    MBProtocol.ExRecSizeLE (StdLe ι ((t + 1) * (t + 1)) (ecGenCount S))
      (StdLp ι ((t + 1) * (t + 1)) (zeroGenCount L))
      (StdLm ι ((t + 1) * (t + 1)) (zeroGenCount L))
      (fun _ : FTProtocol.GateLabel lam => StdLg ι ((t + 1) * (t + 1)) (cliffGenBound S))
      (fun _ : Clifford (Fin 2 × lam) => StdLg (Fin 2 × ι) ((t + 1) * (t + 1)) (pairGenBound S))
      (stdMBExRecSize S L t) := by
  obtain ⟨h1, h2, h3⟩ := exRecSizeLE_std S L t
  exact ⟨h1.trans (le_max_left _ _), fun g => (h2 g).trans (le_max_left _ _),
    fun _ => le_max_right _ _, h3.trans (le_max_left _ _)⟩

set_option synthInstance.maxSize 2000 in
/-- **One level of fault tolerance for multi-block circuits of any stabilizer code** (Theorem 13.3
with the two-block gadgets of Figure 13.5, and Theorem 14.6), in threshold form: for every
circuit on `m` blocks of logical one-block Clifford gates, waits and logical two-block Clifford
gates with deterministic ideal outcomes, the outcomes of `FT(C)` under adversarial local
stochastic noise of rate `p` are within `(2 m + n) * p_th * (p / p_th) ^ (t + 1)` of ideal, with
`p_th = c ^ (-1 / t)`, `c = A.choose (t + 1)` and `A = stdMBExRecSize`. -/
theorem stdMBProtocol_statDist_out_le_thresholdRate (ht : t ≠ 0) {m n : ℕ}
    (op : Fin n → MBGate m (FTProtocol.GateLabel lam) (Clifford (Fin 2 × lam)))
    (hdet : (stdMBProtocol S L hd j₀).IsDeterministic op) {I : Type*} [Fintype I] {p : ℝ}
    (hp : 0 ≤ p) (ν : AdvNoise ((stdMBProtocol S L hd j₀).ftCircuit op hdet) I)
    (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (pointDistOn 0) ≤ (2 * m + n) *
      (thresholdRate ((stdMBExRecSize S L t).choose (t + 1)) t *
        (p / thresholdRate ((stdMBExRecSize S L t).choose (t + 1)) t) ^ (t + 1)) :=
  (stdMBProtocol S L hd j₀).statDist_out_le_thresholdRate op hdet (exRecSizeLE_stdMB S L) ht
    ((t_add_one_le_stdExRecSize hd j₀).trans (le_max_left _ _)) hp ν hν

/-- Multi-block circuits of waits have deterministic ideal outcomes for the multi-block protocol
(the hypothesis of `stdMBProtocol_statDist_out_le_thresholdRate` is satisfiable). -/
theorem stdMBProtocol_isDeterministic_waits {m n : ℕ} (b : Fin n → Fin m) :
    (stdMBProtocol S L hd j₀).IsDeterministic
      (fun i => MBGate.one (none : FTProtocol.GateLabel lam) (b i)) := by
  refine MBProtocol.isDeterministic_of_opAct_eq_id _ _ (fun i => ?_) fun τ hτ =>
    (isStateHat_zeroLogHat L).le_dual (zbar_mem_zeroLogHat L j₀) τ hτ
  refine AddMonoidHom.ext fun s => funext fun b' => ?_
  change (if b' = b i then (AddMonoidHom.id _) (s (b i)) else s b') = s b'
  split_ifs with h
  · rw [h]
    rfl
  · rfl

end StdMB

end PauliFrame
