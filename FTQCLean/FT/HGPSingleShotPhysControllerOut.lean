/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotPhysController
import FTQCLean.FT.HGPSingleShotTeleportLaw

/-!
# The classical controller of the physical circuit

The physical circuit of one run of the single-shot engine (`SingleShotBlocks.Phys.Spec`,
Gottesman `arXiv:1310.2984v3`, §5 for the syndrome extraction, §6 for the teleported gates)
writes a record on its labels. This file defines the classical post-processing of that record
(`Spec.physOut`): the measured syndromes of the blocks that are not live are set to `0`, the
engine's decoder `decS` keeps the Pauli frame through the gate steps, every read-out block is
decoded by `decS₁`, and the decoded Bell records of the gates drive the Pauli frame of the
teleported gates (`SingleShotBlocks.TeleChain.frameRun`), which corrects the final read-outs.

The main statement `Spec.physOut_record` is the controller's correctness at the level of error
vectors: on the record of the circuit with a fault pattern `F` and tape `ω`, the controller
outputs `SingleShotCSS.teleOut` of the error vectors `Spec.errX F`, `Spec.errZ F` of the engine,
with the ideal Bell and final records read from the record of the fault-free circuit on the same
tape.

## Main definitions

* `SingleShotCirc.frameOfSyn`: the decoder's Pauli frame as a function of the measured syndromes.
* `SingleShotCirc.decOfRec`: the decoded outcome of a read-out block from the measured syndromes
  and the read-out bits.
* `Spec.synX`, `Spec.synZ`, `Spec.rawR`: the syndromes (masked to `0` on blocks that are not live)
  and the read-out bits of a record.
* `Spec.ctrlFrame`: the Pauli frame kept by the controller from the decoded Bell records.
* `Spec.physOut`: the controller.
* `Spec.physFrame`: the controller's frame on the output block of a gate right after the gate.
* `Spec.IdealRec`: the facts on the record of the fault-free circuit that the controller uses.

## Main statements

* `SingleShotCirc.decOfRec_eq`: the decoded outcome from the measured syndromes and an ideal
  read-out with zero syndrome plus the flips of the engine is the ideal read-out plus
  `SingleShotCirc.measDec`.
* `Spec.synX_record`, `Spec.synZ_record`: the controller's syndromes of the record are the
  engine's measured syndromes `measuredG` of the error vectors.
* `Spec.decX_record`, `Spec.decZ_record`, `Spec.bellDec_record`: the decoded outcomes and Bell
  records of the record are the ideal ones plus the engine's decoded outcomes.
* `Spec.physOut_record`: the controller's output is `SingleShotCSS.teleOut` of the error vectors.

**Scope restriction (live data blocks; final read-outs at the end):** the `Z`-sector syndromes of
a block that is not live vanish only when the data block of every gate is live when the gate
starts (`Spec.DataLive`): the engine's transposed gate step adds the first ancilla block of a gate
to its data block whether or not that block is live. The final read-outs are those at the last
round boundary of blocks live in the last round. These are the live-block conditions of the scope
restriction (frame reading; live blocks) of `docs/paper-gaps/gottesman_unencoding.tex`;
this file derives the frame reading of that restriction from the physical circuit, with the facts
on the fault-free record (`Spec.IdealRec`: zero syndromes on live blocks, zero syndrome of the
Bell and final read-outs) as hypotheses.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, §§5–6.
-/

open Finset Matrix CSSTower CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule SingleShotSpace
  SingleShotCirc ConstantOverheadCircuit SingleShotBlocks

namespace SingleShotCirc

variable {β κ Q : Type} [Fintype β] [DecidableEq β] [Fintype Q] {S T : ℕ}

/-- **The decoder's Pauli frame from the measured syndromes**: the recursion of
`SingleShotCirc.frameG` with the measured syndromes `σ` in place of those of a flip pattern. -/
def frameOfSyn (HX : Matrix κ Q F2) (L : ℕ → (Q → F2) → Q → F2)
    (decS : (κ → F2) → (κ → F2) × (Q → F2)) (σ : Fin T → κ → F2) : ℕ → Q → F2
  | 0 => 0
  | t + 1 => if h : t < T then
      L t (frameOfSyn HX L decS σ t) + (decS (σ ⟨t, h⟩ + HX *ᵥ L t (frameOfSyn HX L decS σ t))).2
    else frameOfSyn HX L decS σ t

/-- The frame of the engine depends on the flips only through the measured syndromes. -/
theorem frameG_eq_frameOfSyn (HX : Matrix κ Q F2) (τ : κ → Q → Fin S)
    (L : ℕ → (Q → F2) → Q → F2) (decS : (κ → F2) → (κ → F2) × (Q → F2))
    (x : ExtLoc Q κ S T → F2) :
    frameG HX τ L decS x = frameOfSyn HX L decS (measuredG HX τ L x) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [frameG, frameOfSyn, ih]

/-- **The decoded outcome of a read-out block** `m.2` at the round boundary `m.1` from the measured
syndromes `σ` and the read-out bits `r`: the bits corrected by the frame, plus the correction of
the decoder `decS₁` of one block. -/
def decOfRec (HX : Matrix κ Q F2) (L : ℕ → (β × Q → F2) → β × Q → F2)
    (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2)) (decS₁ : (κ → F2) → (κ → F2) × (Q → F2))
    (σ : Fin T → β × κ → F2) (m : Fin (T + 1) × β) (r : Q → F2) : Q → F2 :=
  blk (frameOfSyn (bdiag HX) L decS σ m.1) m.2 + r +
    (decS₁ (HX *ᵥ (blk (frameOfSyn (bdiag HX) L decS σ m.1) m.2 + r))).2

/-- **The controller decodes the engine's outcome**: from the measured syndromes of a flip
pattern and the read-out bits made of an ideal read-out `r0` with zero syndrome, the data of the
engine and the read-out flips `y`, the decoded outcome is `r0` plus `SingleShotCirc.measDec`. -/
theorem decOfRec_eq (HX : Matrix κ Q F2) (τ : β × κ → β × Q → Fin S)
    (L : ℕ → (β × Q → F2) → β × Q → F2) (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2))
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2)) (m : Fin (T + 1) × β)
    (x : ExtLoc (β × Q) (β × κ) S T → F2) (y : RLoc β Q T → F2) (r0 : Q → F2)
    (h0 : HX *ᵥ r0 = 0) :
    decOfRec HX L decS decS₁ (measuredG (bdiag HX) τ L x) m
        (r0 + blk (dataG L x m.1) m.2 + fun q => y (m.1, (m.2, q))) =
      r0 + measDec HX τ L decS decS₁ m x y := by
  unfold decOfRec measDec
  rw [← frameG_eq_frameOfSyn]
  have hk : blk (frameG (bdiag HX) τ L decS x m.1) m.2 +
      (r0 + blk (dataG L x m.1) m.2 + fun q => y (m.1, (m.2, q))) =
      r0 + (blk (dataG L x m.1 + frameG (bdiag HX) τ L decS x m.1) m.2 +
        fun q => y (m.1, (m.2, q))) := by
    funext q
    simp only [blk, Pi.add_apply]
    ring
  rw [hk, mulVec_add, h0, zero_add, add_assoc]

end SingleShotCirc

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q] [Fintype CX] [DecidableEq CX]
  [Fintype CZ] [DecidableEq CZ] (E : Spec B T Nt Ni Q CX CZ)

/-! ### The bases of the read labels -/

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem basis_cellA_inl_last (t : Fin T) (i : Fin B) (c : CX) :
    E.basis (E.cellA t i (.inl c) (lastStep E.evenOrder.two_le)) = false := by
  have := E.evenOrder.two_le
  simp only [basis, cellA, ancBasis, Sum.isLeft_inl, ite_true]
  exact decide_eq_false fun h => h.2 (by rw [lastStep_val]; omega)

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem basis_cellA_inr_last (t : Fin T) (i : Fin B) (c : CZ) :
    E.basis (E.cellA t i (.inr c) (lastStep E.evenOrder.two_le)) = true := by
  have := E.evenOrder.two_le
  simp only [basis, cellA, ancBasis, Sum.isLeft_inr, Bool.false_eq_true, ite_false]
  exact decide_eq_true (Or.inr (by rw [lastStep_val]; omega))

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem period_mul_add_two_lt (k : Fin Nt) : E.chain.start + E.chain.period * k + 2 < T := by
  have h1 := E.chain.three_le_period
  have h2 := E.chain.start_add_le
  have h3 := Nat.mul_le_mul_left E.chain.period (show (k : ℕ) + 1 ≤ Nt from k.isLt)
  rw [mul_add, mul_one] at h3
  omega

/-- The round of the Bell measurement of gate `k`. -/
def bellT (k : Fin Nt) : Fin T :=
  ⟨E.chain.start + E.chain.period * k + 2, E.period_mul_add_two_lt k⟩

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem basis_lR_measTime_anc₁ (k : Fin Nt) (q : Q) :
    E.basis (E.lR (E.chain.measTime k) (E.chain.gate k).anc₁ q) = false := by
  rw [E.basis_lR_of_lt (E.period_mul_add_two_lt k), decide_eq_false_iff_not]
  simp only [TeleChain.measTime, not_exists, not_and]
  intro k' hk' hd
  have := E.chain.eq_of_period_mul_add_eq (k := k') (k' := k) (r := 2) (by omega)
  rw [Fin.ext this] at hd
  exact (E.chain.gate k).data_ne_anc₁ hd

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem basis_lR_measTime_data (k : Fin Nt) (q : Q) :
    E.basis (E.lR (E.chain.measTime k) (E.chain.gate k).data q) = true := by
  rw [E.basis_lR_of_lt (E.period_mul_add_two_lt k), decide_eq_true_iff]
  exact ⟨k, rfl, rfl⟩

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem readAt_bellT (hd : E.DataLive) (k : Fin Nt) (i : Fin B)
    (hi : (E.chain.gate k).data = i ∨ (E.chain.gate k).anc₁ = i) : E.ReadAt (E.bellT k) i :=
  ⟨k, E.cnotAt_of_dataLive hd k, rfl, hi⟩

/-! ### The record -/

variable {Out : Type} (rdo : (E.Lab → Bool) → Out)

/-- **The record on a label** is the record of the fault-free circuit on the same tape plus the
run of the picture of its basis at zero tape. -/
theorem ext_record (F : (E.circ rdo).L → Fault) (ω : (E.circ rdo).L → Bool) (l : E.Lab) :
    CSSLine.ext ((E.circ rdo).record F ω) l =
      CSSLine.ext ((E.circ rdo).record 0 ω) l +
        (run (E.pbas (E.basis l)) E.prog (E.pfl (E.basis l) (CSSLine.ext F)) 0 0).r l := by
  by_cases h : l ∈ E.labs
  · have e1 : CSSLine.ext ((E.circ rdo).record F ω) l = (E.circ rdo).record F ω ⟨l, h⟩ := by
      simp [CSSLine.ext, h]
    have e2 : CSSLine.ext ((E.circ rdo).record 0 ω) l = (E.circ rdo).record 0 ω ⟨l, h⟩ := by
      simp [CSSLine.ext, h]
    rw [e1, e2, E.record_circ_add rdo F ω]
    exact congrArg (_ + ·) (E.record_circ_zero rdo F ⟨l, h⟩)
  · have e1 : ∀ G : (E.circ rdo).L → Bool, CSSLine.ext G l = false := fun G => by
      simp [CSSLine.ext, h]
    have hn : l ∉ E.prog.map Prod.fst := fun hl => h (List.mem_toFinset.2 hl)
    rw [e1, e1, run_r_of_notMem _ _ _ _ _ hn]
    rfl

theorem bf_ext_record (F : (E.circ rdo).L → Fault) (ω : (E.circ rdo).L → Bool) (l : E.Lab) :
    F2.ofBool (CSSLine.ext ((E.circ rdo).record F ω) l) =
      F2.ofBool (CSSLine.ext ((E.circ rdo).record 0 ω) l) +
        F2.ofBool ((run (E.pbas (E.basis l)) E.prog (E.pfl (E.basis l) (CSSLine.ext F)) 0 0).r l) :=
          by
  rw [E.ext_record rdo F ω l, bf_add]

/-! ### The controller -/

/-- **The measured `X`-sector syndromes of a record**, set to `0` on blocks that are not live. -/
def synX (rec : E.Lab → Bool) (t : Fin T) (ic : Fin B × CX) : F2 :=
  if E.live t ic.1 then F2.ofBool (rec (E.cellA t ic.1 (.inl ic.2) (lastStep E.evenOrder.two_le)))
    else 0

/-- **The measured `Z`-sector syndromes of a record**, set to `0` on blocks that are not live. -/
def synZ (rec : E.Lab → Bool) (t : Fin T) (ic : Fin B × CZ) : F2 :=
  if E.live t ic.1 then F2.ofBool (rec (E.cellA t ic.1 (.inr ic.2) (lastStep E.evenOrder.two_le)))
    else 0

/-- The read-out bits of block `m.2` at the round boundary `m.1` in a record. -/
def rawR (rec : E.Lab → Bool) (m : Fin (T + 1) × Fin B) (q : Q) : F2 :=
  F2.ofBool (rec (E.lR m.1 m.2 q))

/-- The decoded `X`-sector outcome of a read-out block of a record. -/
def decX (decS : (Fin B × CX → F2) → (Fin B × CX → F2) × (Fin B × Q → F2))
    (decS₁ : (CX → F2) → (CX → F2) × (Q → F2)) (rec : E.Lab → Bool)
    (m : Fin (T + 1) × Fin B) : Q → F2 :=
  decOfRec E.HX (fun t => blin (E.chain.mat false t)) decS decS₁ (E.synX rec) m (E.rawR rec m)

/-- The decoded `Z`-sector outcome of a read-out block of a record. -/
def decZ (decS : (Fin B × CZ → F2) → (Fin B × CZ → F2) × (Fin B × Q → F2))
    (decS₁ : (CZ → F2) → (CZ → F2) × (Q → F2)) (rec : E.Lab → Bool)
    (m : Fin (T + 1) × Fin B) : Q → F2 :=
  decOfRec E.HZ (fun t => blin (E.chain.mat true t)) decS decS₁ (E.synZ rec) m (E.rawR rec m)

/-- **The Pauli frame kept by the controller** (Gottesman `arXiv:1310.2984v3`, §§5–6): the frame
of the teleported gates (`TeleChain.frameRun`, with the corrections `Γ k`, starting from zero)
kept from the decoded Bell records of the gates of a record (the `X` record of the first ancilla
block, decoded by `decSX`, `decSX₁`, and the `Z` record of the data block, decoded by `decSZ`,
`decSZ₁`), after every number of steps and on every block. -/
def ctrlFrame (decSX : (Fin B × CX → F2) → (Fin B × CX → F2) × (Fin B × Q → F2))
    (decSX₁ : (CX → F2) → (CX → F2) × (Q → F2))
    (decSZ : (Fin B × CZ → F2) → (Fin B × CZ → F2) × (Fin B × Q → F2))
    (decSZ₁ : (CZ → F2) → (CZ → F2) × (Q → F2)) (Γ : Fin Nt → Symp Q F2 →ₗ[F2] Symp Q F2)
    (rec : E.Lab → Bool) : ℕ → Fin B → Symp Q F2 :=
  E.chain.frameRun TeleChain.linkSymp Γ 0 fun k =>
    Symp.mk (E.decX decSX decSX₁ rec (E.chain.measTime k, (E.chain.gate k).anc₁))
      (E.decZ decSZ decSZ₁ rec (E.chain.measTime k, (E.chain.gate k).data))

/-- **The controller** (Gottesman `arXiv:1310.2984v3`, §§5–6): the final read-out of block `m.2`
at the round boundary `m.1`, decoded in both sectors, corrected by the Pauli frame of the
teleported gates (`TeleChain.frameRun`, with the corrections `Γ k`) kept from the decoded Bell
records of the gates (the `X` record of the first ancilla block and the `Z` record of the data
block), reduced to the part read in the final basis of the block (`basisPart`: the `X` sector
for a `Z` measurement, the `Z` sector for an `X` measurement), and read by `rd`. The decoders of
the `X` sector are `decSX`, `decSX₁`, those of the `Z` sector `decSZ`, `decSZ₁`. -/
def physOut {O : Type*} [AddCommGroup O] [Module F2 O]
    (decSX : (Fin B × CX → F2) → (Fin B × CX → F2) × (Fin B × Q → F2))
    (decSX₁ : (CX → F2) → (CX → F2) × (Q → F2))
    (decSZ : (Fin B × CZ → F2) → (Fin B × CZ → F2) × (Fin B × Q → F2))
    (decSZ₁ : (CZ → F2) → (CZ → F2) × (Q → F2)) (Γ : Fin Nt → Symp Q F2 →ₗ[F2] Symp Q F2)
    (rd : Symp Q F2 →ₗ[F2] O) (rec : E.Lab → Bool) (m : Fin (T + 1) × Fin B) : O :=
  rd (basisPart (E.finalBasis m.2)
    (Symp.mk (E.decX decSX decSX₁ rec m) (E.decZ decSZ decSZ₁ rec m) +
      E.ctrlFrame decSX decSX₁ decSZ decSZ₁ Γ rec Nt m.2))

/-- **The controller's frame after a gate** (Gottesman `arXiv:1310.2984v3`, §§5–6): the Pauli
frame `ctrlFrame` kept from the decoded Bell records, on the output block of gate `k` right after
gate `k`, read by `rd`. -/
def physFrame {O : Type*} [AddCommGroup O] [Module F2 O]
    (decSX : (Fin B × CX → F2) → (Fin B × CX → F2) × (Fin B × Q → F2))
    (decSX₁ : (CX → F2) → (CX → F2) × (Q → F2))
    (decSZ : (Fin B × CZ → F2) → (Fin B × CZ → F2) × (Fin B × Q → F2))
    (decSZ₁ : (CZ → F2) → (CZ → F2) × (Q → F2)) (Γ : Fin Nt → Symp Q F2 →ₗ[F2] Symp Q F2)
    (rd : Symp Q F2 →ₗ[F2] O) (rec : E.Lab → Bool) (k : Fin Nt) : O :=
  rd (E.ctrlFrame decSX decSX₁ decSZ decSZ₁ Γ rec (k + 1) (E.chain.gate k).anc₂)

/-- The ideal Bell record of gate `k` in a record: the `X` record of the first ancilla block and
the `Z` record of the data block. -/
def bellRecP (rec : E.Lab → Bool) (k : Fin Nt) : Symp Q F2 :=
  Symp.mk (E.rawR rec (E.chain.measTime k, (E.chain.gate k).anc₁))
    (E.rawR rec (E.chain.measTime k, (E.chain.gate k).data))

/-- **The facts on the record of the fault-free circuit used by the controller**: the syndromes
of live blocks are `0`, and the Bell read-outs have zero syndrome (Gottesman
`arXiv:1310.2984v3`, §§5–6: the blocks hold code states in the absence of faults). -/
structure IdealRec (rec : E.Lab → Bool) : Prop where
  syn : ∀ (t : Fin T) (i : Fin B) (a : CX ⊕ CZ), E.live t i = true →
    rec (E.cellA t i a (lastStep E.evenOrder.two_le)) = false
  bellX : ∀ k, E.HX *ᵥ E.rawR rec (E.chain.measTime k, (E.chain.gate k).anc₁) = 0
  bellZ : ∀ k, E.HZ *ᵥ E.rawR rec (E.chain.measTime k, (E.chain.gate k).data) = 0

/-! ### The controller on the record -/

variable {F : (E.circ rdo).L → Fault} {ω : (E.circ rdo).L → Bool}

/-- **The controller's `X`-sector syndromes of the record are the engine's measured syndromes**
of the `X`-sector error vector (Gottesman `arXiv:1310.2984v3`, §5). -/
theorem synX_record (hF : E.EncFree (CSSLine.ext F)) (hL : E.LinkLive)
    (h0 : E.IdealRec (CSSLine.ext ((E.circ rdo).record 0 ω))) :
    E.synX (CSSLine.ext ((E.circ rdo).record F ω)) =
      measuredG (bdiag E.HX) (stagger E.slot E.τX) (fun t => blin (E.chain.mat false t))
        (E.errX (CSSLine.ext F)).1 := by
  funext t ic
  obtain ⟨i, c⟩ := ic
  unfold synX
  split_ifs with hl
  · rw [E.bf_ext_record rdo F ω, h0.syn t i _ hl, E.basis_cellA_inl_last, bf_false, zero_add]
    exact E.phys_measuredX (CSSLine.ext F) hF hL t hl c
  · exact (E.measuredG_errX_dead hL _ (Bool.eq_false_iff.2 hl) c).symm

/-- **The controller's `Z`-sector syndromes of the record are the engine's measured syndromes**
of the `Z`-sector error vector, when the data block of every gate is live when the gate starts. -/
theorem synZ_record (hd : E.DataLive) (hF : E.EncFree (CSSLine.ext F)) (hL : E.LinkLive)
    (h0 : E.IdealRec (CSSLine.ext ((E.circ rdo).record 0 ω))) :
    E.synZ (CSSLine.ext ((E.circ rdo).record F ω)) =
      measuredG (bdiag E.HZ) (stagger E.slot E.τZ) (fun t => blin (E.chain.mat true t))
        (E.errZ (CSSLine.ext F)).1 := by
  funext t ic
  obtain ⟨i, c⟩ := ic
  unfold synZ
  split_ifs with hl
  · rw [E.bf_ext_record rdo F ω, h0.syn t i _ hl, E.basis_cellA_inr_last, bf_false, zero_add]
    have h := E.phys_measuredZ (CSSLine.ext F) hF hL t hl c
    simp only [TeleChain.mat_transpose] at h
    exact h
  · exact (E.measuredG_errZ_dead hL hd _ (Bool.eq_false_iff.2 hl) c).symm

/-- The `X` read-out of the first ancilla block of gate `k` in the record. -/
theorem rawR_record_anc₁ (hd : E.DataLive) (hF : E.EncFree (CSSLine.ext F)) (hL : E.LinkLive)
    (k : Fin Nt) :
    E.rawR (CSSLine.ext ((E.circ rdo).record F ω)) (E.chain.measTime k, (E.chain.gate k).anc₁) =
      E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω))
          (E.chain.measTime k, (E.chain.gate k).anc₁) +
        blk (dataG (fun t => blin (E.chain.mat false t)) (E.errX (CSSLine.ext F)).1
          (E.chain.measTime k)) (E.chain.gate k).anc₁ +
        fun q => (E.errX (CSSLine.ext F)).2 (E.chain.measTime k, ((E.chain.gate k).anc₁, q)) := by
  funext q
  simp only [rawR, Pi.add_apply, blk]
  rw [E.bf_ext_record rdo F ω, E.basis_lR_measTime_anc₁, add_assoc]
  congr 1
  exact E.phys_readout false (CSSLine.ext F) hF hL _ (E.bellT k)
    (E.readAt_bellT hd k _ (Or.inr rfl)) q (E.basis_lR_measTime_anc₁ k q)

/-- The `Z` read-out of the data block of gate `k` in the record. -/
theorem rawR_record_data (hd : E.DataLive) (hF : E.EncFree (CSSLine.ext F)) (hL : E.LinkLive)
    (k : Fin Nt) :
    E.rawR (CSSLine.ext ((E.circ rdo).record F ω)) (E.chain.measTime k, (E.chain.gate k).data) =
      E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω))
          (E.chain.measTime k, (E.chain.gate k).data) +
        blk (dataG (fun t => blin (E.chain.mat true t)) (E.errZ (CSSLine.ext F)).1
          (E.chain.measTime k)) (E.chain.gate k).data +
        fun q => (E.errZ (CSSLine.ext F)).2 (E.chain.measTime k, ((E.chain.gate k).data, q)) := by
  funext q
  simp only [rawR, Pi.add_apply, blk]
  rw [E.bf_ext_record rdo F ω, E.basis_lR_measTime_data, add_assoc]
  congr 1
  have hb : E.pbas true (E.lR (E.bellT k).castSucc (E.chain.gate k).data q) = false := by
    simp only [pbas, Bool.cond_true, Bool.not_eq_false']
    exact E.basis_lR_measTime_data k q
  exact E.phys_readout true (CSSLine.ext F) hF hL _ (E.bellT k)
    (E.readAt_bellT hd k _ (Or.inl rfl)) q hb

/-- The final read-out of a block live in the last round and measured in the `Z` basis, in the
record. -/
theorem rawR_record_last (hF : E.EncFree (CSSLine.ext F)) (hL : E.LinkLive) {i : Fin B}
    (hi : E.EndLive i) (hb : E.finalBasis i = false) :
    E.rawR (CSSLine.ext ((E.circ rdo).record F ω)) (Fin.last T, i) =
      E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) (Fin.last T, i) +
        blk (dataG (fun t => blin (E.chain.mat false t)) (E.errX (CSSLine.ext F)).1
          (Fin.last T)) i +
        fun q => (E.errX (CSSLine.ext F)).2 (Fin.last T, (i, q)) := by
  funext q
  simp only [rawR, Pi.add_apply, blk]
  rw [E.bf_ext_record rdo F ω, E.basis_lR_last, hb, add_assoc]
  congr 1
  exact E.phys_final false (CSSLine.ext F) hF hL _ hi q (by rw [pbas, E.basis_lR_last, hb]; rfl)

/-- The final read-out of a block live in the last round and measured in the `X` basis, in the
record. -/
theorem rawR_record_lastZ (hF : E.EncFree (CSSLine.ext F)) (hL : E.LinkLive) {i : Fin B}
    (hi : E.EndLive i) (hb : E.finalBasis i = true) :
    E.rawR (CSSLine.ext ((E.circ rdo).record F ω)) (Fin.last T, i) =
      E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) (Fin.last T, i) +
        blk (dataG (fun t => blin (E.chain.mat true t)) (E.errZ (CSSLine.ext F)).1
          (Fin.last T)) i +
        fun q => (E.errZ (CSSLine.ext F)).2 (Fin.last T, (i, q)) := by
  funext q
  simp only [rawR, Pi.add_apply, blk]
  rw [E.bf_ext_record rdo F ω, E.basis_lR_last, hb, add_assoc]
  congr 1
  exact E.phys_final true (CSSLine.ext F) hF hL _ hi q (by rw [pbas, E.basis_lR_last, hb]; rfl)

end SingleShotBlocks.Phys.Spec

namespace SingleShotBlocks.Phys.Spec

open SingleShotCSS HGPSSF

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))

/-- **The decoded `X`-sector outcome of a read-out block of the record** (Gottesman
`arXiv:1310.2984v3`, §5): for the hypergraph-product code `hgp H H`, on the record of the physical
circuit with a fault pattern `F` without faults on the encoding networks and with links between
live blocks, if the ideal read-out at `m` has zero syndrome and the read-out of the record is the
ideal read-out plus the flips of the engine, the decoded outcome is the ideal read-out plus the
engine's decoded outcome `measDec` of the error vector `errX F`. -/
theorem decX_record (hHX : E.HX = hgpHX H H) (hL : E.LinkLive) {Out : Type}
    (rdo : (E.Lab → Bool) → Out) (F : (E.circ rdo).L → Fault)
    (hF : E.EncFree (CSSLine.ext F)) (ω : (E.circ rdo).L → Bool)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (h0 : E.IdealRec (CSSLine.ext ((E.circ rdo).record 0 ω))) (m : Fin (T + 1) × Fin B)
    (hm : E.HX *ᵥ E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) m = 0)
    (hr : E.rawR (CSSLine.ext ((E.circ rdo).record F ω)) m =
      E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) m +
        blk (dataG (fun t => blin (E.chain.mat false t)) (E.errX (CSSLine.ext F)).1 m.1) m.2 +
        (fun q => (E.errX (CSSLine.ext F)).2 (m.1, (m.2, q)))) :
    E.decX decS decS₁ (CSSLine.ext ((E.circ rdo).record F ω)) m =
      E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) m +
        measDec (hgpHX H H) (stagger E.slot E.τX) (fun t => blin (E.chain.mat false t))
          decS decS₁ m (E.errX (CSSLine.ext F)).1 (E.errX (CSSLine.ext F)).2 := by
  rw [decX, E.synX_record rdo hF hL h0, hr, decOfRec_eq _ _ _ _ _ _ _ _ _ hm, hHX]

/-- **The decoded `Z`-sector outcome of a read-out block of the record**: as `decX_record`, with
live data blocks, for the `Z` sector and the decoders `zDecS decS`, `zDecS₁ decS₁`. -/
theorem decZ_record (hHZ : E.HZ = hgpHZ H H) (hd : E.DataLive) (hL : E.LinkLive) {Out : Type}
    (rdo : (E.Lab → Bool) → Out) (F : (E.circ rdo).L → Fault)
    (hF : E.EncFree (CSSLine.ext F)) (ω : (E.circ rdo).L → Bool)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (h0 : E.IdealRec (CSSLine.ext ((E.circ rdo).record 0 ω))) (m : Fin (T + 1) × Fin B)
    (hm : E.HZ *ᵥ E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) m = 0)
    (hr : E.rawR (CSSLine.ext ((E.circ rdo).record F ω)) m =
      E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) m +
        blk (dataG (fun t => blin (E.chain.mat true t)) (E.errZ (CSSLine.ext F)).1 m.1) m.2 +
        (fun q => (E.errZ (CSSLine.ext F)).2 (m.1, (m.2, q)))) :
    E.decZ (zDecS decS) (zDecS₁ decS₁) (CSSLine.ext ((E.circ rdo).record F ω)) m =
      E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) m +
        measDec (hgpHZ H H) (stagger E.slot E.τZ) (fun t => blin (E.chain.mat true t))
          (zDecS decS) (zDecS₁ decS₁) m (E.errZ (CSSLine.ext F)).1
          (E.errZ (CSSLine.ext F)).2 := by
  rw [decZ, E.synZ_record rdo hd hF hL h0, hr, decOfRec_eq _ _ _ _ _ _ _ _ _ hm, hHZ]

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The controller's decoded Bell records** (Gottesman `arXiv:1310.2984v3`, §§5–6): for the
hypergraph-product code `hgp H H`, on the record of the physical circuit with a fault pattern
`F` without faults on the encoding networks, with live data blocks and with links between live
blocks, the decoded Bell records of the gates are the ideal Bell records of the record of the
fault-free circuit on the same tape plus the engine's decoded Bell outcomes `sympMeasDec` of the
error vectors `errX F`, `errZ F`. -/
theorem bellDec_record (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H) (hd : E.DataLive)
    (hL : E.LinkLive) {Out : Type} (rdo : (E.Lab → Bool) → Out)
    (F : (E.circ rdo).L → Fault)
    (hF : E.EncFree (CSSLine.ext F)) (ω : (E.circ rdo).L → Bool)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (h0 : E.IdealRec (CSSLine.ext ((E.circ rdo).record 0 ω))) :
    (fun k => Symp.mk
      (E.decX decS decS₁ (CSSLine.ext ((E.circ rdo).record F ω))
        (E.chain.measTime k, (E.chain.gate k).anc₁))
      (E.decZ (zDecS decS) (zDecS₁ decS₁) (CSSLine.ext ((E.circ rdo).record F ω))
        (E.chain.measTime k, (E.chain.gate k).data))) =
      E.bellRecP (CSSLine.ext ((E.circ rdo).record 0 ω)) + fun k =>
        sympMeasDec H E.chain (stagger E.slot E.τX) (stagger E.slot E.τZ) decS decS₁
          (E.errX (CSSLine.ext F)) (E.errZ (CSSLine.ext F))
          (E.chain.measTime k, (E.chain.gate k).anc₁)
          (E.chain.measTime k, (E.chain.gate k).data) := by
  funext k
  rw [E.decX_record hHX hL rdo F hF ω decS decS₁ h0 _ (h0.bellX k)
      (E.rawR_record_anc₁ rdo hd hF hL k),
    E.decZ_record hHZ hd hL rdo F hF ω decS decS₁ h0 _ (h0.bellZ k)
      (E.rawR_record_data rdo hd hF hL k)]
  funext s
  rcases s with q | q <;> rfl

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The controller outputs the engine's corrected read-out** (Gottesman `arXiv:1310.2984v3`,
§§5–6): for the hypergraph-product code `hgp H H`, on the record of the physical circuit with a
fault pattern `F` without faults on the encoding networks, with disjoint injections and with
links between live blocks, the controller's final read-out of a block `i` live in the last round,
at the last round boundary, is `SingleShotCSS.teleOut` of the error vectors `errX F`, `errZ F`
read by `rd` after `basisPart (finalBasis i)`, with the ideal Bell records and the ideal final
read-out read from the record of the fault-free circuit on the same tape. -/
theorem physOut_record (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H) (hd : E.DataLive)
    (hL : E.LinkLive) {Out : Type} (rdo : (E.Lab → Bool) → Out)
    (F : (E.circ rdo).L → Fault)
    (hF : E.EncFree (CSSLine.ext F)) (ω : (E.circ rdo).L → Bool)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) {O : Type*} [AddCommGroup O]
    [Module F2 O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (h0 : E.IdealRec (CSSLine.ext ((E.circ rdo).record 0 ω))) {i : Fin B} (hi : E.EndLive i)
    (hfX : E.finalBasis i = false →
      E.HX *ᵥ E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) (Fin.last T, i) = 0)
    (hfZ : E.finalBasis i = true →
      E.HZ *ᵥ E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) (Fin.last T, i) = 0) :
    E.physOut decS decS₁ (zDecS decS) (zDecS₁ decS₁) Γ rd (CSSLine.ext ((E.circ rdo).record F ω))
        (Fin.last T, i) =
      teleOut H E.chain (stagger E.slot E.τX) (stagger E.slot E.τZ) decS decS₁ Γ
        (rd ∘ₗ basisPart (E.finalBasis i)) 0
        (E.bellRecP (CSSLine.ext ((E.circ rdo).record 0 ω)))
        (fun m => Symp.mk (E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) m)
          (E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) m))
        (E.errX (CSSLine.ext F)) (E.errZ (CSSLine.ext F)) (Fin.last T, i) := by
  have hfin : basisPart (E.finalBasis i) (Symp.mk
      (E.decX decS decS₁ (CSSLine.ext ((E.circ rdo).record F ω)) (Fin.last T, i))
      (E.decZ (zDecS decS) (zDecS₁ decS₁) (CSSLine.ext ((E.circ rdo).record F ω))
        (Fin.last T, i))) =
      basisPart (E.finalBasis i)
        (Symp.mk (E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) (Fin.last T, i))
          (E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) (Fin.last T, i)) +
        sympMeasDec H E.chain (stagger E.slot E.τX) (stagger E.slot E.τZ) decS decS₁
          (E.errX (CSSLine.ext F)) (E.errZ (CSSLine.ext F)) (Fin.last T, i) (Fin.last T, i)) := by
    cases hb : E.finalBasis i
    · rw [basisPart_false, basisPart_false, E.decX_record hHX hL rdo F hF ω decS decS₁ h0 _
        (hfX hb) (E.rawR_record_last rdo hF hL hi hb)]
      rfl
    · rw [basisPart_true, basisPart_true, E.decZ_record hHZ hd hL rdo F hF ω decS decS₁ h0 _
        (hfZ hb) (E.rawR_record_lastZ rdo hF hL hi hb)]
      rfl
  dsimp only [physOut, ctrlFrame, teleOut]
  rw [E.bellDec_record hHX hHZ hd hL rdo F hF ω decS decS₁ h0, LinearMap.comp_apply]
  congr 1
  rw [map_add, map_add, hfin]

end SingleShotBlocks.Phys.Spec
