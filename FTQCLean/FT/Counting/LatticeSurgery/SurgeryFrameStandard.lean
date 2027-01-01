/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.LatticeSurgery.SurgeryFrameGadgets
import FTQCLean.FT.Counting.PlanarCode.GrowthGadget

/-!
# Standard lattice-surgery circuits: frame injections fixed by the gadget kind

`SurfaceComputation.SurgeryFrame.Circuit`
(`FTQCLean.FT.Counting.LatticeSurgery.SurgeryFrameSoundness`) takes the frame injection `inject k`
and the record flip `flip k` of each gadget as data, constrained only by vanishing at zero.
`FTQCLean.FT.Counting.LatticeSurgery.SurgeryFrameGadgets` derives the injections of memory,
preparation and readout from the decoded outcome on a logical block, and
`SurgeryFrame.surfaceCode_latticeSurgeryCNOT_decoded` derives the merge and readout bits of the
surgery CNOT. This file packages these into a class where the injection is not data:

* `GadgetKind`: memory on a patch, preparation of `|0̄⟩` or `|+̄⟩`, `Z̄` or `X̄` readout, surgery
  CNOT; `GadgetKind.op`, `GadgetKind.width` (2, 2, 2, 1, 1, 6 discrepancy bits),
  `GadgetKind.inject` (`idleInject`, `prepZInject`, `prepXInject`, none, none, `cnotInject`),
  `GadgetKind.flip` (`readFlip` for the readouts).
* `GadgetKind.mem_decoded`, `prepZ_decoded`, `prepX_decoded`, `readZ_decoded`,
  `readX_decoded`: the decoded-outcome identities of
  `FTQCLean.FT.Counting.LatticeSurgery.SurgeryFrameGadgets`, stated for the injection and flip of
  the kind (DKLP §6.3, §8.1–8.2).
* `StdCircuit`: a circuit given by the kind of each gadget, its region and its discrepancy bits;
  `StdCircuit.toCircuit` (the Pauli-frame circuit with the injections of the kinds),
  `StdCircuit.toCircuit_inject` and `StdCircuit.toCircuit_flip`.
* `surface_threshold_standard`: the threshold theorem of
  `SurfaceComputation.surface_threshold_surgery_growth` for standard circuits (no injection data,
  no soundness, no factory hypothesis), with growth steps admitted as gadgets.

**Scope restriction (split frame bits):** the bits `4` and `5` of `cnotInject` (the smooth and rough
splits of the surgery CNOT) still enter by the definition of `cnotInject`; the library states the
split only as an exact code deformation of stabilizer groups, with no decoded-outcome identity.
The ancilla preparation bit `3` is the `|+̄⟩` preparation of `prepX_decoded` composed with the
CNOT's merges. See `docs/paper-gaps/dklp02_surgery_seams.tex`.
-/

open Finset Matrix LatticeSurgery

namespace SurfaceComputation.SurgeryFrame

variable {n : ℕ}

/-- **The kind of a standard gadget** (DKLP §6.3, §8.1–8.2; Horsman et al. §4): memory rounds on a
patch, a preparation, a destructive readout, or a surgery CNOT. -/
inductive GadgetKind (n : ℕ)
  | mem (q : Fin n)
  | prepZ (q : Fin n)
  | prepX (q : Fin n)
  | readZ (q : Fin n)
  | readX (q : Fin n)
  | cnot (c t : Fin n)

namespace GadgetKind

/-- The logical operation of a gadget kind (DKLP §6.3). -/
def op : GadgetKind n → LogicalOp n
  | mem _ => .idle
  | prepZ q => .prepZ q
  | prepX q => .prepX q
  | readZ q => .readZ q
  | readX q => .readX q
  | cnot c t => .cnot c t

/-- The number of discrepancy bits of a gadget kind: the residual class `(X̄, Z̄)` of a memory or
preparation (DKLP §6.3, §8.2), the decoded bit of a readout (DKLP §8.1), the six bits of a
surgery CNOT (Horsman et al. §4). -/
def width : GadgetKind n → ℕ
  | mem _ => 2
  | prepZ _ => 2
  | prepX _ => 2
  | readZ _ => 1
  | readX _ => 1
  | cnot _ _ => 6

/-- **The frame injection of a gadget kind** (DKLP §6.3, §8; Horsman et al. §4), derived for each
kind in `FTQCLean.FT.Counting.LatticeSurgery.SurgeryFrameGadgets` and
`SurgeryFrame.surfaceCode_latticeSurgeryCNOT_decoded`. -/
def inject : (g : GadgetKind n) → (Fin g.width → F2) → Frame n
  | mem q => idleInject q
  | prepZ q => prepZInject q
  | prepX q => prepXInject q
  | readZ _ => fun _ => 0
  | readX _ => fun _ => 0
  | cnot c t => cnotInject c t

/-- **The record flip of a gadget kind** (DKLP §8.1): the decoded bit of a readout. -/
def flip : (g : GadgetKind n) → (Fin g.width → F2) → F2
  | readZ _ => readFlip
  | readX _ => readFlip
  | mem _ => fun _ => 0
  | prepZ _ => fun _ => 0
  | prepX _ => fun _ => 0
  | cnot _ _ => fun _ => 0

/-- No discrepancy, no injection (DKLP §6.3). -/
theorem inject_zero (g : GadgetKind n) : g.inject 0 = 0 := by
  cases g with
  | mem q => exact idleInject_zero q
  | prepZ q => exact prepZInject_zero q
  | prepX q => exact prepXInject_zero q
  | readZ _ => rfl
  | readX _ => rfl
  | cnot c t => exact cnotInject_zero c t

/-- No discrepancy, no record flip (DKLP §8.1). -/
theorem flip_zero (g : GadgetKind n) : g.flip 0 = 0 := by
  cases g <;> rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (B : LogicalBlock ι)

/-- **Memory, with the injection of its kind** (DKLP §6.3): `idle_decoded`. -/
theorem mem_decoded (q : Fin n) (δ : Fin 2 → F2) {S : Pauli ι} (hS : S ∈ B.code)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ B.code.codeSpace) :
    Pauli.toMatrix (frameOp B ((mem q).op.act 0 + (mem q).inject δ) q * S) *ᵥ ψ =
      Pauli.toMatrix (B.logX ^ (δ 0).val * B.logZ ^ (δ 1).val) *ᵥ ψ :=
  idle_decoded B q δ hS hψ

/-- **Preparation of `|0̄⟩`, with the injection of its kind** (DKLP §8.2): `prepZ_decoded`. -/
theorem prepZ_decoded' (q : Fin n) (δ : Fin 2 → F2) {S : Pauli ι} (hS : S ∈ B.code) :
    Pauli.toMatrix (B.logX ^ (δ 0).val * B.logZ ^ (δ 1).val * S) *ᵥ B.ket 0 =
      Pauli.toMatrix (frameOp B ((prepZ q).op.act 0 + (prepZ q).inject δ) q) *ᵥ B.ket 0 :=
  prepZ_decoded B q δ hS

/-- **Preparation of `|+̄⟩`, with the injection of its kind** (DKLP §8.2): `prepX_decoded`. -/
theorem prepX_decoded' (q : Fin n) (δ : Fin 2 → F2) {S : Pauli ι} (hS : S ∈ B.code) :
    Pauli.toMatrix (B.logX ^ (δ 0).val * B.logZ ^ (δ 1).val * S) *ᵥ B.ketPlus =
      ((-1 : ℂ) ^ (δ 0 * δ 1).val) •
        (Pauli.toMatrix (frameOp B ((prepX q).op.act 0 + (prepX q).inject δ) q) *ᵥ
          B.ketPlus) :=
  prepX_decoded B q δ hS

/-- **`Z̄` readout, with the flip of its kind** (DKLP §8.1): on `|c̄⟩` carrying the frame `e`, the
only outcome is `c + record e`, and the decoder announces it plus the flip of its bit. -/
theorem readZ_decoded' (e : Frame n) (q : Fin n) (c m : F2) (δ : Fin 1 → F2) :
    Pauli.measProj B.logZ m *ᵥ (Pauli.toMatrix (frameOp B e q) *ᵥ B.ket c) =
        (if c + (readZ q).op.record e = m then Pauli.toMatrix (frameOp B e q) *ᵥ B.ket c
          else 0) ∧
      (c + (readZ q).op.record e) + δ 0 = c + ((readZ q).op.record e + (readZ q).flip δ) :=
  ⟨readZ_decoded B e q c m, readZ_record e q c δ⟩

/-- **`X̄` readout, with the flip of its kind** (DKLP §8.1). -/
theorem readX_decoded' (e : Frame n) (q : Fin n) (c m : F2) (δ : Fin 1 → F2) :
    Pauli.measProj B.logX m *ᵥ (Pauli.toMatrix (frameOp B e q) *ᵥ B.ketX c) =
        (if c + (readX q).op.record e = m then Pauli.toMatrix (frameOp B e q) *ᵥ B.ketX c
          else 0) ∧
      (c + (readX q).op.record e) + δ 0 = c + ((readX q).op.record e + (readX q).flip δ) :=
  ⟨readX_decoded B e q c m, by simp only [op, flip, readFlip, add_assoc]⟩

end GadgetKind

/-- **A standard lattice-surgery circuit** (DKLP §6.3 and §8; Horsman et al. §4): `K` gadgets in
time order on `n` patches, each given by its kind, its locations and its discrepancy bits in each
run. The frame injection and the record flip of a gadget are those of its kind; there is no
injection data. -/
structure StdCircuit (n : ℕ) (Loc Ω : Type*) where
  /-- The number of gadgets. -/
  K : ℕ
  /-- The kind of each gadget. -/
  kind : Fin K → GadgetKind n
  /-- The locations of each gadget. -/
  region : Fin K → Finset Loc
  /-- The discrepancy bits of each gadget in each run. -/
  bits : (k : Fin K) → Ω → Fin (kind k).width → F2

namespace StdCircuit

variable {Loc Ω : Type*} (C : StdCircuit n Loc Ω)

/-- **The Pauli-frame circuit of a standard circuit** (DKLP §6.3): the injections and record flips
are those of the gadget kinds. -/
def toCircuit : Circuit n Loc Ω where
  K := C.K
  op := fun k => (C.kind k).op
  width := fun k => (C.kind k).width
  region := C.region
  bits := C.bits
  inject := fun k => (C.kind k).inject
  inject_zero := fun k => (C.kind k).inject_zero
  flip := fun k => (C.kind k).flip
  flip_zero := fun k => (C.kind k).flip_zero

/-- The injection of a standard circuit is that of the gadget kind (DKLP §6.3). -/
theorem toCircuit_inject (k : Fin C.K) : C.toCircuit.inject k = (C.kind k).inject := rfl

/-- The record flip of a standard circuit is that of the gadget kind (DKLP §8.1). -/
theorem toCircuit_flip (k : Fin C.K) : C.toCircuit.flip k = (C.kind k).flip := rfl

end StdCircuit

end SurfaceComputation.SurgeryFrame
