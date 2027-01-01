/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.MeasShapes
import FTQCLean.FT.Generic.Scheduling.TableWait

/-!
# The gadget table of a kit with measurements (Definition 10.5, Section 15.3.1)

The threshold theorems of the library take a gadget table `Kit`: a code and, for the error
correction and for every shape of location, a program with a classical memory. The kits `MeasKit`
are given by lists of locations. This file reads a kit of the second form as a gadget table over
the qubit alphabet of the Steane kit, and its GPP, GCP, ECRP and ECCP as the fault tolerance of
the table. All threshold theorems for gadget tables then hold for it.

The final readout of a circuit is a readout of the qubits, so it shows only the part `rdL` of the
logical basis state that a readout of the block shows: all of it for a CSS code whose logical `Z` is
a product of `Z` operators, nothing for a general stabilizer code. The measurements of the alphabet
are fault-tolerant gadgets, their outcomes are in the classical memory. The gadgets run in time
steps, with a wait location on every idle qubit (Definition 10.1).

## Main definitions

* `Kit.ofMeas`: the gadget table of a kit with measurements.

## Main statements

* `Kit.ofMeas_isFTF`: it is fault tolerant, the gadget of the magic state being correct without
  faults only (Gottesman, Sections 13.3, 13.5).
* `Kit.ofMeas_isFT`: without the magic state it is fault tolerant.
* `Kit.ofMeas_fragLocal`: the magic state is prepared at most once in a gadget.
* `Kit.ofMeas_inTimeSteps`: the gadgets run in time steps with every qubit in a location.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.5, 10.10, 10.11, 10.13–10.18; Section 15.3.1.
-/

namespace HilbertMB

open HilbertStrip SteaneKit

namespace KitMeas

/-- The error correction is a program over the alphabet. -/
theorem fits_ecP {t : ℕ} (K : MeasKit t) (u : Prop) : Fits u K.ecP := fun m hm =>
  ⟨K.ecP_ok m hm, fun a ha => absurd (ha ▸ hm) (K.ecP_prepT a)⟩

/-- The bound on the number of locations of a gadget is positive. -/
theorem one_le_length {t : ℕ} (K : MeasKit t) : 1 ≤ 2 * K.L := by
  have := K.two_mul_lt
  omega

end KitMeas

namespace Kit

open KitMeas

variable {t : ℕ} (K : MeasKit t) (u : Prop) {Rd : Type} (rdL : F2 → Rd)
  (rdW : (K.A → Rd) → Rd) (hrd : ∀ l s σ, K.code.D (l, s) σ ≠ 0 → rdW (rdL ∘ σ) = rdL l)
  [Nonempty K.A]

/-- **The gadget table of a kit with measurements** (Gottesman, Definition 10.5), over the qubit
alphabet with the readable part `rdL` of a basis state: `rdW` reads that part of the logical basis
state off a readout of the block. The gadget of a shape is the program of the kit for one or two
logical locations, in time steps with a wait location on every idle qubit; the scratch memory of a
block holds the record of its outcomes. -/
noncomputable def ofMeas : Kit (alph u rdL) (alph u rdL) K.A
    (Fin (2 * waitLen (2 * K.L) (Fintype.card K.A)) → F2) K.Rq :=
  ofTableW (A' := alph u rdL) rdL K.code rdW hrd (L := 2 * K.L) (one_le_length K) (fits_ecP K u)
    (sh := shP (u := u) K) (shP_fits K) par (lab K) ar_pos 2 ar_le_two id id

/-! ### Fault tolerance -/

/-- **The gadget table of a kit with measurements is fault tolerant** (Gottesman,
Definition 10.5), the gadget of the magic state being correct without faults. -/
theorem ofMeas_isFTF : (ofMeas K u rdL rdW hrd).IsFTF t isInj :=
  (ofTableW_isFTFOn _ _ _ _ _ _ _ _ _ _ _ _ K.filt_eq K.pass_mono (fun _ => rfl) one_le_two
    (fun r Q hr ρ hρ M hM => K.waits r Q hr ρ hρ M (hM.mono fun v hv => by simpa using hv))
    (length_shP_le K) (shP_sim K) (K.ecP_length.trans (by omega)) (K.ec_sim 0)).isFTF

/-- **Without the magic state the gadget table is fault tolerant** (Gottesman,
Definition 10.5). -/
theorem ofMeas_isFT (hu : ¬u) : (ofMeas K u rdL rdW hrd).IsFT t :=
  (ofMeas_isFTF K u rdL rdW hrd).isFT _ (isInj_eq_false hu)

/-- **The magic state is prepared at most once in a gadget**, and only in its own gadget
(Gottesman, Sections 13.3, 13.5). -/
theorem ofMeas_fragLocal : (ofMeas K u rdL rdW hrd).FragLocal isInj isInj :=
  ofTableW_fragLocal _ _ _ _ _ _ _ _ _ _ _ _ K.ecP_prepT (prepT_notMem_shP K) (shP_unique K)

/-- **The gadgets run in time steps with every qubit in a location** (Gottesman,
Definition 10.1). -/
theorem ofMeas_inTimeSteps : (ofMeas K u rdL rdW hrd).InTimeSteps id :=
  ofTableW_inTimeSteps _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) one_le_two (length_shP_le K)

end Kit

end HilbertMB
