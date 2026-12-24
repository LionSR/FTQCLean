/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitMeasShapes
import FTQCLean.FT.Generic.KitOfTable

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
are fault-tolerant gadgets, their outcomes are in the classical memory.

## Main definitions

* `Kit.ofMeas`: the gadget table of a kit with measurements.

## Main statements

* `Kit.ofMeas_isFTF`: it is fault tolerant, the gadget of the magic state being correct without
  faults only (Gottesman, Sections 13.3, 13.5).
* `Kit.ofMeas_isFT`: without the magic state it is fault tolerant.
* `Kit.ofMeas_fragLocal`: the magic state is prepared at most once in a gadget.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.5, 10.10, 10.11, 10.13–10.18; Section 15.3.1.
-/

namespace HilbertMB

open HilbertStrip SteaneKit

namespace KitMeas

/-- The error correction is a program over the alphabet. -/
theorem fits_ecP {t : ℕ} (K : MeasKit t) (u : Prop) : Fits u K.ecP := fun m hm =>
  ⟨K.ecP_ok m hm, fun a ha => absurd (ha ▸ hm) (K.ecP_prepT a)⟩

end KitMeas

namespace Kit

open KitMeas

variable {t : ℕ} (K : MeasKit t) (u : Prop) {Rd : Type} (rdL : F2 → Rd)
  (rdW : (K.A → Rd) → Rd) (hrd : ∀ l s σ, K.code.D (l, s) σ ≠ 0 → rdW (rdL ∘ σ) = rdL l)
  (h2 : ∀ {B Bc : Type} (k : MLoc B Bc), k.Ok → (∀ b, k ≠ .idle b) → 2 ≤ (K.prog k).length)
  (h2e : 2 ≤ K.ecP.length)

/-- **The gadget table of a kit with measurements** (Gottesman, Definition 10.5), over the qubit
alphabet with the readable part `rdL` of a basis state: `rdW` reads that part of the logical basis
state off a readout of the block. The gadget of a shape is the program of the kit for one or two
logical locations; the scratch memory of a block holds the record of its outcomes. -/
noncomputable def ofMeas :
    Kit (alph u rdL) (alph u rdL) K.A (Fin (2 * K.L) → F2) K.Rq :=
  ofTable (A' := alph u rdL) rdL K.code rdW hrd (2 * K.L) (fits_ecP K u) h2e
    (sh := shP (u := u) K) (shP_fits K) (two_le_length_shP K h2) (length_shP_le K) par (lab K)
    ar_pos 2 ar_le_two

/-! ### Fault tolerance -/

/-- **The gadget table of a kit with measurements is fault tolerant** (Gottesman,
Definition 10.5), the gadget of the magic state being correct without faults. -/
theorem ofMeas_isFTF : (ofMeas K u rdL rdW hrd h2 h2e).IsFTF t isInj :=
  (ofTable_isFTFOn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K.filt_eq K.pass_mono (shP_sim K)
    (K.ecP_length.trans (by omega)) (K.ec_sim 0)).isFTF

/-- **Without the magic state the gadget table is fault tolerant** (Gottesman,
Definition 10.5). -/
theorem ofMeas_isFT (hu : ¬u) : (ofMeas K u rdL rdW hrd h2 h2e).IsFT t :=
  (ofMeas_isFTF K u rdL rdW hrd h2 h2e).isFT _ (isInj_eq_false hu)

/-- **The magic state is prepared at most once in a gadget**, and only in its own gadget
(Gottesman, Sections 13.3, 13.5). -/
theorem ofMeas_fragLocal : (ofMeas K u rdL rdW hrd h2 h2e).FragLocal isInj isInj :=
  ofTable_fragLocal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K.ecP_prepT (prepT_notMem_shP K)
    (shP_unique K)

end Kit

end HilbertMB
