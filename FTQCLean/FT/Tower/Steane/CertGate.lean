/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane.CertDet
import FTQCLean.FT.Tower.Tableau.MeasEnc

/-!
# Outputs of the gate fragments of the Steane code

At a record with trivial syndromes the tracked frame of a preparation at frame `0` is `0`
(`Steane.gateTrack_zero_of_syn`), and the readout of a measurement is the parity of its string,
a sign bit of the record. The output of a gate fragment that neither prepares nor measures is its
input followed by the logical gate. The output is described by the tableau
run of the logical gate on the reference qubits (`Reflect.fixes_runM_ref`); the factorizations
themselves are in `FTQCLean.FT.Tower.Steane.CertFactor`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.1
(transversal gates of the Steane code); Aliferis–Gottesman–Preskill, quant-ph/0504218, §3.

## Main statements

* `FTQCLean.Tower.Steane.gateTrack_zero_of_syn`, `FTQCLean.Tower.Steane.ecTrack_zero_of_syn`:
  trivial syndromes give the tracked frame `0`.
* `FTQCLean.Tower.Steane.fixes_gateTm`: the description of the output of a gate fragment.
-/

open Finset Matrix FTQCLean.Semantics

namespace FTQCLean.Tower.Steane

open Reflect Noiseless _root_.FTQCLean.Tower.Tableau

/-! ### Trivial syndromes -/

theorem gateTrack_zero_of_syn (k : Kind) {t : (numFrag k).Loc → F2}
    (ht : (gateRule k).syn t = 0) :
    gateTrack k 0 t = 0 := by
  rw [gateTrack_eq, extendInl_zero, Frag.outFrame_zero_zero, Frag.flipIn_zero_zero,
    restrictInl_zero, zero_add, add_zero, (gateRule k).eval_of_syn_eq_zero ht]
  rfl

set_option maxRecDepth 4000 in
theorem ecTrack_zero_of_syn {t : ecFrag.Loc → F2} (ht : ecRule.syn t = 0) : ecTrack 0 t = 0 := by
  rw [ecTrack_eq, extendInl_zero, Frag.outFrame_zero_zero, Frag.flipIn_zero_zero,
    restrictInl_zero, zero_add, add_zero, ecRule.eval_of_syn_eq_zero ht]
  rfl

theorem logicalValue_of_syn (k : Kind) {t : (numFrag k).Loc → F2}
    (ht : synVec (strG k t 0) = 0) :
    logicalValue (strG k t 0) = sgnBit (rowPos 0 3) (posRec (numFrag k) t) := by
  rw [logicalValue_eq_eval, SynRule.eval]
  change _ + corrParity (synVec (strG k t 0)) = _
  rw [ht, ← clsVec_strG]
  change clsVec (strG k t 0) 3 + corrParity 0 = _
  rw [show corrParity 0 = 0 by decide, add_zero]

theorem posRec_numFrag_eq_zero (k : Kind) (t : (numFrag k).Loc → F2) (m : ℕ) (hm : 1000 ≤ m) :
    posRec (numFrag k) t m = 0 := by
  refine (posRec_frag (numG k) (gateOps k) (valid_gateOps k) t m).trans (dite_eq_right ?_)
  rw [length_gateOps]
  split_ifs <;> omega

set_option maxRecDepth 4000 in
theorem posRec_ecFrag_eq_zero (t : ecFrag.Loc → F2) (m : ℕ) (hm : 1000 ≤ m) :
    posRec ecFrag t m = 0 := by
  refine (posRec_frag numE ecOps valid_ecOps t m).trans (dite_eq_right ?_)
  rw [length_ecOps]
  omega

/-! ### The logical gate on the reference qubits -/

/-- The number of the first reference qubit of the gate fragment of a kind. -/
def gBase (k : Kind) : ℕ := 7 * k.arity + 14

/-- The numbering of the reference qubits of the gate fragment of a kind. -/
abbrev NR (k : Kind) : Num (Fin k.arity) := Num.ref k (gBase k)

/-- The description of the output of the gate fragment of a kind, as masks: the logical gate run
on the reference qubits. -/
def gateTm (k : Kind) : List MP :=
  (runM (gpos k) [refOp k (gBase k)] 1000 (S0m k)).map (stripM 1000)

/-- The input with frame `0` of the gate fragment of a kind. -/
noncomputable def gIn0 (k : Kind) :
    Matrix (Fin k.arity × Fin 7 ⊕ Fin 14 → F2) (Fin k.arity → F2) ℂ :=
  encLoc (steane.gateBlk k) Sum.inr (fun _ => steaneEnc 0)

theorem fixes_gateTm (k : Kind) (hk : ¬k.IsPrep) (t : (numFrag k).Loc → F2) :
    ∀ g ∈ (gateTm k).map (decP (NG k)),
      g.Fixes (posRec (numFrag k) t)
        (Tableau.vec (gIn0 k * (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0)) := by
  have h := fixes_runM_ref (NR k) (NG k) (enum_NG k) (fun _ => rfl) [refOp k (gBase k)]
    (valid_refOp k (gBase k))
    1000 (posRec (numFrag k) t) (posRec_numFrag_eq_zero k t) (S0m k) (gIn0 k)
    (fun e he => fixes_S0m k hk e he _)
  simp only [Num.toOps, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    toOp_refOp k (gBase k)] at h
  exact h

end FTQCLean.Tower.Steane
