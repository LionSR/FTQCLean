/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Compiled.Decoder

/-!
# The decoder of an exRec on a run with input errors

In a simulation an exRec does not start from the error-free state: its data blocks carry the
errors left by the exRecs before it, while its ancilla blocks are fresh. AGP's malignant sets
quantify over these input errors (arXiv:quant-ph/0504218, §8.2; Definition 14.7 of the book): a
set of locations is benign when no input error and no faults on it make the ancillas accepted and
the rectangle incorrect. This module reads the decoder of an exRec on the CSS run that starts from
a state whose data qubits carry an input error `u` and whose other qubits are clean: the records
are the bits of the frame state with input `u` plus the tape alone
(`AGP.OneBlock.Spec.record_eq_testBit_from`), acceptance read on the records is acceptance of
that frame state (`AGP.OneBlock.Spec.accepts_from_iff`), and on a set of locations that is not
malignant no faults, input error or tape make the ancillas accepted and the rectangle incorrect
(`AGP.OneBlock.Spec.not_accepts_fails_from`). With `u = 0` these are the statements of
`FT/Threshold/AGP/Compiled/Decoder`.

## Main statements

* `AGP.OneBlock.Spec.record_eq_testBit_from`: the records of a run from a state with input errors.
* `AGP.OneBlock.Spec.accepts_from_iff`: acceptance read on those records.
* `AGP.OneBlock.Spec.not_accepts_fails_from`: **the certificates apply with input errors**.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 12.3, Definition 14.7.
-/

namespace AGP

open FrameCircuit

namespace OneBlock

namespace Spec

variable {D : Spec}

/-- **The record of a measurement read in the picture `p`** of a CSS run with frame faults and a
tape, from a state whose qubits carry the bits of `u`, is the bit of its qubit in the frame state
with input `u` plus the state of the tape alone. -/
theorem record_eq_testBit_from [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hw : D.w ≤ D.Q)
    (hm : D.IsMeasuredLast) (p : Pic) (φ : ℕ → ℕ) (ω : Fin D.n → Bool)
    {s : CSSTower.PSt (Fin D.Q) (Fin D.n)} {u : ℕ} (hs : ∀ q : Fin D.Q, s.v q = u.testBit q)
    (hu : u < 2 ^ D.Q) {i : ℕ} (hi : i < D.n) {q : ℕ} (hq : (D.opAt i).measuredIn p = some q) :
    (CSSTower.run (fun i => p.basis (D.circuit.basis i)) D.circuit.prog (D.pfault p φ) ω s).r
        (Fin.ofNat D.n i) =
      (D.final p φ u ^^^ D.tapeState p ω).testBit q := by
  have hi' : i < (D.pre ++ D.post).length := (length_ops D).symm ▸ hi
  have hqm : q < D.Q :=
    (hD _ (List.getElem_mem hi')).1 q (opAt_eq hi' ▸ Op.mem_qubits_of_measuredIn hq)
  have h2 := run_r_eq_v (β := fun i : Fin D.n => p.basis (D.opAt i).basis) (F := D.pfault p φ)
    (ω := ω) (Fin.ofNat D.n) p φ 0 (D.pre ++ D.post) (fun j hj => by
      have hn : j < D.n := length_ops D ▸ hj
      simp only [Nat.zero_add, pfault, val_ofNat_n hn, opAt_eq hj]
      exact ⟨hD _ (List.getElem_mem hj), trivial, trivial⟩) hm
    (fun a ha b hb hab => by
      have := congrArg Fin.val hab
      rwa [Nat.zero_add, Nat.zero_add, val_ofNat_n (length_ops D ▸ ha),
        val_ofNat_n (length_ops D ▸ hb)] at this) hi' (opAt_eq hi' ▸ hq) s
  rw [Nat.zero_add] at h2
  rw [testBit_final_xor_tapeState hD hw p φ ω hs hu q]
  unfold cssBitTape
  rw [dite_eq_left hqm]
  exact h2.trans (congrArg _ (Fin.ext (by simp [Nat.mod_eq_of_lt hqm])))

/-- **Acceptance read on the records of a run with input errors**: for any frame faults `G` and
any tape `ω`, a state whose bits at the qubits measured in the picture `p` are the records of the
CSS run from a state with the bits of `u` is accepted exactly when the frame state of the frame
faults of `G` with input `u` is. -/
theorem accepts_from_iff [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hw : D.w ≤ D.Q)
    (hm : D.IsMeasuredLast) {p : Pic} (hR : D.ReadsRecords p) (G : Fin D.n → CSSTower.PF)
    (ω : Fin D.n → Bool) {s : CSSTower.PSt (Fin D.Q) (Fin D.n)} {u : ℕ}
    (hs : ∀ q : Fin D.Q, s.v q = u.testBit q) (hu : u < 2 ^ D.Q) {x : ℕ}
    (hx : ∀ i < D.n, ∀ q, (D.opAt i).measuredIn p = some q →
      x.testBit q =
        (CSSTower.run (fun i => p.basis (D.circuit.basis i)) D.circuit.prog G ω s).r
          (Fin.ofNat D.n i)) :
    D.Accepts p x ↔ D.Accepts p (D.final p (D.toFrame p G) u) := by
  rw [← accepts_xor_iff (s := D.final p (D.toFrame p G) u)
    (t := D.tapeState p (ω + D.tapeShift p G)) fun i hi => valAt_tapeState hR _ hi]
  refine accepts_congr fun q hq => ?_
  obtain ⟨i, hi, hiq⟩ := exists_measuredIn hR.1 hq
  rw [hx i hi q hiq, ← record_eq_testBit_from hD hw hm p _ _ hs hu hi hiq]
  exact congrFun (run_eq_frame hD hm p G ω s).1 _

/-- **The certificates apply with input errors**: if the set `S` of locations is not malignant,
then for no frame faults `G` on `S`, no input error `u` on the data qubits and no tapes are the
ancillas of the picture `p` accepted on the records of the CSS run from the state with the bits of
`u` while the rectangle is incorrect on that run. -/
theorem not_accepts_fails_from [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hw : D.w ≤ D.Q)
    (hm : D.IsMeasuredLast) {S : Finset ℕ} (hS : ¬ D.IsMalignant S) {p : Pic}
    (hR : D.ReadsRecords p) (G : Fin D.n → CSSTower.PF) (hG : ∀ l, G l ≠ 0 → (l : ℕ) ∈ S)
    (ω ω' : Fin D.n → Bool) {s : CSSTower.PSt (Fin D.Q) (Fin D.n)} {u : ℕ}
    (hs : ∀ q : Fin D.Q, s.v q = u.testBit q) (hu : u < 2 ^ D.w) {x y : ℕ}
    (hx : ∀ i < D.n, ∀ q, (D.opAt i).measuredIn p = some q →
      x.testBit q =
        (CSSTower.run (fun i => p.basis (D.circuit.basis i)) D.circuit.prog G ω s).r
          (Fin.ofNat D.n i))
    (hy : ∀ b, y.testBit b = D.cssBitTape p (D.toFrame p G) ω' s b) :
    ¬ (D.Accepts p x ∧ D.Fails p y) := by
  have huQ : u < 2 ^ D.Q := hu.trans_le (Nat.pow_le_pow_right two_pos hw)
  rw [accepts_from_iff hD hw hm hR G ω hs huQ hx, fails_tape_iff hD hw hR _ ω' hs huQ hy]
  exact not_accepts_fails_of_not_isMalignant hS p hG hu

end Spec

end OneBlock

end AGP
