/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Compiled.DecoderInput
import FTQCLean.FT.Threshold.AGP.Compiled.PieceRun

/-!
# The certificate of an exRec read on a CSS run

The certificate of an AGP exRec (`AGP.OneBlock.Spec`) decides acceptance and incorrectness on a
state of its frame circuit: the bits of its qubits after the exRec and, above them, the bits of its
data blocks at the input boundary of the rectangle. This file reads that state off a run of the
CSS circuit of the exRec (`AGP.OneBlock.Spec.circuit`) with any faults `G` and any tape `ω`, from a
state with an input error on the data blocks only (`AGP.OneBlock.Spec.certY`):

* a qubit that no location measures carries its bit in the run;
* a qubit measured in the picture carries the record of its measurement;
* the copy of a data bit carries its bit in the run of the locations before the input boundary,
  when none of them measures it.

The certificate applies to this state: if the faulty locations do not form a malignant set, the
ancillas of the picture are not accepted on it while the rectangle is incorrect
(`AGP.OneBlock.Spec.not_accepts_fails_certY`).

## Main definitions

* `AGP.OneBlock.Spec.certY`: the state of the certificate read on a CSS run.

## Main statements

* `AGP.OneBlock.Spec.not_accepts_fails_certY`: the certificate applies to it.
* `AGP.OneBlock.Spec.testBit_certY_of_unmeasured`, `AGP.OneBlock.Spec.testBit_certY_of_measuredIn`,
  `AGP.OneBlock.Spec.testBit_certY_input`: its bits.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 12.3, Definition 14.7.
-/

namespace AGP

open FrameCircuit

/-- No location of an initial part of a list acts on a qubit measured earlier in it. -/
theorem isMeasuredLast_of_append {l : List Op} (l' : List Op) (h : IsMeasuredLast (l ++ l')) :
    IsMeasuredLast l := by
  induction l with
  | nil => trivial
  | cons o l ih => exact ⟨fun q hq o' ho' => h.1 q hq o' (List.mem_append_left _ ho'), ih h.2⟩

namespace OneBlock

namespace Spec

variable {D : Spec} [NeZero D.n] [NeZero D.Q]

/-- **The locations before the input boundary as a frame run**: on a qubit that none of them
measures, their run with the faults `G` and the tape `ω` is their run with the frame faults of `G`
and the tape shifted by `G`. -/
theorem run_pre_eq_frame (hD : D.IsCSS) (hm : D.IsMeasuredLast) (p : Pic)
    (G : Fin D.n → CSSTower.PF) (ω : Fin D.n → Bool) (s : CSSTower.PSt (Fin D.Q) (Fin D.n))
    (q : Fin D.Q) (hq : ∀ o ∈ D.pre, (q : ℕ) ∉ o.measured) :
    (CSSTower.run (fun i => p.basis (D.circuit.basis i)) (cssProg D.Q (Fin.ofNat D.n) 0 D.pre)
        G ω s).v q =
      (CSSTower.run (fun i => p.basis (D.circuit.basis i)) (cssProg D.Q (Fin.ofNat D.n) 0 D.pre)
        (D.pfault p (D.toFrame p G)) (ω + D.tapeShift p G) s).v q := by
  set P := cssProg D.Q (Fin.ofNat D.n) 0 D.pre
  set β := fun i : Fin D.n => p.basis (D.circuit.basis i)
  set M := fun l : Fin D.n => (D.opAt l).residue p (G l)
  have hsub : ∀ y ∈ P, y ∈ cssProg D.Q (Fin.ofNat D.n) 0 (D.pre ++ D.post) := fun y hy => by
    rw [cssProg_append]
    exact List.mem_append_left _ hy
  have hlen : ∀ i < D.pre.length, i < D.n := fun i hi => by
    have := length_ops D
    rw [List.length_append] at this
    omega
  have h1 : CSSTower.run β P G ω s =
      CSSTower.run β P (D.pfault p (D.toFrame p G) + M) (ω + D.tapeShift p G) s := by
    refine CSSTower.run_congr_step (fun y hy s' => ?_) s
    obtain ⟨h2, hok⟩ := mem_cssProg hD (hsub y hy)
    rw [h2, Pi.add_apply, Pi.add_apply, pfault_toFrame]
    exact step_eq_toFrame hok p y.1 (G y.1) (ω y.1) s'
  have h3 := CSSTower.run_add β P (D.pfault p (D.toFrame p G)) M (ω + D.tapeShift p G) 0 s 0
  have hs0 : s + 0 = s := by ext <;> simp
  rw [add_zero, hs0] at h3
  have h4 := run_residue (β := β) (M := M) (Fin.ofNat D.n) p G 0 D.pre
    (fun i hi => by
      have hn : i < D.n := hlen i hi
      have hi' : i < (D.pre ++ D.post).length := by rw [List.length_append]; omega
      have he : D.opAt i = D.pre[i] := by
        rw [opAt_eq hi', List.getElem_append_left hi]
      refine ⟨hD _ (List.mem_append_left _ (List.getElem_mem hi)), ?_, ?_⟩
      · change p.basis (D.opAt (Fin.ofNat D.n (0 + i) : ℕ)).basis = _
        rw [Nat.zero_add, val_ofNat_n hn, he]
      · change (D.opAt (Fin.ofNat D.n (0 + i) : ℕ)).residue p _ = _
        rw [Nat.zero_add, val_ofNat_n hn, he])
    (isMeasuredLast_of_append D.post hm) (s := 0) rfl
    (fun q hq => absurd hq (by simp [show (0 : Bool) = false from rfl]))
  change (CSSTower.run β P G ω s).v q =
    (CSSTower.run β P (D.pfault p (D.toFrame p G)) (ω + D.tapeShift p G) s).v q
  rw [h1, h3, CSSTower.PSt.add_v, Pi.add_apply]
  cases hb : (CSSTower.run β P M 0 0).v q
  · rw [show (false : Bool) = 0 from rfl, add_zero]
  · rcases h4.2 q hb with h | ⟨o, ho, hq'⟩
    · exact absurd h (by simp [show (0 : Bool) = false from rfl])
    · exact absurd hq' (hq o ho)

variable (D) in
/-- **The state of the certificate read on a CSS run** in the picture `p`, with the faults `G`, the
tape `ω` and the initial state `s`: the bits of the CSS run with the frame faults of `G` and the
tape shifted by `G`, with the copy of the data blocks at the input boundary above them. -/
def certY (p : Pic) (G : Fin D.n → CSSTower.PF) (ω : Fin D.n → Bool)
    (s : CSSTower.PSt (Fin D.Q) (Fin D.n)) : ℕ :=
  ofBits (D.cssBitTape p (D.toFrame p G) (ω + D.tapeShift p G) s) (D.Q + D.w)

/-- The bits of `AGP.OneBlock.Spec.certY` are those of `AGP.OneBlock.Spec.cssBitTape`. -/
theorem testBit_certY (p : Pic) (G : Fin D.n → CSSTower.PF) (ω : Fin D.n → Bool)
    (s : CSSTower.PSt (Fin D.Q) (Fin D.n)) (b : ℕ) :
    (D.certY p G ω s).testBit b = D.cssBitTape p (D.toFrame p G) (ω + D.tapeShift p G) s b := by
  rw [certY, testBit_ofBits]
  by_cases hb : b < D.Q + D.w
  · simp [hb]
  · simp only [hb, decide_false, Bool.false_and]
    have h1 : ¬ b < D.Q := by omega
    have h2 : ¬ (b - D.Q < D.w ∧ b - D.Q < D.Q) := by omega
    simp only [cssBitTape, h1, h2, ↓reduceDIte]

/-- **The certificate applies to the state read on a CSS run**: if the set `S` of locations is not
malignant and the faults `G` lie on `S`, then from an input error on the data blocks the ancillas
of the picture `p` are not accepted while the rectangle is incorrect. -/
theorem not_accepts_fails_certY (hD : D.IsCSS) (hw : D.w ≤ D.Q) {S : Finset ℕ}
    (hS : ¬ D.IsMalignant S) {p : Pic} (hR : D.ReadsRecords p) (G : Fin D.n → CSSTower.PF)
    (hG : ∀ l, G l ≠ 0 → (l : ℕ) ∈ S) (ω : Fin D.n → Bool)
    {s : CSSTower.PSt (Fin D.Q) (Fin D.n)} {u : ℕ} (hs : ∀ q : Fin D.Q, s.v q = u.testBit q)
    (hu : u < 2 ^ D.w) :
    ¬ (D.Accepts p (D.certY p G ω s) ∧ D.Fails p (D.certY p G ω s)) := by
  have huQ : u < 2 ^ D.Q := hu.trans_le (Nat.pow_le_pow_right two_pos hw)
  rw [accepts_tape_iff hD hw hR _ _ hs huQ (testBit_certY p G ω s),
    fails_tape_iff hD hw hR _ _ hs huQ (testBit_certY p G ω s)]
  exact not_accepts_fails_of_not_isMalignant hS p hG hu

/-- **A qubit that no location measures carries its bit in the run.** -/
theorem testBit_certY_of_unmeasured (hD : D.IsCSS) (hm : D.IsMeasuredLast) (p : Pic)
    (G : Fin D.n → CSSTower.PF) (ω : Fin D.n → Bool) (s : CSSTower.PSt (Fin D.Q) (Fin D.n))
    (q : Fin D.Q) (hq : ∀ o ∈ D.pre ++ D.post, (q : ℕ) ∉ o.measured) :
    (D.certY p G ω s).testBit q =
      (CSSTower.run (fun i => p.basis (D.circuit.basis i)) D.circuit.prog G ω s).v q := by
  rw [testBit_certY]
  simp only [cssBitTape, q.isLt, ↓reduceDIte]
  exact ((run_eq_frame hD hm p G ω s).2 q hq).symm

/-- **A qubit measured in the picture carries the record of its measurement.** -/
theorem testBit_certY_of_measuredIn (hD : D.IsCSS) (hw : D.w ≤ D.Q) (hm : D.IsMeasuredLast)
    (p : Pic) (G : Fin D.n → CSSTower.PF) (ω : Fin D.n → Bool)
    {s : CSSTower.PSt (Fin D.Q) (Fin D.n)} {u : ℕ} (hs : ∀ q : Fin D.Q, s.v q = u.testBit q)
    (hu : u < 2 ^ D.w) {i : ℕ} (hi : i < D.n) {q : ℕ} (hq : (D.opAt i).measuredIn p = some q) :
    (D.certY p G ω s).testBit q =
      (CSSTower.run (fun i => p.basis (D.circuit.basis i)) D.circuit.prog G ω s).r
        (Fin.ofNat D.n i) := by
  have huQ : u < 2 ^ D.Q := hu.trans_le (Nat.pow_le_pow_right two_pos hw)
  rw [testBit_certY, ← testBit_final_xor_tapeState hD hw p _ _ hs huQ,
    ← record_eq_testBit_from hD hw hm p _ _ hs huQ hi hq]
  exact congrFun (run_eq_frame hD hm p G ω s).1 _ |>.symm

/-- **The copy of a data bit carries its bit before the input boundary**, when no location before
the boundary measures it. -/
theorem testBit_certY_input (hD : D.IsCSS) (hm : D.IsMeasuredLast) (p : Pic)
    (G : Fin D.n → CSSTower.PF) (ω : Fin D.n → Bool) (s : CSSTower.PSt (Fin D.Q) (Fin D.n))
    {b : ℕ} (hbw : b < D.w) (hbQ : b < D.Q) (hb : ∀ o ∈ D.pre, b ∉ o.measured) :
    (D.certY p G ω s).testBit (D.Q + b) =
      (CSSTower.run (fun i => p.basis (D.circuit.basis i)) (cssProg D.Q (Fin.ofNat D.n) 0 D.pre)
        G ω s).v ⟨b, hbQ⟩ := by
  have h1 : ¬ D.Q + b < D.Q := by omega
  have h2 : b < D.w ∧ b < D.Q := ⟨hbw, hbQ⟩
  rw [testBit_certY]
  simp only [cssBitTape, h1, ↓reduceDIte, Nat.add_sub_cancel_left, h2]
  exact (run_pre_eq_frame hD hm p G ω s ⟨b, hbQ⟩ hb).symm

end Spec

end OneBlock

end AGP
