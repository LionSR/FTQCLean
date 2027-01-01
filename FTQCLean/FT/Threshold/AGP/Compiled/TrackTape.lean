/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Compiled.TapeShift

/-!
# The decoder of `FT(C)` is additive in records of zero syndrome

The decoder of one picture of `FT(C)` (`AGP.Compile.track`) reads the records of an EC gadget
only through the syndrome of its syndrome word, and decodes the word of a transversal measurement
with the nearest codeword. Records whose syndrome words and measurement words all have zero
syndrome, as those of the tape alone (the tape adds codewords of the picture that does not see it),
therefore pass through it additively: the estimated frames do not move, and each decoded record
moves by the parity of the measured word (`AGP.Compile.track_add`). The records of a run are
additive in the tape (`CSSTower.Circuit.record_add_tape`), so the decoded records of `FT(C)` with a
tape are those without it plus those of the tape alone (`AGP.Compile.decRp_add_tape`).

## Main statements

* `AGP.Compile.foldl_trStep_add`, `AGP.Compile.track_add`: the decoder on records of zero
  syndrome.
* `CSSTower.Circuit.record_add_tape`: the records are additive in the tape.
* `AGP.Compile.decRp_add_tape`, `AGP.Compile.decR_add_tape`, `AGP.Compile.outcome_ft_add_tape`:
  the decoded records and the outcome of `FT(C)` are additive in a tape whose records have zero
  syndrome.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§5, 8.1;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 10.1, Section 12.3, Definition 10.6.
-/

namespace CSSTower

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-- The sum of two zero states is the zero state. -/
theorem zero_add_zero : (0 : PSt C.Q C.L) + 0 = 0 := by
  ext <;> simp [PSt.add_v, PSt.add_r]

/-- **The X picture is additive in the tape**: the run with the faults `F` and the tape `ω + ω'`
is the run with `F` and `ω` plus the run of the tape `ω'` alone. -/
theorem xRun_add_tape (F : C.L → Fault) (ω ω' : C.L → Bool) :
    C.xRun F (ω + ω') = C.xRun F ω + C.xRun 0 ω' := by
  have h := run_add C.basis C.prog (fun l => (F l).1) (fun l => ((0 : C.L → Fault) l).1) ω ω'
    0 0
  have e : ((fun l => (F l).1) + fun l => ((0 : C.L → Fault) l).1) = fun l => (F l).1 := by
    funext l
    simp
  rw [e, zero_add_zero C] at h
  exact h

/-- **The Z picture is additive in the tape.** -/
theorem zRun_add_tape (F : C.L → Fault) (ω ω' : C.L → Bool) :
    C.zRun F (ω + ω') = C.zRun F ω + C.zRun 0 ω' := by
  have h := run_add (fun l => !C.basis l) C.prog (fun l => (F l).2)
    (fun l => ((0 : C.L → Fault) l).2) ω ω' 0 0
  have e : ((fun l => (F l).2) + fun l => ((0 : C.L → Fault) l).2) = fun l => (F l).2 := by
    funext l
    simp
  rw [e, zero_add_zero C] at h
  exact h

/-- **The records are additive in the tape**: those with the faults `F` and the tape `ω + ω'` are
those with `F` and `ω` plus those of the tape `ω'` alone. -/
theorem record_add_tape (F : C.L → Fault) (ω ω' : C.L → Bool) :
    C.record F (ω + ω') = C.record F ω + C.record 0 ω' := by
  funext l
  simp only [record, Pi.add_apply, xRun_add_tape, zRun_add_tape, PSt.add_r]
  split_ifs <;> rfl

end Circuit

end CSSTower

namespace AGP

namespace Compile

open CSSTower

section Track

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}

/-- The record of a gadget location is additive in the records. -/
theorem gadRec_add (r r' : Site P → Bool) (j : L) (n : ℕ) :
    gadRec (r + r') j n = gadRec r j n + gadRec r' j n := by
  unfold gadRec
  split_ifs <;> rfl

/-- The syndrome word of an EC gadget is additive in the records. -/
theorem ecWord_add (p : Pic) (r r' : Site P → Bool) (k : CSSTower.Lnk P) :
    ecWord p (r + r') k = ecWord p r k + ecWord p r' k := by
  funext i
  simp only [ecWord, ecRec, Pi.add_apply]
  split_ifs <;> rfl

/-- The word of a measurement gadget is additive in the records. -/
theorem measWord_add (r r' : Site P → Bool) (l : L) :
    measWord (r + r') l = measWord r l + measWord r' l := by
  funext i
  exact gadRec_add r r' l i

variable {p : Pic} {r r' : Site P → Bool} (hE : ∀ k, CSSTower.syn (ecWord p r' k) = 0)
  (hM : ∀ l, CSSTower.syn (measWord r' l) = 0)

/-- Updating a sum is the sum of the updates. -/
theorem update_add {α : Type} [DecidableEq α] (f g : α → Bool) (a : α) (x y : Bool) :
    Function.update (f + g) a (x + y) = Function.update f a x + Function.update g a y := by
  funext b
  simp only [Function.update_apply, Pi.add_apply]
  split_ifs <;> rfl

include hM in
/-- **The decoder through a gadget** on records of zero syndrome. -/
theorem trGad_add (b : Bool) (l : L) (tr tr' : TrSt Q L) (htr' : tr'.est = 0)
    (op : CSSTower.Op Q) :
    trGad P p b l (r + r') ⟨tr.est, tr.reg + tr'.reg⟩ op =
        ⟨(trGad P p b l r tr op).est, (trGad P p b l r tr op).reg + (trGad P p b l r' tr' op).reg⟩
      ∧ (trGad P p b l r' tr' op).est = 0 := by
  cases op with
  | prep q => simp [trGad, htr']
  | cnot a c h =>
    unfold trGad
    split_ifs <;> simp [htr']
  | meas q =>
    unfold trGad
    split_ifs
    · exact ⟨rfl, htr'⟩
    · refine ⟨?_, htr'⟩
      simp only [htr', Pi.zero_apply, add_zero, CSSTower.dec_of_syn (hM l), measWord_add,
        add_comm (measWord r l), add_assoc, CSSTower.dec_add_of_syn (hM l), ← update_add,
        add_comm (CSSTower.par (measWord r' l))]
  | wait q => exact ⟨rfl, htr'⟩

include hE in
/-- **The decoder through an EC gadget** on records of zero syndrome. -/
theorem trEC_add (k : CSSTower.Lnk P) (tr tr' : TrSt Q L) (htr' : tr'.est = 0) :
    trEC P p k (r + r') ⟨tr.est, tr.reg + tr'.reg⟩ =
        ⟨(trEC P p k r tr).est, (trEC P p k r tr).reg + (trEC P p k r' tr').reg⟩
      ∧ (trEC P p k r' tr').est = 0 := by
  simp only [trEC, htr', Pi.zero_apply, add_zero, ecWord_add, CSSTower.syn_add, hE k,
    CSSTower.corr_zero, Function.update_eq_self_iff, and_true]

include hE in
/-- **The decoder through the EC gadgets of a location** on records of zero syndrome. -/
theorem trEcs_add (l : L) (qs : List Q) (tr tr' : TrSt Q L) (htr' : tr'.est = 0) :
    trEcs P p l (r + r') ⟨tr.est, tr.reg + tr'.reg⟩ qs =
        ⟨(trEcs P p l r tr qs).est, (trEcs P p l r tr qs).reg + (trEcs P p l r' tr' qs).reg⟩
      ∧ (trEcs P p l r' tr' qs).est = 0 := by
  induction qs generalizing tr tr' with
  | nil => exact ⟨rfl, htr'⟩
  | cons q qs ih =>
    simp only [trEcs, List.foldl_cons] at ih ⊢
    split_ifs with h
    · obtain ⟨h1, h2⟩ := trEC_add hE ⟨(l, q), h⟩ tr tr' htr'
      rw [h1]
      exact ih _ _ h2
    · exact ih tr tr' htr'

include hE hM in
/-- **The decoder on records of zero syndrome**: along any part of `C`, the decoder on `r + r'`
has the frames of the decoder on `r` and the decoded records of both added, and the decoder on
`r'` alone keeps zero frames. -/
theorem foldl_trStep_add (β : L → Bool) (xs : List (L × CSSTower.Op Q)) (tr tr' : TrSt Q L)
    (htr' : tr'.est = 0) :
    xs.foldl (trStep P p β (r + r')) ⟨tr.est, tr.reg + tr'.reg⟩ =
        ⟨(xs.foldl (trStep P p β r) tr).est,
          (xs.foldl (trStep P p β r) tr).reg + (xs.foldl (trStep P p β r') tr').reg⟩
      ∧ (xs.foldl (trStep P p β r') tr').est = 0 := by
  induction xs generalizing tr tr' with
  | nil => exact ⟨rfl, htr'⟩
  | cons x xs ih =>
    simp only [List.foldl_cons, trStep]
    obtain ⟨g1, g2⟩ := trGad_add hM (β x.1) x.1 tr tr' htr' x.2
    rw [g1]
    obtain ⟨e1, e2⟩ := trEcs_add hE x.1 x.2.supp _ _ g2
    rw [e1]
    exact ih _ _ e2

include hE hM in
/-- **The decoder of `FT(C)` on records of zero syndrome**: the estimated frames are those of `r`,
and the decoded records are those of `r` plus those of `r'`. -/
theorem track_add (β : L → Bool) :
    track P p β (r + r') = ⟨(track P p β r).est, (track P p β r).reg + (track P p β r').reg⟩ := by
  have h := (foldl_trStep_add (r := r) hE hM β P ⟨0, 0⟩ ⟨0, 0⟩ rfl).1
  rw [add_zero] at h
  exact h

include hE hM in
/-- **The decoder of the first locations on records of zero syndrome.** -/
theorem trackUpto_add (β : L → Bool) (i : ℕ) :
    trackUpto P β p (r + r') i =
      ⟨(trackUpto P β p r i).est, (trackUpto P β p r i).reg + (trackUpto P β p r' i).reg⟩ := by
  have h := (foldl_trStep_add (r := r) hE hM β (P.take i) ⟨0, 0⟩ ⟨0, 0⟩ rfl).1
  rw [add_zero] at h
  exact h

end Track

section Decoded

variable {Out : Type} (C : CSSTower.Circuit Out) (zf : CSSTower.Lnk C.prog → Bool)

/-- **The decoded records of `FT(C)` are additive in the tape** when the records of the tape alone
have zero syndrome in the picture: those with the faults `F` and the tape `ω + ω'` are those with
`F` and `ω` plus those of the tape `ω'` alone. -/
theorem decRp_add_tape (p : Pic) (F : (ft C zf).L → CSSTower.Fault) (ω ω' : (ft C zf).L → Bool)
    (hE : ∀ k, CSSTower.syn (ecWord p ((ft C zf).record 0 ω') k) = 0)
    (hM : ∀ l, CSSTower.syn (measWord ((ft C zf).record 0 ω') l) = 0) (l : C.L) :
    decRp C zf F (ω + ω') p l = decRp C zf F ω p l + decRp C zf 0 ω' p l := by
  simp only [decRp, CSSTower.Circuit.record_add_tape]
  have h := track_add (P := C.prog) (p := p) (r := (ft C zf).record F ω)
    (r' := (ft C zf).record 0 ω') hE hM C.basis
  exact congrArg (fun t : TrSt C.Q C.L => t.reg l) h

/-- **The decoded records of `FT(C)` are additive in a tape whose records have zero syndrome** in
both pictures. -/
theorem decR_add_tape (F : (ft C zf).L → CSSTower.Fault) (ω ω' : (ft C zf).L → Bool)
    (hE : ∀ p k, CSSTower.syn (ecWord p ((ft C zf).record 0 ω') k) = 0)
    (hM : ∀ l, CSSTower.syn (measWord ((ft C zf).record 0 ω') l) = 0) (l : C.L) :
    decR C zf F (ω + ω') l = decR C zf F ω l + decR C zf 0 ω' l := by
  unfold decR
  split_ifs
  · exact decRp_add_tape C zf .Z F ω ω' (hE .Z) hM l
  · exact decRp_add_tape C zf .X F ω ω' (hE .X) hM l

/-- **The outcome of `FT(C)` with a tape of zero syndrome added**: the readout of `C` applied to
the decoded records without it plus those of the tape alone. -/
theorem outcome_ft_add_tape (F : (ft C zf).L → CSSTower.Fault) (ω ω' : (ft C zf).L → Bool)
    (hE : ∀ p k, CSSTower.syn (ecWord p ((ft C zf).record 0 ω') k) = 0)
    (hM : ∀ l, CSSTower.syn (measWord ((ft C zf).record 0 ω') l) = 0) :
    (ft C zf).outcome F (ω + ω') =
      C.readout fun l => C.isMeasAt l && (decR C zf F ω l + decR C zf 0 ω' l) := by
  rw [outcome_ft]
  simp only [decR_add_tape C zf F ω ω' hE hM]

end Decoded

end Compile

end AGP
