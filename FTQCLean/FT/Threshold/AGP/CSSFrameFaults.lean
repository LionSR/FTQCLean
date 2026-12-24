/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSRun

/-!
# Every fault of the CSS circuit of an AGP exRec is a frame fault

`FTQCLean.FT.Threshold.AGP.CSSRun` shows that the frame circuits in which the malignant pairs of
the AGP exRecs are counted compute runs of the shared CSS circuit (`CSSTower.Circuit`) with
particular faults (`AGP.OneBlock.Spec.fault`). This file shows the converse: every fault of that
CSS circuit gives the outcome distribution of a frame fault on the same locations. So the counts
of malignant sets are sound for the shared circuit.

A CSS fault component `f` at a location splits (`AGP.step_eq_toFrame`) into three parts:

* the frame fault `AGP.Op.toFrame p o f`, which the frame model counts;
* the flip of a qubit that a preparation or a measurement in the other basis randomizes
  (`AGP.Op.tapeShift`), absorbed by a shift of the uniform tape (`CSSTower.lawOf_comp_add`);
* at a measurement read in the picture, the flip of the measured qubit after its outcome beyond the
  outcome flip (`AGP.Op.residue`), which no record sees because no later location acts on a
  measured qubit (`AGP.OneBlock.Spec.IsMeasuredLast`).

## Main statements

* `AGP.OneBlock.Spec.run_eq_frame`: in one picture, a run with any faults has the record of a run
  with the frame faults and a shifted tape, and the same qubits except measured ones.
* `AGP.OneBlock.Spec.record_eq_frame`, `AGP.OneBlock.Spec.lawOf_outcome_eq_frame`: the same for
  both pictures, and the outcome distributions agree.
* `AGP.OneBlock.Spec.exists_frame_real`: every realization of the noisy CSS circuit confined to a
  set of locations has the outcome distribution of a frame realization confined to it.
* `AGP.OneBlock.Spec.not_accepts_fails_of_not_isMalignant`: on a set of locations that is not
  malignant, the frame fault of no CSS fault makes the ancillas accepted and the rectangle
  incorrect.
* `AGP.OneBlock.Spec.testBit_final_eq_record`: a measured qubit is not acted on afterwards, and
  the final bit of the frame circuit at that qubit is the record of the measurement.
* `AGP.OneBlock.isMeasuredLast_cnotSSpec` and its companions: the exRecs of the simulation
  measure each qubit last.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 10.1, Section 12.3, Definition 14.1.
-/

namespace CSSTower

/-- Runs agree when every location takes the same step from every state. -/
theorem run_congr_step {Q L : Type} [DecidableEq Q] [DecidableEq L]
    {β β' : L → Bool} {P : List (L × Op Q)} {F F' : L → PF} {ω ω' : L → Bool}
    (h : ∀ x ∈ P, ∀ s, step (β x.1) x.1 x.2 (F x.1) (ω x.1) s =
      step (β' x.1) x.1 x.2 (F' x.1) (ω' x.1) s) (s : PSt Q L) :
    run β P F ω s = run β' P F' ω' s := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [run_cons, run_cons, h x List.mem_cons_self]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

end CSSTower

namespace AGP

open FrameCircuit

/-- The frame fault of a CSS fault component `f` at the location `o` in the picture `p`: the
flips of the qubits that the frame model lets a fault act on, and, at a measurement read in the
picture, the flip of the outcome (which the frame model also applies to the measured qubit).
The flips of the frame model are the bits of the result (`AGP.Op.pf` reads them back). -/
def Op.toFrame : Pic → Op → CSSTower.PF → ℕ
  | .X, .prep0 _, f | .Z, .prepP _, f | _, .restG _, f | _, .restM _, f => f.1.1.toNat
  | _, .cnot _ _, f => f.1.1.toNat + 2 * f.1.2.toNat
  | .X, .measZ _, f | .Z, .measX _, f => f.2.toNat
  | .X, .prepP _, _ | .X, .measX _, _ | .Z, .prep0 _, _ | .Z, .measZ _, _ => 0

/-- The part of a CSS fault component that the uniform tape absorbs: the flip of the qubit that a
preparation or measurement in the other basis randomizes. -/
def Op.tapeShift : Pic → Op → CSSTower.PF → Bool
  | .X, .prepP _, f | .X, .measX _, f | .Z, .prep0 _, f | .Z, .measZ _, f => f.1.1
  | _, _, _ => false

/-- The part of a CSS fault component that no record sees: at a measurement read in the picture,
the flip of the measured qubit after its outcome, beyond the outcome flip. -/
def Op.residue : Pic → Op → CSSTower.PF → CSSTower.PF
  | .X, .measZ _, f | .Z, .measX _, f => ((f.1.1 + f.2, false), false)
  | _, _, _ => 0

/-- The two low bits of `a + 2 b`. -/
private theorem testBit_boolToNat_add_two_mul (a b : Bool) :
    (a.toNat + 2 * b.toNat).testBit 0 = a ∧ (a.toNat + 2 * b.toNat).testBit 1 = b := by
  cases a <;> cases b <;> decide

/-- The low bit of `a`. -/
private theorem testBit_boolToNat (a : Bool) : a.toNat.testBit 0 = a := by
  cases a <;> decide

/-- **A CSS fault splits into a frame fault, a tape shift and a residue**, at one location. -/
theorem step_eq_toFrame {m : ℕ} [NeZero m] {L : Type} [DecidableEq L] {o : Op} (ho : o.IsCSSOn m)
    (p : Pic) (l : L) (f : CSSTower.PF) (w : Bool) (s : CSSTower.PSt (Fin m) L) :
    CSSTower.step (p.basis o.basis) l (o.toCSS m) f w s =
      CSSTower.step (p.basis o.basis) l (o.toCSS m) (o.pf p (o.toFrame p f) + o.residue p f)
        (w + o.tapeShift p f) s := by
  obtain ⟨⟨a, b⟩, c⟩ := f
  obtain ⟨hlt, hnd⟩ := ho
  cases o <;> cases p <;>
    simp only [Op.qubits, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.nodup_cons, List.nodup_nil, and_true] at hlt hnd <;>
    simp only [CSSTower.step, Op.toCSS, Op.pf, Op.toFrame, Op.residue, Op.tapeShift, Pic.basis,
      Op.basis, testBit_boolToNat_add_two_mul, testBit_boolToNat, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt, hlt, hnd,
      dite_false, Prod.mk_add_mk, add_zero, Prod.fst_zero] <;>
    first | (congr 2 <;> grind) | (cases a <;> cases c <;> rfl)

/-- A shift of the tape by the tape part of a fault of the other picture changes no step of a
location in this picture: the tape bit of the other picture is unused. -/
theorem step_add_tapeShift_of_ne {m : ℕ} [NeZero m] {L : Type} [DecidableEq L] (o : Op) {p p' : Pic}
    (hp : p ≠ p') (l : L) (f g : CSSTower.PF) (w : Bool) (s : CSSTower.PSt (Fin m) L) :
    CSSTower.step (p.basis o.basis) l (o.toCSS m) f (w + o.tapeShift p' g) s =
      CSSTower.step (p.basis o.basis) l (o.toCSS m) f w s := by
  cases p <;> cases p' <;> first | exact absurd rfl hp | cases o <;>
    simp [Op.tapeShift, Op.basis, Pic.basis, Op.toCSS, CSSTower.step, Bool.add_eq_xor]

/-- A location of the CSS program of a list of locations is one of them, with its label. -/
theorem exists_of_mem_cssProg {m : ℕ} [NeZero m] {L : Type} {lbl : ℕ → L} {l : ℕ} {os : List Op}
    {x : L × CSSTower.Op (Fin m)} (hx : x ∈ cssProg m lbl l os) :
    ∃ i, ∃ hi : i < os.length, x = (lbl (l + i), os[i].toCSS m) := by
  induction os generalizing l with
  | nil => simp [cssProg] at hx
  | cons o os ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨i, hi, rfl⟩ := ih hx
      exact ⟨i + 1, by simpa using hi, by simp [Nat.add_assoc, Nat.add_comm 1 i]⟩

/-- The qubit measured at a location, in either basis. -/
def Op.measured : Op → Option ℕ
  | measZ q | measX q => some q
  | _ => none

/-- No location of the list acts on a qubit measured at an earlier location. -/
def IsMeasuredLast : List Op → Prop
  | [] => True
  | o :: os => (∀ q ∈ o.measured, ∀ o' ∈ os, q ∉ o'.qubits) ∧ IsMeasuredLast os

/-- `AGP.IsMeasuredLast` is decidable. -/
instance instDecidableIsMeasuredLast : ∀ os, Decidable (IsMeasuredLast os)
  | [] => inferInstanceAs (Decidable True)
  | _ :: os => have := instDecidableIsMeasuredLast os; inferInstanceAs (Decidable (_ ∧ _))

/-- A residue step from a state with zero record and with the qubits of the location unflipped
leaves the record zero and flips at most the measured qubit. -/
theorem step_residue {m : ℕ} [NeZero m] {L : Type} [DecidableEq L] {o : Op} (ho : o.IsCSSOn m)
    (p : Pic) (l : L) (f : CSSTower.PF) {s : CSSTower.PSt (Fin m) L} (hr : s.r = 0)
    (hv : ∀ a ∈ o.qubits, s.v (Fin.ofNat m a) = false) :
    (CSSTower.step (p.basis o.basis) l (o.toCSS m) (o.residue p f) 0 s).r = 0 ∧
      ∀ q : Fin m, (CSSTower.step (p.basis o.basis) l (o.toCSS m) (o.residue p f) 0 s).v q = true →
        s.v q = true ∨ (q : ℕ) ∈ o.measured := by
  obtain ⟨hlt, hnd⟩ := ho
  cases o <;> cases p <;>
    simp only [Op.qubits, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.nodup_cons, List.nodup_nil, and_true] at hlt hnd hv <;>
    simp only [CSSTower.step, Op.toCSS, Op.residue, Pic.basis, Op.basis, Op.measured,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff, Fin.val_ofNat,
      Nat.mod_eq_of_lt, hlt, hnd, dite_false, update_ofNat, hv, hr, Prod.fst_zero, Prod.snd_zero,
      Option.mem_def, Option.some.injEq, reduceCtorEq] <;>
    refine ⟨?_, fun q hq => ?_⟩ <;>
    first
    | trivial
    | (funext x; simp [Function.update_apply, show (0 : Bool) = false from rfl])
    | (split_ifs at hq <;> simp_all [show (0 : Bool) = false from rfl, Bool.add_eq_xor])

/-- **The residues of a run are invisible**: from a zero record and flips only on qubits that no
location acts on, the residues of the faults leave the record zero and flip only qubits that are
not acted on or are measured. -/
theorem run_residue {m : ℕ} [NeZero m] {L : Type} [DecidableEq L] (lbl : ℕ → L) (p : Pic)
    {β : L → Bool} {M : L → CSSTower.PF} (G : L → CSSTower.PF) (l : ℕ) (os : List Op)
    (h : ∀ i (hi : i < os.length), os[i].IsCSSOn m ∧ β (lbl (l + i)) = p.basis os[i].basis ∧
      M (lbl (l + i)) = os[i].residue p (G (lbl (l + i))))
    (hlast : IsMeasuredLast os) {s : CSSTower.PSt (Fin m) L} (hr : s.r = 0)
    (hv : ∀ q : Fin m, s.v q = true → ∀ o ∈ os, (q : ℕ) ∉ o.qubits) :
    (CSSTower.run β (cssProg m lbl l os) M 0 s).r = 0 ∧
      ∀ q : Fin m, (CSSTower.run β (cssProg m lbl l os) M 0 s).v q = true →
        s.v q = true ∨ ∃ o ∈ os, (q : ℕ) ∈ o.measured := by
  induction os generalizing l s with
  | nil => exact ⟨hr, fun q hq => Or.inl hq⟩
  | cons o os ih =>
    obtain ⟨hok, hβ, hM⟩ := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hok hβ hM
    rw [cssProg, CSSTower.run_cons, Pi.zero_apply, hβ, hM]
    have hz : ∀ a ∈ o.qubits, s.v (Fin.ofNat m a) = false := fun a ha => by
      by_contra hne
      refine hv _ (Bool.eq_true_of_not_eq_false hne) o List.mem_cons_self ?_
      rwa [Fin.val_ofNat, Nat.mod_eq_of_lt (hok.1 a ha)]
    obtain ⟨hr', hv'⟩ := step_residue hok p (lbl l) (G (lbl l)) hr hz
    obtain ⟨h1, h2⟩ := ih (l + 1) (fun i hi => by
        have := h (i + 1) (by simpa using hi)
        simp only [List.getElem_cons_succ] at this
        rwa [Nat.add_assoc, Nat.add_comm 1 i])
      hlast.2 hr' (fun q hq o' ho' => by
        rcases hv' q hq with hq | hq
        · exact hv q hq o' (List.mem_cons_of_mem _ ho')
        · exact hlast.1 _ hq o' ho')
    refine ⟨h1, fun q hq => ?_⟩
    rcases h2 q hq with hq | ⟨o', ho', hq⟩
    · rcases hv' q hq with hq | hq
      · exact Or.inl hq
      · exact Or.inr ⟨o, List.mem_cons_self, hq⟩
    · exact Or.inr ⟨o', List.mem_cons_of_mem _ ho', hq⟩

/-- A location leaves the records of other labels and the qubits it does not act on unchanged. -/
theorem step_of_notMem {m : ℕ} [NeZero m] {L : Type} [DecidableEq L] {o : Op} (ho : o.IsCSSOn m)
    (b : Bool) {l L0 : L} (hl : l ≠ L0) (f : CSSTower.PF) (w : Bool)
    (s : CSSTower.PSt (Fin m) L) {q0 : Fin m} (hq : (q0 : ℕ) ∉ o.qubits) :
    (CSSTower.step b l (o.toCSS m) f w s).r L0 = s.r L0 ∧
      (CSSTower.step b l (o.toCSS m) f w s).v q0 = s.v q0 := by
  have hq' : ∀ a ∈ o.qubits, (a = (q0 : ℕ)) = False := fun a ha => eq_false fun h => hq (h ▸ ha)
  obtain ⟨hlt, hnd⟩ := ho
  cases o <;> cases b <;>
    simp only [Op.qubits, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.nodup_cons, List.nodup_nil, and_true] at hlt hnd hq' <;>
    simp only [CSSTower.step, Op.toCSS, Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt, hlt, hnd,
      dite_false, update_ofNat, hq', Function.update_of_ne (Ne.symm hl), Bool.false_eq_true,
      ↓reduceIte, and_self]

/-- A run leaves the record of a label it does not use and a qubit it does not act on
unchanged. -/
theorem run_of_notMem {m : ℕ} [NeZero m] {L : Type} [DecidableEq L] (lbl : ℕ → L) {β : L → Bool}
    {F : L → CSSTower.PF} {ω : L → Bool} (l : ℕ) (os : List Op)
    (hok : ∀ o ∈ os, o.IsCSSOn m) {L0 : L} (hl : ∀ i < os.length, lbl (l + i) ≠ L0)
    {q0 : Fin m} (hq : ∀ o ∈ os, (q0 : ℕ) ∉ o.qubits) (s : CSSTower.PSt (Fin m) L) :
    (CSSTower.run β (cssProg m lbl l os) F ω s).r L0 = s.r L0 ∧
      (CSSTower.run β (cssProg m lbl l os) F ω s).v q0 = s.v q0 := by
  induction os generalizing l s with
  | nil => exact ⟨rfl, rfl⟩
  | cons o os ih =>
    rw [cssProg, CSSTower.run_cons]
    obtain ⟨h1, h2⟩ := step_of_notMem (hok o List.mem_cons_self) (β (lbl l))
      (by simpa using hl 0 (by simp)) (F (lbl l)) (ω (lbl l)) s (hq o List.mem_cons_self)
    obtain ⟨h3, h4⟩ := ih (l + 1) (fun o' ho' => hok o' (List.mem_cons_of_mem _ ho'))
      (fun i hi => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hl (i + 1) (by simpa using hi))
      (fun o' ho' => hq o' (List.mem_cons_of_mem _ ho')) _
    exact ⟨h3.trans h1, h4.trans h2⟩

/-- The qubit whose measurement at a location is read in the picture `p`. -/
def Op.measuredIn : Pic → Op → Option ℕ
  | .X, measZ q | .Z, measX q => some q
  | _, _ => none

/-- A qubit measured in a picture is measured. -/
theorem Op.measured_of_measuredIn {p : Pic} {o : Op} {q : ℕ} (h : o.measuredIn p = some q) :
    o.measured = some q := by
  cases p <;> cases o <;> simp_all [Op.measuredIn, Op.measured]

/-- A qubit measured in a picture is a qubit of the location. -/
theorem Op.mem_qubits_of_measuredIn {p : Pic} {o : Op} {q : ℕ} (h : o.measuredIn p = some q) :
    q ∈ o.qubits := by
  cases p <;> cases o <;> simp_all [Op.measuredIn, Op.qubits]

/-- After a measurement read in the picture with a frame fault, its record is the bit of the
measured qubit. -/
theorem step_r_eq_v {m : ℕ} [NeZero m] {L : Type} [DecidableEq L] {o : Op} {p : Pic} {q : ℕ}
    (hq : o.measuredIn p = some q) (l : L) (k : ℕ) (w : Bool) (s : CSSTower.PSt (Fin m) L) :
    (CSSTower.step (p.basis o.basis) l (o.toCSS m) (o.pf p k) w s).r l =
      (CSSTower.step (p.basis o.basis) l (o.toCSS m) (o.pf p k) w s).v (Fin.ofNat m q) := by
  cases p <;> cases o <;>
    simp_all [Op.measuredIn, CSSTower.step, Op.toCSS, Op.pf, Pic.basis, Op.basis]

/-- **The record of a measurement is the final bit of its qubit**, when no later location acts on
a measured qubit and the labels are distinct. -/
theorem run_r_eq_v {m : ℕ} [NeZero m] {L : Type} [DecidableEq L] (lbl : ℕ → L) (p : Pic)
    (φ : ℕ → ℕ) {β : L → Bool} {F : L → CSSTower.PF} {ω : L → Bool} (l : ℕ) (os : List Op)
    (h : ∀ i (hi : i < os.length), os[i].IsCSSOn m ∧ β (lbl (l + i)) = p.basis os[i].basis ∧
      F (lbl (l + i)) = os[i].pf p (φ (l + i)))
    (hlast : IsMeasuredLast os)
    (hlbl : ∀ i < os.length, ∀ j < os.length, lbl (l + i) = lbl (l + j) → i = j)
    {i : ℕ} (hi : i < os.length) {q : ℕ} (hq : os[i].measuredIn p = some q)
    (s : CSSTower.PSt (Fin m) L) :
    (CSSTower.run β (cssProg m lbl l os) F ω s).r (lbl (l + i)) =
      (CSSTower.run β (cssProg m lbl l os) F ω s).v (Fin.ofNat m q) := by
  induction os generalizing l i s with
  | nil => simp at hi
  | cons o os ih =>
    obtain ⟨hok, hβ, hF⟩ := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hok hβ hF
    have hok' : ∀ o' ∈ os, o'.IsCSSOn m := fun o' ho' => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho'
      have := (h (j + 1) (by simpa using hj)).1
      simp only [List.getElem_cons_succ] at this
      exact this
    rw [cssProg, CSSTower.run_cons]
    dsimp only
    rcases i with _ | i
    · simp only [List.getElem_cons_zero] at hq
      have hqm : q < m := hok.1 q (Op.mem_qubits_of_measuredIn hq)
      obtain ⟨h1, h2⟩ := run_of_notMem (β := β) (F := F) (ω := ω) lbl (l + 1) os hok'
        (L0 := lbl l) (fun j hj he => by
          have := hlbl (j + 1) (by simpa using hj) 0 (by simp)
            (by simpa [Nat.add_assoc, Nat.add_comm 1 j] using he)
          omega)
        (q0 := Fin.ofNat m q) (fun o' ho' => by
          rw [Fin.val_ofNat, Nat.mod_eq_of_lt hqm]
          exact hlast.1 q (Op.measured_of_measuredIn hq) o' ho')
        (CSSTower.step (β (lbl l)) (lbl l) (o.toCSS m) (F (lbl l)) (ω (lbl l)) s)
      rw [show lbl (l + 0) = lbl l from rfl, h1, h2, hβ, hF]
      exact step_r_eq_v hq _ _ _ _
    · have := ih (l + 1) (fun j hj => by
          have := h (j + 1) (by simpa using hj)
          simp only [List.getElem_cons_succ] at this
          rwa [Nat.add_assoc, Nat.add_comm 1 j]) hlast.2
        (fun a ha b hb hab => by
          have := hlbl (a + 1) (by simpa using ha) (b + 1) (by simpa using hb)
            (by simpa [Nat.add_assoc, Nat.add_comm 1 a, Nat.add_comm 1 b] using hab)
          omega)
        (i := i) (by simpa using hi) (by simpa using hq)
        (CSSTower.step (β (lbl l)) (lbl l) (o.toCSS m) (F (lbl l)) (ω (lbl l)) s)
      rwa [Nat.add_assoc, Nat.add_comm 1 i] at this

/-- The frame fault of no fault is zero. -/
theorem Op.toFrame_zero (p : Pic) (o : Op) : o.toFrame p 0 = 0 := by
  cases p <;> cases o <;> rfl

/-- The CSS fault of the zero frame fault is zero. -/
theorem Op.pf_zero (p : Pic) (o : Op) : o.pf p 0 = 0 := by
  cases p <;> cases o <;> rfl

namespace OneBlock.Spec

variable (D : Spec)

/-- No location of the exRec acts on a qubit measured at an earlier location. -/
def IsMeasuredLast : Prop :=
  AGP.IsMeasuredLast (D.pre ++ D.post)

/-- `AGP.OneBlock.Spec.IsMeasuredLast` is decidable. -/
instance : Decidable D.IsMeasuredLast :=
  inferInstanceAs (Decidable (AGP.IsMeasuredLast (D.pre ++ D.post)))

/-- The frame fault of a fault `G` of the CSS circuit of `D` in the picture `p`, as a function of
the location index (zero beyond the locations). -/
def toFrame (p : Pic) (G : Fin D.n → CSSTower.PF) (i : ℕ) : ℕ :=
  if h : i < D.n then (D.opAt i).toFrame p (G ⟨i, h⟩) else 0

/-- The shift of the tape that absorbs the randomized flips of a fault `G`. -/
def tapeShift (p : Pic) (G : Fin D.n → CSSTower.PF) (l : Fin D.n) : Bool :=
  (D.opAt l).tapeShift p (G l)

variable {D}

/-- The location of an index below the length is the list entry. -/
theorem opAt_eq {i : ℕ} (hi : i < (D.pre ++ D.post).length) :
    D.opAt i = (D.pre ++ D.post)[i] :=
  List.getD_eq_getElem _ _ hi

/-- A location of the CSS program of `D` is the translation of the location of its label. -/
theorem mem_cssProg [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) {y : Fin D.n × CSSTower.Op (Fin D.Q)}
    (hy : y ∈ cssProg D.Q (Fin.ofNat D.n) 0 (D.pre ++ D.post)) :
    y.2 = (D.opAt y.1).toCSS D.Q ∧ (D.opAt y.1).IsCSSOn D.Q := by
  obtain ⟨i, hi, rfl⟩ := exists_of_mem_cssProg hy
  have hn : i < D.n := length_ops D ▸ hi
  simp only [Nat.zero_add, val_ofNat_n hn, opAt_eq hi]
  exact ⟨trivial, hD _ (List.getElem_mem hi)⟩

/-- The CSS fault of the frame fault of `G` at a label. -/
theorem pfault_toFrame [NeZero D.n] (p : Pic) (G : Fin D.n → CSSTower.PF) (l : Fin D.n) :
    D.pfault p (D.toFrame p G) l = (D.opAt l).pf p ((D.opAt l).toFrame p (G l)) := by
  simp [pfault, toFrame, l.isLt]

/-- `AGP.OneBlock.Spec.run_eq_frame` for the program of the circuit. -/
theorem run_cssProg_eq_frame [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hm : D.IsMeasuredLast)
    (p : Pic)
    (G : Fin D.n → CSSTower.PF) (ω : Fin D.n → Bool) (s : CSSTower.PSt (Fin D.Q) (Fin D.n)) :
    let P := cssProg D.Q (Fin.ofNat D.n) 0 (D.pre ++ D.post)
    let β := fun i : Fin D.n => p.basis (D.opAt i).basis
    (CSSTower.run β P G ω s).r =
        (CSSTower.run β P (D.pfault p (D.toFrame p G)) (ω + D.tapeShift p G) s).r ∧
      ∀ q : Fin D.Q, (∀ o ∈ D.pre ++ D.post, (q : ℕ) ∉ o.measured) →
        (CSSTower.run β P G ω s).v q =
          (CSSTower.run β P (D.pfault p (D.toFrame p G)) (ω + D.tapeShift p G) s).v q := by
  intro P β
  set M := fun l : Fin D.n => (D.opAt l).residue p (G l)
  have h1 : CSSTower.run β P G ω s =
      CSSTower.run β P (D.pfault p (D.toFrame p G) + M) (ω + D.tapeShift p G) s := by
    refine CSSTower.run_congr_step (fun y hy s' => ?_) s
    obtain ⟨h2, hok⟩ := mem_cssProg hD hy
    rw [h2, Pi.add_apply, Pi.add_apply, pfault_toFrame]
    exact step_eq_toFrame hok p y.1 (G y.1) (ω y.1) s'
  have h3 := CSSTower.run_add β P (D.pfault p (D.toFrame p G)) M (ω + D.tapeShift p G) 0 s 0
  have hs0 : s + 0 = s := by ext <;> simp
  rw [add_zero, hs0] at h3
  have h4 := run_residue (β := β) (M := M) (Fin.ofNat D.n) p G 0 (D.pre ++ D.post)
    (fun i hi => by
      have hn : i < D.n := length_ops D ▸ hi
      simp only [Nat.zero_add, β, M, val_ofNat_n hn, opAt_eq hi]
      exact ⟨hD _ (List.getElem_mem hi), trivial, trivial⟩) hm (s := 0) rfl
    (fun q hq => absurd hq (by simp [show (0 : Bool) = false from rfl]))
  rw [h1, h3]
  refine ⟨by rw [CSSTower.PSt.add_r, h4.1, add_zero], fun q hq => ?_⟩
  rw [CSSTower.PSt.add_v, Pi.add_apply]
  cases hb : (CSSTower.run β P M 0 0).v q
  · rw [show (false : Bool) = 0 from rfl, add_zero]
  · rcases h4.2 q hb with h | ⟨o, ho, hq'⟩
    · exact absurd h (by simp [show (0 : Bool) = false from rfl])
    · exact absurd hq' (hq o ho)

/-- **Every fault of the CSS circuit is a frame fault**, in one picture. -/
theorem run_eq_frame [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hm : D.IsMeasuredLast) (p : Pic)
    (G : Fin D.n → CSSTower.PF) (ω : Fin D.n → Bool) (s : CSSTower.PSt (Fin D.Q) (Fin D.n)) :
    (CSSTower.run (fun i => p.basis (D.circuit.basis i)) D.circuit.prog G ω s).r =
        (CSSTower.run (fun i => p.basis (D.circuit.basis i)) D.circuit.prog
          (D.pfault p (D.toFrame p G)) (ω + D.tapeShift p G) s).r ∧
      ∀ q : Fin D.Q, (∀ o ∈ D.pre ++ D.post, (q : ℕ) ∉ o.measured) →
        (CSSTower.run (fun i => p.basis (D.circuit.basis i)) D.circuit.prog G ω s).v q =
          (CSSTower.run (fun i => p.basis (D.circuit.basis i)) D.circuit.prog
            (D.pfault p (D.toFrame p G)) (ω + D.tapeShift p G) s).v q :=
  run_cssProg_eq_frame hD hm p G ω s

/-- The frame fault of `G` vanishes where `G` does. -/
theorem pfault_toFrame_eq_zero [NeZero D.n] {p : Pic} {G : Fin D.n → CSSTower.PF} {l : Fin D.n}
    (hl : G l = 0) : D.pfault p (D.toFrame p G) l = 0 := by
  rw [pfault_toFrame, hl, Op.toFrame_zero, Op.pf_zero]

/-- A run in one picture ignores the tape shift of the other picture. -/
theorem run_cssProg_add_tapeShift_of_ne [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) {p p' : Pic}
    (hp : p ≠ p')
    (F' G : Fin D.n → CSSTower.PF) (ω : Fin D.n → Bool) (s : CSSTower.PSt (Fin D.Q) (Fin D.n)) :
    CSSTower.run (fun i : Fin D.n => p.basis (D.opAt i).basis)
        (cssProg D.Q (Fin.ofNat D.n) 0 (D.pre ++ D.post)) F' (ω + D.tapeShift p' G) s =
      CSSTower.run (fun i : Fin D.n => p.basis (D.opAt i).basis)
        (cssProg D.Q (Fin.ofNat D.n) 0 (D.pre ++ D.post)) F' ω s := by
  refine CSSTower.run_congr_step (fun y hy s' => ?_) s
  rw [(mem_cssProg hD hy).1]
  exact step_add_tapeShift_of_ne (D.opAt y.1) hp _ _ _ _ _

/-- **The record of a run of the circuit** with any faults `F` and tape `ω` is the record of a run
with frame faults and a shifted tape. -/
theorem record_eq_frame [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hm : D.IsMeasuredLast)
    (F : Fin D.n → CSSTower.Fault) (ω : Fin D.n → Bool) :
    D.circuit.record F ω =
      D.circuit.record (D.fault (D.toFrame .X fun l => (F l).1) (D.toFrame .Z fun l => (F l).2))
        (ω + (D.tapeShift .X (fun l => (F l).1) + D.tapeShift .Z (fun l => (F l).2))) := by
  set δX := D.tapeShift .X (fun l => (F l).1)
  set δZ := D.tapeShift .Z (fun l => (F l).2)
  set φX := D.toFrame .X fun l => (F l).1
  set φZ := D.toFrame .Z fun l => (F l).2
  set P := cssProg D.Q (Fin.ofNat D.n) 0 (D.pre ++ D.post)
  have hX := (run_cssProg_eq_frame hD hm .X (fun l => (F l).1) ω 0).1
  have hZ := (run_cssProg_eq_frame hD hm .Z (fun l => (F l).2) ω 0).1
  have tX := run_cssProg_add_tapeShift_of_ne hD (p := .X) (p' := .Z) (by decide) (D.pfault .X φX)
    (fun l => (F l).2) (ω + δX) 0
  have tZ := run_cssProg_add_tapeShift_of_ne hD (p := .Z) (p' := .X) (by decide) (D.pfault .Z φZ)
    (fun l => (F l).1) (ω + δZ) 0
  refine funext fun (l : Fin D.n) => ?_
  change (if (D.opAt l).basis then
      (CSSTower.run (fun i : Fin D.n => Pic.Z.basis (D.opAt i).basis) P (fun l => (F l).2) ω 0).r l
    else
      (CSSTower.run (fun i : Fin D.n => Pic.X.basis (D.opAt i).basis) P (fun l => (F l).1) ω 0).r
        l) =
    if (D.opAt l).basis then
      (CSSTower.run (fun i : Fin D.n => Pic.Z.basis (D.opAt i).basis) P (D.pfault .Z φZ)
        (ω + (δX + δZ)) 0).r l
    else
      (CSSTower.run (fun i : Fin D.n => Pic.X.basis (D.opAt i).basis) P (D.pfault .X φX)
        (ω + (δX + δZ)) 0).r l
  split_ifs
  · rw [hZ, add_comm δX, ← add_assoc, tZ]
  · rw [hX, ← add_assoc, tX]

/-- **The outcome distribution of a faulty run** of the circuit is that of a run with frame
faults on the same locations. -/
theorem lawOf_outcome_eq_frame [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hm : D.IsMeasuredLast)
    (F : Fin D.n → CSSTower.Fault) :
    CSSTower.lawOf (D.circuit.outcome F) =
      CSSTower.lawOf (D.circuit.outcome
        (D.fault (D.toFrame .X fun l => (F l).1) (D.toFrame .Z fun l => (F l).2))) := by
  have key := CSSTower.lawOf_comp_add (AddMonoidHom.id (D.circuit.L → Bool)) (fun x => ⟨x, rfl⟩)
    (D.tapeShift .X (fun l => (F l).1) + D.tapeShift .Z (fun l => (F l).2))
    (D.circuit.outcome (D.fault (D.toFrame .X fun l => (F l).1) (D.toFrame .Z fun l => (F l).2)))
  rw [← key]
  congr 1
  funext ω
  unfold CSSTower.Circuit.outcome
  rw [AddMonoidHom.id_apply, record_eq_frame hD hm F ω]
  rfl

/-- **Soundness of the frame model**: a realization of the noisy circuit confined to `Φ` has the
outcome distribution of one whose faults are frame faults, confined to `Φ`. -/
theorem exists_frame_real [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hm : D.IsMeasuredLast)
    {Φ : Finset (Fin D.n)}
    (F : (CSSTower.noisy D.circuit).Real Φ) :
    ∃ F' : (CSSTower.noisy D.circuit).Real Φ,
      (CSSTower.noisy D.circuit).out F' = (CSSTower.noisy D.circuit).out F ∧
        F'.val =
          D.fault (D.toFrame .X fun l => (F.val l).1) (D.toFrame .Z fun l => (F.val l).2) := by
  refine ⟨⟨D.fault (D.toFrame .X fun l => (F.val l).1) (D.toFrame .Z fun l => (F.val l).2),
    fun l hl => ?_⟩, ?_, rfl⟩
  · have h0 : F.val l = 0 := F.property l hl
    exact Prod.ext (pfault_toFrame_eq_zero (congrArg Prod.fst h0))
      (pfault_toFrame_eq_zero (congrArg Prod.snd h0))
  · exact (lawOf_outcome_eq_frame hD hm F.val).symm

/-- **The certificate applies to every CSS fault**: if `S` is not malignant, then for no fault of
the CSS circuit on the locations `S` and no input error does the frame fault make the ancillas
accepted and the rectangle incorrect. -/
theorem not_accepts_fails_of_not_isMalignant [NeZero D.n] {S : Finset ℕ} (hS : ¬ D.IsMalignant S)
    (p : Pic) {G : Fin D.n → CSSTower.PF} (hG : ∀ l, G l ≠ 0 → (l : ℕ) ∈ S) {u : ℕ}
    (hu : u < 2 ^ D.w) :
    ¬ (D.Accepts p (D.final p (D.toFrame p G) u) ∧ D.Fails p (D.final p (D.toFrame p G) u)) :=
  fun h => hS ⟨p, u, hu, D.toFrame p G, fun l hl => by
    unfold toFrame
    split_ifs with hn
    · rw [show G ⟨l, hn⟩ = 0 from by_contra fun h0 => hl (hG _ h0), Op.toFrame_zero]
    · rfl, h.1, h.2⟩

/-- **The final bit of a measured qubit is its outcome**: in the frame circuit, the bit of the
qubit measured at the location `i` in the picture `p` is the record of that location in the CSS
run. -/
theorem testBit_final_eq_record [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hw : D.w ≤ D.Q)
    (hm : D.IsMeasuredLast)
    (p : Pic) (φ : ℕ → ℕ) {s : CSSTower.PSt (Fin D.Q) (Fin D.n)} {u : ℕ}
    (hs : ∀ q : Fin D.Q, s.v q = u.testBit q) {i : ℕ} (hi : i < D.n) {q : ℕ}
    (hq : (D.opAt i).measuredIn p = some q) :
    (D.final p φ u).testBit q =
      (CSSTower.run (fun i => p.basis (D.circuit.basis i)) D.circuit.prog (D.pfault p φ) 0
        s).r (Fin.ofNat D.n i) := by
  have hi' : i < (D.pre ++ D.post).length := (length_ops D).symm ▸ hi
  have hqm : q < D.Q :=
    (hD _ (List.getElem_mem hi')).1 q (opAt_eq hi' ▸ Op.mem_qubits_of_measuredIn hq)
  have h1 := testBit_final hD hw p φ hs ⟨q, hqm⟩
  have h2 := run_r_eq_v (β := fun i : Fin D.n => p.basis (D.opAt i).basis) (F := D.pfault p φ)
    (ω := 0) (Fin.ofNat D.n) p φ 0 (D.pre ++ D.post) (fun j hj => by
      have hn : j < D.n := length_ops D ▸ hj
      simp only [Nat.zero_add, pfault, val_ofNat_n hn, opAt_eq hj]
      exact ⟨hD _ (List.getElem_mem hj), trivial, trivial⟩) hm
    (fun a ha b hb hab => by
      have := congrArg Fin.val hab
      rwa [Nat.zero_add, Nat.zero_add, val_ofNat_n (length_ops D ▸ ha),
        val_ofNat_n (length_ops D ▸ hb)] at this) hi' (opAt_eq hi' ▸ hq) s
  rw [Nat.zero_add] at h2
  have h3 : (⟨q, hqm⟩ : Fin D.Q) = Fin.ofNat D.Q q := Fin.ext (by simp [Nat.mod_eq_of_lt hqm])
  rw [h1, h3]
  exact h2.symm

end OneBlock.Spec

/-! ### The exRecs of the simulation -/

/-- The mask of the qubit measured at a location. -/
def Op.mmask (o : Op) : ℕ :=
  (o.measured.map (2 ^ ·)).getD 0

/-- The measured qubit is a bit of the mask. -/
theorem Op.testBit_mmask {o : Op} {q : ℕ} (h : q ∈ o.measured) : o.mmask.testBit q = true := by
  cases o <;> simp_all [Op.mmask, Op.measured]

/-- The check, in one pass, that no location acts on a qubit measured before it (in the mask
`m` or at an earlier location of the list). -/
def measuredLastFrom : List Op → ℕ → Bool
  | [], _ => true
  | o :: os, m => (o.qubits.all fun q => !m.testBit q) && measuredLastFrom os (m ||| o.mmask)

/-- The check `AGP.measuredLastFrom` proves `AGP.IsMeasuredLast`. -/
theorem isMeasuredLast_of_measuredLastFrom {os : List Op} {m : ℕ}
    (h : measuredLastFrom os m = true) :
    (∀ q, m.testBit q = true → ∀ o ∈ os, q ∉ o.qubits) ∧ IsMeasuredLast os := by
  induction os generalizing m with
  | nil => exact ⟨fun _ _ _ h => absurd h List.not_mem_nil, trivial⟩
  | cons o os ih =>
    simp only [measuredLastFrom, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := ih h.2
    refine ⟨fun q hq o' ho' hq' => ?_, fun q hq o' ho' => h1 q ?_ o' ho', h2⟩
    · rcases List.mem_cons.mp ho' with rfl | ho'
      · rw [h.1 q hq'] at hq
        exact Bool.false_ne_true hq
      · exact h1 q (by rw [Nat.testBit_or, hq, Bool.true_or]) o' ho' hq'
    · rw [Nat.testBit_or, Op.testBit_mmask hq, Bool.or_true]

namespace OneBlock

/-- The rest exRec measures each qubit last. -/
theorem isMeasuredLast_restSpec : restSpec.IsMeasuredLast :=
  (isMeasuredLast_of_measuredLastFrom (m := 0) (by decide +kernel)).2

/-- The `CNOT` exRec with switch locations measures each qubit last. -/
theorem isMeasuredLast_cnotSSpec : cnotSSpec.IsMeasuredLast :=
  (isMeasuredLast_of_measuredLastFrom (m := 0) (by decide +kernel)).2

/-- The measurement exRecs measure each qubit last. -/
theorem isMeasuredLast_measSpec (x : Bool) : (measSpec x).IsMeasuredLast := by
  cases x <;> exact (isMeasuredLast_of_measuredLastFrom (m := 0) (by decide +kernel)).2

/-- The preparation exRecs measure each qubit last. -/
theorem isMeasuredLast_prepSpec (plus : Bool) : (prepSpec plus).IsMeasuredLast := by
  cases plus <;> exact (isMeasuredLast_of_measuredLastFrom (m := 0) (by decide +kernel)).2

/-- The rest exRec with switch locations measures each qubit last. -/
theorem isMeasuredLast_restSSpec : restSSpec.IsMeasuredLast :=
  (isMeasuredLast_of_measuredLastFrom (m := 0) (by decide +kernel)).2

/-- The measurement exRecs with switch locations measure each qubit last. -/
theorem isMeasuredLast_measSSpec (x : Bool) : (measSSpec x).IsMeasuredLast := by
  cases x <;> exact (isMeasuredLast_of_measuredLastFrom (m := 0) (by decide +kernel)).2

/-- The preparation exRecs with switch locations measure each qubit last. -/
theorem isMeasuredLast_prepSSpec (plus : Bool) : (prepSSpec plus).IsMeasuredLast := by
  cases plus <;> exact (isMeasuredLast_of_measuredLastFrom (m := 0) (by decide +kernel)).2

end OneBlock

end AGP
