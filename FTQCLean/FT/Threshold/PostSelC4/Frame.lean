/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.PostSelC4.Ends
import FTQCLean.FT.Threshold.PostSelC4.ExtFail

/-!
# The level reduction of the postselected `[[4, 2, 2]]` simulation

For faults `Φ` of `FT(C)` (`PostSelC4.Compile.ft`), the simulation of
`FTQCLean.FT.Threshold.PostSelC4.Reduce` gives faults `G Φ` of `C` (`PostSelC4.Compile.simF`): an
accepted run of `FT(C)` is a run of `C` with the faults `G Φ`. These faults sit at every location
whose gadget or trailing error detections are faulty, even when a single fault is detected
later. This file moves them along the links of `C` (`CSSTower.cob`), which changes no record of
`C`, so that they sit only at the bad locations of `C` (`PostSelC4.Compile.redF`).

## The bad locations

The extended rectangle of a location `x` of `C` is its gadget with the error detections of the
links entering and leaving it (`PostSelC4.Compile.InExt`). A set of its locations is *malignant*
(`PostSelC4.Compile.IsMal`) when some faults there, in some picture, pass the checks of the
extended rectangle and make it incorrect (`PostSelC4.Compile.extFailAt`, the criterion of
`FTQCLean.FT.Threshold.PostSelC4.ExtFail` read on the effects of the faults in `FT(C)`). As in
Procedure 14.1 of Gottesman (`DagExRec.Wiring.badBy`), from the end of `C` backwards, `x` is bad
when its extended rectangle, without the trailing error detections of the links whose consumer is
bad, holds at least three faults or a malignant set of faults (`PostSelC4.Compile.badSet`). The
error detections are those of the links of `C` with one (`PostSelC4.Compile.edWiring`).

## The frame

In each picture, the frame of the link leaving a good location `x` on `q` is the effect `τ` of
the faults of its error detection when its consumer is good: that effect passes to the consumer.
When the consumer is bad, or the link has no error detection, the frame is the whole effect on
the logical bit of `q` of the faults of the gadget of `x`, of its trailing error detection, and
of the error detections entering `x` from good locations (`PostSelC4.Compile.resQ`): the fault
passes to the bad consumer. The frame of a link leaving a bad location is zero
(`PostSelC4.Compile.phi`). The reduced faults are `G Φ` plus the coboundary of the frames
(`PostSelC4.Compile.redF`): at a good location they are the effect of its own faults and of those
of the error detections entering it, which a single fault cannot make nonzero undetected.

## Main definitions

* `PostSelC4.Compile.edWiring`, `PostSelC4.Compile.badSet`: the wiring and the bad locations.
* `PostSelC4.Compile.InExt`, `PostSelC4.Compile.Near`: the extended rectangles and the nearness
  of two sites (in one extended rectangle).
* `PostSelC4.Compile.extFailAt`, `PostSelC4.Compile.IsMal`: the failure of an extended rectangle
  and its malignant sets of locations.
* `PostSelC4.Compile.tIn`, `PostSelC4.Compile.resQ`, `PostSelC4.Compile.phi`: the frame.
* `PostSelC4.Compile.redF`: the reduced faults.

## Main statements

* `PostSelC4.Compile.record_redF`: the reduced faults give the records of `G Φ`.
* `PostSelC4.Compile.lawOf_ft_eq`: the law of the outcome of `FT(C)` is that of `C` with the
  reduced faults when the run is accepted, and the rejection otherwise.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, §§6, 11.1, 12.1; D. Gottesman, *Surviving as a Quantum
Computer in a Classical World* (draft of 31 March 2026), Procedure 14.1, Definitions 14.2–14.4,
L8834–9003.
-/

open Finset CSSTower

namespace PostSelC4.Compile

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}

/-! ### The wiring of the error detections -/

variable (P) in
/-- **The wiring of the error detections** of `FT(C)`: the links of `C` with an error detection,
from their source to their consumer, in the order of the program. -/
def edWiring (hP : (P.map Prod.fst).Nodup) : DagExRec.Wiring L (EdLnk P) where
  prod k := k.val.1
  cons k := k.cons
  rk := BitTower.lpos P
  rk_lt := EdLnk.lpos_lt hP
  depth := P.length + 1
  rk_lt_depth j := Nat.lt_succ_of_le (BitTower.lpos_le_length P j)

/-- **The extended rectangle of `x`**: its gadget and the error detections of the links entering
and leaving it. -/
def InExt (x : L) : Site P → Prop
  | Sum.inl (k, _) => k.cons = x ∨ k.val.1 = x
  | Sum.inr ⟨j, _⟩ => j = x

/-- **Two sites are near** when they lie in one extended rectangle. -/
def Near (s s' : Site P) : Prop :=
  ∃ x : L, InExt x s ∧ InExt x s'

theorem inExRec_false_iff (hP : (P.map Prod.fst).Nodup) (x : L) (s : Site P) :
    (edWiring P hP).inExRec x (fun _ => false) s = true ↔ InExt x s := by
  rcases s with ⟨k, e⟩ | ⟨j, g⟩
  · exact ((edWiring P hP).inExRec_ec x _ k e).trans (by simp [InExt, edWiring])
  · exact (edWiring P hP).inExRec_gad (Le := Fin 28) (Lg := fun j => Fin (gadLen (P.lookup j)))
      x _ j g

theorem inExt_of_inExRec (hP : (P.map Prod.fst).Nodup) {x : L} {cut : EdLnk P → Bool}
    {s : Site P} (h : (edWiring P hP).inExRec x cut s = true) : InExt x s :=
  (inExRec_false_iff hP x s).mp ((edWiring P hP).inExRec_mono h)

instance (x : L) : DecidablePred (InExt (P := P) x) := fun s => by
  rcases s with ⟨k, e⟩ | ⟨j, g⟩ <;> unfold InExt <;> infer_instance

/-! ### The malignant sets of locations -/

section Mal

variable (β : L → Bool)

/-- The local block of the logical bit of the qubit `q` in the gadget of a `CNOT` on `a` and `c`
with the basis `b`. -/
def blkIdx (b : Bool) (a q : Q) : ℕ :=
  if q = a then (if b then 1 else 0) else (if b then 0 else 1)

/-- **The effect of the faults of the gadget of `x`** on the logical bit of its output `q` in the
picture `p` (none in the picture in which a preparation is random). -/
def lamQ (p : AGP.Pic) (Φ : Site P → Fault) (x : L) (q : Q) : Bool :=
  match P.lookup x with
  | some (.prep _) =>
    if p.basis (β x) then 0 else gadLam (prepOps (β x)) 6 p 0 (gadF p Φ x)
  | some (.cnot a _ _) => gadLam cnotOps 4 p (blkIdx (β x) a q) (gadF p Φ x)
  | some (.wait _) => gadLam waitOps 4 p 0 (gadF p Φ x)
  | _ => 0

/-- **The effect of the faults of the gadget of `x` on the parity** of the block of its output
`q`. -/
def muQ (p : AGP.Pic) (Φ : Site P → Fault) (x : L) (q : Q) : Bool :=
  match P.lookup x with
  | some (.prep _) => gadMu (prepOps (β x)) 6 p 0 (gadF p Φ x)
  | some (.cnot a _ _) => gadMu cnotOps 4 p (blkIdx (β x) a q) (gadF p Φ x)
  | some (.wait _) => gadMu waitOps 4 p 0 (gadF p Φ x)
  | _ => false

open Classical in
/-- **The effect on the logical bit** of the faults of the error detection of the link entering
`x` on `q`. -/
noncomputable def tauIn (p : AGP.Pic) (Φ : Site P → Fault) (x : L) (q : Q) : Bool :=
  if h : ∃ k : EdLnk P, k.cons = x ∧ k.val.2 = q then edTau p (edF p Φ h.choose) else false

open Classical in
/-- **The effect on the check** of the faults of the error detection of the link entering `x` on
`q`. -/
noncomputable def sigIn (p : AGP.Pic) (Φ : Site P → Fault) (x : L) (q : Q) : Bool :=
  if h : ∃ k : EdLnk P, k.cons = x ∧ k.val.2 = q then edSig p (edF p Φ h.choose) else false

/-- **The effect on the check** of the faults of the error detection of the link leaving `x` on
`q`. -/
def sigOut (p : AGP.Pic) (Φ : Site P → Fault) (x : L) (q : Q) : Bool :=
  if h : edAt P (x, q) = true then edSig p (edF p Φ ⟨(x, q), h⟩) else false

/-- The effect of the faults of the gadget of `x` on the logical bit of its output `q`, or on the
outcome of a measurement. -/
def laAt (p : AGP.Pic) (Φ : Site P → Fault) (x : L) (q : Q) : Bool :=
  match P.lookup x with
  | some (.meas _) => measLam (β x) p (gadF p Φ x)
  | _ => lamQ β p Φ x q

/-- The effect of the faults of the gadget of `x` on the parity of its output `q`, or on the check
of a measurement. -/
def muAt (p : AGP.Pic) (Φ : Site P → Fault) (x : L) (q : Q) : Bool :=
  match P.lookup x with
  | some (.meas _) => measMu (β x) p (gadF p Φ x)
  | _ => muQ β p Φ x q

/-- **The extended rectangle of `x` fails** in the picture `p` for the faults `Φ`, with its inputs
in the modes `m` and the outputs `kept` (`PostSelC4.Compile.extFail`): its checks pass and it is
not correct. -/
noncomputable def extFailAt (p : AGP.Pic) (m kept : Q → Bool) (Φ : Site P → Fault) (x : L) :
    Bool :=
  match P.lookup x with
  | some op => extFail (p.basis (β x)) (!p.basis (β x)) op m kept (tauIn p Φ x) (pIn p Φ x)
      (sigIn p Φ x) (laAt β p Φ x) (muAt β p Φ x) (sigOut p Φ x)
  | none => false

/-- **A malignant set of locations** of the extended rectangle of `x`: some faults there make it
fail, in some picture, with some modes of its inputs and some kept outputs. -/
def IsMal (x : L) (T : Finset (Site P)) : Prop :=
  ∃ (p : AGP.Pic) (m kept : Q → Bool) (Ψ : Site P → Fault), (∀ s, Ψ s ≠ 0 → s ∈ T) ∧
    extFailAt β p m kept Ψ x = true

/-- **The criterion of a bad location** `x` for the faults `S` of its extended rectangle: at least
three of them, or a malignant set. -/
def IsBadRect (x : L) (S : Finset (Site P)) : Prop :=
  3 ≤ (S.filter (InExt x)).card ∨ IsMal β x S

end Mal

/-! ### The bad locations -/

section Bad

variable [Fintype Q] [Fintype L]

/-- The sites with a fault. -/
def faultSupp (Φ : Site P → Fault) : Finset (Site P) :=
  univ.filter fun s => Φ s ≠ 0

theorem mem_faultSupp {Φ : Site P → Fault} {s : Site P} : s ∈ faultSupp Φ ↔ Φ s ≠ 0 := by
  simp [faultSupp]

open Classical in
/-- **The bad locations of `C`** for the faults `Φ` of `FT(C)` (Procedure 14.1 with the criterion
`PostSelC4.Compile.IsBadRect`): from the end backwards, a location is bad when its extended
rectangle, truncated at the links whose consumer is bad, holds at least three faults or a
malignant set of faults. -/
noncomputable def badSet (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (Φ : Site P → Fault) :
    Finset L :=
  (edWiring P hP).badBy (fun x _ => IsBadRect β x) (faultSupp Φ)

end Bad

/-! ### The frame -/

section Frame

variable [Fintype Q] [Fintype L] (hP : (P.map Prod.fst).Nodup) (β : L → Bool)

open Classical in
/-- **The frame entering `x` on `q`** in the picture `p`: the effect of the faults of the error
detection of the link entering `x` on `q` when its source is good, and nothing otherwise. -/
noncomputable def tIn (p : AGP.Pic) (Φ : Site P → Fault) (x : L) (q : Q) : Bool :=
  if h : ∃ k : EdLnk P, k.cons = x ∧ k.val.2 = q then
    (if h.choose.val.1 ∈ badSet hP β Φ then 0 else edTau p (edF p Φ h.choose)) else 0

theorem tIn_eq (p : AGP.Pic) (Φ : Site P → Fault) (k : EdLnk P) :
    tIn hP β p Φ k.cons k.val.2 =
      if k.val.1 ∈ badSet hP β Φ then 0 else edTau p (edF p Φ k) := by
  have h : ∃ k' : EdLnk P, k'.cons = k.cons ∧ k'.val.2 = k.val.2 := ⟨k, rfl, rfl⟩
  rw [tIn, dite_eq_left h]
  rw [EdLnk.eq_of_cons_eq hP h.choose_spec.2 h.choose_spec.1]

/-- **The effect of the faults of the gadget of `x` and of its trailing error detection** on the
logical bit of its output `q`: the fault `G Φ` of `x` read on `q`. -/
def outQ (p : AGP.Pic) (Φ : Site P → Fault) (x : L) (q : Q) : Bool :=
  match P.lookup x with
  | some (.meas _) => 0
  | _ => outF p Φ x q (lamQ β p Φ x q)

/-- The frames entering `x` propagated to its outputs. -/
noncomputable def propAt (p : AGP.Pic) (Φ : Site P → Fault) (x : L) : Q → Bool :=
  match P.lookup x with
  | some op => undoOut (p.basis (β x)) op (tIn hP β p Φ x)
  | none => 0

/-- **The residual effect at the output `q` of `x`**: the effect of the faults of its gadget, of
its trailing error detection on `q` and of the error detections entering it from good
locations. -/
noncomputable def resQ (p : AGP.Pic) (Φ : Site P → Fault) (x : L) (q : Q) : Bool :=
  outQ β p Φ x q + propAt hP β p Φ x q

/-- **The frame of the link leaving `w.1` on `w.2`** in the picture `p`: zero from a bad location;
from a good one, the effect of the faults of its error detection when its consumer is good, and
the residual effect otherwise. -/
noncomputable def phi (p : AGP.Pic) (Φ : Site P → Fault) (w : L × Q) : Bool :=
  if w.1 ∈ badSet hP β Φ then 0 else
    if h : edAt P w = true then
      (if EdLnk.cons (⟨w, h⟩ : EdLnk P) ∈ badSet hP β Φ then resQ hP β p Φ w.1 w.2
        else edTau p (edF p Φ ⟨w, h⟩))
    else resQ hP β p Φ w.1 w.2

/-- **The reduced faults of `C`**: the faults `G Φ` simulated by `FT(C)` plus the coboundary of
the frames of the two pictures. -/
noncomputable def redF (Φ : Site P → Fault) : L → Fault :=
  simF β Φ + fun x => (cob β P (phi hP β .X Φ) x, cob (fun l => !β l) P (phi hP β .Z Φ) x)

/-- The component of the reduced faults in the picture `p`. -/
theorem picF_redF (p : AGP.Pic) (Φ : Site P → Fault) (x : L) :
    picF p (redF hP β Φ x) =
      simFP β p Φ x + cob (fun l => p.basis (β l)) P (phi hP β p Φ) x := by
  cases p <;> rfl

theorem redF_eq_zero_iff (Φ : Site P → Fault) (x : L) :
    redF hP β Φ x = 0 ↔ ∀ p : AGP.Pic,
      simFP β p Φ x + cob (fun l => p.basis (β l)) P (phi hP β p Φ) x = 0 := by
  constructor
  · intro h p
    rw [← picF_redF, h]
    cases p <;> rfl
  · intro h
    have hX := h .X
    have hZ := h .Z
    rw [← picF_redF] at hX hZ
    exact Prod.ext hX hZ

end Frame

/-! ### The law of the outcome -/

section Law

variable {Out : Type}

/-- **The reduced faults give the records of the simulated faults.** -/
theorem record_redF (D : CSSTower.Circuit (Option Out)) (Φ : (ft D).L → Fault)
    (ω : D.L → Bool) : D.record (redF D.nodup D.basis Φ) ω = D.record (simF D.basis Φ) ω :=
  D.record_add_cobF _ _ _ ω

/-- The law of a constant outcome is the point mass. -/
theorem lawOf_const {α Out' : Type} [Fintype α] [DecidableEq α] [DecidableEq Out'] (c : Out')
    (x : Out') : lawOf (fun _ : α → Bool => c) x = if x = c then 1 else 0 := by
  unfold lawOf
  by_cases h : x = c
  · subst h
    have e : (univ.filter fun _ : α → Bool => x = x) = univ := filter_true_of_mem fun _ _ => rfl
    rw [e, card_univ, card_tape]
    simp
  · have e : (univ.filter fun _ : α → Bool => c = x) = ∅ :=
      filter_false_of_mem fun _ _ e => h e.symm
    rw [e]
    simp [h]

open Classical in
/-- **The law of the outcome of `FT(C)`**: the law of the outcome of `C` with the reduced faults
when the predicted checks pass, the rejection otherwise. -/
theorem lawOf_ft_eq [DecidableEq Out] (D : CSSTower.Circuit (Option Out)) (hPI : D.IsPrepInit)
    (hMD : D.IsMeasDestructive) (Φ : (ft D).L → Fault) :
    lawOf ((ft D).outcome Φ) = if AccF D.prog D.basis Φ then
      lawOf (D.outcome (redF D.nodup D.basis Φ)) else fun x => if x = none then 1 else 0 := by
  split_ifs with hA
  · rw [lawOf_ft_of_accF D hPI hMD Φ hA]
    congr 1
    funext ω
    unfold CSSTower.Circuit.outcome
    rw [record_redF]
  · have e : (ft D).outcome Φ = fun _ => none :=
      funext fun ω => outcome_ft_of_not_accF D hPI hMD Φ ω hA
    rw [e]
    funext x
    exact lawOf_const none x

end Law

end PostSelC4.Compile
