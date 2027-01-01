/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.PauliCircuit

/-!
# Moving Pauli frames along the links of a CSS circuit

In the Pauli-frame model of `FTQCLean.FT.Tower.CSS.Circuits.PauliCircuit` a fault flips bits
after a location.
A flip `φ (l, q)` of the bit of `q` after the location `l` can be moved to the next location `z`
acting on `q`: flip the bit after `l`, and let `z` undo the flip of its input by an extra fault.
The extra fault of `z` is the response of `z` to flips of its inputs (`CSSTower.undo`): a `CNOT`
propagates them, a measurement records them, a preparation discards them. Doing this for a frame
`φ` on all pairs `(l, q)` at once adds to the faults the *coboundary* of `φ`
(`CSSTower.cob`): at every location the flips `φ` of its outputs and the response to the flips
`φ` of the links entering it (`CSSTower.inFlip`). A bit not used again keeps its flip, which is
never read.

**The coboundary of a frame does not change the record** (`CSSTower.run_cob_r`,
`CSSTower.Circuit.record_add_cobF`): it changes the faults of a run without changing its outcome.
This is how an error of a location is moved forward to a later location in a level reduction.

## Main definitions

* `CSSTower.undo`, `CSSTower.outFlip`: the faults undoing input flips and flipping outputs.
* `CSSTower.inFlip`, `CSSTower.cob`, `CSSTower.Circuit.cobF`: the coboundary of a frame.

## Main statements

* `CSSTower.run_cob_r`, `CSSTower.Circuit.record_add_cobF`: coboundaries are not seen.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 10.1 (the model of locations), Theorem 10.1 (Pauli faults suffice);
P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, §6.2 (errors of a good exRec moved into the following one).
-/

namespace CSSTower

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **The fault that undoes flips `δ` of the input bits** of a location with the basis `b`, in
one picture: after the location the bits and the record are those without the flips. A
preparation discards its input. -/
def undo (b : Bool) : Op Q → (Q → Bool) → PF
  | .prep _, _ => 0
  | .cnot a c _, δ => if b then ((δ a + δ c, δ c), 0) else ((δ a, δ c + δ a), 0)
  | .meas q, δ => if b then ((δ q, 0), 0) else ((δ q, 0), δ q)
  | .wait q, δ => ((δ q, 0), 0)

/-- **The fault that flips the output bits** of a location by `ψ`. -/
def outFlip : Op Q → (Q → Bool) → PF
  | .cnot a c _, ψ => ((ψ a, ψ c), 0)
  | .prep q, ψ | .meas q, ψ | .wait q, ψ => ((ψ q, 0), 0)

/-- **The flips `δ` of the input bits propagated to the output bits** of a location with the basis
`b`: a preparation discards them, a `CNOT` adds the flip of its control to its target. -/
def undoOut (b : Bool) : Op Q → (Q → Bool) → Q → Bool
  | .prep _, _, _ => 0
  | .cnot a c _, δ, q =>
    if q = a then δ a + (if b then δ c else 0) else if q = c then δ c + (if b then 0 else δ a)
    else 0
  | .meas _, δ, q => δ q
  | .wait _, δ, q => δ q

/-- The flip of the outcome by the flips `δ` of the input bits of a location with the basis `b`:
that of the measured bit for a measurement read in the picture. -/
def undoRec (b : Bool) : Op Q → (Q → Bool) → Bool
  | .meas q, δ => if b then 0 else δ q
  | _, _ => 0

/-- The undoing fault flips the outputs by the propagated flips and the outcome by the flip of the
measured bit. -/
theorem undo_eq (b : Bool) (op : Op Q) (δ : Q → Bool) :
    undo b op δ = outFlip op (undoOut b op δ) + ((0, 0), undoRec b op δ) := by
  cases op with
  | prep q => rfl
  | cnot a c h =>
    cases b <;> simp [undo, outFlip, undoOut, undoRec, Ne.symm h]
  | meas q => cases b <;> simp [undo, outFlip, undoOut, undoRec]
  | wait q => simp [undo, outFlip, undoOut, undoRec]

omit [DecidableEq Q] in
theorem outFlip_add (op : Op Q) (ψ ψ' : Q → Bool) :
    outFlip op (ψ + ψ') = outFlip op ψ + outFlip op ψ' := by
  cases op <;> simp [outFlip]

omit [DecidableEq Q] in
/-- The flip of the outputs depends only on the flips of the bits of the location. -/
theorem outFlip_congr {op : Op Q} {ψ ψ' : Q → Bool} (h : ∀ q ∈ op.supp, ψ q = ψ' q) :
    outFlip op ψ = outFlip op ψ' := by
  cases op <;> simp_all [outFlip, Op.supp]

omit [DecidableEq Q] in
/-- The undoing fault depends only on the flips of the bits of the location. -/
theorem undo_congr (b : Bool) {op : Op Q} {δ δ' : Q → Bool} (h : ∀ q ∈ op.supp, δ q = δ' q) :
    undo b op δ = undo b op δ' := by
  cases op <;> simp_all [undo, Op.supp]

/-- **The flip of the input bit `q` of the location `z`** by the frame `φ`: the frame of the link
entering `z` on `q`, that is of the pair `(l, q)` of the previous location `l` on `q`. -/
def inFlip : List (L × Op Q) → (L × Q → Bool) → L → Q → Bool
  | [], _, _, _ => 0
  | (l, op) :: P, φ, z, q =>
    (if q ∈ op.supp ∧ BitTower.firstUse (skel P) q = some z then φ (l, q) else 0) +
      inFlip P φ z q

/-- The coboundary of the frame `φ`, with in addition the flips `v` of the bits before the
program undone at their first use. -/
def cobFrom (β : L → Bool) (P : List (L × Op Q)) (φ : L × Q → Bool) (v : Q → Bool) (z : L) :
    PF :=
  match P.lookup z with
  | some op =>
    undo (β z) op (fun q => inFlip P φ z q +
      if BitTower.firstUse (skel P) q = some z then v q else 0) +
      outFlip op fun q => φ (z, q)
  | none => 0

/-- **The coboundary of the frame `φ`**: at every location, the flips `φ` of its outputs and the
fault undoing the flips `φ` of the links entering it. -/
def cob (β : L → Bool) (P : List (L × Op Q)) (φ : L × Q → Bool) (z : L) : PF :=
  match P.lookup z with
  | some op => undo (β z) op (inFlip P φ z) + outFlip op fun q => φ (z, q)
  | none => 0

theorem cobFrom_zero (β : L → Bool) (P : List (L × Op Q)) (φ : L × Q → Bool) :
    cobFrom β P φ 0 = cob β P φ := by
  funext z
  unfold cobFrom cob
  split
  · simp only [Pi.zero_apply, ite_self, add_zero]
  · rfl

/-- **One location with the undoing fault**: if `δ` are the input bits of the location, the fault
undoing them and flipping the outputs by `ψ` leaves the outputs `ψ` and records nothing. -/
theorem step_undo (b : Bool) (l : L) (op : Op Q) (δ ψ : Q → Bool) (v : Q → Bool)
    (hδ : ∀ q ∈ op.supp, δ q = v q) :
    step b l op (undo b op δ + outFlip op ψ) 0 ⟨v, 0⟩ =
      ⟨fun q => if q ∈ op.supp then ψ q else v q, 0⟩ := by
  cases op with
  | prep q =>
    cases b <;> ext x <;>
      simp only [step, undo, outFlip, Op.supp, List.mem_singleton, Bool.false_eq_true,
        ↓reduceIte, Prod.fst_add, Function.update_apply, Pi.zero_apply,
        Prod.fst_zero] <;> split_ifs <;> grind
  | cnot a c h =>
    have ha := hδ a (by simp [Op.supp])
    have hc := hδ c (by simp [Op.supp])
    cases b <;> ext x <;>
      simp only [step, undo, outFlip, Op.supp, List.mem_cons, List.not_mem_nil, or_false,
        Bool.false_eq_true, ↓reduceIte, Prod.fst_add, Prod.snd_add, Function.update_apply,
        Pi.zero_apply] <;> split_ifs <;> grind
  | meas q =>
    have := hδ q (by simp [Op.supp])
    cases b <;> ext x <;>
      simp only [step, undo, outFlip, Op.supp, List.mem_singleton, Bool.false_eq_true,
        ↓reduceIte, Prod.fst_add, Prod.snd_add, Function.update_apply, Pi.zero_apply] <;>
      split_ifs <;> grind
  | wait q =>
    have := hδ q (by simp [Op.supp])
    cases b <;> ext x <;>
      simp only [step, undo, outFlip, Op.supp, List.mem_singleton, Prod.fst_add,
        Function.update_apply, Pi.zero_apply] <;> split_ifs <;> grind

/-- A location not in the program receives no flip. -/
theorem inFlip_of_notMem {P : List (L × Op Q)} {z : L} (hz : z ∉ P.map Prod.fst)
    (φ : L × Q → Bool) (q : Q) : inFlip P φ z q = 0 := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    simp only [List.map_cons, List.mem_cons, not_or] at hz
    have h : ¬ (q ∈ op.supp ∧ BitTower.firstUse (skel P) q = some z) := fun h =>
      hz.2 (by simpa using BitTower.mem_of_firstUse h.2)
    simp only [inFlip, h, ↓reduceIte, ih hz.2, add_zero]

/-- The first location using a bit receives no flip on it. -/
theorem inFlip_eq_zero_of_firstUse {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup)
    {z : L} {q : Q} (h : BitTower.firstUse (skel P) q = some z) (φ : L × Q → Bool) :
    inFlip P φ z q = 0 := by
  induction P with
  | nil => simp [skel, BitTower.firstUse] at h
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hP
    rw [skel_cons, BitTower.firstUse_cons, Op.supp_toBit] at h
    by_cases hq : q ∈ op.supp
    · simp only [hq, ↓reduceIte, Option.some.injEq] at h
      subst h
      have h1 : ¬ (q ∈ op.supp ∧ BitTower.firstUse (skel P) q = some l) := fun h' =>
        hP.1 (by simpa using BitTower.mem_of_firstUse h'.2)
      simp only [inFlip, h1, ↓reduceIte, inFlip_of_notMem hP.1, add_zero]
    · simp only [hq, ↓reduceIte] at h
      simp only [inFlip, hq, false_and, ↓reduceIte, ih hP.2 h, add_zero]

/-- **The flip of an input bit is the frame of the link entering on it**: the link of the bit `q`
from `v` to its next use `z`. -/
theorem inFlip_eq_of_nextUse {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup) {v z : L}
    {q : Q} (hq : q ∈ BitTower.outs (skel P) v) (hz : BitTower.nextUse (skel P) v q = some z)
    (φ : L × Q → Bool) : inFlip P φ z q = φ (v, q) := by
  induction P with
  | nil => simp [skel, BitTower.outs] at hq
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    have hP' := hP
    simp only [List.map_cons, List.nodup_cons] at hP'
    rw [skel_cons] at hq hz
    simp only [BitTower.outs, BitTower.nextUse] at hq hz
    by_cases hlv : l = v
    · subst hlv
      simp only [↓reduceIte, Op.supp_toBit] at hq hz
      simp only [inFlip, hq, hz, and_self, ↓reduceIte, inFlip_eq_zero_of_firstUse hP'.2 hz,
        add_zero]
    · simp only [hlv, ↓reduceIte] at hq hz
      have hP2 : ((skel P).map Prod.fst).Nodup := by
        rw [map_fst_skel]
        exact hP'.2
      have h1 : ¬ (q ∈ op.supp ∧ BitTower.firstUse (skel P) q = some z) := fun h' => by
        have h2 := BitTower.lpos_firstUse_le hP2 h'.2 hq
        have h3 := BitTower.lpos_lt_of_nextUse hP2 hz
        omega
      simp only [inFlip, h1, ↓reduceIte, ih hP'.2 hq hz, zero_add]

/-- The flip of an input bit depends only on the frame of the links entering on it. -/
theorem inFlip_congr {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup) {z : L} {q : Q}
    {φ φ' : L × Q → Bool}
    (h : ∀ v, q ∈ BitTower.outs (skel P) v → BitTower.nextUse (skel P) v q = some z →
      φ (v, q) = φ' (v, q)) :
    inFlip P φ z q = inFlip P φ' z q := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hP
    have ht : inFlip P φ z q = inFlip P φ' z q := by
      refine ih hP.2 fun v hv hvz => ?_
      have hne : l ≠ v := fun he => hP.1 (by
        rw [← map_fst_skel, he]
        exact BitTower.mem_of_mem_outs hv)
      refine h v ?_ ?_
      · rw [skel_cons]
        simpa [BitTower.outs, hne] using hv
      · rw [skel_cons]
        simpa [BitTower.nextUse, hne] using hvz
    simp only [inFlip, ht]
    congr 1
    split_ifs with h1
    · refine h l ?_ ?_
      · rw [skel_cons]
        simpa [BitTower.outs, Op.toBit_supp] using h1.1
      · rw [skel_cons]
        simpa [BitTower.nextUse] using h1.2
    · rfl

/-- **The coboundary of a frame records nothing**, whatever the flips `v` of the bits before the
program, when they are undone at their first use. -/
theorem run_cobFrom_r (β : L → Bool) {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup)
    (φ : L × Q → Bool) (v : Q → Bool) :
    (run β P (cobFrom β P φ v) 0 ⟨v, 0⟩).r = 0 := by
  induction P generalizing v with
  | nil => rfl
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hP
    have hlP : l ∉ P.map Prod.fst := hP.1
    rw [run_cons]
    have hfu : ∀ q, BitTower.firstUse (skel P) q ≠ some l := fun q h =>
      hlP (by simpa using BitTower.mem_of_firstUse h)
    have hl : cobFrom β ((l, op) :: P) φ v l =
        undo (β l) op (fun q => if q ∈ op.supp then v q else 0) +
          outFlip op fun q => φ (l, q) := by
      simp only [cobFrom, List.lookup, beq_self_eq_true]
      congr 2
      funext q
      by_cases hq : q ∈ op.supp <;>
        simp [inFlip, skel_cons, Op.toBit_supp, hfu q, inFlip_of_notMem hlP, hq]
    simp only [Pi.zero_apply]
    rw [hl, step_undo _ _ _ _ _ _ fun q hq => by simp [hq]]
    refine (congrArg PSt.r (run_congr (F' := cobFrom β P φ
      fun q => if q ∈ op.supp then φ (l, q) else v q) (fun y hy => ⟨rfl, ?_, rfl⟩) _)).trans
        (ih hP.2 _)
    have hy' : l ≠ y.1 := fun h => hlP (h ▸ List.mem_map_of_mem hy)
    have hb : (y.1 == l) = false := beq_eq_false_iff_ne.mpr (Ne.symm hy')
    simp only [cobFrom, List.lookup, hb]
    split
    · congr 2
      funext q
      by_cases hq : q ∈ op.supp <;>
        simp only [inFlip, skel_cons, BitTower.firstUse_cons, Op.supp_toBit, hq, true_and,
          false_and, ↓reduceIte, Option.some.injEq, hy'] <;> split_ifs <;> grind
    · rfl

/-- **The coboundary of a frame records nothing.** -/
theorem run_cob_r (β : L → Bool) {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup)
    (φ : L × Q → Bool) : (run β P (cob β P φ) 0 0).r = 0 := by
  rw [← cobFrom_zero]
  exact run_cobFrom_r β hP φ 0

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-- **The coboundary of the frames `φX` and `φZ`** of the two pictures. -/
def cobF (φX φZ : C.L × C.Q → Bool) (l : C.L) : Fault :=
  (cob C.basis C.prog φX l, cob (fun l => !C.basis l) C.prog φZ l)

/-- **Adding the coboundary of frames does not change the record** of any run. -/
theorem record_add_cobF (F : C.L → Fault) (φX φZ : C.L × C.Q → Bool) (ω : C.L → Bool) :
    C.record (F + C.cobF φX φZ) ω = C.record F ω := by
  have hX : (C.xRun (F + C.cobF φX φZ) ω).r = (C.xRun F ω).r := by
    have h := congrArg PSt.r
      (run_add C.basis C.prog (fun l => (F l).1) (cob C.basis C.prog φX) ω 0 0 0)
    rw [PSt.add_r, run_cob_r C.basis C.nodup, add_zero, add_zero] at h
    exact h
  have hZ : (C.zRun (F + C.cobF φX φZ) ω).r = (C.zRun F ω).r := by
    have h := congrArg PSt.r (run_add (fun l => !C.basis l) C.prog (fun l => (F l).2)
      (cob (fun l => !C.basis l) C.prog φZ) ω 0 0 0)
    rw [PSt.add_r, run_cob_r _ C.nodup, add_zero, add_zero] at h
    exact h
  funext l
  unfold record
  rw [hX, hZ]

end Circuit

end CSSTower
