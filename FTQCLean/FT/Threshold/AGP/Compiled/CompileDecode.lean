/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Compiled.Compile
import FTQCLean.FT.Threshold.CSSCircuit.Dag

/-!
# The decoded semantics of the circuit compiled from AGP's gadgets, at a fixed tape

The circuit `FT(C)` of `FTQCLean.FT.Threshold.AGP.Compiled.Compile` (`AGP.Compile.ft`) replaces
every location of `C`, in the order of `C`, by its gadget and the EC gadgets of its outgoing links
(`AGP.Compile.blockProg`). At a fixed tape `ω` and faults `F` of `FT(C)`, this file defines its
decoded semantics on the wiring of `C`, in the form that the post-selected simulation
(`PSDag.PSFT`) takes: for every link `k = (l, q)` of `C` and each picture, the decoded value of the
block of `q` after the gadget of `l` (`AGP.Compile.decB`) and after the EC gadget of `k`
(`AGP.Compile.decA`), with the Pauli frame that the decoder has tracked up to that point; and the
decoded record of every location (`AGP.Compile.decR`). A value is a pair of bits, the `X` picture
and the `Z` picture, as in `CSSTower.Circuit.dagWith`.

The outcome of `FT(C)` is the readout of `C` applied to the decoded records of its measurements
(`AGP.Compile.outcome_ft`), in the form of the readout of `CSSTower.Circuit.dagWith`.

## Main definitions

* `AGP.Compile.blockProg`, `AGP.Compile.prefixProg`: the part of `FT(C)` replacing one location,
  and the part replacing the first `i` locations.
* `AGP.Compile.picRun`: the run of one picture of a part of `FT(C)`.
* `AGP.Compile.trackUpto`: the decoder after the first `i` locations.
* `AGP.Compile.decB`, `AGP.Compile.decA`, `AGP.Compile.decR`: the decoded semantics.

## Main statements

* `AGP.Compile.ftProg_eq_append`: `FT(C)` is the part replacing the locations before `l`, the
  part replacing `l`, and the rest.
* `AGP.Compile.reg_track_of_isMeasAt`: the decoder records only the measurements of `C`.
* `AGP.Compile.outcome_ft`: **the outcome of `FT(C)` is the readout of `C` applied to the decoded
  records**.

**Scope restriction (one attempt per ancilla):** as in `FTQCLean.FT.Threshold.AGP.Compiled.Compile`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Definition 10.6, Theorem 14.1, §14.7.4; P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §§5, 8.
-/

open Finset

namespace AGP

namespace Compile

/-! ### The parts of `FT(C)` -/

/-- A list mapped and flattened around its entry at position `i`. -/
theorem flatMap_eq_around {α γ : Type*} (l : List α) (g : α → List γ) {i : ℕ}
    (hi : i < l.length) :
    l.flatMap g = (l.take i).flatMap g ++ g l[i] ++ (l.drop (i + 1)).flatMap g := by
  conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]

section Parts

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × CSSTower.Op Q))
  (β : L → Bool) (zf : CSSTower.Lnk P → Bool)

/-- **The part of `FT(C)` replacing the location `x`**: its gadget and the EC gadgets of its
outgoing links. -/
def blockProg (x : L × CSSTower.Op Q) : List (Site P × CSSTower.Op (CSSTower.FQ P)) :=
  gadProg P β zf x.1 ++ DagExRec.trailingECs (ecProg P β zf) x.1 x.2.supp

/-- The part of `FT(C)` replacing the first `i` locations of `C`. -/
def prefixProg (i : ℕ) : List (Site P × CSSTower.Op (CSSTower.FQ P)) :=
  (P.take i).flatMap (blockProg P β zf)

theorem ftProg_eq_flatMap : ftProg P β zf = P.flatMap (blockProg P β zf) := rfl

/-- **`FT(C)` around the location at position `i`**: the parts replacing the locations before it,
the part replacing it, and the parts replacing the later ones. -/
theorem ftProg_eq_append {i : ℕ} (hi : i < P.length) :
    ftProg P β zf = prefixProg P β zf i ++ blockProg P β zf P[i] ++
      (P.drop (i + 1)).flatMap (blockProg P β zf) := by
  rw [ftProg_eq_flatMap, prefixProg]
  exact flatMap_eq_around P _ hi

/-- The part replacing the first `i + 1` locations. -/
theorem prefixProg_succ {i : ℕ} (hi : i < P.length) :
    prefixProg P β zf (i + 1) = prefixProg P β zf i ++ blockProg P β zf P[i] := by
  rw [prefixProg, prefixProg, List.take_add_one, List.getElem?_eq_getElem hi, List.flatMap_append]
  simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- The data block of the qubit `q` of `C` in a state of `FT(C)`. -/
def blockWord {L' : Type} (s : CSSTower.PSt (CSSTower.FQ P) L') (q : Q) : CSSTower.W7 :=
  fun i => s.v (Sum.inl q, i)

/-- The decoder of the picture `p` after the first `i` locations of `C`. -/
def trackUpto (p : Pic) (r : Site P → Bool) (i : ℕ) : CSSTower.TrSt Q L :=
  (P.take i).foldl (trStep P p β r) ⟨0, 0⟩

theorem track_eq_trackUpto (p : Pic) (r : Site P → Bool) :
    track P p β r = trackUpto P β p r P.length := by
  rw [trackUpto, List.take_length]
  rfl

/-- The decoder through the EC gadgets of a location keeps the decoded record. -/
theorem trEcs_reg (p : Pic) (l : L) (r : Site P → Bool) (tr : CSSTower.TrSt Q L) (qs : List Q) :
    (trEcs P p l r tr qs).reg = tr.reg := by
  induction qs generalizing tr with
  | nil => rfl
  | cons q qs ih =>
    rw [trEcs, List.foldl_cons, ← trEcs, ih]
    split_ifs <;> rfl

end Parts

/-! ### The decoded semantics -/

variable {Out : Type} (C : CSSTower.Circuit Out) (zf : CSSTower.Lnk C.prog → Bool)

/-- The fault component of the picture `p`. -/
def pic : Pic → CSSTower.Fault → CSSTower.PF
  | .X, f => f.1
  | .Z, f => f.2

/-- **The run of the picture `p`** of a part `P'` of `FT(C)`, with the faults `F` and the tape
`ω`, from the zero state. -/
noncomputable def picRun (p : Pic) (F : (ft C zf).L → CSSTower.Fault) (ω : (ft C zf).L → Bool)
    (P' : List ((ft C zf).L × CSSTower.Op (ft C zf).Q)) : CSSTower.PSt (ft C zf).Q (ft C zf).L :=
  CSSTower.run (fun s => p.basis ((ft C zf).basis s)) P' (fun s => pic p (F s)) ω 0

/-- The run of the `X` picture of `FT(C)`. -/
theorem picRun_X (F : (ft C zf).L → CSSTower.Fault) (ω : (ft C zf).L → Bool) :
    picRun C zf .X F ω (ft C zf).prog = (ft C zf).xRun F ω := rfl

/-- The run of the `Z` picture of `FT(C)`. -/
theorem picRun_Z (F : (ft C zf).L → CSSTower.Fault) (ω : (ft C zf).L → Bool) :
    picRun C zf .Z F ω (ft C zf).prog = (ft C zf).zRun F ω := rfl

variable (F : (ft C zf).L → CSSTower.Fault) (ω : (ft C zf).L → Bool)

/-- **The decoded value of the link `k = (l, q)` before its EC gadget** in the picture `p`: the
data block of `q` after the gadget of `l`, decoded with the frame that the decoder has tracked
through that gadget. -/
noncomputable def decBp (p : Pic) (k : CSSTower.Lnk C.prog) : Bool :=
  match C.prog[BitTower.lpos C.prog k.val.1]? with
  | some x =>
    CSSTower.dec (blockWord C.prog (picRun C zf p F ω
        (prefixProg C.prog C.basis zf (BitTower.lpos C.prog k.val.1) ++
          gadProg C.prog C.basis zf x.1)) k.val.2 +
      (trGad C.prog p (C.basis x.1) x.1 ((ft C zf).record F ω)
        (trackUpto C.prog C.basis p ((ft C zf).record F ω)
          (BitTower.lpos C.prog k.val.1)) x.2).est k.val.2)
  | none => false

/-- **The decoded value of the link `k = (l, q)` after its EC gadget** in the picture `p`: the data
block of `q` after the part replacing `l`, decoded with the frame tracked through it. -/
noncomputable def decAp (p : Pic) (k : CSSTower.Lnk C.prog) : Bool :=
  CSSTower.dec (blockWord C.prog (picRun C zf p F ω
      (prefixProg C.prog C.basis zf (BitTower.lpos C.prog k.val.1 + 1))) k.val.2 +
    (trackUpto C.prog C.basis p ((ft C zf).record F ω)
      (BitTower.lpos C.prog k.val.1 + 1)).est k.val.2)

/-- The decoded record of the location `l` of `C` in the picture `p`. -/
noncomputable def decRp (p : Pic) (l : C.L) : Bool :=
  (track C.prog p C.basis ((ft C zf).record F ω)).reg l

/-- **The decoded value of a link before its EC gadget**, in both pictures. -/
noncomputable def decB (k : CSSTower.Lnk C.prog) : Bool × Bool :=
  (decBp C zf F ω .X k, decBp C zf F ω .Z k)

/-- **The decoded value of a link after its EC gadget**, in both pictures. -/
noncomputable def decA (k : CSSTower.Lnk C.prog) : Bool × Bool :=
  (decAp C zf F ω .X k, decAp C zf F ω .Z k)

/-- **The decoded record of a location**: a `Z` measurement from the `X` picture, an `X`
measurement from the `Z` picture. -/
noncomputable def decR (l : C.L) : Bool :=
  if C.basis l then decRp C zf F ω .Z l else decRp C zf F ω .X l

/-- **The decoder records only the measurements of `C`.** -/
theorem reg_track_of_isMeasAt (p : Pic) (r : Site C.prog → Bool) {l : C.L}
    (hl : C.isMeasAt l = false) : (track C.prog p C.basis r).reg l = false := by
  suffices h : ∀ (P' : List (C.L × CSSTower.Op C.Q)), (∀ x ∈ P', x ∈ C.prog) →
      ∀ tr : CSSTower.TrSt C.Q C.L, tr.reg l = false →
        (P'.foldl (trStep C.prog p C.basis r) tr).reg l = false from
    h C.prog (fun _ hx => hx) ⟨0, 0⟩ rfl
  intro P' hP'
  induction P' with
  | nil => exact fun _ h => h
  | cons x P' ih =>
    intro tr htr
    rw [List.foldl_cons]
    refine ih (fun y hy => hP' y (List.mem_cons_of_mem _ hy)) _ ?_
    rw [trStep, trEcs_reg]
    obtain ⟨j, op⟩ := x
    cases op with
    | prep q => exact htr
    | cnot a c h =>
      simp only [trGad]
      split_ifs <;> exact htr
    | meas q =>
      simp only [trGad]
      split_ifs
      · exact htr
      · have hj : j ≠ l := by
          rintro rfl
          have hm : C.isMeasAt j = true := by
            simp only [CSSTower.Circuit.isMeasAt, CSSTower.Circuit.locProg, List.any_eq_true,
              List.mem_filter, decide_eq_true_eq]
            exact ⟨(j, .meas q), ⟨hP' _ List.mem_cons_self, rfl⟩, rfl⟩
          rw [hm] at hl
          exact Bool.noConfusion hl
        change Function.update tr.reg j _ l = false
        rw [Function.update_of_ne hj.symm]
        exact htr
    | wait q => exact htr

/-- **The outcome of `FT(C)` is the readout of `C` applied to the decoded records** of its
measurements (the readout of `CSSTower.Circuit.dagWith`). -/
theorem outcome_ft :
    (ft C zf).outcome F ω = C.readout fun l => C.isMeasAt l && decR C zf F ω l := by
  change C.readout _ = _
  congr 1
  funext l
  cases hm : C.isMeasAt l
  · simp only [Bool.false_and]
    split_ifs <;> exact reg_track_of_isMeasAt C _ _ hm
  · simp only [Bool.true_and, decR, decRp]

end Compile

end AGP
