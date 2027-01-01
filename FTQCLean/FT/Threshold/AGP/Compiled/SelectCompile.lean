/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Compiled.CompileDecode
import FTQCLean.FT.Tower.CSS.Circuits.SelectCircuit

/-!
# The simulation of a circuit with selected attempts

A circuit with selected attempts (`CSSTower.SelectCircuit`) chooses, after some locations, one of
several attempts of a block on its records and moves it into a slot. Its fault-tolerant
simulation `FT(D)` with AGP's gadgets (`AGP.Compile.ftS`) is the simulation of its locations
(`AGP.Compile.ft`) in which every choice of `D` becomes the choice among the encoded attempts, made
on the records of `D` decoded from those of `FT(D)` and moving the encoded block of the chosen
attempt into the encoded slot. Logical selections become selections of encoded blocks on decoded
records (Aliferis, Gottesman and Preskill, §8.3), so the simulation is again a circuit with
selected attempts, and the construction can be iterated.

## The decoder with moves

The decoder of `FT(C)` (`AGP.Compile.track`) follows the estimated frame of every data block. With
choices it also follows the moves (`AGP.Compile.trackS`): the decoders of the two pictures run
together, and after a location every choice of `D` is made on the record decoded so far, the
estimated frames of the slot becoming those of the chosen attempt in both pictures. The record of
`D` decoded from `FT(D)` (`AGP.Compile.decRS`) is read from it; without choices it is the one of
`FT(C)` (`AGP.Compile.trackS_of_sel_nil`).

## The encoded choices

A choice `g` of `D` made after the location `x` becomes the choice of `FT(D)` made after the last
location of the part of `FT(D)` replacing `x` (its gadget and the EC gadgets of its outgoing links,
so that a block leaving `x` passes its EC gadget before the move): the attempts are the encoded
blocks of the attempts of `g`, the slot the encoded block of its slot, and attempt `i` is accepted
when `g` accepts it on the record of `D` decoded from the records of the part of `FT(D)` up to
there (`AGP.Compile.encSel`). These are records of locations before the choice
(`AGP.Compile.checksBefore_ftS`), so the choices of `FT(D)` have the fixed-choice semantics of
`SelectCircuit.run_eq_runWith`.

## Main definitions

* `AGP.Compile.trackS`, `AGP.Compile.decRS`: the decoder with moves and the decoded record.
* `AGP.Compile.encSel`, `AGP.Compile.ftSel`: the encoded choices.
* `AGP.Compile.ftS`: the simulation `FT(D)`, a circuit with selected attempts.

## Main statements

* `AGP.Compile.checksBefore_ftS`: the encoded choices read records of earlier locations.
* `AGP.Compile.ftS_toSelect`: without choices `FT(D)` is `FT(C)`.

Inside the gadgets every verified ancilla is prepared once here, as in `AGP.Compile.ft`; the
choices of `FT(D)` are those of `D`, encoded. AGP's `M + 1` attempts per verified ancilla are
built in `AGP.Compile.ftN`, whose outcome is the outcome of `FT(D)` here at the faults and the tape
of the attempts used (`AGP.Compile.outcome_ftN`).

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§5, 8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6, Section 14.5.2.
-/

namespace AGP

namespace Compile

open CSSTower (TrSt Select FQ Lnk SelectCircuit Circuit)

section Decoder

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × CSSTower.Op Q))
  (sel : L → List (Select Q L)) (β : L → Bool)

/-- **The record of `C` read from the decoders of both pictures**: a location of basis `true` from
the `Z` picture, the others from the `X` picture (as `AGP.Compile.ft` reads its readout). -/
def regOf (tx tz : TrSt Q L) (l : L) : Bool :=
  if β l then tz.reg l else tx.reg l

/-- **The decoders after a choice**: `g` is made on the record decoded so far, and the estimated
frames of its slot become those of the chosen attempt, in both pictures. -/
def trMove (t : TrSt Q L × TrSt Q L) (g : Select Q L) : TrSt Q L × TrSt Q L :=
  let ps := g.slot.zip (g.blk (g.choice (regOf β t.1 t.2)))
  (⟨Select.moveV ps t.1.est t.1.est, t.1.reg⟩, ⟨Select.moveV ps t.2.est t.2.est, t.2.reg⟩)

/-- The decoders of both pictures through the part of `FT(D)` replacing a location, followed by
the choices made after it. -/
def trStepS (r : Site P → Bool) (t : TrSt Q L × TrSt Q L) (x : L × CSSTower.Op Q) :
    TrSt Q L × TrSt Q L :=
  (sel x.1).foldl (trMove β) (trStep P .X β r t.1 x, trStep P .Z β r t.2 x)

/-- **The decoder of `FT(D)` with moves**, in both pictures, on the record `r` of `FT(D)`. -/
def trackS (r : Site P → Bool) : TrSt Q L × TrSt Q L :=
  P.foldl (trStepS P sel β r) (⟨0, 0⟩, ⟨0, 0⟩)

/-- **The record of `D` decoded from the record `r` of `FT(D)`.** -/
def decRS (r : Site P → Bool) : L → Bool :=
  regOf β (trackS P sel β r).1 (trackS P sel β r).2

/-- Without choices the decoders of the two pictures run separately. -/
theorem foldl_trStepS_of_sel_nil (hsel : ∀ l, sel l = []) (r : Site P → Bool)
    (xs : List (L × CSSTower.Op Q)) (t : TrSt Q L × TrSt Q L) :
    xs.foldl (trStepS P sel β r) t =
      (xs.foldl (trStep P .X β r) t.1, xs.foldl (trStep P .Z β r) t.2) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp only [trStepS, hsel, List.foldl_nil]

/-- **Without choices the decoder with moves is the decoder of each picture.** -/
theorem trackS_of_sel_nil (hsel : ∀ l, sel l = []) (r : Site P → Bool) :
    trackS P sel β r = (track P .X β r, track P .Z β r) :=
  foldl_trStepS_of_sel_nil P sel β hsel r P _

end Decoder

/-! ### The encoded choices -/

section Encode

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × CSSTower.Op Q))
  (sel : L → List (Select Q L)) (β : L → Bool) (zf : Lnk P → Bool)

/-- **The encoded block of the qubits `qs`**: the seven qubits of the data block of each. -/
def encBlk (qs : List Q) : List (FQ P) :=
  qs.flatMap fun q => List.ofFn fun i : Fin 7 => (Sum.inl q, i)

/-- **The records read by an encoded choice made after `x`**: those of the part of `FT(D)`
replacing the locations up to `x`. -/
def encChecks (x : L × CSSTower.Op Q) : List (Site P) :=
  (prefixProg P β zf (BitTower.lpos P x.1 + 1)).map Prod.fst

/-- The record of `FT(D)` read on the sites `s` only. -/
def maskRec (s : List (Site P)) (r : Site P → Bool) (a : Site P) : Bool :=
  decide (a ∈ s) && r a

/-- **The encoded choice of `g`**, made after `x`: the encoded attempts and slot of `g`, the
attempt `i` accepted when `g` accepts it on the record of `D` decoded from the records of `FT(D)`
up to there. -/
def encSel (x : L × CSSTower.Op Q) (g : Select Q L) : Select (FQ P) (Site P) where
  N := g.N
  blk i := encBlk P (g.blk i)
  checks := encChecks P β zf x
  acc i r := g.acc i (decRS P sel β (maskRec P (encChecks P β zf x) r))
  acc_congr i r r' h := by
    have e : maskRec P (encChecks P β zf x) r = maskRec P (encChecks P β zf x) r' := by
      funext a
      by_cases ha : a ∈ encChecks P β zf x
      · simp [maskRec, ha, h a ha]
      · simp [maskRec, ha]
    simp only [e]
  slot := encBlk P g.slot

/-- **The choices of `FT(D)` made after the site `s`**: the encoded choices of `D` made after the
location `x` whose part of `FT(D)` ends with `s`. -/
def ftSel (s : Site P) : List (Select (FQ P) (Site P)) :=
  P.flatMap fun x => if ((blockProg P β zf x).getLast?.map Prod.fst) = some s then
    (sel x.1).map (encSel P sel β zf x) else []

end Encode

/-! ### The simulation -/

variable {Out : Type}

/-- **The simulation `FT(D)` of a circuit with selected attempts**, with AGP's gadgets and the
order `zf k` of the coupling of the ancillas in the EC gadget of the link `k`: the locations of
`FT(D)` (`AGP.Compile.ft`), the encoded choices, and the readout of `D` applied to the record
decoded with moves. -/
noncomputable def ftS (D : SelectCircuit Out) (zf : Lnk D.prog → Bool) : SelectCircuit Out where
  toCircuit :=
    { ft D.toCircuit zf with readout := fun r => D.readout (decRS D.prog D.sel D.basis r) }
  sel := ftSel D.prog D.sel D.basis zf

theorem ftS_prog (D : SelectCircuit Out) (zf : Lnk D.prog → Bool) :
    (ftS D zf).prog = ftProg D.prog D.basis zf :=
  rfl

/-- **Without choices `FT(D)` is `FT(C)`.** -/
theorem ftS_toSelect (C : Circuit Out) (zf : Lnk C.prog → Bool) :
    ftS C.toSelect zf = (ft C zf).toSelect := by
  have hr : (fun r => C.readout (decRS C.prog (fun _ => []) C.basis r)) = (ft C zf).readout := by
    funext r
    simp only [decRS, trackS_of_sel_nil C.prog (fun _ => []) C.basis (fun _ => rfl) r]
    rfl
  have hs : ftSel C.prog (fun _ => []) C.basis zf = fun _ => [] := by
    funext s
    refine List.flatMap_eq_nil_iff.mpr fun x _ => ?_
    split <;> rfl
  have key : ∀ R, R = (ft C zf).readout →
      ({ ft C zf with readout := R } : Circuit Out) = ft C zf := by
    rintro R rfl
    rfl
  unfold ftS Circuit.toSelect
  simp only [hs]
  congr 1
  exact key _ hr

/-! ### The encoded choices read earlier records -/

/-- **A split of a list with distinct labels at a label is unique.** -/
theorem eq_of_append_cons_of_nodup {α β : Type*} {pre A rest B : List (α × β)} {y z : α × β}
    (hn : ((pre ++ y :: rest).map Prod.fst).Nodup) (h : pre ++ y :: rest = A ++ z :: B)
    (hyz : y.1 = z.1) : pre = A ∧ y = z := by
  induction pre generalizing A with
  | nil =>
    cases A with
    | nil => exact ⟨rfl, (List.cons.inj h).1⟩
    | cons a A =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      rw [List.nil_append, List.map_cons, List.nodup_cons] at hn
      exact absurd (List.mem_map.mpr ⟨z, by simp, hyz.symm⟩) hn.1
  | cons p pre ih =>
    cases A with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      rw [List.cons_append, List.map_cons, List.nodup_cons] at hn
      exact absurd (List.mem_map.mpr ⟨y, by simp, hyz⟩) hn.1
    | cons a A =>
      obtain ⟨rfl, h'⟩ := List.cons.inj h
      rw [List.cons_append, List.map_cons, List.nodup_cons] at hn
      obtain ⟨e1, e2⟩ := ih hn.2 h'
      exact ⟨by rw [e1], e2⟩

/-- **The encoded choices of `FT(D)` read records of earlier locations**: those of the part of
`FT(D)` up to the location after which they are made. -/
theorem checksBefore_ftS (D : SelectCircuit Out) (zf : Lnk D.prog → Bool) :
    (ftS D zf).ChecksBefore := by
  intro pre y rest h g' hg' s hs
  obtain ⟨x, hx, hg'⟩ := List.mem_flatMap.mp hg'
  split_ifs at hg' with hlast
  swap
  · cases hg'
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hg'
  obtain ⟨z, hz, hzy⟩ := Option.map_eq_some_iff.mp hlast
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hz
  obtain ⟨pre₀, rest₀, hsplit⟩ := List.append_of_mem hx
  have hx1 : x.1 ∉ pre₀.map Prod.fst := by
    have hnd := D.nodup
    rw [hsplit, List.map_append, List.nodup_append] at hnd
    exact fun hm => hnd.2.2 x.1 hm x.1 (by simp) rfl
  have hpos : BitTower.lpos D.prog x.1 = pre₀.length := by
    rw [hsplit]
    exact CSSTower.lpos_append_cons hx1
  have htake : D.prog.take (pre₀.length + 1) = pre₀ ++ [x] := by
    rw [hsplit, show pre₀ ++ x :: rest₀ = (pre₀ ++ [x]) ++ rest₀ by simp]
    exact List.take_left' (by simp)
  have hft : ftProg D.prog D.basis zf =
      (pre₀.flatMap (blockProg D.prog D.basis zf) ++ ys) ++ z ::
        rest₀.flatMap (blockProg D.prog D.basis zf) := by
    rw [ftProg_eq_flatMap, congrArg (fun l => l.flatMap (blockProg D.prog D.basis zf)) hsplit,
      List.flatMap_append, List.flatMap_cons, hys]
    simp
  obtain ⟨hpre, rfl⟩ := eq_of_append_cons_of_nodup
    (by rw [← h]; exact nodup_ftProg D.basis zf D.nodup) (h.symm.trans hft) hzy.symm
  change s ∈ (prefixProg D.prog D.basis zf (BitTower.lpos D.prog x.1 + 1)).map Prod.fst at hs
  rw [prefixProg, hpos, htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, hys, ← List.append_assoc, ← hpre] at hs
  exact hs

end Compile

end AGP
