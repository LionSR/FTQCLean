/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSPieceChecks
import FTQCLean.FT.Threshold.CSSLiftRun

/-!
# The attempts of AGP's gadgets, checked on their local locations

An attempt at a verified ancilla prepares its blocks from scratch. In the attempts of the EC
gadget (its local locations `0–99`, `AGP.ecS`) and of the preparation gadget (`0–49`,
`OneBlock.prepGadget`) no qubit is read before a location of the attempt prepares it, and after
the attempts the gadget does not read the verifier blocks. These facts are decided on the local
locations (`AGP.deadOKL`) and hold for the gadget placed on any blocks (`AGP.deadOK_place`), in the
sense of `CSSTower.DeadOK`. The attempt of each ancilla of the EC gadget acts on the blocks of that
ancilla only (`AGP.Compile.ecSegA_inst`).

The verifier of an attempt reads, from the tape alone, a word of even parity of the simplex code:
the encoded ancilla and its verifier carry random code words (`AGP.Compile.ecSegA_ver`,
`AGP.Compile.prepSegA_ver`, `AGP.Compile.verTape_codeword`). So the tape does not change whether
an attempt is accepted.

## Main definitions

* `AGP.Op.readsL`, `AGP.deadOKL`: the local qubits read by a location, and the decision that no
  dead local qubit is read before it is prepared.
* `AGP.Compile.ecAncN`: the ancilla of a local location of the EC gadget.
* `AGP.Compile.verCheck`: the decision that every tape bit adds a word of even parity of the
  simplex code to a verifier.

## Main statements

* `AGP.Op.map_place`: a placed location moved along an injective map is placed along the
  composite.
* `AGP.deadOK_place`: **the decision on local locations gives `CSSTower.DeadOK` when placed**.
* `AGP.Compile.ecSegA_dead`, `AGP.Compile.ecSegB_dead`, `AGP.Compile.prepSegA_dead`,
  `AGP.Compile.prepSegB_dead`, `AGP.Compile.ecInst_dead`: the attempts prepare their blocks, and
  the rest of the gadgets does not read the verifiers.
* `AGP.Compile.verTape_codeword`, `AGP.Compile.ecSegA_ver`, `AGP.Compile.prepSegA_ver`: the
  verifiers read code words from the tape.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§6.2, 7.2.2, 8.1–8.3,
Figs. 7, 12; D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 14.5.2.
-/

namespace AGP

/-- **The local qubits that a location reads**: its qubits, except for a preparation. -/
def Op.readsL : Op → List ℕ
  | prep0 _ | prepP _ => []
  | cnot c t => [c, t]
  | measZ q | measX q | restG q | restM q => [q]

/-- **No dead local qubit is read before a location prepares or acts on it**, decided on a list of
local locations with the list `dl` of dead qubits. -/
def deadOKL : List Op → List ℕ → Bool
  | [], _ => true
  | o :: os, dl => (o.readsL.all fun n => !dl.contains n) &&
      deadOKL os (dl.filter fun n => !o.qubits.contains n)

theorem readsL_subset_qubits (o : Op) {n : ℕ} (h : n ∈ o.readsL) : n ∈ o.qubits := by
  cases o <;> simp_all [Op.readsL, Op.qubits]

/-- **A placed location moved along an injective map** is the location placed along the
composite. -/
theorem Op.map_place {X Y : Type} [DecidableEq X] [DecidableEq Y] (f : ℕ → X) (ι : X → Y)
    (hι : Function.Injective ι) (o : Op) : (o.place f).map ι hι = o.place (ι ∘ f) := by
  cases o with
  | cnot c t =>
    by_cases h : f c = f t
    · simp [Op.place, h, CSSTower.Op.map]
    · simp [Op.place, h, CSSTower.Op.map, hι.eq_iff]
  | _ => rfl

variable {X : Type} [DecidableEq X]

/-- The qubits that a placed location reads are placed local qubits that it reads. -/
theorem reads_place (ι : ℕ → X) (o : Op) {q : X} (h : q ∈ (o.place ι).reads) :
    ∃ n ∈ o.readsL, ι n = q := by
  cases o with
  | cnot c t =>
    by_cases hct : ι c = ι t
    · simp only [Op.place, hct, dite_true, CSSTower.Op.reads, List.mem_cons,
        List.not_mem_nil, or_false] at h
      exact ⟨t, by simp [Op.readsL], h.symm⟩
    · simp only [Op.place, hct, dite_false, CSSTower.Op.reads, List.mem_cons,
        List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨c, by simp [Op.readsL], rfl⟩
      · exact ⟨t, by simp [Op.readsL], rfl⟩
  | prep0 _ | prepP _ => simp [Op.place, CSSTower.Op.reads] at h
  | _ =>
    simp only [Op.place, CSSTower.Op.reads, List.mem_cons, List.not_mem_nil, or_false] at h
    exact ⟨_, by simp [Op.readsL], h.symm⟩

/-- A placed local qubit is a qubit of a placed location exactly when the local qubit is one of
the location, for a placement injective on the local qubits. -/
theorem mem_supp_place_iff (ι : ℕ → X) {U : Set ℕ} (hι : Set.InjOn ι U) (o : Op)
    (ho : ∀ n ∈ o.qubits, n ∈ U) {n : ℕ} (hn : n ∈ U) :
    ι n ∈ (o.place ι).supp ↔ n ∈ o.qubits := by
  cases o with
  | cnot c t =>
    have hc := ho c (by simp [Op.qubits])
    have ht := ho t (by simp [Op.qubits])
    by_cases hct : ι c = ι t
    · have e : c = t := hι hc ht hct
      subst e
      simp [Op.place, CSSTower.Op.supp, Op.qubits, hι.eq_iff hn hc]
    · simp [Op.place, hct, CSSTower.Op.supp, Op.qubits, hι.eq_iff hn hc, hι.eq_iff hn ht]
  | prep0 q | prepP q | measZ q | measX q | restG q | restM q =>
    have hq := ho q (by simp [Op.qubits])
    simp [Op.place, CSSTower.Op.supp, Op.qubits, hι.eq_iff hn hq]

/-- **The decision on local locations gives `CSSTower.DeadOK`** for the locations placed along a
map injective on a set of local qubits holding all of theirs, when the dead qubits there are
those of the list. -/
theorem deadOK_place {A L' : Type} (ι : ℕ → X) {U : Set ℕ}
    (hι : Set.InjOn ι U) (lab : A → L') (g : A → Op) (xs : List A)
    (hU : ∀ a ∈ xs, ∀ n ∈ (g a).qubits, n ∈ U) (dl : List ℕ) (d : X → Bool)
    (hd : ∀ n ∈ U, d (ι n) = dl.contains n) (h : deadOKL (xs.map g) dl = true) :
    CSSTower.DeadOK (xs.map fun a => (lab a, (g a).place ι)) d := by
  induction xs generalizing dl d with
  | nil => trivial
  | cons a xs ih =>
    simp only [List.map_cons, deadOKL, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at h
    refine ⟨fun q hq => ?_, ih (fun b hb => hU b (List.mem_cons_of_mem _ hb)) _ _
      (fun n hn => ?_) h.2⟩
    · obtain ⟨n, hn, rfl⟩ := reads_place ι (g a) hq
      rw [hd n (hU a List.mem_cons_self n (readsL_subset_qubits _ hn))]
      exact h.1 n hn
    · simp only [mem_supp_place_iff ι hι (g a) (hU a List.mem_cons_self) hn, hd n hn]
      by_cases hq : n ∈ (g a).qubits <;> by_cases hdl : n ∈ dl <;>
        simp [hq, hdl, List.mem_filter]

namespace Compile

/-! ### The attempts of the gadgets, on their local locations -/

/-- **The ancilla of a local location of the EC gadget**, by its number: the `|0̄⟩` ancilla
(`false`) at the locations `0–35`, `72–78` and `86–92` (its encoder, that of its verifier, the
`CNOT`s into the verifier and the measurement of the verifier), the `|+̄⟩` ancilla (`true`) at
`36–71`, `79–85` and `93–99`, none at the others (`AGP.ecS`). -/
def ecAncN (n : ℕ) : Option Bool :=
  if n < 36 then some false else if n < 72 then some true
  else if n < 79 then some false else if n < 86 then some true
  else if n < 93 then some false else if n < 100 then some true else none

/-- The locations `0–99` of the EC gadget: the attempts of its two ancillas. -/
def ecSegA (z : Bool) : List Op :=
  (ecS 0 0 z).take 100

/-- The locations `100–155` of the EC gadget: after the attempts. -/
def ecSegB (z : Bool) : List Op :=
  (ecS 0 0 z).drop 100

/-- The locations `0–49` of the preparation gadget: the attempt of its ancilla. -/
def prepSegA (b : Bool) : List Op :=
  (prepOps b).take 50

/-- The locations `50–63` of the preparation gadget: after the attempt. -/
def prepSegB (b : Bool) : List Op :=
  (prepOps b).drop 50

/-- **The attempts of the EC gadget prepare its ancilla blocks** (local qubits `14–41`) before
reading them. -/
theorem ecSegA_dead (z : Bool) : deadOKL (ecSegA z) ((List.range 28).map (14 + ·)) = true := by
  cases z <;> decide +kernel

/-- **After its attempts the EC gadget does not read the verifier blocks** (local qubits `21–27`
and `35–41`). -/
theorem ecSegB_dead (z : Bool) :
    deadOKL (ecSegB z) ((List.range 7).map (21 + ·) ++ (List.range 7).map (35 + ·)) = true := by
  cases z <;> decide +kernel

/-- **The attempt of the preparation gadget prepares its blocks** (local qubits `0–13`) before
reading them. -/
theorem prepSegA_dead (b : Bool) : deadOKL (prepSegA b) (List.range 14) = true := by
  cases b <;> decide +kernel

/-- **After its attempt the preparation gadget does not read the verifier block** (local qubits
`7–13`). -/
theorem prepSegB_dead (b : Bool) : deadOKL (prepSegB b) ((List.range 7).map (7 + ·)) = true := by
  cases b <;> decide +kernel

/-- **The attempt of each ancilla of the EC gadget prepares its blocks** before reading them, on
its own. -/
theorem ecInst_dead (z h : Bool) :
    deadOKL (((List.range 100).filter fun a => ecAncN a == some h).map fun a =>
      (ecS 0 0 z).getD a (.restG 0)) (List.range 42) = true := by
  cases z <;> cases h <;> decide +kernel

/-- The ancilla whose blocks hold the local qubit `n` of the EC gadget. -/
def ecQAnc (n : ℕ) : Option Bool :=
  if 14 ≤ n ∧ n < 28 then some false else if 28 ≤ n ∧ n < 42 then some true else none

/-- **The attempt of each ancilla of the EC gadget acts on the blocks of that ancilla.** -/
theorem ecSegA_inst (z : Bool) : ∀ a < 100,
    ((ecS 0 0 z).getD a (.restG 0)).qubits.all (fun n => ecQAnc n == ecAncN a) = true := by
  cases z <;> decide +kernel

/-- The locations of the attempts of the EC gadget act on qubits below `42`. -/
theorem isCSSOn_ecSegA (z : Bool) : ∀ o ∈ ecSegA z, o.IsCSSOn 42 := by
  cases z <;> decide +kernel

/-- No location of the attempts of the EC gadget acts on a qubit after measuring it. -/
theorem isMeasuredLast_ecSegA (z : Bool) : IsMeasuredLast (ecSegA z) := by
  cases z <;> decide +kernel

/-- The locations of the attempt of the preparation gadget act on qubits below `14`. -/
theorem isCSSOn_prepSegA (b : Bool) : ∀ o ∈ prepSegA b, o.IsCSSOn 14 := by
  cases b <;> decide +kernel

/-- No location of the attempt of the preparation gadget acts on a qubit after measuring it. -/
theorem isMeasuredLast_prepSegA (b : Bool) : IsMeasuredLast (prepSegA b) := by
  cases b <;> decide +kernel

/-! ### The verifiers read a code word from the tape -/

/-- The picture in which the verifier of an ancilla of the EC gadget is read: `X` for the `|0̄⟩`
ancilla, whose verifier is measured in the `Z` basis, `Z` for the `|+̄⟩` ancilla. -/
def ancPic (h : Bool) : Pic :=
  if h then .Z else .X

/-- The first local qubit of the verifier of an ancilla of the EC gadget. -/
def verBase (h : Bool) : ℕ :=
  if h then 35 else 21

/-- The first local location of the measurement of the verifier of an ancilla of the EC
gadget. -/
def verLoc (h : Bool) : ℕ :=
  if h then 93 else 86

/-- The measurement of the verifier of an ancilla of the EC gadget, read in its picture. -/
theorem measuredIn_ecSegA (z h : Bool) : ∀ i < 7,
    ((ecSegA z).getD (verLoc h + i) (.restG 0)).measuredIn (ancPic h) = some (verBase h + i) := by
  cases z <;> cases h <;> decide +kernel

/-- The measurement of the verifier of the preparation gadget, read in its picture. -/
theorem measuredIn_prepSegA (b : Bool) : ∀ i < 7,
    ((prepSegA b).getD (43 + i) (.restG 0)).measuredIn (ancPic b) = some (7 + i) := by
  cases b <;> decide +kernel

/-- **The check that the tape adds a word of even parity of the simplex code at `b`**: every
single tape bit does. -/
def verCheck (os : List Op) (p : Pic) (b : ℕ) : Bool :=
  (List.range os.length).all fun t => !(os.getD t (.restG 0)).isTape p ||
    (decide (CSSTower.syn (wd (FrameCircuit.run (single t) (gSteps os p) 0) b) = 0) &&
      !CSSTower.par (wd (FrameCircuit.run (single t) (gSteps os p) 0) b))

/-- **A passed check gives the word of the whole tape**: of zero syndrome and even parity. -/
theorem verTape_codeword {os : List Op} {p : Pic} {b : ℕ} (h : verCheck os p b = true)
    (ω : ℕ → Bool) : CSSTower.syn (wd (pieceRun os p ω 0) b) = 0 ∧
      CSSTower.par (wd (pieceRun os p ω 0) b) = false := by
  have hT : ∀ a < os.length, (os.getD a (.restG 0)).isTape p = true →
      CSSTower.syn (wd (FrameCircuit.run (single a) (gSteps os p) 0) b) = 0 ∧
        CSSTower.par (wd (FrameCircuit.run (single a) (gSteps os p) 0) b) = false := by
    intro a ha ht
    have := List.all_eq_true.mp h a (List.mem_range.mpr ha)
    simp only [ht, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_eq_eq_not, Bool.not_true] at this
    exact this
  exact ⟨eq_zero_of_tape (fun y => CSSTower.syn (wd y b)) (fun y z => syn_wd_xor b y z) _ p ω
    fun a ha ht => (hT a ha ht).1,
    eq_zero_of_tape (fun y => CSSTower.par (wd y b)) (fun y z => par_wd_xor b y z) _ p ω
      fun a ha ht => (hT a ha ht).2⟩

/-- **The verifier of an ancilla of the EC gadget reads a word of even parity of the simplex code
from the tape** (AGP §8.1: the encoded `|0̄⟩` and `|+̄⟩` and their verifiers carry random code
words). -/
theorem ecSegA_ver (z h : Bool) : verCheck (ecSegA z) (ancPic h) (verBase h) = true := by
  cases z <;> cases h <;> decide +kernel

/-- **The verifier of the preparation gadget reads a word of even parity of the simplex code from
the tape.** -/
theorem prepSegA_ver (b : Bool) : verCheck (prepSegA b) (ancPic b) 7 = true := by
  cases b <;> decide +kernel

end Compile

end AGP
