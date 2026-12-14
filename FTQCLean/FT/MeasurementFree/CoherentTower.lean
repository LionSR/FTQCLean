/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BitThreshold

/-!
# A measurement-free concatenated threshold theorem: coherent majority-vote error correction

Gottesman's Section 15.3.1 replaces the measurements and classical processing of fault-tolerant
gadgets by circuits on classical data protected by the repetition code. The error correction is
then a coherent majority vote: "Perform three (or more) copies of the computation and periodically
compare the current states of the copies, taking the majority for any bit where they disagree"
(p. 287), with fresh ancillas ("we only need to bring in a few ancilla bits, calculate the error
syndrome in them, and then correct the state"), and with care over `Toffoli` gates, since a fault
in one can corrupt both of its controls. `FTQCLean.FT.MeasurementFree.ClassicalThreshold` gives the
one-level threshold for such a scheme, and `FTQCLean.FT.Tower.Threshold` (`BitTower`) the full
tower with **measurement-based** EC (measurement into the register, classically controlled
correction). This file gives the full tower with **coherent** EC, for a gate class closed under
`FT`: no level uses intermediate measurements or classical control.

## The model

* **Locations** (`MFTower.MInstr`): one-, two- and three-bit gates on distinct bits (preparation
  of `|0⟩`, `X`, `CNOT`, `SWAP`, `Toffoli`, and in general any map of the bits), and `Z`
  measurements into an output register. No location reads the register (`MInstr.apply_x_eq`,
  `mrun_x_eq`, `final_x_indep`): the measurements are terminal readouts, their outcomes are read
  only by the noiseless final readout of the circuit (`MCircuit`).
* **Faults**: a faulty location writes arbitrary values on its bits (and an arbitrary recorded
  bit); the noise is adversarial local stochastic noise (`AdvNoise`), as in `BitTower`.
* **`FT(C)`** (`MFTower.ft`): every bit becomes a 3-bit repetition block with nine ancillas, every
  location its transversal gadget (three locations), and every link (a wire between two
  consecutive locations on a bit) a coherent EC gadget of thirty locations (`ecList`): for each
  position `i` in turn, reset three fresh ancillas, copy the block onto them by `CNOT`s, compute
  their majority by `MAJ` (`CNOT`, `CNOT`, `Toffoli`), and `SWAP` it into the position `i`
  (`posProg`). The register cells are tripled and decoded by majority at the readout.

## What is proved

* **Gadget properties of the coherent EC** in counting form: without faults it outputs the
  codeword of the majority (`ecOut_none`, by `decide` on one position, `posOut_none`); ECRP: the
  output is within `f` of the codeword of its majority, `f` the number of faulty locations
  (`wrongs_ecOut_maj3_le`); ECCP: if the input has `w` wrong bits and `w + f ≤ 1`, the output
  has at most `f` wrong bits (`wrongs_ecOut_le`, from `wrongs_posOut_single`: one fault anywhere
  in the majority vote of one position, whatever its ancillas held, leaves at most one wrong bit
  in a correct block). The positional form of these properties used by `BitTower` fails here: a
  fault in a copying `CNOT` changes a data bit read by the later votes.
* **Lemma 14.5** (`MFTower.exists_sim`), with the invariant in counting form (`MFTower.Inv`): on
  every wire entering a good location, the block has at most as many wrong bits as the leading EC
  gadget of that location has faults. The step (`MFTower.inv_step`) counts the faults of a good
  exRec by kinds (`fiber_sum_le`): leading EC gadgets, the gadget, trailing EC gadgets.
* **One level for every circuit** (`MFTower.levelReduction`): `FT(C)` and `C` form a
  `LevelReduction` with the bad locations of Procedure 14.1 (`t = 1`) and malignant pairs in
  exRecs of at most `A = 6 · 30 + 3 = 183` locations (`card_exRec_le`).
* **The tower, unconditionally** (`MFTower.tower_statDist_le`, `tower_statDist_le_num`,
  `tower_toleratesRate`, `tower_prob_correct`): for `p ≤ p_th = 1 / C(183, 2) = 1 / 16653`
  (`towerThreshold_eq`), the level `l` simulation of any measurement-free circuit with `T`
  locations is within `T * (1 / 16653) * (16653 p) ^ (2 ^ l)` of the ideal outcome distribution.
  Without faults every level computes the outcome of `C` (`noisy_tower_ideal`); a level has at
  most `93 ^ l` times the locations (`card_tower_le`) and twelve times the bits of the level
  below (`card_ft_Q`).
* **Closure of the gate class** (`MInstr.IsCoherent`, `ft_isCoherent`, `tower_isCoherent`): if
  every location of `C` is a reset, a reversible gate or a terminal measurement, so is every
  location of every level: the EC gadgets use only resets, `CNOT`, `Toffoli` and `SWAP`.
* **Non-vacuity** (`demo`, `demo_statDist_le`): a coherent 7-location circuit with a `Toffoli`.

## Restrictions

* **The bit-flip model**: locations act on computational basis states and faults are arbitrary
  maps of basis states. This is the classical part of measurement-free fault tolerance, which
  Gottesman reduces to classical fault tolerance with the repetition code (p. 287); the coherent
  gate class (`IsCoherent`) consists of quantum gates permuting the computational basis, but phase
  errors and superpositions are not modelled. A quantum measurement-free tower (the phase-flip
  sector, coherent syndrome decoding for a quantum code, the one-level
  `FTQCLean.FT.MeasurementFree.LevelReduction` concatenated) is not formalized; nor is a
  Hilbert-space coherent decoder.
* Only the 3-bit repetition code (`t = 1`): a coherent majority of `2 t + 1` bits for general `t`
  needs a larger circuit.
* The constants are crude (`A = 183`); the final readout (majority decoding and the readout of
  `C`) is noiseless, as in Gottesman's model.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 15.3.1 (pp. 286–289); Definitions 10.6, 10.13, 10.14, 14.2–14.4, 14.9, Lemma 14.5,
Procedure 14.1, Theorems 14.6, 14.7 and eq. (14.50).
-/

open Finset

namespace MFTower

open BitTower (St)

/-! ### Measurement-free locations and their semantics -/

/-- The faulty output of a location: arbitrary values on its (at most three) bits, the second
component being the recorded bit for a measurement. -/
abbrev MFault : Type := Bool × Bool × Bool

/-- **A location of a measurement-free bit circuit** on the bits `Q` with the output register
`K`: a one-, two- or three-bit gate on distinct bits (preparation of `|0⟩`, `X`, `CNOT`, `SWAP`,
`Toffoli`, …), none of which reads the register, and a `Z` measurement of a bit into a cell of
the output register, which no location reads (it is read only by the final readout). -/
inductive MInstr (Q K : Type) where
  /-- The one-bit gate on `q`: its new value is `f b` for its old value `b`. -/
  | gate1 (q : Q) (f : Bool → Bool)
  /-- The two-bit gate on the distinct bits `a`, `b`. -/
  | gate2 (a b : Q) (h : a ≠ b) (g : Bool → Bool → Bool × Bool)
  /-- The three-bit gate on the distinct bits `a`, `b`, `c`. -/
  | gate3 (a b c : Q) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (g : Bool → Bool → Bool → Bool × Bool × Bool)
  /-- The `Z` measurement of `q`, recorded in the output cell `c`. -/
  | meas (q : Q) (c : K)

namespace MInstr

variable {Q K : Type}

/-- **Preparation** of `|0⟩` (a reset). -/
def prep (q : Q) : MInstr Q K :=
  gate1 q fun _ => false

/-- **The `X` gate.** -/
def xGate (q : Q) : MInstr Q K :=
  gate1 q fun b => !b

/-- **The `CNOT`** with control `a` and target `b`. -/
def cnot (a b : Q) (h : a ≠ b) : MInstr Q K :=
  gate2 a b h fun x y => (x, xor y x)

/-- **The `SWAP`** of `a` and `b`. -/
def swap (a b : Q) (h : a ≠ b) : MInstr Q K :=
  gate2 a b h fun x y => (y, x)

/-- **The `Toffoli` gate** with controls `a`, `b` and target `c`. -/
def toffoli (a b c : Q) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : MInstr Q K :=
  gate3 a b c hab hac hbc fun x y z => (x, y, xor z (x && y))

/-- The bits the location acts on. -/
def supp : MInstr Q K → List Q
  | gate1 q _ => [q]
  | gate2 a b _ _ => [a, b]
  | gate3 a b c _ _ _ _ => [a, b, c]
  | meas q _ => [q]

theorem supp_nodup (ins : MInstr Q K) : ins.supp.Nodup := by
  cases ins <;> simp_all [supp]

theorem length_supp_le (ins : MInstr Q K) : ins.supp.length ≤ 3 := by
  cases ins <;> simp [supp]

section Bits

variable [DecidableEq Q]

/-- The ideal action on the bits. -/
def qact : MInstr Q K → (Q → Bool) → Q → Bool
  | gate1 q f, x => Function.update x q (f (x q))
  | gate2 a b _ g, x =>
    Function.update (Function.update x a (g (x a) (x b)).1) b (g (x a) (x b)).2
  | gate3 a b c _ _ _ g, x =>
    Function.update (Function.update (Function.update x a (g (x a) (x b) (x c)).1) b
      (g (x a) (x b) (x c)).2.1) c (g (x a) (x b) (x c)).2.2
  | meas _ _, x => x

/-- The action of the faulty location on the bits: arbitrary outputs on its support. -/
def qfault : MInstr Q K → MFault → (Q → Bool) → Q → Bool
  | gate1 q _, v, x => Function.update x q v.1
  | gate2 a b _ _, v, x => Function.update (Function.update x a v.1) b v.2.1
  | gate3 a b c _ _ _ _, v, x =>
    Function.update (Function.update (Function.update x a v.1) b v.2.1) c v.2.2
  | meas q _, v, x => Function.update x q v.1

theorem qact_of_notMem {ins : MInstr Q K} {q : Q} (h : q ∉ ins.supp) (x : Q → Bool) :
    ins.qact x q = x q := by
  cases ins <;> simp_all [supp, qact]

theorem qfault_of_notMem {ins : MInstr Q K} {q : Q} (h : q ∉ ins.supp) (v : MFault)
    (x : Q → Bool) : ins.qfault v x q = x q := by
  cases ins <;> simp_all [supp, qfault]

/-- The ideal action on a bit of the support depends only on the bits of the support. -/
theorem qact_congr {ins : MInstr Q K} {q : Q} (hq : q ∈ ins.supp) {x y : Q → Bool}
    (h : ∀ q' ∈ ins.supp, x q' = y q') : ins.qact x q = ins.qact y q := by
  cases ins with
  | gate1 q₀ f => simp_all [supp, qact]
  | gate2 a b hab g =>
    simp only [supp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hq h
    simp only [qact, Function.update_apply]
    rcases hq with rfl | rfl <;> simp [h.1, h.2]
  | gate3 a b c hab hac hbc g =>
    simp only [supp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hq h
    simp only [qact, Function.update_apply]
    rcases hq with rfl | rfl | rfl <;> simp [h.1, h.2.1, h.2.2]
  | meas q₀ c₀ => simp_all [supp, qact]

end Bits

section Register

variable [DecidableEq K]

/-- The ideal action on the output register: a measurement records its bit. -/
def ract : MInstr Q K → (Q → Bool) → (K → Bool) → K → Bool
  | meas q c, x, r => Function.update r c (x q)
  | _, _, r => r

/-- The action of the faulty location on the output register. -/
def rfault : MInstr Q K → MFault → (K → Bool) → K → Bool
  | meas _ c, v, r => Function.update r c v.2.1
  | _, _, r => r

end Register

variable [DecidableEq Q] [DecidableEq K]

/-- **The semantics of a location**, ideal (`none`) or faulty (`some v`). The bits never depend
on the register. -/
def apply (ins : MInstr Q K) : Option MFault → St Q K → St Q K
  | none, s => ⟨ins.qact s.x, ins.ract s.x s.r⟩
  | some v, s => ⟨ins.qfault v s.x, ins.rfault v s.r⟩

theorem apply_x_of_notMem {ins : MInstr Q K} {q : Q} (h : q ∉ ins.supp) (o : Option MFault)
    (s : St Q K) : (ins.apply o s).x q = s.x q := by
  cases o with
  | none => exact qact_of_notMem h s.x
  | some v => exact qfault_of_notMem h v s.x

/-- **No feedback from measurements**: the bits after a location do not depend on the output
register. -/
theorem apply_x_eq (ins : MInstr Q K) (o : Option MFault) (s s' : St Q K) (h : s.x = s'.x) :
    (ins.apply o s).x = (ins.apply o s').x := by
  cases o <;> simp [apply, h]

section Map

variable {Q' K' : Type} [DecidableEq Q'] [DecidableEq K']

/-- A location moved along injections of the bits and the cells. -/
def map (e : Q ↪ Q') (ek : K ↪ K') : MInstr Q K → MInstr Q' K'
  | gate1 q f => gate1 (e q) f
  | gate2 a b h g => gate2 (e a) (e b) (e.injective.ne h) g
  | gate3 a b c hab hac hbc g =>
    gate3 (e a) (e b) (e c) (e.injective.ne hab) (e.injective.ne hac) (e.injective.ne hbc) g
  | meas q c => meas (e q) (ek c)

/-- The view of a state through injections of the bits and the cells. -/
def pull (e : Q ↪ Q') (ek : K ↪ K') (s : St Q' K') : St Q K :=
  ⟨fun q => s.x (e q), fun c => s.r (ek c)⟩

/-- **A moved location acts on the view as the location.** -/
theorem pull_apply_map (e : Q ↪ Q') (ek : K ↪ K') (ins : MInstr Q K) (o : Option MFault)
    (s : St Q' K') : pull e ek ((ins.map e ek).apply o s) = ins.apply o (pull e ek s) := by
  cases ins <;> cases o <;> ext <;>
    simp [map, apply, qact, qfault, ract, rfault, pull, Function.update_apply]

omit [DecidableEq Q] [DecidableEq K] in
theorem apply_map_x_of_notMem (e : Q ↪ Q') (ek : K ↪ K') (ins : MInstr Q K) (o : Option MFault)
    (s : St Q' K') {q' : Q'} (h : ∀ q, e q ≠ q') : ((ins.map e ek).apply o s).x q' = s.x q' := by
  refine apply_x_of_notMem ?_ o s
  cases ins <;> simp [map, supp, Ne.symm (h _)]

omit [DecidableEq Q] [DecidableEq K] in
theorem apply_map_r_of_notMem (e : Q ↪ Q') (ek : K ↪ K') (ins : MInstr Q K) (o : Option MFault)
    (s : St Q' K') {c' : K'} (h : ∀ c, ek c ≠ c') : ((ins.map e ek).apply o s).r c' = s.r c' := by
  cases ins <;> cases o <;> simp [map, apply, ract, rfault, Ne.symm (h _)]

end Map

end MInstr

/-! ### Runs -/

section Runs

variable {Q K L : Type} [DecidableEq Q] [DecidableEq K]

/-- **The run of a circuit**: the locations act in order, the location labelled `l` with the
fault `F l`. -/
def mrun (P : List (L × MInstr Q K)) (F : L → Option MFault) (s : St Q K) : St Q K :=
  P.foldl (fun s x => x.2.apply (F x.1) s) s

@[simp]
theorem mrun_nil (F : L → Option MFault) (s : St Q K) : mrun [] F s = s := rfl

@[simp]
theorem mrun_cons (x : L × MInstr Q K) (P : List (L × MInstr Q K)) (F : L → Option MFault)
    (s : St Q K) : mrun (x :: P) F s = mrun P F (x.2.apply (F x.1) s) := rfl

theorem mrun_append (P P' : List (L × MInstr Q K)) (F : L → Option MFault) (s : St Q K) :
    mrun (P ++ P') F s = mrun P' F (mrun P F s) := by
  simp [mrun, List.foldl_append]

theorem mrun_congr {P : List (L × MInstr Q K)} {F G : L → Option MFault}
    (h : ∀ x ∈ P, F x.1 = G x.1) (s : St Q K) : mrun P F s = mrun P G s := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [mrun_cons, mrun_cons, h x List.mem_cons_self]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

/-- **No feedback from measurements**: the bits at the end of a run do not depend on the output
register. -/
theorem mrun_x_eq (P : List (L × MInstr Q K)) (F : L → Option MFault) {s s' : St Q K}
    (h : s.x = s'.x) : (mrun P F s).x = (mrun P F s').x := by
  induction P generalizing s s' with
  | nil => exact h
  | cons x P ih => exact ih (MInstr.apply_x_eq _ _ _ _ h)

variable {Q' K' L' : Type} [DecidableEq Q'] [DecidableEq K'] (e : Q ↪ Q') (ek : K ↪ K')

/-- A circuit moved along injections, with relabelled locations. -/
def moveList (site : L → L') (P : List (L × MInstr Q K)) : List (L' × MInstr Q' K') :=
  P.map fun x => (site x.1, x.2.map e ek)

theorem pull_mrun_moveList (site : L → L') (P : List (L × MInstr Q K)) (F : L' → Option MFault)
    (s : St Q' K') :
    MInstr.pull e ek (mrun (moveList e ek site P) F s) =
      mrun P (fun l => F (site l)) (MInstr.pull e ek s) := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    simp only [moveList, List.map_cons, mrun_cons] at ih ⊢
    rw [ih, MInstr.pull_apply_map]

omit [DecidableEq Q] [DecidableEq K] in
theorem mrun_moveList_x_of_notMem (site : L → L') (P : List (L × MInstr Q K))
    (F : L' → Option MFault) (s : St Q' K') {q' : Q'} (h : ∀ q, e q ≠ q') :
    (mrun (moveList e ek site P) F s).x q' = s.x q' := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    simp only [moveList, List.map_cons, mrun_cons] at ih ⊢
    rw [ih, MInstr.apply_map_x_of_notMem e ek _ _ _ h]

omit [DecidableEq Q] [DecidableEq K] in
theorem mrun_moveList_r_of_notMem (site : L → L') (P : List (L × MInstr Q K))
    (F : L' → Option MFault) (s : St Q' K') {c' : K'} (h : ∀ c, ek c ≠ c') :
    (mrun (moveList e ek site P) F s).r c' = s.r c' := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    simp only [moveList, List.map_cons, mrun_cons] at ih ⊢
    rw [ih, MInstr.apply_map_r_of_notMem e ek _ _ _ h]

end Runs

/-! ### Uses, links and the wiring of a circuit -/

section Uses

variable {Q K L : Type} [DecidableEq Q] [DecidableEq L]

/-- The first location of `P` acting on the bit `q`. -/
def firstUse : List (L × MInstr Q K) → Q → Option L
  | [], _ => none
  | (l, ins) :: P, q => if q ∈ ins.supp then some l else firstUse P q

/-- The next location acting on `q` after the location labelled `l`. -/
def nextUse : List (L × MInstr Q K) → L → Q → Option L
  | [], _, _ => none
  | (l', _) :: P, l, q => if l' = l then firstUse P q else nextUse P l q

/-- The bits the location labelled `l` acts on (empty if there is no such location). -/
def outs : List (L × MInstr Q K) → L → List Q
  | [], _ => []
  | (l', ins) :: P, l => if l' = l then ins.supp else outs P l

/-- The position of the label `l` in the circuit (its time step). -/
def lpos : List (L × MInstr Q K) → L → ℕ
  | [], _ => 0
  | (l', _) :: P, l => if l' = l then 0 else lpos P l + 1

omit [DecidableEq L] in
@[simp]
theorem firstUse_cons (l : L) (ins : MInstr Q K) (P : List (L × MInstr Q K)) (q : Q) :
    firstUse ((l, ins) :: P) q = if q ∈ ins.supp then some l else firstUse P q := rfl

omit [DecidableEq Q] in
theorem lpos_le_length (P : List (L × MInstr Q K)) (l : L) : lpos P l ≤ P.length := by
  induction P with
  | nil => simp [lpos]
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    simp only [lpos, List.length_cons]
    split_ifs <;> omega

omit [DecidableEq L] in
theorem mem_of_firstUse {P : List (L × MInstr Q K)} {q : Q} {j : L} (h : firstUse P q = some j) :
    j ∈ P.map Prod.fst := by
  induction P with
  | nil => simp [firstUse] at h
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    rw [firstUse_cons] at h
    split_ifs at h with hq
    · simp [← Option.some_inj.mp h]
    · exact List.mem_cons_of_mem _ (ih h)

theorem mem_of_nextUse {P : List (L × MInstr Q K)} {l : L} {q : Q} {j : L}
    (h : nextUse P l q = some j) : j ∈ P.map Prod.fst := by
  induction P with
  | nil => simp [nextUse] at h
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    simp only [nextUse] at h
    split_ifs at h
    · exact List.mem_cons_of_mem _ (mem_of_firstUse h)
    · exact List.mem_cons_of_mem _ (ih h)

omit [DecidableEq Q] in
theorem exists_of_mem_outs {P : List (L × MInstr Q K)} {l : L} {q : Q} (h : q ∈ outs P l) :
    ∃ ins, (l, ins) ∈ P ∧ q ∈ ins.supp := by
  induction P with
  | nil => simp [outs] at h
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    simp only [outs] at h
    split_ifs at h with hl
    · exact ⟨ins, by simp [hl], h⟩
    · obtain ⟨ins', h1, h2⟩ := ih h
      exact ⟨ins', List.mem_cons_of_mem _ h1, h2⟩

omit [DecidableEq Q] in
theorem mem_of_mem_outs {P : List (L × MInstr Q K)} {l : L} {q : Q} (h : q ∈ outs P l) :
    l ∈ P.map Prod.fst := by
  obtain ⟨ins, h1, -⟩ := exists_of_mem_outs h
  exact List.mem_map.mpr ⟨_, h1, rfl⟩

omit [DecidableEq Q] in
theorem length_outs_le (P : List (L × MInstr Q K)) (l : L) : (outs P l).length ≤ 3 := by
  induction P with
  | nil => simp [outs]
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    simp only [outs]
    split_ifs
    · exact ins.length_supp_le
    · exact ih

theorem nextUse_append {pre P : List (L × MInstr Q K)} {l : L} (ins : MInstr Q K)
    (hl : l ∉ pre.map Prod.fst) (q : Q) : nextUse (pre ++ (l, ins) :: P) l q = firstUse P q := by
  induction pre with
  | nil => simp [nextUse]
  | cons x pre ih =>
    obtain ⟨l', ins'⟩ := x
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    simp only [List.cons_append, nextUse, ite_eq_right (Ne.symm hl.1)]
    exact ih hl.2

omit [DecidableEq Q] in
theorem outs_append {pre P : List (L × MInstr Q K)} {l : L} (ins : MInstr Q K)
    (hl : l ∉ pre.map Prod.fst) : outs (pre ++ (l, ins) :: P) l = ins.supp := by
  induction pre with
  | nil => simp [outs]
  | cons x pre ih =>
    obtain ⟨l', ins'⟩ := x
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    simp only [List.cons_append, outs, ite_eq_right (Ne.symm hl.1)]
    exact ih hl.2

variable {P : List (L × MInstr Q K)}

theorem mem_outs_of_firstUse (hP : (P.map Prod.fst).Nodup) {q : Q} {j : L}
    (h : firstUse P q = some j) : q ∈ outs P j := by
  induction P with
  | nil => simp [firstUse] at h
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hP
    rw [firstUse_cons] at h
    split_ifs at h with hq
    · cases h
      simpa [outs] using hq
    · have hj := mem_of_firstUse h
      have hne : l' ≠ j := fun he => hP.1 (he ▸ hj)
      simp only [outs, ite_eq_right hne]
      exact ih hP.2 h

theorem mem_outs_of_nextUse (hP : (P.map Prod.fst).Nodup) {l : L} {q : Q} {j : L}
    (h : nextUse P l q = some j) : q ∈ outs P j := by
  induction P with
  | nil => simp [nextUse] at h
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hP
    simp only [nextUse] at h
    have hj : j ∈ P.map Prod.fst := by
      split_ifs at h
      · exact mem_of_firstUse h
      · exact mem_of_nextUse h
    have hne : l' ≠ j := fun he => hP.1 (he ▸ hj)
    simp only [outs, ite_eq_right hne]
    split_ifs at h
    · exact mem_outs_of_firstUse hP.2 h
    · exact ih hP.2 h

/-- **Links go forward in time**: the next use of a bit comes after the location. -/
theorem lpos_lt_of_nextUse (hP : (P.map Prod.fst).Nodup) {l : L} {q : Q} {j : L}
    (h : nextUse P l q = some j) : lpos P l < lpos P j := by
  induction P with
  | nil => simp [nextUse] at h
  | cons x P ih =>
    obtain ⟨l', ins⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hP
    simp only [nextUse] at h
    have hj : j ∈ P.map Prod.fst := by
      split_ifs at h
      · exact mem_of_firstUse h
      · exact mem_of_nextUse h
    have hne : l' ≠ j := fun he => hP.1 (he ▸ hj)
    simp only [lpos, ite_eq_right hne]
    split_ifs at h ⊢ with hl
    · omega
    · exact Nat.succ_lt_succ (ih hP.2 h)

/-- The first use of a bit comes no later than any use of it. -/
theorem lpos_firstUse_le (hP : (P.map Prod.fst).Nodup) {q : Q} {j l' : L}
    (h : firstUse P q = some j) (hl' : q ∈ outs P l') : lpos P j ≤ lpos P l' := by
  induction P with
  | nil => simp [firstUse] at h
  | cons x P ih =>
    obtain ⟨l₀, ins⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hP
    rw [firstUse_cons] at h
    split_ifs at h with hq
    · cases h
      simp [lpos]
    · have hj := mem_of_firstUse h
      have hne : l₀ ≠ j := fun he => hP.1 (he ▸ hj)
      simp only [outs] at hl'
      split_ifs at hl' with h0
      · exact absurd hl' hq
      · simp only [lpos, ite_eq_right hne, ite_eq_right h0]
        exact Nat.succ_le_succ (ih hP.2 h hl')

/-- The next use of a bit after `l` comes no later than any later use of it. -/
theorem lpos_nextUse_le (hP : (P.map Prod.fst).Nodup) {l : L} {q : Q} {j l' : L}
    (h : nextUse P l q = some j) (hl' : q ∈ outs P l') (hlt : lpos P l < lpos P l') :
    lpos P j ≤ lpos P l' := by
  induction P with
  | nil => simp [nextUse] at h
  | cons x P ih =>
    obtain ⟨l₀, ins⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hP
    simp only [nextUse] at h
    have hj : j ∈ P.map Prod.fst := by
      split_ifs at h
      · exact mem_of_firstUse h
      · exact mem_of_nextUse h
    have hne : l₀ ≠ j := fun he => hP.1 (he ▸ hj)
    by_cases h0 : l₀ = l'
    · simp only [lpos, ite_eq_left h0] at hlt
      omega
    simp only [outs, ite_eq_right h0] at hl'
    simp only [lpos, ite_eq_right hne, ite_eq_right h0] at hlt ⊢
    split_ifs at h hlt with hl
    · exact Nat.succ_le_succ (lpos_firstUse_le hP.2 h hl')
    · exact Nat.succ_le_succ (ih hP.2 h hl' (by omega))

omit [DecidableEq Q] in
theorem lpos_injOn {l l' : L} (hl : l ∈ P.map Prod.fst) (hl' : l' ∈ P.map Prod.fst)
    (h : lpos P l = lpos P l') : l = l' := by
  induction P with
  | nil => simp at hl
  | cons x P ih =>
    obtain ⟨l₀, ins⟩ := x
    simp only [List.map_cons, List.mem_cons] at hl hl'
    simp only [lpos] at h
    split_ifs at h with h1 h2 h2
    · exact h1.symm.trans h2
    · rcases hl with hl | hl
      · exact absurd hl.symm h1
      rcases hl' with hl' | hl'
      · exact absurd hl'.symm h2
      exact ih hl hl' (by omega)

end Uses

/-! ### Links and the wiring of a circuit -/

section Wiring

variable {Q K L : Type} [DecidableEq Q] [DecidableEq L]

/-- The pair `(l, q)` is a link: `q` is a bit of the location `l` and is used again later. -/
def IsLink (P : List (L × MInstr Q K)) (p : L × Q) : Prop :=
  p.2 ∈ outs P p.1 ∧ (nextUse P p.1 p.2).isSome = true

instance (P : List (L × MInstr Q K)) : DecidablePred (IsLink P) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- **The links of a circuit**: the wire of the bit `q` from the location `l` to the next
location acting on `q`. In the fault-tolerant simulation an EC gadget sits on every link. -/
abbrev Link (P : List (L × MInstr Q K)) : Type :=
  {p : L × Q // IsLink P p}

variable {P : List (L × MInstr Q K)}

/-- The location consuming a link: the next use of its bit. -/
def Link.cons (k : Link P) : L :=
  (nextUse P k.val.1 k.val.2).get k.property.2

theorem Link.nextUse_eq (k : Link P) : nextUse P k.val.1 k.val.2 = some k.cons :=
  (Option.some_get _).symm

/-- **The wiring of a circuit** (`DagExRec.Wiring`): a link leaves the location `l` and enters
the next use of its bit; the time step of a location is its position. -/
def wiring (P : List (L × MInstr Q K)) (hP : (P.map Prod.fst).Nodup) :
    DagExRec.Wiring L (Link P) where
  prod k := k.val.1
  cons k := k.cons
  rk := lpos P
  rk_lt k := lpos_lt_of_nextUse hP k.nextUse_eq
  depth := P.length + 1
  rk_lt_depth j := Nat.lt_succ_of_le (lpos_le_length P j)

@[simp]
theorem wiring_prod (hP : (P.map Prod.fst).Nodup) (k : Link P) : (wiring P hP).prod k = k.val.1 :=
  rfl

@[simp]
theorem wiring_cons (hP : (P.map Prod.fst).Nodup) (k : Link P) : (wiring P hP).cons k = k.cons :=
  rfl

/-- **A location has at most one incoming link per bit**: two links on the same bit entering the
same location are equal. -/
theorem link_eq_of_cons_eq (hP : (P.map Prod.fst).Nodup) {k k' : Link P}
    (hq : k.val.2 = k'.val.2) (hc : k.cons = k'.cons) : k = k' := by
  obtain ⟨⟨l, q⟩, hk⟩ := k
  obtain ⟨⟨l', q'⟩, hk'⟩ := k'
  simp only at hq
  subst hq
  set j := Link.cons ⟨(l', q), hk'⟩
  have h1 : nextUse P l q = some j := hc ▸ Link.nextUse_eq (P := P) ⟨(l, q), hk⟩
  have h2 : nextUse P l' q = some j := Link.nextUse_eq (P := P) ⟨(l', q), hk'⟩
  have ho : q ∈ outs P l := hk.1
  have ho' : q ∈ outs P l' := hk'.1
  have hll' : l = l' := by
    rcases lt_trichotomy (lpos P l) (lpos P l') with hlt | heq | hlt
    · have h3 : lpos P j ≤ lpos P l' := lpos_nextUse_le hP h1 ho' hlt
      have h4 : lpos P l' < lpos P j := lpos_lt_of_nextUse hP h2
      omega
    · exact lpos_injOn (mem_of_mem_outs ho) (mem_of_mem_outs ho') heq
    · have h3 : lpos P j ≤ lpos P l := lpos_nextUse_le hP h2 ho hlt
      have h4 : lpos P l < lpos P j := lpos_lt_of_nextUse hP h1
      omega
  subst hll'
  rfl

variable [Fintype Q] [Fintype L]

/-- **Every location has at most six links**: at most three incoming (one per bit) and three
outgoing. -/
theorem deg_wiring_le (hP : (P.map Prod.fst).Nodup) (j : L) : (wiring P hP).deg j ≤ 6 := by
  classical
  unfold DagExRec.Wiring.deg
  rw [filter_or]
  refine (card_union_le _ _).trans ?_
  have hc : (univ.filter fun k : Link P => (wiring P hP).cons k = j).card ≤ 3 := by
    refine (card_le_card_of_injOn (fun k : Link P => k.val.2) (t := (outs P j).toFinset)
      (fun k hk => ?_) (fun k hk k' hk' h => ?_)).trans
        ((List.toFinset_card_le _).trans (length_outs_le P j))
    · have hk := (mem_filter.mp hk).2
      rw [wiring_cons] at hk
      rw [List.coe_toFinset]
      exact mem_outs_of_nextUse hP (hk ▸ k.nextUse_eq)
    · have hk := (mem_filter.mp hk).2
      have hk' := (mem_filter.mp hk').2
      rw [wiring_cons] at hk hk'
      exact link_eq_of_cons_eq hP h (hk.trans hk'.symm)
  have hp : (univ.filter fun k : Link P => (wiring P hP).prod k = j).card ≤ 3 := by
    refine (card_le_card_of_injOn (fun k : Link P => k.val.2) (t := (outs P j).toFinset)
      (fun k hk => ?_) (fun k hk k' hk' h => ?_)).trans
        ((List.toFinset_card_le _).trans (length_outs_le P j))
    · have hk := (mem_filter.mp hk).2
      rw [wiring_prod] at hk
      rw [List.coe_toFinset]
      exact hk ▸ k.property.1
    · have hk := (mem_filter.mp hk).2
      have hk' := (mem_filter.mp hk').2
      rw [wiring_prod] at hk hk'
      exact Subtype.ext (Prod.ext (hk.trans hk'.symm) h)
  omega

end Wiring

/-! ### The coherent majority vote of one position -/

section Position

/-- The majority of three bits. -/
def maj3 (v : Fin 3 → Bool) : Bool :=
  (v 0 && v 1) || (v 0 && v 2) || (v 1 && v 2)

/-- The number of bits of a block that differ from `b`. -/
def wrongs (v : Fin 3 → Bool) (b : Bool) : ℕ :=
  #{i | v i ≠ b}

/-- The bits of one position of the EC gadget: the data block `inl j` and the three fresh
ancillas `inr j` of the position. -/
abbrev PBit : Type := Fin 3 ⊕ Fin 3

/-- **The coherent majority vote into the position `i`** (ten locations): reset the three
ancillas, copy the data block onto them by `CNOT`s, compute their majority into the ancilla `2`
by the `MAJ` circuit (`CNOT 2 → 1`, `CNOT 2 → 0`, `Toffoli 0, 1 → 2`), and swap it into the data
bit `i`. No measurement, no classical control. -/
def posProg (i : Fin 3) : List (Fin 10 × MInstr PBit Empty) :=
  [(0, .prep (.inr 0)), (1, .prep (.inr 1)), (2, .prep (.inr 2)),
    (3, .cnot (.inl 0) (.inr 0) Sum.inl_ne_inr), (4, .cnot (.inl 1) (.inr 1) Sum.inl_ne_inr),
    (5, .cnot (.inl 2) (.inr 2) Sum.inl_ne_inr),
    (6, .cnot (.inr 2) (.inr 1) (by decide)), (7, .cnot (.inr 2) (.inr 0) (by decide)),
    (8, .toffoli (.inr 0) (.inr 1) (.inr 2) (by decide) (by decide) (by decide)),
    (9, .swap (.inr 2) (.inl i) Sum.inr_ne_inl)]

/-- The state of a position with the data block `d` and the ancillas `a`. -/
def pst (d a : Fin 3 → Bool) : St PBit Empty :=
  ⟨Sum.elim d a, fun _ => false⟩

/-- The data block after the position `i` with the faults `G`. -/
def posOut (i : Fin 3) (G : Fin 10 → Option MFault) (d a : Fin 3 → Bool) : Fin 3 → Bool :=
  fun j => (mrun (posProg i) G (pst d a)).x (.inl j)

/-- A single fault with the output `v` at the location `s₀`. -/
def single (s₀ : Fin 10) (v : MFault) : Fin 10 → Option MFault :=
  fun s => if s = s₀ then some v else none

theorem posOut_none : ∀ (i : Fin 3) (d a : Fin 3 → Bool),
    posOut i (fun _ => none) d a = Function.update d i (maj3 d) := by
  decide

theorem wrongs_posOut_single : ∀ (i : Fin 3) (b : Bool) (a : Fin 3 → Bool) (s₀ : Fin 10)
    (v : MFault), wrongs (posOut i (single s₀ v) (fun _ => b) a) b ≤ 1 := by
  decide

end Position

/-! ### The coherent EC gadget of a block -/

section ECGadget

/-- The locations of the coherent EC gadget of a block: ten for each of the three positions. -/
abbrev ECLoc : Type :=
  Fin 3 × Fin 10

/-- The output block of the coherent EC gadget, with the faults `G`, from the data block `v` and
the ancillas `a i` of the three positions: the majority votes into the positions `0`, `1`, `2`
in turn. -/
def ecOut (G : ECLoc → Option MFault) (v : Fin 3 → Bool) (a : Fin 3 → Fin 3 → Bool) :
    Fin 3 → Bool :=
  posOut 2 (fun s => G (2, s)) (posOut 1 (fun s => G (1, s))
    (posOut 0 (fun s => G (0, s)) v (a 0)) (a 1)) (a 2)

/-- The number of faulty locations of an EC gadget. -/
def nfault (G : ECLoc → Option MFault) : ℕ :=
  #{a | G a ≠ none}

theorem maj3_eq_of_wrongs_le : ∀ (v : Fin 3 → Bool) (b : Bool), wrongs v b ≤ 1 → maj3 v = b := by
  decide

theorem wrongs_maj3_le : ∀ v : Fin 3 → Bool, wrongs v (maj3 v) ≤ 1 := by
  decide

theorem wrongs_const (b : Bool) : wrongs (fun _ => b) b = 0 := by
  simp [wrongs]

theorem ecOut_votes : ∀ v : Fin 3 → Bool,
    Function.update (Function.update (Function.update v 0 (maj3 v)) 1
      (maj3 (Function.update v 0 (maj3 v)))) 2
      (maj3 (Function.update (Function.update v 0 (maj3 v)) 1
        (maj3 (Function.update v 0 (maj3 v))))) = fun _ => maj3 v := by
  decide

theorem wrongs_vote_le : ∀ (v : Fin 3 → Bool) (i : Fin 3) (b : Bool), wrongs v b ≤ 1 →
    wrongs (Function.update v i (maj3 v)) b ≤ wrongs v b := by
  decide

theorem update_const_maj3 : ∀ (i : Fin 3) (b : Bool),
    Function.update (fun _ : Fin 3 => b) i (maj3 fun _ => b) = fun _ => b := by
  decide

/-- **The fault-free coherent EC outputs the codeword of the majority** of its input. -/
theorem ecOut_none (v : Fin 3 → Bool) (a : Fin 3 → Fin 3 → Bool) :
    ecOut (fun _ => none) v a = fun _ => maj3 v := by
  simp only [ecOut, posOut_none]
  exact ecOut_votes v

theorem eq_none_of_nfault_eq_zero {G : ECLoc → Option MFault} (h : nfault G = 0) (a : ECLoc) :
    G a = none := by
  by_contra hne
  have : a ∈ ({a | G a ≠ none} : Finset ECLoc) := by simp [hne]
  rw [nfault, card_eq_zero] at h
  simp [h] at this

/-- **ECRP for the coherent EC** (Definition 10.13, counting form): the output differs from the
codeword of its majority in at most as many bits as the EC gadget has faults. -/
theorem wrongs_ecOut_maj3_le (G : ECLoc → Option MFault) (v : Fin 3 → Bool)
    (a : Fin 3 → Fin 3 → Bool) : wrongs (ecOut G v a) (maj3 (ecOut G v a)) ≤ nfault G := by
  rcases Nat.eq_zero_or_pos (nfault G) with h | h
  · have hG : G = fun _ => none := funext (eq_none_of_nfault_eq_zero h)
    subst hG
    rw [ecOut_none, show (maj3 fun _ : Fin 3 => maj3 v) = maj3 v by simp [maj3], wrongs_const]
    exact Nat.zero_le _
  · exact (wrongs_maj3_le _).trans h

theorem posOut_congr {i : Fin 3} {G G' : Fin 10 → Option MFault} (h : ∀ s, G s = G' s)
    (d a : Fin 3 → Bool) : posOut i G d a = posOut i G' d a := by
  rw [funext h]

/-- **ECCP for the coherent EC** (Definition 10.14, counting form): if the input block has `w`
wrong bits with respect to `b` and the gadget has `f` faults, `w + f ≤ 1`, the output has at most
`f` wrong bits with respect to `b`. -/
theorem wrongs_ecOut_le {G : ECLoc → Option MFault} {v : Fin 3 → Bool} {b : Bool}
    (h : wrongs v b + nfault G ≤ 1) (a : Fin 3 → Fin 3 → Bool) :
    wrongs (ecOut G v a) b ≤ nfault G := by
  rcases Nat.eq_zero_or_pos (nfault G) with h0 | h0
  · have hG : G = fun _ => none := funext (eq_none_of_nfault_eq_zero h0)
    subst hG
    rw [ecOut_none, maj3_eq_of_wrongs_le v b (by omega), wrongs_const]
    exact Nat.zero_le _
  have h1 : nfault G = 1 := by omega
  have hv : v = fun _ => b := by
    have hw : wrongs v b = 0 := by omega
    funext j
    by_contra hj
    have : j ∈ ({i | v i ≠ b} : Finset (Fin 3)) := by simp [hj]
    rw [wrongs, card_eq_zero] at hw
    simp [hw] at this
  subst hv
  obtain ⟨⟨i₀, s₀⟩, hG⟩ := card_eq_one.mp h1
  have hs : ∀ a, G a ≠ none ↔ a = (i₀, s₀) := fun a => by
    have := congrArg (a ∈ ·) hG
    simpa using this
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp ((hs _).mpr rfl)
  have hGi : ∀ i, (fun s => G (i, s)) = if i = i₀ then single s₀ w else fun _ => none := by
    intro i
    funext s
    by_cases ha : (i, s) = (i₀, s₀)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp ha
      simp [single, hw]
    · have hn : G (i, s) = none := by
        by_contra hc
        exact ha ((hs _).mp hc)
      rw [hn]
      split_ifs with hi
      · subst hi
        have : s ≠ s₀ := fun he => ha (by rw [he])
        simp [single, this]
      · rfl
  have hc : ∀ i (a' : Fin 3 → Bool), posOut i (fun _ => none) (fun _ => b) a' = fun _ => b :=
    fun i a' => by rw [posOut_none, update_const_maj3]
  have hcl : ∀ i (d a' : Fin 3 → Bool), wrongs d b ≤ 1 →
      wrongs (posOut i (fun _ => none) d a') b ≤ 1 := fun i d a' hd => by
    rw [posOut_none]
    exact (wrongs_vote_le d i b hd).trans hd
  rw [h1]
  simp only [ecOut, hGi]
  fin_cases i₀ <;> simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
  · exact hcl _ _ _ (hcl _ _ _ (wrongs_posOut_single _ _ _ _ _))
  · rw [hc]
    exact hcl _ _ _ (wrongs_posOut_single _ _ _ _ _)
  · rw [hc, hc]
    exact wrongs_posOut_single _ _ _ _ _

end ECGadget

/-! ### Measurement-free bit circuits and their noise -/

/-- **A measurement-free bit circuit** with outcomes in `Out`: bits `Q`, an output register `K`
that no location reads, a program of locations with pairwise distinct labels of the finite type
`L`, every label occurring, and a noiseless classical readout of the outcome from the final
register. -/
structure MCircuit (Out : Type) where
  /-- The bits. -/
  Q : Type
  /-- The cells of the output register. -/
  K : Type
  /-- The labels of the locations. -/
  L : Type
  [fintypeQ : Fintype Q]
  [decEqQ : DecidableEq Q]
  [decEqK : DecidableEq K]
  [fintypeL : Fintype L]
  [decEqL : DecidableEq L]
  /-- The locations, in the order in which they act. -/
  prog : List (L × MInstr Q K)
  /-- Distinct locations have distinct labels. -/
  nodup : (prog.map Prod.fst).Nodup
  /-- Every label is the label of a location. -/
  complete : ∀ l : L, l ∈ prog.map Prod.fst
  /-- The classical readout of the outcome. -/
  readout : (K → Bool) → Out

attribute [instance] MCircuit.fintypeQ MCircuit.decEqQ MCircuit.decEqK MCircuit.fintypeL
  MCircuit.decEqL

namespace MCircuit

variable {Out : Type}

/-- The number of locations of a circuit is the length of its program. -/
theorem card_L (C : MCircuit Out) : Fintype.card C.L = C.prog.length := by
  classical
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup C.nodup, ← card_univ]
  congr 1
  ext l
  simp only [mem_univ, List.mem_toFinset, true_iff]
  exact C.complete l

/-- The wiring of a circuit. -/
abbrev wiring (C : MCircuit Out) : DagExRec.Wiring C.L (Link C.prog) :=
  MFTower.wiring C.prog C.nodup

/-- The final state of a run with the faults `F`, from all bits `0`. -/
def final (C : MCircuit Out) (F : C.L → Option MFault) : St C.Q C.K :=
  mrun C.prog F BitTower.St.init

/-- The outcome of a run with the faults `F`. -/
def outcome (C : MCircuit Out) (F : C.L → Option MFault) : Out :=
  C.readout (C.final F).r

/-- A choice of faulty outputs confined to the fault path `Φ`. -/
def Confined (C : MCircuit Out) (Φ : Finset C.L) (F : C.L → Option MFault) : Prop :=
  ∀ l, l ∉ Φ → F l = none

end MCircuit

section Noisy

variable {Out : Type} [Fintype Out] [DecidableEq Out]

open PauliFrame in
/-- **The noisy measurement-free circuit**: a realization confined to the fault path `Φ` is an
arbitrary choice of faulty outputs at the locations of `Φ`, the other locations being ideal. -/
def noisy (C : MCircuit Out) : NoisyCircuit C.L Out where
  Real Φ := {F : C.L → Option MFault // C.Confined Φ F}
  out F := pointDistOn (C.outcome F.val)
  ideal := pointDistOn (C.outcome fun _ => none)
  isProbDist_out _ := isProbDist_pointDistOn _
  isProbDist_ideal := isProbDist_pointDistOn _
  out_empty F := by
    have : F.val = fun _ => none := funext fun l => F.property l (notMem_empty l)
    change pointDistOn (C.outcome F.val) = _
    rw [this]

theorem noisy_ideal (C : MCircuit Out) :
    (noisy C).ideal = PauliFrame.pointDistOn (C.outcome fun _ => none) := rfl

end Noisy

/-! ### The simulation `FT(C)` with coherent error correction -/

section FT

/-- The bits of `FT(C)`: the data bit `inl (q, i)` of position `i` of the block of `q`, and the
ancilla `inr (q, i, j)`, the `j`-th fresh ancilla of the majority vote into position `i` of the
block of `q`. -/
abbrev FQ (Q : Type) : Type :=
  Q × Fin 3 ⊕ Q × Fin 3 × Fin 3

/-- The output register of `FT(C)`: three cells per cell of `C`. -/
abbrev FK (K : Type) : Type :=
  K × Fin 3

variable {Q K L : Type}

/-- The slice `i` of the data bits. -/
def eS (i : Fin 3) : Q ↪ FQ Q :=
  ⟨fun q => .inl (q, i), fun a b h => by simpa using h⟩

/-- The slice `i` of the register. -/
def ekS (i : Fin 3) : K ↪ FK K :=
  ⟨fun c => (c, i), fun a b h => by simpa using h⟩

/-- The bits of position `i` of the EC gadget of the block of `q`. -/
def eP (q : Q) (i : Fin 3) : PBit ↪ FQ Q :=
  ⟨Sum.elim (fun j => .inl (q, j)) (fun j => .inr (q, i, j)), by
    rintro (a | a) (b | b) h <;> simp_all⟩

@[simp]
theorem eS_apply (i : Fin 3) (q : Q) : eS i q = .inl (q, i) :=
  rfl

@[simp]
theorem ekS_apply (i : Fin 3) (c : K) : ekS i c = (c, i) :=
  rfl

@[simp]
theorem eP_inl (q : Q) (i j : Fin 3) : eP q i (.inl j) = .inl (q, j) :=
  rfl

@[simp]
theorem eP_inr (q : Q) (i j : Fin 3) : eP q i (.inr j) = .inr (q, i, j) :=
  rfl

/-- The EC gadget writes no cell. -/
def ekE : Empty ↪ FK K :=
  ⟨Empty.elim, fun a => a.elim⟩

/-- The locations of the EC gadget in the order of the program. -/
def ecl : List ECLoc :=
  (List.finRange 10).map (fun s => ((0 : Fin 3), s)) ++
    (List.finRange 10).map (fun s => ((1 : Fin 3), s)) ++
      (List.finRange 10).map fun s => ((2 : Fin 3), s)

theorem ecl_nodup : ecl.Nodup := by
  decide

theorem mem_ecl : ∀ a : ECLoc, a ∈ ecl := by
  decide

theorem posProg_fst : ∀ i : Fin 3, (posProg i).map Prod.fst = List.finRange 10 := by
  decide

variable [DecidableEq Q] [DecidableEq L]

/-- **The locations of `FT(C)`**: the location `a` of the EC gadget of every link, and the three
locations of the transversal gadget of every location of `C`. -/
abbrev Site (P : List (L × MInstr Q K)) : Type :=
  DagExRec.Site (Loc := L) (Link P) ECLoc (fun _ => Fin 3)

/-- Decidable equality of the sites (stated in steps). -/
instance instDecidableEqSite (P : List (L × MInstr Q K)) : DecidableEq (Site P) :=
  have : DecidableEq (Link P) := inferInstance
  have : DecidableEq (Link P × ECLoc) := inferInstance
  have : DecidableEq (Σ _ : L, Fin 3) := inferInstance
  inferInstanceAs (DecidableEq ((Link P × ECLoc) ⊕ Σ _ : L, Fin 3))

variable [DecidableEq K] (P : List (L × MInstr Q K))

/-- **The transversal gadget of the location `l`**: the location on every slice. -/
def gadList (l : L) (ins : MInstr Q K) : List (Site P × MInstr (FQ Q) (FK K)) :=
  (List.finRange 3).map fun i => (DagExRec.Site.gad l i, ins.map (eS i) (ekS i))

/-- The majority vote into the position `i` of the EC gadget of the link `k`. -/
def posList (k : Link P) (i : Fin 3) : List (Site P × MInstr (FQ Q) (FK K)) :=
  moveList (eP k.val.2 i) ekE (fun s => DagExRec.Site.ec k (i, s)) (posProg i)

/-- **The coherent EC gadget of the link `k`**: the majority votes into the positions `0`, `1`,
`2` of the block, each from three fresh ancillas (thirty locations, no measurement). -/
def ecList (k : Link P) : List (Site P × MInstr (FQ Q) (FK K)) :=
  posList P k 0 ++ posList P k 1 ++ posList P k 2

/-- The EC gadgets of the outgoing links of the location `l`, on its bits `qs`. -/
def ecsOf (l : L) (qs : List Q) : List (Site P × MInstr (FQ Q) (FK K)) :=
  qs.flatMap fun q => if h : IsLink P (l, q) then ecList P ⟨(l, q), h⟩ else []

/-- **The program of `FT(C)`** (Gottesman, Definition 10.6): every location is replaced by its
transversal gadget followed by the coherent EC gadgets of its outgoing links. -/
def ftProg : List (Site P × MInstr (FQ Q) (FK K)) :=
  P.flatMap fun x => gadList P x.1 x.2 ++ ecsOf P x.1 x.2.supp

variable {P}

omit [DecidableEq K] in
theorem posList_fst (k : Link P) (i : Fin 3) :
    (posList P k i).map Prod.fst =
      (List.finRange 10).map fun s => (DagExRec.Site.ec k (i, s) : Site P) := by
  rw [← posProg_fst i, List.map_map, posList, moveList, List.map_map]
  rfl

omit [DecidableEq K] in
theorem ecList_fst (k : Link P) :
    (ecList P k).map Prod.fst = ecl.map (DagExRec.Site.ec k : ECLoc → Site P) := by
  simp only [ecList, List.map_append, posList_fst, ecl, List.map_map]
  rfl

omit [DecidableEq K] in
theorem nodup_ecList (k : Link P) : ((ecList P k).map Prod.fst).Nodup := by
  rw [ecList_fst]
  exact ecl_nodup.map fun a a' h => (DagExRec.Site.ec_injective2 h).2

omit [DecidableEq K] in
theorem mem_ecList {k : Link P} {s : Site P} (h : s ∈ (ecList P k).map Prod.fst) :
    ∃ a, s = DagExRec.Site.ec k a := by
  rw [ecList_fst] at h
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp h
  exact ⟨a, rfl⟩

omit [DecidableEq K] in
theorem ec_mem_ecList (k : Link P) (a : ECLoc) :
    (DagExRec.Site.ec k a : Site P) ∈ (ecList P k).map Prod.fst := by
  rw [ecList_fst]
  exact List.mem_map.mpr ⟨a, mem_ecl a, rfl⟩

omit [DecidableEq K] in
theorem ecsOf_cons (l : L) (q₀ : Q) (qs : List Q) :
    ecsOf P l (q₀ :: qs) =
      (if h : IsLink P (l, q₀) then ecList P ⟨(l, q₀), h⟩ else []) ++ ecsOf P l qs :=
  rfl

omit [DecidableEq K] in
theorem mem_ecsOf {l : L} {qs : List Q} {s : Site P}
    (h : s ∈ (ecsOf P l qs).map Prod.fst) :
    ∃ (k : Link P) (a : ECLoc), k.val.1 = l ∧ k.val.2 ∈ qs ∧ s = DagExRec.Site.ec k a := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
  obtain ⟨q, hq, hy⟩ := List.mem_flatMap.mp hy
  by_cases hl : IsLink P (l, q)
  · rw [dite_eq_left hl] at hy
    obtain ⟨a, ha⟩ := mem_ecList (List.mem_map.mpr ⟨y, hy, rfl⟩)
    exact ⟨⟨(l, q), hl⟩, a, rfl, hq, ha⟩
  · rw [dite_eq_right hl] at hy
    simp at hy

omit [DecidableEq K] in
theorem mem_dite_ecList {l : L} {q : Q} {s : Site P}
    (h : s ∈ (if h : IsLink P (l, q) then ecList P ⟨(l, q), h⟩ else []).map Prod.fst) :
    ∃ (k : Link P) (a : ECLoc), k.val = (l, q) ∧ s = DagExRec.Site.ec k a := by
  by_cases hl : IsLink P (l, q)
  · rw [dite_eq_left hl] at h
    obtain ⟨a, ha⟩ := mem_ecList h
    exact ⟨_, a, rfl, ha⟩
  · rw [dite_eq_right hl] at h
    simp at h

omit [DecidableEq K] in
theorem nodup_ecsOf (l : L) {qs : List Q} (hqs : qs.Nodup) :
    ((ecsOf P l qs).map Prod.fst).Nodup := by
  rw [ecsOf, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun q _ => ?_, (List.Nodup.pairwise_of_forall_ne hqs fun q _ q' _ hne => ?_)⟩
  · by_cases hl : IsLink P (l, q)
    · rw [dite_eq_left hl]
      exact nodup_ecList _
    · rw [dite_eq_right hl]
      simp
  · intro s hs hs'
    obtain ⟨k, c, hk, rfl⟩ := mem_dite_ecList hs
    obtain ⟨k', c', hk', he⟩ := mem_dite_ecList hs'
    have := (DagExRec.Site.ec_injective2 he).1
    subst this
    exact hne ((congrArg Prod.snd hk).symm.trans (congrArg Prod.snd hk'))

omit [DecidableEq K] in
theorem nodup_block (x : L × MInstr Q K) :
    ((gadList P x.1 x.2 ++ ecsOf P x.1 x.2.supp).map Prod.fst).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨?_, nodup_ecsOf x.1 x.2.supp_nodup, fun a ha b hb => ?_⟩
  · rw [gadList, List.map_map]
    exact (List.nodup_finRange _).map fun i i' h => DagExRec.Site.gad_injective x.1 h
  · obtain ⟨k, c, -, -, rfl⟩ := mem_ecsOf hb
    simp only [gadList, List.map_map, List.mem_map, List.mem_finRange, true_and,
      Function.comp_apply] at ha
    obtain ⟨i, rfl⟩ := ha
    exact (DagExRec.Site.ec_ne_gad (Lg := fun _ : L => Fin 3) k c x.1 i).symm

variable (P) in
/-- The location of `C` whose part of `FT(C)` a site belongs to. -/
def owner : Site P → L
  | Sum.inl (k, _) => k.val.1
  | Sum.inr ⟨j, _⟩ => j

omit [DecidableEq K] in
theorem owner_of_mem_block {x : L × MInstr Q K} {s : Site P}
    (h : s ∈ (gadList P x.1 x.2 ++ ecsOf P x.1 x.2.supp).map Prod.fst) :
    owner P s = x.1 := by
  rw [List.map_append, List.mem_append] at h
  rcases h with h | h
  · simp only [gadList, List.map_map, List.mem_map, List.mem_finRange, true_and,
      Function.comp_apply] at h
    obtain ⟨i, rfl⟩ := h
    rfl
  · obtain ⟨k, a, hk, -, rfl⟩ := mem_ecsOf h
    exact hk

omit [DecidableEq K] in
/-- **The locations of `FT(C)` are pairwise distinct.** -/
theorem nodup_ftProg (hP : (P.map Prod.fst).Nodup) : ((ftProg P).map Prod.fst).Nodup := by
  rw [ftProg, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun x _ => nodup_block x, ?_⟩
  have hpw : P.Pairwise fun x y => x.1 ≠ y.1 := List.pairwise_map.mp hP
  refine hpw.imp fun {x y} hne s hs hs' => hne ?_
  rw [← owner_of_mem_block hs, ← owner_of_mem_block hs']

omit [DecidableEq K] in
/-- **Every site is a location of `FT(C)`.** -/
theorem mem_ftProg (hc : ∀ l : L, l ∈ P.map Prod.fst) (s : Site P) :
    s ∈ (ftProg P).map Prod.fst := by
  rw [ftProg, List.map_flatMap, List.mem_flatMap]
  rcases s with ⟨k, a⟩ | ⟨j, i⟩
  · obtain ⟨ins, hmem, hq⟩ := exists_of_mem_outs k.property.1
    refine ⟨(k.val.1, ins), hmem, ?_⟩
    rw [List.map_append, List.mem_append]
    refine Or.inr ?_
    have hk : IsLink P (k.val.1, k.val.2) := k.property
    obtain ⟨y, hy, hy'⟩ := List.mem_map.mp (ec_mem_ecList k a)
    refine List.mem_map.mpr ⟨y, List.mem_flatMap.mpr ⟨k.val.2, hq, ?_⟩, hy'⟩
    rw [dite_eq_left hk]
    exact hy
  · obtain ⟨⟨j', ins⟩, hmem, hj⟩ := List.mem_map.mp (hc j)
    simp only at hj
    subst hj
    refine ⟨(j', ins), hmem, ?_⟩
    rw [List.map_append, List.mem_append]
    refine Or.inl ?_
    simp only [gadList, List.map_map, List.mem_map, List.mem_finRange, true_and,
      Function.comp_apply]
    exact ⟨i, rfl⟩

end FT

/-- The decoded register: the majority of the three cells of every cell. -/
def dec {K : Type} (r : FK K → Bool) (c : K) : Bool :=
  maj3 fun i => r (c, i)

/-- **The fault-tolerant simulation `FT(C)` of a measurement-free circuit** with the 3-bit
repetition code and coherent error correction: bits `FQ C.Q` (twelve per bit of `C`), register
`FK C.K`, the sites of the wiring of `C` as locations, and the readout of `C` applied to the
majority-decoded register. `FT(C)` is again a measurement-free circuit. -/
def ft {Out : Type} (C : MCircuit Out) : MCircuit Out where
  Q := FQ C.Q
  K := FK C.K
  L := Site C.prog
  prog := ftProg C.prog
  nodup := nodup_ftProg C.nodup
  complete := mem_ftProg C.complete
  readout r := C.readout (dec r)

/-! ### The runs of the gadgets -/

section Semantics

variable {Q K L L' : Type} [DecidableEq Q] [DecidableEq K]

/-- The slice `i` of a state of `FT(C)`: the data bits `(q, i)` and the cells `(c, i)`. -/
def slice (i : Fin 3) (s : St (FQ Q) (FK K)) : St Q K :=
  MInstr.pull (eS i) (ekS i) s

/-- The data block of `q` in a state of `FT(C)`. -/
def blk (s : St (FQ Q) (FK K)) (q : Q) : Fin 3 → Bool :=
  fun j => s.x (.inl (q, j))

/-- The ancillas of the block of `q` in a state of `FT(C)`. -/
def anc (s : St (FQ Q) (FK K)) (q : Q) : Fin 3 → Fin 3 → Bool :=
  fun i j => s.x (.inr (q, i, j))

theorem slice_apply_map (ins : MInstr Q K) (i j : Fin 3) (o : Option MFault)
    (s : St (FQ Q) (FK K)) :
    slice j ((ins.map (eS i) (ekS i)).apply o s) =
      if j = i then ins.apply o (slice i s) else slice j s := by
  split_ifs with h
  · subst h
    exact MInstr.pull_apply_map _ _ ins o s
  · refine BitTower.St.ext (funext fun q => ?_) (funext fun c => ?_)
    · exact MInstr.apply_map_x_of_notMem _ _ ins o s fun q' he => h (by
        simp only [eS_apply, Sum.inl.injEq, Prod.mk.injEq] at he
        exact he.2.symm)
    · exact MInstr.apply_map_r_of_notMem _ _ ins o s fun c' he => h (by
        simp only [ekS_apply, Prod.mk.injEq] at he
        exact he.2.symm)

/-- **The transversal gadget acts slice by slice.** -/
theorem slice_run_gadList (ins : MInstr Q K) (site : Fin 3 → L') (F : L' → Option MFault) :
    ∀ (is : List (Fin 3)), is.Nodup → ∀ (s : St (FQ Q) (FK K)) (j : Fin 3),
      slice j (mrun (is.map fun i => (site i, ins.map (eS i) (ekS i))) F s) =
        if j ∈ is then ins.apply (F (site j)) (slice j s) else slice j s
  | [], _, s, j => by simp
  | i :: is, hnd, s, j => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, mrun_cons, slice_run_gadList ins site F is hnd.2 _ j, slice_apply_map]
    by_cases hj : j ∈ is
    · have hji : j ≠ i := fun h => hnd.1 (h ▸ hj)
      simp [hj, hji]
    · by_cases hji : j = i
      · subst hji
        simp [hj]
      · simp [hj, hji]

omit [DecidableEq Q] [DecidableEq K] in
theorem pull_eP (s : St (FQ Q) (FK K)) (q : Q) (i : Fin 3) :
    MInstr.pull (eP q i) ekE s = pst (blk s q) (anc s q i) := by
  refine BitTower.St.ext (funext fun b => ?_) (funext fun c => c.elim)
  rcases b with j | j <;> rfl

variable [DecidableEq L] {P : List (L × MInstr Q K)}

theorem blk_run_posList (k : Link P) (i : Fin 3) (F : Site P → Option MFault)
    (s : St (FQ Q) (FK K)) :
    blk (mrun (posList P k i) F s) k.val.2 =
      posOut i (fun s' => F (DagExRec.Site.ec k (i, s'))) (blk s k.val.2) (anc s k.val.2 i) := by
  funext j
  have h := congrArg (fun st => st.x (Sum.inl j)) (pull_mrun_moveList (eP k.val.2 i) ekE
    (fun s' => (DagExRec.Site.ec k (i, s') : Site P)) (posProg i) F s)
  simp only [pull_eP] at h
  exact h

theorem run_posList_x (k : Link P) (i : Fin 3) (F : Site P → Option MFault)
    (s : St (FQ Q) (FK K)) {b : FQ Q} (hb : ∀ p, eP k.val.2 i p ≠ b) :
    (mrun (posList P k i) F s).x b = s.x b :=
  mrun_moveList_x_of_notMem _ _ _ _ _ _ hb

theorem run_posList_r (k : Link P) (i : Fin 3) (F : Site P → Option MFault)
    (s : St (FQ Q) (FK K)) : (mrun (posList P k i) F s).r = s.r :=
  funext fun _ => mrun_moveList_r_of_notMem _ _ _ _ _ _ fun c' => c'.elim

/-- **The run of a coherent EC gadget**: it replaces its block by `ecOut` of the block and its
ancillas, and leaves the other data blocks and the register alone. -/
theorem run_ecList (k : Link P) (F : Site P → Option MFault) (s : St (FQ Q) (FK K)) :
    blk (mrun (ecList P k) F s) k.val.2 =
      ecOut (fun a => F (DagExRec.Site.ec k a)) (blk s k.val.2) (anc s k.val.2) ∧
    (∀ q', q' ≠ k.val.2 → blk (mrun (ecList P k) F s) q' = blk s q') ∧
    (mrun (ecList P k) F s).r = s.r := by
  have hnot : ∀ i i' : Fin 3, i ≠ i' → ∀ j p, eP k.val.2 i p ≠ .inr (k.val.2, i', j) := by
    intro i i' h j p
    rcases p with p | p <;> simp [h]
  have hnotd : ∀ q', q' ≠ k.val.2 → ∀ i j p, eP k.val.2 i p ≠ .inl (q', j) := by
    intro q' h i j p
    rcases p with p | p <;> simp [Ne.symm h]
  simp only [ecList, mrun_append]
  refine ⟨?_, fun q' hq' => funext fun j => ?_, by rw [run_posList_r, run_posList_r,
    run_posList_r]⟩
  · rw [blk_run_posList, blk_run_posList, blk_run_posList]
    have h1 : anc (mrun (posList P k 1) F (mrun (posList P k 0) F s)) k.val.2 2 =
        anc s k.val.2 2 := funext fun j => by
      simp only [anc]
      rw [run_posList_x _ _ _ _ (hnot 1 2 (by decide) j),
        run_posList_x _ _ _ _ (hnot 0 2 (by decide) j)]
    have h2 : anc (mrun (posList P k 0) F s) k.val.2 1 = anc s k.val.2 1 :=
      funext fun j => run_posList_x _ _ _ _ (hnot 0 1 (by decide) j)
    rw [h1, h2]
    rfl
  · simp only [blk]
    rw [run_posList_x _ _ _ _ (hnotd q' hq' 2 j), run_posList_x _ _ _ _ (hnotd q' hq' 1 j),
      run_posList_x _ _ _ _ (hnotd q' hq' 0 j)]

/-- The EC gadgets of a location act on the blocks of its outgoing links. -/
theorem run_ecsOf (l : L) (F : Site P → Option MFault) :
    ∀ (qs : List Q), qs.Nodup → ∀ (s : St (FQ Q) (FK K)),
      (∀ q' (h : IsLink P (l, q')), q' ∈ qs → ∃ a,
        blk (mrun (ecsOf P l qs) F s) q' =
          ecOut (fun a => F (DagExRec.Site.ec ⟨(l, q'), h⟩ a)) (blk s q') a) ∧
      (∀ q', (q' ∉ qs ∨ ¬IsLink P (l, q')) → blk (mrun (ecsOf P l qs) F s) q' = blk s q') ∧
      (mrun (ecsOf P l qs) F s).r = s.r
  | [], _, s => ⟨fun _ _ h => by simp at h, fun _ _ => rfl, rfl⟩
  | q₀ :: qs, hnd, s => by
    rw [List.nodup_cons] at hnd
    rw [ecsOf_cons, mrun_append]
    set s₁ := mrun (if h : IsLink P (l, q₀) then ecList P ⟨(l, q₀), h⟩ else []) F s
    have hs₁ : (∀ q', q' ≠ q₀ ∨ ¬IsLink P (l, q₀) → blk s₁ q' = blk s q') ∧
        (∀ (h : IsLink P (l, q₀)), ∃ a, blk s₁ q₀ =
          ecOut (fun a => F (DagExRec.Site.ec ⟨(l, q₀), h⟩ a)) (blk s q₀) a) ∧
        s₁.r = s.r := by
      by_cases hl : IsLink P (l, q₀)
      · have hs : s₁ = mrun (ecList P ⟨(l, q₀), hl⟩) F s := by simp [s₁, hl]
        obtain ⟨e1, e2, e3⟩ := run_ecList (P := P) ⟨(l, q₀), hl⟩ F s
        refine ⟨fun q' h => ?_, fun _ => ⟨_, by rw [hs]; exact e1⟩, by rw [hs, e3]⟩
        rw [hs]
        exact e2 q' (h.resolve_right (not_not.mpr hl))
      · have hs : s₁ = s := by simp [s₁, hl]
        exact ⟨fun _ _ => by rw [hs], fun h => absurd h hl, by rw [hs]⟩
    obtain ⟨ih1, ih2, ih3⟩ := run_ecsOf l F qs hnd.2 s₁
    refine ⟨fun q' h hq => ?_, fun q' h => ?_, by rw [ih3, hs₁.2.2]⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · rw [ih2 _ (Or.inl hnd.1)]
        exact hs₁.2.1 h
      · have hne : q' ≠ q₀ := fun he => hnd.1 (he ▸ hq)
        obtain ⟨a, ha⟩ := ih1 q' h hq
        exact ⟨a, by rw [ha, hs₁.1 q' (Or.inl hne)]⟩
    · have h' : q' ∉ qs ∨ ¬IsLink P (l, q') := by
        rcases h with h | h
        · exact Or.inl fun hm => h (List.mem_cons_of_mem _ hm)
        · exact Or.inr h
      rw [ih2 q' h', hs₁.1 q' ?_]
      rcases h with h | h
      · exact Or.inl fun he => h (he ▸ List.mem_cons_self)
      · by_cases he : q' = q₀
        · exact Or.inr (he ▸ h)
        · exact Or.inl he

end Semantics

/-! ### Lemma 14.5 for the coherent simulation -/

/-- Counting the faults of a set by kinds: a sum of the sizes of the fibres over distinct values
is at most the size of the set. -/
theorem fiber_sum_le {α β : Type*} [DecidableEq β] (X : Finset α) (τ : α → Option (Bool × β))
    (S : Finset β) (q₀ : β) :
    ∑ q ∈ S, #(X.filter fun s => τ s = some (true, q)) + #(X.filter fun s => τ s = none) +
      #(X.filter fun s => τ s = some (false, q₀)) ≤ #X := by
  have h := sum_card_fiberwise_eq_card_filter X
    (insert none (insert (some (false, q₀)) (S.image fun q => some (true, q)))) τ
  rw [sum_insert (by simp), sum_insert (by simp),
    sum_image (by intro a _ b _ h; simpa using h)] at h
  have := card_filter_le X fun s =>
    τ s ∈ insert none (insert (some (false, q₀)) (S.image fun q => some (true, q)))
  omega

theorem wrongs_le_card {v : Fin 3 → Bool} {b : Bool} {W : Finset (Fin 3)}
    (h : ∀ i, v i ≠ b → i ∈ W) : wrongs v b ≤ #W :=
  card_le_card fun i hi => h i (mem_filter.mp hi).2

section Simulation

variable {Q K L : Type} [DecidableEq Q] [DecidableEq K] [Fintype L] [DecidableEq L]
  {P : List (L × MInstr Q K)}

variable (P) in
/-- The site is a location of the leading EC gadget of the location `j` on the bit `q`. -/
def leadB (j : L) (q : Q) : Site P → Bool
  | Sum.inl (k, _) => decide (k.cons = j ∧ k.val.2 = q)
  | Sum.inr _ => false

/-- **The bad locations** of Procedure 14.1 with the criterion of Definition 14.4 for `t = 1`
(at least two faults in the truncated exRec), on the wiring of `C`. -/
abbrev badSet (hP : (P.map Prod.fst).Nodup) (Φ : Finset (Site P)) : Finset L :=
  (wiring P hP).bad 1 Φ

/-- The number of faulty locations of the leading EC gadget of `j` on the bit `q`. -/
def leadCnt (Φ : Finset (Site P)) (j : L) (q : Q) : ℕ :=
  #(Φ.filter fun s => leadB P j q s = true)

variable (P) in
/-- The kind of a site seen from the location `l`: a gadget location (`none`), a location of an
EC gadget on a link of the bit `q` entering `l` (`some (true, q)`) or not (`some (false, q)`). -/
def kind (l : L) : Site P → Option (Bool × Q)
  | Sum.inl (k, _) => some (decide (k.cons = l), k.val.2)
  | Sum.inr _ => none

variable {hP : (P.map Prod.fst).Nodup}

omit [Fintype L] [DecidableEq K] in
theorem leadCnt_le_kind (Φ : Finset (Site P)) (l : L) (q : Q) :
    leadCnt Φ l q ≤ #(((wiring P hP).faultsIn Φ l ((wiring P hP).cutOf 1 Φ l)).filter
      fun s => kind P l s = some (true, q)) := by
  refine card_le_card fun s hs => ?_
  obtain ⟨hsΦ, hs⟩ := mem_filter.mp hs
  rcases s with ⟨k, a⟩ | ⟨j', i'⟩
  · simp only [leadB, decide_eq_true_eq] at hs
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hsΦ,
      ((wiring P hP).inExRec_ec l _ k a).mpr (Or.inl hs.1)⟩, ?_⟩
    simp [kind, hs.1, hs.2]
  · simp [leadB] at hs

omit [Fintype L] [DecidableEq K] in
theorem card_gad_le (Φ : Finset (Site P)) (l : L) :
    #(univ.filter fun i : Fin 3 => (DagExRec.Site.gad l i : Site P) ∈ Φ) ≤
      #(((wiring P hP).faultsIn Φ l ((wiring P hP).cutOf 1 Φ l)).filter
        fun s => kind P l s = none) := by
  refine card_le_card_of_injOn (fun i => (DagExRec.Site.gad l i : Site P)) (fun i hi => ?_)
    (fun i _ i' _ h => DagExRec.Site.gad_injective l h)
  have hi := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi, ((wiring P hP).inExRec_gad (Le := ECLoc)
    (Lg := fun _ => Fin 3) l _ l i).mpr rfl⟩, rfl⟩

omit [DecidableEq K] in
/-- The leading EC gadget of a good location is a trailing EC gadget of the exRec of the location
producing its link. -/
theorem leadCnt_cons_le (Φ : Finset (Site P)) {l : L} (k : Link P) (hk : k.val.1 = l)
    (hc : k.cons ∉ badSet hP Φ) :
    leadCnt Φ k.cons k.val.2 ≤ #(((wiring P hP).faultsIn Φ l ((wiring P hP).cutOf 1 Φ l)).filter
      fun s => kind P l s = some (false, k.val.2)) := by
  refine card_le_card fun s hs => ?_
  obtain ⟨hsΦ, hs⟩ := mem_filter.mp hs
  rcases s with ⟨k', a⟩ | ⟨j', i'⟩
  · simp only [leadB, decide_eq_true_eq] at hs
    obtain rfl : k' = k := link_eq_of_cons_eq hP hs.2 hs.1
    have hne : k'.cons ≠ l := by
      have := lpos_lt_of_nextUse hP k'.nextUse_eq
      rw [hk] at this
      exact fun he => by rw [he] at this; omega
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hsΦ, ((wiring P hP).inExRec_ec l _ k' a).mpr
      (Or.inr ⟨hk, ?_⟩)⟩, by simp [kind, hne]⟩
    cases hcut : (wiring P hP).cutOf 1 Φ l k' with
    | false => rfl
    | true => exact absurd ((wiring P hP).cutBy_eq_true_iff.mp hcut).2 hc
  · simp [leadB] at hs

omit [Fintype L] [DecidableEq K] in
theorem nfault_le_leadCnt {Φ : Finset (Site P)} {F' : Site P → Option MFault}
    (hconf : ∀ s, F' s ≠ none → s ∈ Φ) (k : Link P) :
    nfault (fun a => F' (DagExRec.Site.ec k a)) ≤ leadCnt Φ k.cons k.val.2 := by
  refine card_le_card_of_injOn (fun a => (DagExRec.Site.ec k a : Site P)) (fun a ha => ?_)
    (fun a _ a' _ h => (DagExRec.Site.ec_injective2 h).2)
  have ha := (mem_filter.mp ha).2
  exact mem_filter.mpr ⟨hconf _ ha, by simp [leadB, DagExRec.Site.ec]⟩

omit [Fintype L] [DecidableEq L] in
/-- The faulty outputs given to a bad location of `C` in Lemma 14.5: the majority of every output
block of `FT(C)` after its EC gadgets, and the decoded recorded bit for a measurement. -/
def faultVal : MInstr Q K → St (FQ Q) (FK K) → MFault
  | .gate1 q _, s => (maj3 (blk s q), false, false)
  | .gate2 a b _ _, s => (maj3 (blk s a), maj3 (blk s b), false)
  | .gate3 a b c _ _ _ _, s => (maj3 (blk s a), maj3 (blk s b), maj3 (blk s c))
  | .meas q c, s => (maj3 (blk s q), dec s.r c, false)

omit [Fintype L] [DecidableEq L] [DecidableEq K] in
theorem qfault_faultVal {ins : MInstr Q K} {q : Q} (hq : q ∈ ins.supp) (s : St (FQ Q) (FK K))
    (x : Q → Bool) : ins.qfault (faultVal ins s) x q = maj3 (blk s q) := by
  cases ins with
  | gate2 a b h g =>
    simp only [MInstr.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · simp [MInstr.qfault, faultVal, h]
    · simp [MInstr.qfault, faultVal]
  | gate3 a b c hab hac hbc g =>
    simp only [MInstr.supp, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · simp [MInstr.qfault, faultVal, hab, hac]
    · simp [MInstr.qfault, faultVal, hbc]
    · simp [MInstr.qfault, faultVal]
  | _ => simp_all [MInstr.supp, MInstr.qfault, faultVal]

/-- **The invariant of Lemma 14.5 for the coherent simulation**, between the run of `C` with
faults at the bad locations (state `sk`) and the run of `FT(C)` (state `sf`), before the
locations `rest`: the register of `C` is the decoded register of `FT(C)`, and on every bit whose
next location `j` is good, the block has at most as many wrong bits as the leading EC gadget of
`j` on that bit has faulty locations (the counting form of the invariant; the positional form of
`BitTower.Inv` fails for coherent EC, whose faults can spread to other positions). -/
def Inv (hP : (P.map Prod.fst).Nodup) (Φ : Finset (Site P)) (rest : List (L × MInstr Q K))
    (sk : St Q K) (sf : St (FQ Q) (FK K)) : Prop :=
  sk.r = dec sf.r ∧ ∀ q j, firstUse rest q = some j → j ∉ badSet hP Φ →
    wrongs (blk sf q) (sk.x q) ≤ leadCnt Φ j q

/-- The fault of the location `l` of `C` in Lemma 14.5: faulty with the outputs of `FT(C)` when
`l` is bad, ideal otherwise. -/
def stepFault (hP : (P.map Prod.fst).Nodup) (Φ : Finset (Site P)) (l : L) (ins : MInstr Q K)
    (s : St (FQ Q) (FK K)) : Option MFault :=
  if l ∈ badSet hP Φ then some (faultVal ins s) else none

variable (P) in
/-- The part of `FT(C)` replacing the location `x`: its gadget and the EC gadgets of its
outgoing links. -/
def block (x : L × MInstr Q K) : List (Site P × MInstr (FQ Q) (FK K)) :=
  gadList P x.1 x.2 ++ ecsOf P x.1 x.2.supp

omit [Fintype L] [DecidableEq K] in
theorem ftProg_eq : ftProg P = P.flatMap (block P) :=
  rfl

/-- **One step of Lemma 14.5** (with Theorem 14.1 for the good exRec, `t = 1`): the invariant is
kept through a location `l` of `C` and its part of `FT(C)`. -/
theorem inv_step (hP : (P.map Prod.fst).Nodup) {Φ : Finset (Site P)}
    {F' : Site P → Option MFault} (hF' : ∀ s, s ∉ Φ → F' s = none)
    {pre rest : List (L × MInstr Q K)} {l : L} {ins : MInstr Q K}
    (hpre : pre ++ (l, ins) :: rest = P) {sk : St Q K} {sf : St (FQ Q) (FK K)}
    (hinv : Inv hP Φ ((l, ins) :: rest) sk sf) :
    Inv hP Φ rest (ins.apply (stepFault hP Φ l ins (mrun (block P (l, ins)) F' sf)) sk)
      (mrun (block P (l, ins)) F' sf) := by
  obtain ⟨hreg, hblk⟩ := hinv
  have hconf : ∀ s, F' s ≠ none → s ∈ Φ := fun s h => by
    by_contra hs
    exact h (hF' s hs)
  have hnd : ((pre ++ (l, ins) :: rest).map Prod.fst).Nodup := hpre ▸ hP
  rw [List.map_append, List.nodup_append] at hnd
  have hlpre : l ∉ pre.map Prod.fst := fun h => hnd.2.2 l h l (by simp) rfl
  have hnext : ∀ q, nextUse P l q = firstUse rest q := fun q => hpre ▸ nextUse_append ins hlpre q
  have houts : outs P l = ins.supp := hpre ▸ outs_append ins hlpre
  set sg := mrun (gadList P l ins) F' sf with hsg
  set sf₁ := mrun (block P (l, ins)) F' sf with hsf₁
  have hsf₁' : sf₁ = mrun (ecsOf P l ins.supp) F' sg := by
    rw [hsf₁, block, mrun_append]
  have hgs : ∀ i, slice i sg = ins.apply (F' (DagExRec.Site.gad l i)) (slice i sf) := by
    intro i
    rw [hsg, gadList, slice_run_gadList ins (fun i => (DagExRec.Site.gad l i : Site P)) F' _
      (List.nodup_finRange _) sf i]
    simp
  have hgx : ∀ q i, sg.x (.inl (q, i)) =
      (ins.apply (F' (DagExRec.Site.gad l i)) (slice i sf)).x q :=
    fun q i => congrArg (fun s => s.x q) (hgs i)
  have hgr : ∀ c i, sg.r (c, i) = (ins.apply (F' (DagExRec.Site.gad l i)) (slice i sf)).r c :=
    fun c i => congrArg (fun s => s.r c) (hgs i)
  obtain ⟨he1, he2, he3⟩ := run_ecsOf l F' ins.supp ins.supp_nodup sg
  rw [← hsf₁'] at he1 he2 he3
  have hin : ∀ q ∈ ins.supp, firstUse ((l, ins) :: rest) q = some l := fun q hq => by simp [hq]
  -- the slices of a good gadget with a fault or a wrong input
  set Bs : Finset (Fin 3) := univ.filter fun i =>
    F' (DagExRec.Site.gad l i) ≠ none ∨ ∃ q ∈ ins.supp, sf.x (.inl (q, i)) ≠ sk.x q with hBs_def
  have hBs : ∀ i, i ∉ Bs → F' (DagExRec.Site.gad l i) = none ∧
      ∀ q ∈ ins.supp, (slice i sf).x q = sk.x q := by
    intro i hi
    simp only [Bs, mem_filter, mem_univ, true_and, not_or, not_exists, not_and, not_not] at hi
    exact ⟨hi.1, fun q hq => hi.2 q hq⟩
  -- the budget of a good exRec: one fault
  have hbud : l ∉ badSet hP Φ → ∀ q₀, #Bs + #(((wiring P hP).faultsIn Φ l
      ((wiring P hP).cutOf 1 Φ l)).filter fun s => kind P l s = some (false, q₀)) ≤ 1 := by
    intro hl q₀
    set X := (wiring P hP).faultsIn Φ l ((wiring P hP).cutOf 1 Φ l)
    have hX : #X ≤ 1 := (wiring P hP).card_faultsIn_le_of_notMem_bad hl
    set U := univ.filter fun i : Fin 3 => (DagExRec.Site.gad l i : Site P) ∈ Φ
    set V := ins.supp.toFinset.biUnion fun q => univ.filter fun i => sf.x (.inl (q, i)) ≠ sk.x q
    have hsub : Bs ⊆ U ∪ V := by
      intro i hi
      simp only [Bs, mem_filter, mem_univ, true_and] at hi
      rcases hi with h | ⟨q, hq, h⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hconf _ h⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq,
          mem_filter.mpr ⟨mem_univ _, h⟩⟩)
    have c1 := card_le_card hsub
    have c2 := card_union_le U V
    have c3 : #V ≤ ∑ q ∈ ins.supp.toFinset, #(X.filter fun s => kind P l s = some (true, q)) :=
      card_biUnion_le.trans (sum_le_sum fun q hq =>
        (hblk q l (hin q (List.mem_toFinset.mp hq)) hl).trans (leadCnt_le_kind Φ l q))
    have c4 : #U ≤ #(X.filter fun s => kind P l s = none) := card_gad_le (hP := hP) Φ l
    have c5 : ∑ q ∈ ins.supp.toFinset, #(X.filter fun s => kind P l s = some (true, q)) +
        #(X.filter fun s => kind P l s = none) +
          #(X.filter fun s => kind P l s = some (false, q₀)) ≤ #X :=
      fiber_sum_le X (kind P l) ins.supp.toFinset q₀
    omega
  -- a good gadget computes correctly outside the slices of `Bs`
  have hgood : l ∉ badSet hP Φ → ∀ q ∈ ins.supp,
      wrongs (blk sg q) (ins.qact sk.x q) ≤ #Bs := by
    intro hl q hq
    refine wrongs_le_card fun i hi => ?_
    by_contra hib
    obtain ⟨h1, h2⟩ := hBs i hib
    apply hi
    change sg.x (.inl (q, i)) = _
    rw [hgx, h1]
    exact MInstr.qact_congr hq h2
  refine ⟨?_, fun q j hj hjb => ?_⟩
  · -- the register
    funext c
    have hdec : dec sf₁.r c = maj3 fun i => sg.r (c, i) := by
      simp only [dec, he3]
    rw [hdec]
    cases ins with
    | meas q₀ c₀ =>
      by_cases hc : c = c₀
      · subst hc
        by_cases hl : l ∈ badSet hP Φ
        · simp only [MInstr.apply, stepFault, hl, ↓reduceIte, MInstr.rfault, faultVal,
            Function.update_self]
          rw [hdec]
        · simp only [MInstr.apply, stepFault, hl, ↓reduceIte, MInstr.ract,
            Function.update_self]
          refine (maj3_eq_of_wrongs_le _ _ ((wrongs_le_card (W := Bs) fun i hi => ?_).trans
            (by have := hbud hl q₀; omega))).symm
          by_contra hib
          obtain ⟨h1, h2⟩ := hBs i hib
          apply hi
          rw [hgr, h1]
          simp [MInstr.apply, MInstr.ract, h2 q₀ (by simp [MInstr.supp])]
      · have hrc : ∀ i, sg.r (c, i) = sf.r (c, i) := by
          intro i
          rw [hgr]
          cases F' (DagExRec.Site.gad l i) <;>
            simp [MInstr.apply, MInstr.ract, MInstr.rfault, slice, MInstr.pull, hc]
        simp only [hrc]
        change _ = dec sf.r c
        rw [← hreg]
        unfold stepFault
        split_ifs <;> simp [MInstr.apply, MInstr.ract, MInstr.rfault, hc]
    | _ =>
      have hrc : ∀ i, sg.r (c, i) = sf.r (c, i) := by
        intro i
        rw [hgr]
        cases F' (DagExRec.Site.gad l i) <;> rfl
      simp only [hrc]
      change _ = dec sf.r c
      rw [← hreg]
      unfold stepFault
      split_ifs <;> rfl
  · -- the blocks
    by_cases hq : q ∈ ins.supp
    · have hnq : nextUse P l q = some j := (hnext q).trans hj
      have hlink : IsLink P (l, q) := ⟨houts ▸ hq, by simp [hnq]⟩
      obtain ⟨a, ha⟩ := he1 q hlink hq
      set k : Link P := ⟨(l, q), hlink⟩ with hk
      have hkc : k.cons = j := Option.some_inj.mp (k.nextUse_eq.symm.trans hnq)
      have hnf : nfault (fun a => F' (DagExRec.Site.ec k a)) ≤ leadCnt Φ j q := by
        have := nfault_le_leadCnt hconf k
        rwa [hkc] at this
      by_cases hl : l ∈ badSet hP Φ
      · have hA : (ins.apply (stepFault hP Φ l ins sf₁) sk).x q = maj3 (blk sf₁ q) := by
          simp only [stepFault, hl, ↓reduceIte, MInstr.apply]
          exact qfault_faultVal hq _ _
        rw [hA, ha]
        exact (wrongs_ecOut_maj3_le _ _ _).trans hnf
      · have hA : (ins.apply (stepFault hP Φ l ins sf₁) sk).x q = ins.qact sk.x q := by
          simp only [stepFault, hl, ↓reduceIte, MInstr.apply]
        rw [hA, ha]
        have htr : leadCnt Φ j q ≤ #(((wiring P hP).faultsIn Φ l
            ((wiring P hP).cutOf 1 Φ l)).filter fun s => kind P l s = some (false, q)) := by
          have := leadCnt_cons_le (hP := hP) Φ k rfl (hkc ▸ hjb)
          rwa [hkc] at this
        have hb := hbud hl q
        have hw := hgood hl q hq
        refine (wrongs_ecOut_le ?_ a).trans hnf
        omega
    · have hfu : firstUse ((l, ins) :: rest) q = some j := by simp [hq, hj]
      have h1 : blk sf₁ q = blk sf q := by
        rw [he2 q (Or.inl hq)]
        funext i
        simp only [blk]
        rw [hgx]
        exact MInstr.apply_x_of_notMem hq _ _
      have h2 : (ins.apply (stepFault hP Φ l ins sf₁) sk).x q = sk.x q :=
        MInstr.apply_x_of_notMem hq _ _
      rw [h1, h2]
      exact hblk q j hfu hjb

/-- **Lemma 14.5 along the circuit**: from a state pair satisfying the invariant before the
locations `rest`, the run of `C` with faults at bad locations only ends with the decoded register
of `FT(C)`. -/
theorem exists_run_eq (hP : (P.map Prod.fst).Nodup) {Φ : Finset (Site P)}
    {F' : Site P → Option MFault} (hF' : ∀ s, s ∉ Φ → F' s = none) :
    ∀ (rest pre : List (L × MInstr Q K)), pre ++ rest = P → ∀ (sk : St Q K)
      (sf : St (FQ Q) (FK K)), Inv hP Φ rest sk sf →
        ∃ F : L → Option MFault, (∀ l, l ∉ badSet hP Φ → F l = none) ∧
          (mrun rest F sk).r = dec (mrun (rest.flatMap (block P)) F' sf).r
  | [], _, _, _, _, hinv => ⟨fun _ => none, fun _ _ => rfl, hinv.1⟩
  | (l, ins) :: rest, pre, hpre, sk, sf, hinv => by
    have hinv' := inv_step hP hF' hpre hinv
    obtain ⟨F₀, hF₀, hrun⟩ := exists_run_eq hP hF' rest (pre ++ [(l, ins)])
      (by simpa using hpre) _ _ hinv'
    have hnd : ((pre ++ (l, ins) :: rest).map Prod.fst).Nodup := hpre ▸ hP
    rw [List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at hnd
    have hlrest : l ∉ rest.map Prod.fst := hnd.2.1.1
    refine ⟨Function.update F₀ l (stepFault hP Φ l ins (mrun (block P (l, ins)) F' sf)),
      fun l' hl' => ?_, ?_⟩
    · by_cases h : l' = l
      · subst h
        simp [stepFault, hl']
      · simp [h, hF₀ l' hl']
    · rw [mrun_cons, List.flatMap_cons, mrun_append, Function.update_self]
      rw [mrun_congr (G := F₀) (fun x hx => ?_)]
      · exact hrun
      · have : x.1 ≠ l := fun he => hlrest (he ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
        simp [this]

omit [DecidableEq Q] [DecidableEq K] in
theorem dec_init : dec (BitTower.St.init : St (FQ Q) (FK K)).r = (BitTower.St.init : St Q K).r := by
  funext c
  simp [dec, maj3, BitTower.St.init]

/-- **Lemma 14.5** (Gottesman, p. 266) for measurement-free circuits with coherent error
correction: for every fault path `Φ` of `FT(C)` and every choice `F'` of faulty outputs confined
to `Φ`, there are faulty outputs `F` of `C`, confined to the bad locations (Procedure 14.1,
Definition 14.4 with `t = 1`), such that `C` run with `F` ends with the majority-decoded register
of `FT(C)` run with `F'`. -/
theorem exists_sim (hP : (P.map Prod.fst).Nodup) {Φ : Finset (Site P)}
    {F' : Site P → Option MFault} (hF' : ∀ s, s ∉ Φ → F' s = none) :
    ∃ F : L → Option MFault, (∀ l, l ∉ badSet hP Φ → F l = none) ∧
      (mrun P F BitTower.St.init).r = dec (mrun (ftProg P) F' BitTower.St.init).r := by
  refine exists_run_eq hP hF' P [] rfl BitTower.St.init BitTower.St.init
    ⟨dec_init.symm, fun q j _ _ => ?_⟩
  have : blk (BitTower.St.init : St (FQ Q) (FK K)) q = fun _ => false := rfl
  rw [this]
  simp [wrongs, BitTower.St.init]

end Simulation

/-! ### One level of the tower -/

section Level

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- The size of the largest exRec, `A = 6 · 30 + 3 = 183`: six EC gadgets of thirty locations
(a `Toffoli` has three incoming and three outgoing links) and a gadget of three locations. -/
abbrev exRecBound : ℕ :=
  183

omit [Fintype Out] [DecidableEq Out] in
/-- **The size of an exRec** is at most `183`. -/
theorem card_exRec_le (C : MCircuit Out) (j : C.L) (cut : Link C.prog → Bool) :
    (C.wiring.exRec (Le := ECLoc) (Lg := fun _ => Fin 3) j cut).card ≤ exRecBound := by
  refine (C.wiring.card_exRec_le j cut).trans ?_
  have : C.wiring.deg j ≤ 6 := deg_wiring_le C.nodup j
  simp only [ECLoc, Fintype.card_prod, Fintype.card_fin, exRecBound]
  omega

/-- **Level reduction for measurement-free circuits** (Gottesman, Lemma 14.5 and Theorem 14.6):
`FT(C)`, the simulation of `C` with the 3-bit repetition code and coherent EC, and `C` form a
`LevelReduction`. The bad locations are those of Procedure 14.1 with `t = 1`, and the malignant
sets of a location are the pairs of locations of its exRec. -/
def levelReduction (C : MCircuit Out) : LevelReduction (noisy (ft C)) (noisy C) where
  bad Φ := badSet C.nodup Φ
  malignant j :=
    (C.wiring.exRec (Le := ECLoc) (Lg := fun _ => Fin 3) j fun _ => false).powersetCard (1 + 1)
  sim {Φ} F := by
    obtain ⟨F₀, hF₀, h⟩ := exists_sim C.nodup (Φ := Φ) (F' := F.val) F.property
    refine ⟨⟨F₀, hF₀⟩, ?_⟩
    change PauliFrame.pointDistOn (C.readout (mrun C.prog F₀ BitTower.St.init).r) =
      PauliFrame.pointDistOn (C.readout (dec (mrun (ftProg C.prog) F.val BitTower.St.init).r))
    rw [h]
  exists_disjoint_witness Φ := C.wiring.exists_disjoint_witness_full Φ

omit [Fintype Out] [DecidableEq Out] in
/-- Without faults, `FT(C)` has the outcome of `C`. -/
theorem outcome_ft (C : MCircuit Out) :
    (ft C).outcome (fun _ => none) = C.outcome fun _ => none := by
  obtain ⟨F, hF, h⟩ := exists_sim C.nodup (Φ := ∅) (F' := fun _ => none) fun _ _ => rfl
  have hbad : badSet C.nodup ∅ = ∅ := C.wiring.bad_empty 1
  have hF0 : F = fun _ => none := funext fun l => hF l (by rw [hbad]; exact notMem_empty l)
  subst hF0
  change C.readout (dec (mrun (ftProg C.prog) (fun _ => none) BitTower.St.init).r) =
    C.readout (mrun C.prog (fun _ => none) BitTower.St.init).r
  rw [h]

omit [Fintype Out] [DecidableEq Out] in
/-- **Theorem 14.2 for the coherent simulation**: if every exRec of `FT(C)` contains at most one
faulty location, `FT(C)` has the ideal outcome of `C`, whatever the faulty locations do. -/
theorem outcome_ft_eq_of_good (C : MCircuit Out) {Φ : Finset (ft C).L}
    {F' : (ft C).L → Option MFault} (hF' : (ft C).Confined Φ F')
    (hgood : ∀ j, (C.wiring.faultsIn (Le := ECLoc) (Lg := fun _ => Fin 3) Φ j
      fun _ => false).card ≤ 1) :
    (ft C).outcome F' = C.outcome fun _ => none := by
  obtain ⟨F, hF, h⟩ := exists_sim C.nodup (Φ := Φ) (F' := F') hF'
  have hbad : badSet C.nodup Φ = ∅ := C.wiring.bad_eq_empty_of_faultsIn hgood
  have hF0 : F = fun _ => none := funext fun l => hF l (by rw [hbad]; exact notMem_empty l)
  subst hF0
  change C.readout (dec (mrun (ftProg C.prog) F' BitTower.St.init).r) =
    C.readout (mrun C.prog (fun _ => none) BitTower.St.init).r
  rw [h]

omit [Fintype Out] [DecidableEq Out] in
/-- The number of links of a circuit is at most three times its number of locations. -/
theorem card_link_le (C : MCircuit Out) :
    Fintype.card (Link C.prog) ≤ 3 * Fintype.card C.L := by
  classical
  calc Fintype.card (Link C.prog)
      = ∑ l : C.L, (univ.filter fun k : Link C.prog => k.val.1 = l).card := by
        rw [← card_univ]
        exact card_eq_sum_card_fiberwise fun _ _ => mem_univ _
    _ ≤ ∑ _l : C.L, 3 := sum_le_sum fun l _ => ?_
    _ = 3 * Fintype.card C.L := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  refine (card_le_card_of_injOn (fun k : Link C.prog => k.val.2) (t := (outs C.prog l).toFinset)
    (fun k hk => ?_) (fun k hk k' hk' h => ?_)).trans
      ((List.toFinset_card_le _).trans (length_outs_le C.prog l))
  · have hk := (mem_filter.mp hk).2
    rw [List.coe_toFinset]
    exact hk ▸ k.property.1
  · have hk := (mem_filter.mp hk).2
    have hk' := (mem_filter.mp hk').2
    exact Subtype.ext (Prod.ext (hk.trans hk'.symm) h)

omit [DecidableEq Out] [Fintype Out] in
/-- **The size of `FT(C)`**: at most `93` locations per location of `C` (the gadget of three
locations and at most three EC gadgets of thirty). -/
theorem card_ft_le (C : MCircuit Out) : Fintype.card (ft C).L ≤ 93 * Fintype.card C.L := by
  have h := card_link_le C
  change Fintype.card (Site C.prog) ≤ _
  simp only [Site, DagExRec.Site, ECLoc, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
    Fintype.card_fin, sum_const, card_univ, smul_eq_mul]
  omega

omit [DecidableEq Out] [Fintype Out] in
/-- **The bits of `FT(C)`**: twelve per bit of `C` (three data bits and nine ancillas). -/
theorem card_ft_Q (C : MCircuit Out) : Fintype.card (ft C).Q = 12 * Fintype.card C.Q := by
  change Fintype.card (FQ C.Q) = _
  simp only [FQ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

end Level

/-! ### The tower and the threshold theorem -/

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The concatenated tower** (Gottesman, Definition 14.9): `C_0 = C` and `C_{k+1} = FT(C_k)`.
Every level is a measurement-free circuit, so the construction iterates. -/
def tower (C : MCircuit Out) : ℕ → MCircuit Out
  | 0 => C
  | k + 1 => ft (tower C k)

omit [Fintype Out] [DecidableEq Out] in
@[simp]
theorem tower_zero (C : MCircuit Out) : tower C 0 = C := rfl

omit [Fintype Out] [DecidableEq Out] in
@[simp]
theorem tower_succ (C : MCircuit Out) (k : ℕ) : tower C (k + 1) = ft (tower C k) := rfl

/-- The threshold `p_th = 1 / C(183, 2) = 1 / 16653` of the tower (eq. (14.50), `t = 1`). -/
noncomputable abbrev towerThreshold : ℝ :=
  thresholdRate (exRecBound.choose (1 + 1)) 1

theorem towerThreshold_eq : towerThreshold = 1 / 16653 := by
  rw [towerThreshold, thresholdRate, exRecBound]
  norm_num [Nat.choose_two_right]

theorem towerThreshold_pos : 0 < towerThreshold := by
  rw [towerThreshold_eq]
  norm_num

/-- Every level of the tower computes, without faults, the outcome of the original circuit. -/
theorem noisy_tower_ideal (C : MCircuit Out) (l : ℕ) :
    (noisy (tower C l)).ideal = (noisy C).ideal := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [← ih, noisy_ideal, noisy_ideal, tower_succ, outcome_ft]

omit [DecidableEq Out] [Fintype Out] in
/-- **The overhead of the tower**: the level `l` has at most `93 ^ l` times as many locations as
the original circuit. -/
theorem card_tower_le (C : MCircuit Out) (l : ℕ) :
    Fintype.card (tower C l).L ≤ 93 ^ l * Fintype.card C.L :=
  card_loc_le_pow_mul (Loc := fun k => (tower C k).L) (fun k => card_ft_le (tower C k)) l

variable {I : Type} [Fintype I]

/-- **Theorem 14.7 for measurement-free circuits with coherent error correction,
unconditionally.** Let `C` be any measurement-free circuit with `T` locations and
`p ≤ p_th = 1 / 16653`. Under every adversarial local stochastic noise of rate at most `p` on the
level `l` simulation of `C` (3-bit repetition code, EC by coherent majority votes into fresh
ancillas, no measurement and no classical control below the final readout), the outcome
distribution is within `T * p_th * (p / p_th) ^ (2 ^ l)` of the ideal outcome distribution of
`C`. No level reduction is assumed: every level is `MFTower.levelReduction`. -/
theorem tower_statDist_le (C : MCircuit Out) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold)
    (l : ℕ) (ν : AdvNoise (noisy (tower C l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (noisy C).ideal ≤
      Fintype.card C.L * (towerThreshold * (p / towerThreshold) ^ ((1 + 1) ^ l)) :=
  tvDist_le_thresholdRate_pow_of_exRecs (Loc := fun k => (tower C k).L)
    (A := exRecBound)
    (fun k => noisy (tower C k)) (fun k => levelReduction (tower C k)) one_ne_zero
    (by simp only [exRecBound]; omega)
    (fun k j => (tower C k).wiring.exRec (Le := ECLoc) (Lg := fun _ => Fin 3) j fun _ => false)
    (fun _ _ => subset_rfl) (fun k j => card_exRec_le (tower C k) j _) hp0 hp l ν hν

/-- **Theorem 14.7 in numbers**: for `p ≤ 1 / 16653`, the level `l` simulation of a
measurement-free circuit `C` with `T` locations is within `T * (1 / 16653) * (16653 p) ^ (2 ^ l)`
of the ideal outcome distribution of `C`. -/
theorem tower_statDist_le_num (C : MCircuit Out) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16653)
    (l : ℕ) (ν : AdvNoise (noisy (tower C l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (noisy C).ideal ≤ Fintype.card C.L * (1 / 16653 * (16653 * p) ^ (2
        ^ l)) := by
  have h := tower_statDist_le C hp0 (towerThreshold_eq ▸ hp) l ν hν
  rw [towerThreshold_eq] at h
  convert h using 4
  ring

/-- **Theorem 10.4 for measurement-free circuits, unconditionally**: every physical rate below
`p_th = 1 / 16653` is tolerated by the tower. -/
theorem tower_toleratesRate (C : MCircuit Out) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < towerThreshold) :
    ToleratesRate (Loc := fun k => (tower C k).L) I (fun k => noisy (tower C k)) p :=
  toleratesRate_of_lt_thresholdRate (Loc := fun k => (tower C k).L)
    (A := exRecBound)
    (fun k => noisy (tower C k)) (fun k => levelReduction (tower C k)) one_ne_zero
    (by simp only [exRecBound]; omega)
    (fun k j => (tower C k).wiring.exRec (Le := ECLoc) (Lg := fun _ => Fin 3) j fun _ => false)
    (fun _ _ => subset_rfl) (fun k j => card_exRec_le (tower C k) j _) hp0 hp

/-- **The level `l` simulation outputs the correct answer** except with probability at most
`T * p_th * (p / p_th) ^ (2 ^ l)`. -/
theorem tower_prob_correct (C : MCircuit Out) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold)
    (l : ℕ) (ν : AdvNoise (noisy (tower C l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    1 - Fintype.card C.L * (towerThreshold * (p / towerThreshold) ^ ((1 + 1) ^ l)) ≤
      ν.out (C.outcome fun _ => none) := by
  have h := tower_statDist_le C hp0 hp l ν hν
  rw [noisy_ideal, BitTower.statDist_pointDistOn_eq ν.isProbDist_out] at h
  linarith

end Tower

/-! ### The gate class is closed under `FT` -/

namespace MInstr

variable {Q K : Type}

/-- **A coherent location**: a reset to `0`, a reversible gate on one, two or three bits, or a
measurement whose outcome only the final readout reads. These are the locations of a quantum
circuit without intermediate measurements, read in the computational basis. -/
def IsCoherent : MInstr Q K → Prop
  | gate1 _ f => Function.Bijective f ∨ f = fun _ => false
  | gate2 _ _ _ g => Function.Bijective fun p : Bool × Bool => g p.1 p.2
  | gate3 _ _ _ _ _ _ g => Function.Bijective fun p : Bool × Bool × Bool => g p.1 p.2.1 p.2.2
  | meas _ _ => True

theorem isCoherent_map {Q' K' : Type} (e : Q ↪ Q') (ek : K ↪ K') (ins : MInstr Q K) :
    (ins.map e ek).IsCoherent ↔ ins.IsCoherent := by
  cases ins <;> rfl

theorem isCoherent_prep (q : Q) : (prep q : MInstr Q K).IsCoherent :=
  Or.inr rfl

theorem isCoherent_xGate (q : Q) : (xGate q : MInstr Q K).IsCoherent :=
  Or.inl (by decide)

theorem isCoherent_cnot (a b : Q) (h : a ≠ b) : (cnot a b h : MInstr Q K).IsCoherent := by
  change Function.Bijective _
  decide

theorem isCoherent_swap (a b : Q) (h : a ≠ b) : (swap a b h : MInstr Q K).IsCoherent := by
  change Function.Bijective _
  decide

theorem isCoherent_toffoli (a b c : Q) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (toffoli a b c hab hac hbc : MInstr Q K).IsCoherent := by
  change Function.Bijective _
  decide

end MInstr

/-- The coherent majority vote consists of resets, `CNOT`s, a `Toffoli` and a `SWAP`. -/
theorem posProg_isCoherent (i : Fin 3) : ∀ x ∈ posProg i, x.2.IsCoherent := by
  unfold posProg
  simp only [List.forall_mem_cons]
  refine ⟨MInstr.isCoherent_prep _, MInstr.isCoherent_prep _, MInstr.isCoherent_prep _,
    MInstr.isCoherent_cnot _ _ _, MInstr.isCoherent_cnot _ _ _, MInstr.isCoherent_cnot _ _ _,
    MInstr.isCoherent_cnot _ _ _, MInstr.isCoherent_cnot _ _ _,
    MInstr.isCoherent_toffoli _ _ _ _ _ _, MInstr.isCoherent_swap _ _ _, fun _ h => by simp at h⟩

/-- A circuit is coherent when all its locations are. -/
def MCircuit.IsCoherent {Out : Type} (C : MCircuit Out) : Prop :=
  ∀ x ∈ C.prog, x.2.IsCoherent

theorem ftProg_isCoherent {Q K L : Type} [DecidableEq Q] [DecidableEq L]
    {P : List (L × MInstr Q K)} (h : ∀ x ∈ P, x.2.IsCoherent) :
    ∀ x ∈ ftProg P, x.2.IsCoherent := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact (MInstr.isCoherent_map _ _ _).mpr (h y hy)
  · obtain ⟨q, -, hq⟩ := List.mem_flatMap.mp hx
    by_cases hl : IsLink P (y.1, q)
    · rw [dite_eq_left hl, ecList, List.mem_append, List.mem_append] at hq
      rcases hq with (hq | hq) | hq <;>
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hq
          exact (MInstr.isCoherent_map _ _ _).mpr (posProg_isCoherent _ z hz)
    · rw [dite_eq_right hl] at hq
      simp at hq

/-- **The class of coherent measurement-free circuits is closed under `FT`**: the transversal
gadgets are the locations of `C` on the slices, and the EC gadgets consist of resets, `CNOT`s,
`Toffoli`s and `SWAP`s. No location of `FT(C)` reads the register (by the type of locations), so
no level of the tower has classical control or intermediate measurements feeding back. -/
theorem ft_isCoherent {Out : Type} {C : MCircuit Out} (h : C.IsCoherent) : (ft C).IsCoherent :=
  ftProg_isCoherent h

theorem tower_isCoherent {Out : Type} {C : MCircuit Out} (h : C.IsCoherent) (l : ℕ) :
    (tower C l).IsCoherent := by
  induction l with
  | zero => exact h
  | succ l ih => exact ft_isCoherent ih

/-- **No feedback**: at every level, the bits at the end of a run do not depend on the initial
register, so no location acts on a measurement outcome. -/
theorem final_x_indep {Out : Type} (C : MCircuit Out) (F : C.L → Option MFault)
    (r : C.K → Bool) :
    (mrun C.prog F ⟨fun _ => false, r⟩).x = (C.final F).x :=
  mrun_x_eq C.prog F rfl

/-! ### A concrete circuit (non-vacuity) -/

section Example

/-- A `Toffoli` gate on two bits prepared in `1`, its target measured: the ideal outcome is `1`.
-/
def demo : MCircuit Bool where
  Q := Fin 3
  K := Fin 1
  L := Fin 7
  prog := [(0, .prep 0), (1, .xGate 0), (2, .prep 1), (3, .xGate 1), (4, .prep 2),
    (5, .toffoli 0 1 2 (by decide) (by decide) (by decide)), (6, .meas 2 0)]
  nodup := by decide
  complete := by decide
  readout r := r 0

theorem demo_outcome : demo.outcome (fun _ => none) = true := by
  decide

theorem demo_isCoherent : demo.IsCoherent := by
  unfold MCircuit.IsCoherent demo
  simp only [List.forall_mem_cons]
  exact ⟨MInstr.isCoherent_prep _, MInstr.isCoherent_xGate _, MInstr.isCoherent_prep _,
    MInstr.isCoherent_xGate _, MInstr.isCoherent_prep _, MInstr.isCoherent_toffoli _ _ _ _ _ _,
    trivial, fun _ h => by simp at h⟩

/-- **The threshold theorem for `demo`**: for `p ≤ 1 / 16653`, the level `l` coherent simulation
of `demo` outputs `1` except with probability at most `7 * (1 / 16653) * (16653 p) ^ (2 ^ l)`
(in statistical distance), under every adversarial local stochastic noise of rate `p`; every level
is coherent (`tower_isCoherent`). -/
theorem demo_statDist_le {I : Type} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16653)
    (l : ℕ) (ν : AdvNoise (noisy (tower demo l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (PauliFrame.pointDistOn true) ≤ 7 * (1 / 16653 * (16653 * p) ^ (2 ^
        l)) := by
  have h := tower_statDist_le_num demo hp0 hp l ν hν
  rwa [noisy_ideal, demo_outcome, show Fintype.card demo.L = 7 from rfl, Nat.cast_ofNat] at h

end Example

end MFTower
