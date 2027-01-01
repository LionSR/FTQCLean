/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.FixedChoices.Choices
import FTQCLean.FT.Threshold.BiasedRep.GadgetRun
import FTQCLean.FT.Threshold.BiasedRep.Noise
import FTQCLean.FT.Tower.BitCircuit.Repetition

/-!
# The simulation of a CSS circuit by the gadgets of the repetition code

Every location of a CSS circuit with selected attempts `D` (`CSSTower.SelectCircuit`) is replaced by
its gadget (`BiasedRep.gop`), which consists of preparations of `|+⟩`, measurements of `X` and
`CPHASE` gates (`BiasedRep.isPhase_enc`). The decoder takes the majority of the `2 u + 1`
measurements of every parity and of the `2 t + 1` measurements of `X` of every input; these *tests*
give the logical Pauli operator of the teleportation (`BiasedRep.testFault`). The decoded record is
the record of `D` with these operators as faults (`BiasedRep.decRec`), so that the Pauli frame is
followed by the rules of `D` itself. A choice of `D` is made on the decoded record of the gadgets up
to it, and moves blocks.

## Main definitions

* `BiasedRep.testFault`, `BiasedRep.tests`, `BiasedRep.decRec`: the decoder.
* `BiasedRep.relabel`, `BiasedRep.encSel`: the moves after a gadget.
* `BiasedRep.enc`: the encoded circuit.

## Main statements

* `BiasedRep.isPhase_enc`: the encoded circuit consists of `CPHASE` gates, preparations of `|+⟩` and
  measurements of `X`.
* `BiasedRep.checksBefore_enc`: its choices read records made before them.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section III; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Section 15.5.
-/

open Finset

namespace BiasedRep

open CSSTower (Op PF Fault PSt SelectCircuit Select Choice)

/-! ### The decoder -/

/-- **The logical operator given by the tests** of a location: `s z` is the value of the parity `z`
and `m j` that of the `X` measurement of the input `j`. -/
def testFault {Q : Type} (b : Bool) (op : Op Q) (s m : Bool → Bool) : Fault :=
  match op with
  | .cnot _ _ _ =>
    if b then (((s false + s true, s false), 0), ((m false, m false + m true), 0))
    else (((s false, s false + s true), 0), ((m false + m true, m true), 0))
  | .wait _ => (((s false, 0), 0), ((m false, 0), 0))
  | .prep _ => if b then 0 else (((s false, 0), 0), 0)
  | .meas _ => if b then (0, ((m false, 0), m false))
      else (((s false + s true, 0), s false), 0)

variable {Out : Type} (D : SelectCircuit Out) (t u : ℕ)

variable {t u} in
/-- **The tests of all locations** on a record of the encoded circuit: majorities of the measured
parities and of the `X` measurements of the inputs. -/
noncomputable def tests (r : D.L × Lab t u → Bool) (l : D.L) : Fault :=
  testFault (D.basis l) (D.opAt l) (fun z => BitTower.maj u fun k => r (l, .read z k))
    fun j => BitTower.maj t fun i => r (l, .mx j i)

variable {t u} in
/-- **The decoded record**: the record of `D` with the tests as faults. -/
noncomputable def decRec (r : D.L × Lab t u → Bool) : D.L → Bool :=
  D.record (tests D r) 0

/-! ### The moves -/

/-- The positions of a location. -/
def ports {Q : Type} : Op Q → List Bool
  | .cnot _ _ _ => [false, true]
  | _ => [false]

/-- The qubits of the block of a qubit. -/
def block {Q : Type} (q : Q) : List (Qb Q t) :=
  (List.finRange (2 * t + 1)).map (.data q)

/-- **The fresh blocks take the place of the inputs**: a move without a choice. -/
def relabel {Q : Type} (L' : Type) (op : Op Q) : Select (Qb Q t) L' where
  N := 0
  blk _ := (ports op).flatMap fun j => (List.finRange (2 * t + 1)).map (.fresh j)
  checks := []
  acc _ _ := true
  acc_congr _ _ _ _ := rfl
  slot := (ports op).flatMap fun j => block t (op.qubit j)

/-- The labels of `D` up to `l`. -/
def upTo (l : D.L) : List D.L :=
  (D.prog.takeWhile fun x => decide (x.1 ≠ l)).map Prod.fst ++ [l]

variable {t u} in
/-- A record of the encoded circuit read on the gadgets up to `l` only. -/
def maskTo (l : D.L) (r : D.L × Lab t u → Bool) (y : D.L × Lab t u) : Bool :=
  decide (y.1 ∈ upTo D l) && r y

/-- **The encoded choice** of `g`, made after the location `l`: the blocks of the attempts and of
the slot of `g`, and the acceptance of `g` on the record decoded from the gadgets up to `l`. -/
noncomputable def encSel (l : D.L) (g : Select D.Q D.L) :
    Select (Qb D.Q t) (D.L × Lab t u) where
  N := g.N
  blk i := (g.blk i).flatMap (block t)
  checks := (univ.filter fun y : D.L × Lab t u => y.1 ∈ upTo D l).toList
  acc i r := g.acc i (decRec D (maskTo D l r))
  acc_congr i r r' h := by
    have e : maskTo D l r = maskTo D l r' := by
      funext y
      by_cases hy : y.1 ∈ upTo D l
      · simp [maskTo, hy, h y (by simp [hy])]
      · simp [maskTo, hy]
    simp only [e]
  slot := g.slot.flatMap (block t)

/-! ### The encoded circuit -/

/-- The gadget of a location. -/
noncomputable def gad (x : D.L × Op D.Q) : List ((D.L × Lab t u) × Op (Qb D.Q t)) :=
  gprog x.1 (D.basis x.1) x.2 (gadList t u)

variable {D t u} in
theorem fst_gad {x : D.L × Op D.Q} {y : D.L × Lab t u} (h : y ∈ (gad D t u x).map Prod.fst) :
    y.1 = x.1 := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hz
  rfl

theorem nodup_gad (x : D.L × Op D.Q) : ((gad D t u x).map Prod.fst).Nodup := by
  rw [gad, gprog, List.map_map]
  exact nodup_gadList.map fun _ _ h => (Prod.ext_iff.mp h).2

/-- **The encoded circuit**: every location of `D` replaced by its gadget, with the encoded choices
and the readout of `D` on the decoded record. -/
noncomputable def enc : SelectCircuit Out where
  Q := Qb D.Q t
  L := D.L × Lab t u
  prog := D.prog.flatMap (gad D t u)
  nodup := by
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun x _ => nodup_gad D t u x, ?_⟩
    have h := D.nodup
    rw [List.Nodup, List.pairwise_map] at h
    exact h.imp fun hne y hy hy' => hne ((fst_gad hy).symm.trans (fst_gad hy'))
  complete y := by
    obtain ⟨x, hx, h⟩ := List.mem_map.mp (D.complete y.1)
    rw [List.map_flatMap, List.mem_flatMap]
    refine ⟨x, hx, ?_⟩
    rw [gad, gprog, List.map_map]
    exact List.mem_map.mpr ⟨y.2, mem_gadList _, Prod.ext h rfl⟩
  basis y := gbasis y.2
  readout r := D.readout (decRec D r)
  sel y := match y.2 with
    | .close => relabel t (D.L × Lab t u) (D.opAt y.1) :: (D.sel y.1).map (encSel D t u y.1)
    | _ => []

/-- **The encoded circuit consists of preparations of `|+⟩`, measurements of `X` and `CPHASE`
gates**, in the frame of the ancilla. -/
theorem isPhase_enc : (enc D t u).IsPhase frame := by
  intro y hy
  obtain ⟨x, -, hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
  cases g with
  | cpl z k s i =>
    by_cases h : inc (D.basis x.1) x.2 z s = true
    · simp only [gop_cpl_pos h]
      refine ⟨rfl, ?_, rfl⟩
      unfold src
      split_ifs <;> rfl
    · simp only [gop_cpl_neg h]
      rfl
  | mx j i =>
    by_cases h : mxOn (D.basis x.1) x.2 j = true
    · simp only [gop_mx_pos h]
      rfl
    · simp only [gop_mx_neg h]
      rfl
  | _ => rfl

/-! ### The choices read earlier records -/

variable {D t u}

theorem upTo_eq {pre rest : List (D.L × Op D.Q)} {x : D.L × Op D.Q}
    (h : D.prog = pre ++ x :: rest) : upTo D x.1 = (pre ++ [x]).map Prod.fst := by
  rw [upTo, h, (CSSTower.takeWhile_split (h ▸ D.nodup)).1, List.map_append]
  rfl

theorem checksBefore_enc : (enc D t u).ChecksBefore := by
  intro pre y rest h g hg y' hy'
  obtain ⟨⟨l, a⟩, op⟩ := y
  cases a with
  | close =>
    rcases List.mem_cons.mp hg with rfl | hg
    · exact absurd hy' List.not_mem_nil
    obtain ⟨g', -, rfl⟩ := List.mem_map.mp hg
    have hy : y'.1 ∈ upTo D l := by
      have : y' ∈ (univ.filter fun y : D.L × Lab t u => y.1 ∈ upTo D l).toList := hy'
      exact (mem_filter.mp (mem_toList.mp this)).2
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (D.complete l)
    obtain ⟨p₀, r₀, hp⟩ := List.append_of_mem hx
    obtain ⟨L', hL'⟩ : ∃ L', gadList t u = L' ++ [Lab.close] :=
      ⟨_, by rw [gadList, ← List.append_assoc, ← List.append_assoc]⟩
    have hsplit : (enc D t u).prog = (p₀.flatMap (gad D t u) ++
        gprog x.1 (D.basis x.1) x.2 L') ++ ((x.1, (Lab.close : Lab t u)),
          gop (D.basis x.1) x.2 (.close : Lab t u)) :: r₀.flatMap (gad D t u) := by
      change D.prog.flatMap (gad D t u) = _
      rw [hp, List.flatMap_append, List.flatMap_cons, gad, hL', gprog_append]
      simp [gprog]
    obtain ⟨he, -⟩ := AGP.Compile.eq_of_append_cons_of_nodup (h ▸ (enc D t u).nodup)
      (h.symm.trans hsplit) rfl
    obtain ⟨y1, y2⟩ := y'
    rw [upTo_eq hp, List.map_append, List.mem_append] at hy
    rw [he]
    rcases hy with hy | hy
    · obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hy
      exact List.mem_map.mpr ⟨((x'.1, y2), gop (D.basis x'.1) x'.2 y2),
        List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨x', hx', List.mem_map_of_mem (mem_gadList _)⟩)), rfl⟩
    · obtain rfl : y1 = x.1 := by simpa using hy
      have h2 : y2 ∈ L' ++ [Lab.close] := hL' ▸ mem_gadList y2
      rcases List.mem_append.mp h2 with h2 | h2
      · exact List.mem_map.mpr ⟨((x.1, y2), gop (D.basis x.1) x.2 y2),
          List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h2)), rfl⟩
      · obtain rfl := List.mem_singleton.mp h2
        exact List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
  | _ => exact absurd hg List.not_mem_nil

/-- **The decoded records of the first locations** depend only on the records of their gadgets. -/
theorem decRec_mask (r : D.L × Lab t u → Bool) {l l' : D.L} (hl : l' ∈ upTo D l) :
    decRec D (maskTo D l r) l' = decRec D r l' := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (D.complete l)
  obtain ⟨p₀, r₀, hp⟩ := List.append_of_mem hx
  have hu := upTo_eq hp
  refine D.record_congr_of_prefix (pre := p₀ ++ [x]) (rest := r₀) (by rw [hp]; simp)
    (fun y hy => ?_) (fun _ _ => rfl) (hu ▸ hl)
  have hy' : y.1 ∈ upTo D x.1 := hu ▸ List.mem_map_of_mem hy
  simp [tests, maskTo, hy']

/-- **An encoded choice is the choice of `D` on the decoded record.** -/
theorem choice_encSel (hD : D.ChecksBefore) {x : D.L × Op D.Q} (hx : x ∈ D.prog)
    {g : Select D.Q D.L} (hg : g ∈ D.sel x.1) (r : D.L × Lab t u → Bool) :
    (encSel D t u x.1 g).choice r = g.choice (decRec D r) := by
  obtain ⟨p₀, r₀, hp⟩ := List.append_of_mem hx
  refine (?_ : g.choice (decRec D (maskTo D x.1 r)) = _)
  exact g.choice_congr fun l hl => decRec_mask r (upTo_eq hp ▸ hD p₀ x r₀ hp g hg l hl)

end BiasedRep
