/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.Dag

/-!
# Where the wires of a CSS circuit begin and end

AGP's simulations run circuits whose qubits begin with preparations and end with measurements:
"the initial 1-preparations produce input blocks with at most one error, … Finally, the
1-measurements at the end of the circuit simulate the ideal measurements of the output blocks"
(arXiv:quant-ph/0504218, §2, source line 315), and the proof of Lemma 4 replaces "the final
`k`-measurements" by ideal decoders and "the initial `k`-preparations" by ideal preparations (§3,
source line 591). A measured qubit is "destructively" measured (§2, source lines 182 and 186), a
qubit being "discarded and replaced by fresh qubits" (§1, source line 131). This file states the
three conditions on a CSS circuit of the shared model (`CSSTower.Circuit`):

* `CSSTower.Circuit.IsPrepInit`: the first location acting on a qubit prepares it;
* `CSSTower.Circuit.IsMeasFinal`: a location acting on a qubit that is not used again measures it;
* `CSSTower.Circuit.IsMeasDestructive`: a measured qubit is next used only by a preparation.

Under the first two, every location that is not a preparation has a link into it on each of its
qubits (`CSSTower.Circuit.exists_link_cons`), and every location that is not a measurement has a
link out of it on each of its qubits (`CSSTower.Circuit.isLink_of_isMeasAt_eq_false`): the exRec
of a location has a leading EC gadget on each input block and a trailing EC gadget on each output
block, as AGP's exRecs do.

## Main definitions

* `CSSTower.Circuit.IsPrepInit`, `CSSTower.Circuit.IsMeasFinal`,
  `CSSTower.Circuit.IsMeasDestructive`: the conditions.

## Main statements

* `BitTower.exists_nextUse_of_firstUse_ne`: a use of a bit that is not its first use is the next
  use of an earlier location.
* `CSSTower.Circuit.exists_link_cons`, `CSSTower.Circuit.isLink_of_isMeasAt_eq_false`: the links
  into and out of a location.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§1–3 (source lines
131, 182, 186, 315, 591); D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Definition 10.6.
-/

namespace BitTower

variable {I Q L : Type} [HasSupp I Q] [DecidableEq Q] [DecidableEq L]

omit [DecidableEq Q] in
/-- The bits of a location of a circuit with distinct labels are the bits of its instruction. -/
theorem outs_eq_of_mem {P : List (L × I)} (hP : (P.map Prod.fst).Nodup) {j : L} {ins : I}
    (hj : (j, ins) ∈ P) : outs P j = HasSupp.supp ins := by
  induction P with
  | nil => simp at hj
  | cons x P ih =>
    obtain ⟨l', ins'⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hP
    rcases List.mem_cons.mp hj with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [outs]
    · have hl : l' ≠ j := fun hl => hP.1 (hl ▸ List.mem_map_of_mem h)
      simp only [outs, hl, ↓reduceIte]
      exact ih hP.2 h

/-- **A use of a bit that is not its first use** is the next use of an earlier location acting
on the bit. -/
theorem exists_nextUse_of_firstUse_ne {P : List (L × I)} (hP : (P.map Prod.fst).Nodup) {j : L}
    {ins : I} (hj : (j, ins) ∈ P) {q : Q} (hq : q ∈ HasSupp.supp ins) (hf : firstUse P q ≠ some j) :
    ∃ l, q ∈ outs P l ∧ nextUse P l q = some j := by
  induction P with
  | nil => simp at hj
  | cons x P ih =>
    obtain ⟨l', ins'⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hP
    by_cases hl : l' = j
    · subst hl
      rcases List.mem_cons.mp hj with h | h
      · obtain rfl := (Prod.mk.inj h).2
        exact absurd (by simp [firstUse, hq]) hf
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) h) hP.1
    · have hjP : (j, ins) ∈ P := by
        rcases List.mem_cons.mp hj with h | h
        · exact absurd (congrArg Prod.fst h).symm hl
        · exact h
      have hlift : ∀ l, q ∈ outs P l → nextUse P l q = some j →
          ∃ l, q ∈ outs ((l', ins') :: P) l ∧ nextUse ((l', ins') :: P) l q = some j :=
        fun l h1 h2 => by
          have hll : l' ≠ l := fun h => hP.1 (h ▸ mem_of_mem_outs h1)
          exact ⟨l, by simpa [outs, hll] using h1, by simpa [nextUse, hll] using h2⟩
      by_cases hq' : q ∈ HasSupp.supp ins'
      · by_cases h1 : firstUse P q = some j
        · exact ⟨l', by simp [outs, hq'], by simp [nextUse, h1]⟩
        · obtain ⟨l, hl1, hl2⟩ := ih hP.2 hjP h1
          exact hlift l hl1 hl2
      · have hf' : firstUse P q ≠ some j := by
          simpa [firstUse, hq'] using hf
        obtain ⟨l, hl1, hl2⟩ := ih hP.2 hjP hf'
        exact hlift l hl1 hl2

end BitTower

namespace CSSTower

variable {Q L : Type}

/-- Whether a location is a preparation. -/
def Op.isPrep : Op Q → Bool
  | prep _ => true
  | _ => false

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-- Whether the location labelled `j` is a preparation. -/
def isPrepAt (j : C.L) : Bool :=
  (C.locProg j).any fun x => x.2.isPrep

/-- **Measurements are destructive**: a measured qubit is next used only by a preparation. This
is the circuit model of AGP, whose 0-measurement "destructively measures a qubit in a standard
basis and records the outcome as a classical bit" (arXiv:quant-ph/0504218, §2, source lines 182
and 186), a qubit being "discarded and replaced by fresh qubits" (§1, source line 131). -/
def IsMeasDestructive : Prop :=
  ∀ k : C.Link, C.isMeasAt k.val.1 = true → C.isPrepAt k.cons = true

/-- **Every qubit begins with a preparation**: the first location acting on a qubit prepares it.
This is the circuit model of AGP, whose simulations start from "the initial 1-preparations"
(arXiv:quant-ph/0504218, §2, source line 315) and whose Lemma 4 replaces "the initial
`k`-preparations" by ideal ones (§3, source line 591). -/
def IsPrepInit : Prop :=
  ∀ q j, BitTower.firstUse (skel C.prog) q = some j → C.isPrepAt j = true

/-- **Every qubit ends with a measurement**: a location acting on a qubit that is not used again
measures it. This is the circuit model of AGP, whose simulations end with "the 1-measurements at
the end of the circuit" (arXiv:quant-ph/0504218, §2, source line 315) and whose Lemma 4 replaces
"the final `k`-measurements" by ideal decoders (§3, source line 591). -/
def IsMeasFinal : Prop :=
  ∀ j q, q ∈ BitTower.outs (skel C.prog) j → BitTower.nextUse (skel C.prog) j q = none →
    C.isMeasAt j = true

variable {C}

/-- A location of the program is the location of its label. -/
theorem mem_locProg {j : C.L} {op : Op C.Q} (hj : (j, op) ∈ C.prog) : (j, op) ∈ C.locProg j :=
  List.mem_filter.mpr ⟨hj, by simp⟩

/-- The skeleton of a location of the program is a location of the skeleton. -/
theorem mem_skel {j : C.L} {op : Op C.Q} (hj : (j, op) ∈ C.prog) :
    (j, op.toBit) ∈ skel C.prog :=
  List.mem_map.mpr ⟨_, hj, rfl⟩

/-- **The link into a location on each of its qubits**: when every qubit begins with a
preparation, a location that is not a preparation has, on each of its qubits, a link of `C` into
it. -/
theorem exists_link_cons (hC : C.IsPrepInit) {j : C.L} {op : Op C.Q} (hj : (j, op) ∈ C.prog)
    (hp : C.isPrepAt j = false) {q : C.Q} (hq : q ∈ op.supp) :
    ∃ k : C.Link, k.cons = j ∧ k.val.2 = q := by
  have hf : BitTower.firstUse (skel C.prog) q ≠ some j := fun h => by
    rw [hC q j h] at hp
    simp at hp
  obtain ⟨l, hl1, hl2⟩ := BitTower.exists_nextUse_of_firstUse_ne C.nodup_skel (mem_skel hj)
    (by rwa [Op.supp_toBit]) hf
  have hlink : BitTower.IsLink (skel C.prog) (l, q) := ⟨hl1, by simp [hl2]⟩
  refine ⟨⟨(l, q), hlink⟩, ?_, rfl⟩
  exact Option.some.inj ((BitTower.Link.nextUse_eq (P := skel C.prog) ⟨(l, q), hlink⟩).symm.trans
    hl2)

/-- **The link out of a location on each of its qubits**: when every qubit ends with a
measurement, a location that is not a measurement starts a link of `C` on each of its qubits. -/
theorem isLink_of_isMeasAt_eq_false (hC : C.IsMeasFinal) {j : C.L} {op : Op C.Q}
    (hj : (j, op) ∈ C.prog) (hm : C.isMeasAt j = false) {q : C.Q} (hq : q ∈ op.supp) :
    BitTower.IsLink (skel C.prog) (j, q) := by
  have hout : q ∈ BitTower.outs (skel C.prog) j := by
    rw [BitTower.outs_eq_of_mem C.nodup_skel (mem_skel hj), Op.supp_toBit]
    exact hq
  refine ⟨hout, ?_⟩
  cases h : BitTower.nextUse (skel C.prog) j q with
  | none =>
    rw [hC j q hout h] at hm
    simp at hm
  | some _ => rfl

end Circuit

end CSSTower
