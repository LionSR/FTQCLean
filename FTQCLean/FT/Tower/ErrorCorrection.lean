/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SingleFault

/-!
# The single-fault reduction of error correction

The frame gadget of an error-correction fragment `P` on a block `κ` and ancillas, with the rule
`T` computing the tracked frame from the record (`Frag.ecGadget`, of which `Gadgets.ecGadget` is
an instance), maps an input error `e` and faults `F` to the error left on the block plus the
frame tracked from the record, `Frag.ecOut T e F`. For a fragment that does not touch its input
without faults
(`restrictInl (outFrame (extendInl e) 0) = e`) and whose rule does not see the flip of an element
of the normalizer (the syndrome bits it reads vanish on the normalizer), an element `n` of the
normalizer passes through: `ecOut (n + e) F = n + ecOut e F` (`Frag.ecOut_add_of_mem_dual`).

Hence, for `t = 1`, ECRP and ECCP (Gottesman, Definitions 10.17 and 10.18) reduce to finitely
many instances:

* ECRP: the input is taken modulo the normalizer, one representative per syndrome, and the
  faults are none or one Pauli operator on the qubits of one location
  (`Frag.isECRP_of_single`);
* ECCP: the input is taken modulo the normalizer as well; with `r + s ≤ 1` either there is no
  fault and the input is an error of weight at most one, or there is one fault and no input
  error (`Frag.isECCP_of_single`).

Each instance is a statement about one frame of one block, which a code instance decides by a
finite check.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definitions 10.16–10.18
and Section 12.3 (Steane error correction); Aliferis–Gottesman–Preskill, quant-ph/0504218, §3.

**Scope restriction:** `t = 1`.

## Main definitions

* `FTQCLean.Tower.Frag.ecOut`, `FTQCLean.Tower.Frag.ecGadget`: the output and the frame gadget of
  an error-correction fragment with a rule.

## Main statements

* `FTQCLean.Tower.Gadgets.ecGadget_eq`: the error-correction gadget of a set of gadgets.
* `FTQCLean.Tower.Frag.ecOut_add_of_mem_dual`: the normalizer passes through.
* `FTQCLean.Tower.Frag.isECRP_of_single`, `FTQCLean.Tower.Frag.isECCP_of_single`,
  `FTQCLean.Tower.Frag.isFTEC_of_single`: ECRP and ECCP from single faults.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

namespace Frag

variable {κ X : Type} [Fintype κ] [DecidableEq κ] [Fintype X] [DecidableEq X]
  (P : Frag (κ ⊕ X)) (T : (P.Loc → F2) → Symp κ F2)

/-- The output of an error-correction fragment with the rule `T` on the input error `e` with
faults `F`: the error on the block after the fragment plus the frame tracked from the flip of the
record. -/
def ecOut (e : Symp κ F2) (F : P.Loc → Symp (κ ⊕ X) F2) : Symp κ F2 :=
  restrictInl (P.outFrame (extendInl e) F) + T (P.flipIn (extendInl e) F)

/-- The frame gadget of an error-correction fragment with the rule `T` (Gottesman,
Definition 10.16). -/
def ecGadget : ECGadget κ P.Branch where
  out e φ := P.ecOut T e φ.1
  faults φ := P.nFaults φ.1

variable {P T} {V : Submodule F2 (Symp κ F2)}

/-- **The normalizer passes through error correction**: if the fault-free fragment leaves its
input unchanged and the rule does not see the flip of an element of the normalizer, adding an
element `n` of the normalizer to the input adds `n` to the output. -/
theorem ecOut_add_of_mem_dual (hin : ∀ e, restrictInl (P.outFrame (extendInl e) 0) = e)
    (hsh : ∀ n ∈ Symp.dual V, ∀ ρ, T (P.flipIn (extendInl n) 0 + ρ) = T ρ)
    {n : Symp κ F2} (hn : n ∈ Symp.dual V) (e : Symp κ F2)
    (F : P.Loc → Symp (κ ⊕ X) F2) : P.ecOut T (n + e) F = n + P.ecOut T e F := by
  have h1 := P.outFrame_add (extendInl n) (extendInl e) 0 F
  have h2 := P.flipIn_add (extendInl n) (extendInl e) 0 F
  rw [zero_add] at h1 h2
  rw [ecOut, ecOut, extendInl_add, h1, h2, restrictInl_add, hin, hsh n hn, add_assoc]

/-- **ECRP from single faults** (`t = 1`). The inputs are represented modulo the normalizer by
a family `rep` (one representative per syndrome); for each representative, the output without
fault passes the `0`-filter and the output with one fault passes the `1`-filter. -/
theorem isECRP_of_single (hin : ∀ e, restrictInl (P.outFrame (extendInl e) 0) = e)
    (hsh : ∀ n ∈ Symp.dual V, ∀ ρ, T (P.flipIn (extendInl n) 0 + ρ) = T ρ)
    {S : Type*} (rep : S → Symp κ F2) (hrep : ∀ e, ∃ s, e + rep s ∈ Symp.dual V)
    (h0 : ∀ s, PassesFilter V 0 (P.ecOut T (rep s) 0))
    (h1 : ∀ s l p, p ≠ 0 → Symp.support p ⊆ (P.op l).support →
      PassesFilter V 1 (P.ecOut T (rep s) (Pi.single l p))) :
    (P.ecGadget T).IsECRP V 1 := by
  intro e φ hφ
  obtain ⟨s, hs⟩ := hrep e
  have he : e = (e + rep s) + rep s := by rw [add_assoc, symp_add_self, add_zero]
  change PassesFilter V (P.nFaults φ.1) (P.ecOut T e φ.1)
  change P.nFaults φ.1 ≤ 1 at hφ
  rw [he, ecOut_add_of_mem_dual hin hsh hs, add_comm]
  refine PassesFilter.add_mem_dual ?_ hs
  refine P.induction_single
    (Pr := fun F => PassesFilter V (P.nFaults F) (P.ecOut T (rep s) F)) ?_ ?_ φ.1 φ.2 hφ
  · rw [Frag.nFaults_zero]; exact h0 s
  · intro l p hp hsp
    rw [Frag.nFaults_single _ l p hp]
    exact h1 s l p hp hsp

/-- **ECCP from single faults** (`t = 1`). Without fault, every input error of weight at most one
leaves an output at most one error away from the stabilizer space; with one fault, so does the
trivial input. -/
theorem isECCP_of_single (hiso : V ≤ Symp.dual V)
    (hin : ∀ e, restrictInl (P.outFrame (extendInl e) 0) = e)
    (hsh : ∀ n ∈ Symp.dual V, ∀ ρ, T (P.flipIn (extendInl n) 0 + ρ) = T ρ)
    (h0 : ∀ f, Symp.weight f ≤ 1 → ∃ g, Symp.weight g ≤ 1 ∧ P.ecOut T f 0 + g ∈ V)
    (h1 : ∀ l p, p ≠ 0 → Symp.support p ⊆ (P.op l).support →
      ∃ g, Symp.weight g ≤ 1 ∧ P.ecOut T 0 (Pi.single l p) + g ∈ V) :
    (P.ecGadget T).IsECCP V 1 := by
  intro r e l φ hl ⟨f, hf, hn⟩ hr
  change r + P.nFaults φ.1 ≤ 1 at hr
  change Decodes V 1 (P.ecOut T e φ.1) l
  have hnl : e + f + l + l ∈ Symp.dual V := add_mem (hiso hn) hl
  have he : e = (e + f + l + l) + f := by
    rw [show e + f + l + l + f = e + (f + f) + (l + l) by abel, symp_add_self, symp_add_self,
      add_zero, add_zero]
  have key : ∃ g, Symp.weight g ≤ 1 ∧ P.ecOut T f φ.1 + g ∈ V := by
    rcases P.eq_zero_or_single_of_nFaults_le_one φ.1 (by omega) with h | ⟨l', hl', hne⟩
    · rw [h]
      rw [h, Frag.nFaults_zero] at hr
      exact h0 f (hf.trans (by omega))
    · have hr0 : r = 0 := by rw [hl', Frag.nFaults_single _ l' _ hne] at hr; omega
      have hf0 : f = 0 := Symp.weight_eq_zero.mp (Nat.le_zero.mp (hr0 ▸ hf))
      rw [hf0, hl']
      exact h1 l' _ hne (φ.2.2 l')
  obtain ⟨g, hg, hgV⟩ := key
  refine ⟨g, hg, ?_⟩
  rw [he, ecOut_add_of_mem_dual hin hsh hnl]
  have : e + f + l + l + P.ecOut T f φ.1 + g + l = (e + f + l) + (P.ecOut T f φ.1 + g) := by
    rw [show e + f + l + l + P.ecOut T f φ.1 + g + l =
      e + f + l + (P.ecOut T f φ.1 + g) + (l + l) by abel, symp_add_self, add_zero]
  rw [this]
  exact V.add_mem hn hgV

/-- **ECRP and ECCP from single faults** (`t = 1`): `Gadgets.isECRP_of_single` and
`Gadgets.isECCP_of_single`. -/
theorem isFTEC_of_single (hiso : V ≤ Symp.dual V)
    (hin : ∀ e, restrictInl (P.outFrame (extendInl e) 0) = e)
    (hsh : ∀ n ∈ Symp.dual V, ∀ ρ, T (P.flipIn (extendInl n) 0 + ρ) = T ρ)
    {S : Type*} (rep : S → Symp κ F2) (hrep : ∀ e, ∃ s, e + rep s ∈ Symp.dual V)
    (hrp0 : ∀ s, PassesFilter V 0 (P.ecOut T (rep s) 0))
    (hrp1 : ∀ s l p, p ≠ 0 → Symp.support p ⊆ (P.op l).support →
      PassesFilter V 1 (P.ecOut T (rep s) (Pi.single l p)))
    (hcp0 : ∀ f, Symp.weight f ≤ 1 → ∃ g, Symp.weight g ≤ 1 ∧ P.ecOut T f 0 + g ∈ V)
    (hcp1 : ∀ l p, p ≠ 0 → Symp.support p ⊆ (P.op l).support →
      ∃ g, Symp.weight g ≤ 1 ∧ P.ecOut T 0 (Pi.single l p) + g ∈ V) :
    (P.ecGadget T).IsFTEC V 1 :=
  ⟨isECRP_of_single hin hsh rep hrep hrp0 hrp1, isECCP_of_single hiso hin hsh hcp0 hcp1⟩

end Frag

/-- The error-correction gadget of a set of gadgets is the frame gadget of its error-correction
fragment with the rule from the tracked frame `0`. -/
theorem Gadgets.ecGadget_eq (G : Gadgets) : G.ecGadget = G.ec.ecGadget (G.ecTrack 0) := rfl

end FTQCLean.Tower
