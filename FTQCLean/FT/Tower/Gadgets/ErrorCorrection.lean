/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.SingleFault

/-!
# The fault-set and single-fault reductions of error correction

The frame gadget of an error-correction fragment `P` on a block `κ` and ancillas, with the rule
`T` computing the tracked frame from the record (`Frag.ecGadget`, of which `Gadgets.ecGadget` is
an instance), maps an input error `e` and faults `F` to the error left on the block plus the
frame tracked from the record, `Frag.ecOut T e F`. For a fragment that does not touch its input
without faults
(`restrictInl (outFrame (extendInl e) 0) = e`) and whose rule does not see the flip of an element
of the normalizer (the syndrome bits it reads vanish on the normalizer), an element `n` of the
normalizer passes through: `ecOut (n + e) F = n + ecOut e F` (`Frag.ecOut_add_of_mem_dual`).

Hence ECRP and ECCP (Gottesman, Definitions 10.17 and 10.18) reduce to finitely many instances,
for every `t`:

* ECRP: the input is taken modulo the normalizer, one representative per syndrome, and the
  faults are the fault sets of at most `t` locations (`Frag.isECRP_of_faultSets`);
* ECCP: the input is taken modulo the normalizer as well, to an error `f`, and the faults are the
  fault sets of `s` locations with `wt f + s ≤ t` (`Frag.isECCP_of_faultSets`).

For `t = 1` the fault sets are no fault or one Pauli operator on the qubits of one location
(`Frag.isECRP_of_single`, `Frag.isECCP_of_single`): either there is no fault and the input is an
error of weight at most one, or there is one fault and no input error.

Each instance is a statement about one frame of one block, which a code instance decides by a
finite check.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definitions 10.16–10.18
and Section 12.3 (Steane error correction); Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3
and §9.

## Main definitions

* `FTQCLean.Tower.Frag.ecOut`, `FTQCLean.Tower.Frag.ecGadget`: the output and the frame gadget of
  an error-correction fragment with a rule.

## Main statements

* `FTQCLean.Tower.Gadgets.ecGadget_eq`: the error-correction gadget of a set of gadgets.
* `FTQCLean.Tower.Frag.ecOut_add_of_mem_dual`: the normalizer passes through.
* `FTQCLean.Tower.Frag.isECRP_of_faultSets`, `FTQCLean.Tower.Frag.isECCP_of_faultSets`,
  `FTQCLean.Tower.Frag.isFTEC_of_faultSets`: ECRP and ECCP from fault sets (any `t`).
* `FTQCLean.Tower.Frag.isECRP_of_single`, `FTQCLean.Tower.Frag.isECCP_of_single`,
  `FTQCLean.Tower.Frag.isFTEC_of_single`: ECRP and ECCP from single faults (`t = 1`).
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
  out e φ := P.ecOut T e φ.val
  faults φ := P.nFaults φ.val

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

/-- **ECRP from fault sets** (Gottesman, Definition 10.17, any `t`). The inputs are represented
modulo the normalizer by a family `rep` (one representative per syndrome); for each representative
and every set `S` of at most `t` faulty locations, the output passes the `#S`-filter. -/
theorem isECRP_of_faultSets (hin : ∀ e, restrictInl (P.outFrame (extendInl e) 0) = e)
    (hsh : ∀ n ∈ Symp.dual V, ∀ ρ, T (P.flipIn (extendInl n) 0 + ρ) = T ρ)
    {S : Type*} (rep : S → Symp κ F2) (hrep : ∀ e, ∃ s, e + rep s ∈ Symp.dual V) (t : ℕ)
    (h : ∀ s (L : Finset P.Loc), #L ≤ t → ∀ p, P.IsFaultSet L p →
      PassesFilter V #L (P.ecOut T (rep s) (P.faultSet L p))) :
    (P.ecGadget T).IsECRP V t := by
  intro e φ hφ
  obtain ⟨s, hs⟩ := hrep e
  have he : e = (e + rep s) + rep s := by rw [add_assoc, symp_add_self, add_zero]
  change PassesFilter V (P.nFaults φ.val) (P.ecOut T e φ.val)
  rw [he, ecOut_add_of_mem_dual hin hsh hs, add_comm]
  refine PassesFilter.add_mem_dual ?_ hs
  exact P.forall_nFaults_le_iff (t := t)
    (Pr := fun n F => PassesFilter V n (P.ecOut T (rep s) F)) |>.2 (h s) φ.val φ.property hφ

/-- **ECRP from single faults** (`t = 1`). The inputs are represented modulo the normalizer by
a family `rep` (one representative per syndrome); for each representative, the output without
fault passes the `0`-filter and the output with one fault passes the `1`-filter. This is
`Frag.isECRP_of_faultSets` at `t = 1`. -/
theorem isECRP_of_single (hin : ∀ e, restrictInl (P.outFrame (extendInl e) 0) = e)
    (hsh : ∀ n ∈ Symp.dual V, ∀ ρ, T (P.flipIn (extendInl n) 0 + ρ) = T ρ)
    {S : Type*} (rep : S → Symp κ F2) (hrep : ∀ e, ∃ s, e + rep s ∈ Symp.dual V)
    (h0 : ∀ s, PassesFilter V 0 (P.ecOut T (rep s) 0))
    (h1 : ∀ s l p, p ≠ 0 → Symp.support p ⊆ (P.op l).support →
      PassesFilter V 1 (P.ecOut T (rep s) (Pi.single l p))) :
    (P.ecGadget T).IsECRP V 1 :=
  isECRP_of_faultSets hin hsh rep hrep 1 fun s =>
    P.faultSets_le_one (Pr := fun n F => PassesFilter V n (P.ecOut T (rep s) F)) (h0 s) (h1 s)

/-- **ECCP from fault sets** (Gottesman, Definition 10.18, any `t`). For every input error `f`
and every set `S` of faulty locations with `wt f + #S ≤ t`, the output is at most `t` errors away
from the stabilizer space. The input is taken modulo the normalizer, as for ECRP: an input `r`
errors away from a logical frame `l` is `f` plus an element of the normalizer, with `wt f ≤ r`. -/
theorem isECCP_of_faultSets (hiso : V ≤ Symp.dual V)
    (hin : ∀ e, restrictInl (P.outFrame (extendInl e) 0) = e)
    (hsh : ∀ n ∈ Symp.dual V, ∀ ρ, T (P.flipIn (extendInl n) 0 + ρ) = T ρ) (t : ℕ)
    (h : ∀ f (L : Finset P.Loc), Symp.weight f + #L ≤ t → ∀ p, P.IsFaultSet L p →
      ∃ g, Symp.weight g ≤ t ∧ P.ecOut T f (P.faultSet L p) + g ∈ V) :
    (P.ecGadget T).IsECCP V t := by
  intro r e l φ hl ⟨f, hf, hn⟩ hr
  change r + P.nFaults φ.val ≤ t at hr
  change Decodes V t (P.ecOut T e φ.val) l
  have hnl : e + f + l + l ∈ Symp.dual V := add_mem (hiso hn) hl
  have he : e = (e + f + l + l) + f := by
    rw [show e + f + l + l + f = e + (f + f) + (l + l) by abel, symp_add_self, symp_add_self,
      add_zero, add_zero]
  have key : ∃ g, Symp.weight g ≤ t ∧ P.ecOut T f φ.val + g ∈ V := by
    have := P.forall_nFaults_le_iff (t := t - Symp.weight f)
      (Pr := fun _ F => ∃ g, Symp.weight g ≤ t ∧ P.ecOut T f F + g ∈ V) |>.2
      (fun L hL p hp => h f L (by omega) p hp)
    exact this φ.val φ.property (by omega)
  obtain ⟨g, hg, hgV⟩ := key
  refine ⟨g, hg, ?_⟩
  rw [he, ecOut_add_of_mem_dual hin hsh hnl]
  have : e + f + l + l + P.ecOut T f φ.val + g + l = (e + f + l) + (P.ecOut T f φ.val + g) := by
    rw [show e + f + l + l + P.ecOut T f φ.val + g + l =
      e + f + l + (P.ecOut T f φ.val + g) + (l + l) by abel, symp_add_self, add_zero]
  rw [this]
  exact V.add_mem hn hgV

/-- **ECCP from single faults** (`t = 1`). Without fault, every input error of weight at most one
leaves an output at most one error away from the stabilizer space; with one fault, so does the
trivial input. This is `Frag.isECCP_of_faultSets` at `t = 1`. -/
theorem isECCP_of_single (hiso : V ≤ Symp.dual V)
    (hin : ∀ e, restrictInl (P.outFrame (extendInl e) 0) = e)
    (hsh : ∀ n ∈ Symp.dual V, ∀ ρ, T (P.flipIn (extendInl n) 0 + ρ) = T ρ)
    (h0 : ∀ f, Symp.weight f ≤ 1 → ∃ g, Symp.weight g ≤ 1 ∧ P.ecOut T f 0 + g ∈ V)
    (h1 : ∀ l p, p ≠ 0 → Symp.support p ⊆ (P.op l).support →
      ∃ g, Symp.weight g ≤ 1 ∧ P.ecOut T 0 (Pi.single l p) + g ∈ V) :
    (P.ecGadget T).IsECCP V 1 := by
  refine isECCP_of_faultSets hiso hin hsh 1 fun f L hL p hp => ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (show #L ≤ 1 by omega) with hc | hc
  · rw [Finset.card_eq_zero.1 hc, faultSet_empty]
    exact h0 f (by omega)
  · obtain ⟨l, rfl⟩ := Finset.card_eq_one.1 hc
    have hf0 : f = 0 := Symp.weight_eq_zero.mp (by omega)
    rw [hf0, faultSet_singleton]
    exact h1 l (p l) (hp l (mem_singleton_self l)).1 (hp l (mem_singleton_self l)).2

/-- **ECRP and ECCP from fault sets** (any `t`): `Frag.isECRP_of_faultSets` and
`Frag.isECCP_of_faultSets`. -/
theorem isFTEC_of_faultSets (hiso : V ≤ Symp.dual V)
    (hin : ∀ e, restrictInl (P.outFrame (extendInl e) 0) = e)
    (hsh : ∀ n ∈ Symp.dual V, ∀ ρ, T (P.flipIn (extendInl n) 0 + ρ) = T ρ)
    {S : Type*} (rep : S → Symp κ F2) (hrep : ∀ e, ∃ s, e + rep s ∈ Symp.dual V) (t : ℕ)
    (hrp : ∀ s (L : Finset P.Loc), #L ≤ t → ∀ p, P.IsFaultSet L p →
      PassesFilter V #L (P.ecOut T (rep s) (P.faultSet L p)))
    (hcp : ∀ f (L : Finset P.Loc), Symp.weight f + #L ≤ t → ∀ p, P.IsFaultSet L p →
      ∃ g, Symp.weight g ≤ t ∧ P.ecOut T f (P.faultSet L p) + g ∈ V) :
    (P.ecGadget T).IsFTEC V t :=
  ⟨isECRP_of_faultSets hin hsh rep hrep t hrp, isECCP_of_faultSets hiso hin hsh t hcp⟩

/-- **ECRP and ECCP from single faults** (`t = 1`): `Frag.isECRP_of_single` and
`Frag.isECCP_of_single`. -/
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
