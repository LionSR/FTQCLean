/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Unencode.Bad
import FTQCLean.FT.Tower.Unencode.ZInputFault
import FTQCLean.FT.ConstantOverhead.Protocol.BlockPair

/-!
# The output of preparation and unencoding

After preparation and unencoding, the output qubits carry a Pauli error. In
the frame semantics of the tower it is the error `Frag.outFrame 0 F` at the output qubits,
corrected by the Pauli frame that the classical processing reads from the record (Gottesman,
`arXiv:1310.2984v3`, Section 6, lines 449–502; Fawzi–Grospellier–Leverrier, `arXiv:1808.03821`,
Lemma 5). This file defines that residual error relative to a tracking rule and states the
soundness of unencoding as a property (`Gadgets.Unenc.IsUnencodingSound`); the tower of
preparation and unencoding with storage steps derives its output statements from it
(`FT/Tower/Unencode/WaitTower.lean`, `FT/Tower/Unencode/WaitTowerLev.lean`).

Outside the logical failure event the residual is not zero in general: a good preparation may
leave a logical error that acts trivially on the prepared state, such as `Z̄` on `|0̄⟩`, which no
record reveals and which the unencoding carries to the output qubits. Soundness therefore asks that
the residual, a full Pauli error with `X` and `Z` part, be supported in the bad region (in both
parts, `CircuitMemory.sympRegion`) modulo a stabilizer space `S` of Pauli errors, the form in which
the consumer of the output uses it. For an ancilla pair the consumer
(`CircuitMemory.AncillaQuality`) takes the stabilizer space `Sp` of the pair on both blocks at once,
read in the coordinates `CircuitMemory.pairSymp` of a pair of Pauli errors; it may contain logical
operators of each block such as `Z̄ ⊗ Z̄` and `X̄ ⊗ X̄` on the encoded Bell pair.

## Main definitions

* `FTQCLean.Tower.OutCirc.residual`: the output error relative to a tracking rule `fr`, for the
  ideal record `s`: the error at the output qubits plus `fr (s + flip F) + fr s`.
* `FTQCLean.Tower.OutCirc.stabTerm`: the same for an input error `v` without faults.
* `FTQCLean.Tower.Gadgets.Unenc.IsUnencodingSound`: outside the failure event, the residual is
  supported in the bad region modulo `S`.

## Main statements

* `FTQCLean.Tower.OutCirc.stabTerm_add`, `FTQCLean.Tower.OutCirc.stabTerm_mem_of_zAt`: the
  residual of a sum of input errors, and the reduction of a stabilizer hypothesis on the residuals
  of `Z`-type input errors to single-qubit `Z` errors.
* `FTQCLean.Tower.Gadgets.Unenc.IsUnencodingSound.mono`: soundness for a larger region.

**Scope restriction (unencoding semantics):** the statements of this file take soundness as the
property `Gadgets.Unenc.IsUnencodingSound`; one step of unencoding preserves it
(`FT/Tower/Unencode/SoundLevel.lean`), under the hypotheses recorded in
`docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset SmallSetFlip CircuitMemory

namespace FTQCLean.Tower

noncomputable section

namespace OutCirc

variable {Out O : Type} (X : OutCirc Out O)

/-- **The residual output error** relative to a tracking rule `fr` (the Pauli frame of the output
qubits that the classical processing reads from the record): with faults `F` and ideal record
`s`, the error at the output qubits, corrected by the frame read from the noisy record
`s + flip F`, relative to the frame of the ideal record `s`. -/
def residual (fr : (X.circ.Loc → F2) → Symp O F2) (F : X.circ.Loc → Symp X.circ.Q F2)
    (s : X.circ.Loc → F2) : Symp O F2 :=
  Symp.comap X.out (X.circ.frag.outFrame 0 F) + fr (s + X.circ.frag.flip F) + fr s

/-- **The residual of an input error** `v` without faults, relative to the tracking rule `fr`, at
the ideal record `r`. For an input error of `Z` type it is a stabilizer of the output on the
branch `r` when the tracking rule is correct (`Frag.toMatrix_cliffordAut_conj_branch`). -/
def stabTerm (fr : (X.circ.Loc → F2) → Symp O F2) (v : Symp X.circ.Q F2)
    (r : X.circ.Loc → F2) : Symp O F2 :=
  Symp.comap X.out (X.circ.frag.outFrame v 0) + fr (r + X.circ.frag.flipIn v 0) + fr r

theorem stabTerm_zero (fr : (X.circ.Loc → F2) → Symp O F2) (r : X.circ.Loc → F2) :
    X.stabTerm fr 0 r = 0 := by
  have h0 : X.circ.frag.outFrame 0 0 = 0 := by
    have h := X.circ.frag.outFrame_add 0 0 0 0
    rw [add_zero, add_zero] at h
    exact add_eq_left.mp h.symm
  rw [stabTerm, h0, Frag.flipIn_zero, Frag.flip_zero, add_zero, map_zero, zero_add]
  exact ZModModule.add_self _

/-- **The residual of a sum of input errors** (a cocycle relation): the residual of `v + v'` at
the record `r` is the residual of `v` at the record shifted by the flip of `v'`, plus the residual
of `v'` at `r`. -/
theorem stabTerm_add (fr : (X.circ.Loc → F2) → Symp O F2) (v v' : Symp X.circ.Q F2)
    (r : X.circ.Loc → F2) :
    X.stabTerm fr (v + v') r =
      X.stabTerm fr v (r + X.circ.frag.flipIn v' 0) + X.stabTerm fr v' r := by
  have h1 : X.circ.frag.outFrame (v + v') 0 =
      X.circ.frag.outFrame v 0 + X.circ.frag.outFrame v' 0 := by
    rw [← Frag.outFrame_add, add_zero]
  have h2 : X.circ.frag.flipIn (v + v') 0 = X.circ.frag.flipIn v 0 + X.circ.frag.flipIn v' 0 := by
    rw [← Frag.flipIn_add, add_zero]
  rw [stabTerm, stabTerm, stabTerm, h1, h2, map_add,
    show r + (X.circ.frag.flipIn v 0 + X.circ.frag.flipIn v' 0) =
      r + X.circ.frag.flipIn v' 0 + X.circ.frag.flipIn v 0 by abel]
  have key : ∀ b c d e a : Symp O F2, b + c + d + e = b + d + a + (c + a + e) := by
    intro b c d e a
    rw [show b + d + a + (c + a + e) = b + c + d + e + (a + a) by abel,
      ZModModule.add_self, add_zero]
  exact key _ _ _ _ _

/-- **The residual of an input error that is one fault**: if the input error `v` gives the same
final error and the same flip as the faults `F`, its residual is the residual of `F`. -/
theorem stabTerm_eq_residual (fr : (X.circ.Loc → F2) → Symp O F2) {v : Symp X.circ.Q F2}
    {F : X.circ.Loc → Symp X.circ.Q F2}
    (hout : X.circ.frag.outFrame v 0 = X.circ.frag.outFrame 0 F)
    (hflip : X.circ.frag.flipIn v 0 = X.circ.frag.flip F) (r : X.circ.Loc → F2) :
    X.stabTerm fr v r = X.residual fr F r := by
  rw [stabTerm, residual, hout, hflip]

/-- **The residuals of `Z`-type input errors from those of single-qubit `Z` errors**: if the
residual of `Symp.eZ q` lies in `S` at every record of positive probability, for every qubit `q`, so
does the residual of every input error of `Z` type (`stabTerm_add`, and the invariance of the
record law under the flip of a `Z`-type input error, `Frag.recLaw_add_flipIn`). -/
theorem stabTerm_mem_of_zAt {fr : (X.circ.Loc → F2) → Symp O F2} {S : Submodule F2 (Symp O F2)}
    (h : ∀ q r, X.circ.frag.recLaw r ≠ 0 → X.stabTerm fr (Symp.eZ q) r ∈ S)
    {v : Symp X.circ.Q F2} (hv : Symp.x v = 0) {r : X.circ.Loc → F2}
    (hr : X.circ.frag.recLaw r ≠ 0) : X.stabTerm fr v r ∈ S := by
  classical
  rw [eq_sum_zAt hv]
  generalize (univ.filter fun q => Symp.z v q = 1) = s
  induction s using Finset.induction_on generalizing r with
  | empty => rw [sum_empty, stabTerm_zero]; exact S.zero_mem
  | insert a s ha ih =>
    have hx : Symp.x (∑ q ∈ s, (Symp.eZ q : Symp X.circ.Q F2)) = 0 := by rw [map_sum]; simp
    rw [sum_insert ha, stabTerm_add]
    exact S.add_mem (h a _ (by rwa [Frag.recLaw_add_flipIn _ hx])) (ih hr)

end OutCirc

/-- A vector supported in the empty set modulo `S` lies in `S`. -/
theorem _root_.SmallSetFlip.IsSupportedMod.mem_of_empty {ι : Type*} {S : Submodule F2 (ι → F2)}
    {x : ι → F2} (h : IsSupportedMod S x ∅) : x ∈ S := by
  obtain ⟨y, hy, hP⟩ := h
  have h0 : x + y = 0 := funext fun q => by
    by_contra hq
    exact notMem_empty q (hP q hq)
  rw [eq_neg_of_add_eq_zero_left h0]
  exact S.neg_mem hy

namespace Gadgets.Unenc

variable {G : Gadgets} (t : ℕ) (U : G.Unenc) {Out O : Type} [Fintype O] [DecidableEq O]
  (X : OutCirc Out O)

/-- **Soundness of unencoding** (the semantic half of link 7; Gottesman `1310.2984v3`, Section 6,
lines 449–502; FGL `1808.03821`, Lemma 5), for a circuit with output qubits `X`, a tracking rule
`fr`, a bad region `reg` and a failure event `fail` of the fault paths: for every fault path `Φ`
outside the failure event and faults `F` on it, at every ideal record of positive probability, the
residual (a Pauli error with `X` and `Z` part) is supported in the bad region of `Φ`, in both
parts, modulo the space `S` of Pauli errors. -/
def IsUnencodingSound (fr : (X.circ.Loc → F2) → Symp O F2)
    (reg : Finset X.circ.Loc → Finset O) (fail : Finset X.circ.Loc → Prop)
    (S : Submodule F2 (Symp O F2)) : Prop :=
  ∀ (Φ : Finset X.circ.Loc) (F : X.circ.Loc → Symp X.circ.Q F2), X.circ.frag.Adm Φ F →
    ¬ fail Φ → ∀ s, X.circ.frag.recLaw s ≠ 0 →
      IsSupportedMod S (X.residual fr F s) (sympRegion (reg Φ))

variable {t U X}

omit [Fintype O] [DecidableEq O] in
/-- A larger region. -/
theorem IsUnencodingSound.mono {fr : (X.circ.Loc → F2) → Symp O F2}
    {reg reg' : Finset X.circ.Loc → Finset O} {fail : Finset X.circ.Loc → Prop}
    {S : Submodule F2 (Symp O F2)}
    (h : IsUnencodingSound X fr reg fail S) (hreg : ∀ Φ, reg Φ ⊆ reg' Φ) :
    IsUnencodingSound X fr reg' fail S := by
  intro Φ F hF hfail s hs
  obtain ⟨x, hx, hP⟩ := h Φ F hF hfail s hs
  exact ⟨x, hx, fun q hq => sympRegion_mono (hreg Φ) (hP q hq)⟩

end Gadgets.Unenc

end

end FTQCLean.Tower
