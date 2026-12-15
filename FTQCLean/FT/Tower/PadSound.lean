/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PadWaits
import FTQCLean.FT.Tower.UnencodeOutput
import FTQCLean.FT.Tower.UnencodePrepares

/-!
# Soundness and preparation of a circuit padded with wait locations

In Gottesman's model a wait is a location, faulty like every other one (`arXiv:1310.2984v3`,
l.95). This file pads a circuit with designated output qubits (`FTQCLean.Tower.OutCirc`) with
wait locations: every wait `w` of a finite type `W` has an owner `own w`, a location of the
circuit, acts on a qubit `wq w` of the owner and is inserted directly after it
(`FTQCLean.Tower.Frag.padAfter`). The output qubits and the classical output are those of the
circuit; the tracking rule of the padded circuit reads the record of the original locations.

A Pauli fault at a wait is the same operator injected right after its owner, so the faults of
the padded circuit are absorbed into faults of the circuit (`FTQCLean.Tower.Frag.absorb`), and
the fault paths are read through the map `Sum.elim id own`, which sends a wait to its owner. When
every wait acts on a qubit of its owner and no owner is a measurement, the residual output error
of the padded circuit is the residual of the absorbed faults at the record of the original
locations, and a record of positive probability records `0` at every wait. Hence soundness of
unencoding, the residual of `Z`-type input errors, the hypotheses on the output qubits of one step
of unencoding (`Gadgets.Unenc.IsUnencodingSound.step`) and the preparation property all pass to
the padded circuit.

## Main definitions

* `FTQCLean.Tower.OutCirc.pad`: the circuit padded with waits after their owners.

## Main statements

* `FTQCLean.Tower.Frag.locOp_padAfter`: the branch operator of a record of the padded fragment.
* `FTQCLean.Tower.OutCirc.residual_pad`, `FTQCLean.Tower.OutCirc.stabTerm_pad`: the residuals of
  the padded circuit.
* `FTQCLean.Tower.Gadgets.Unenc.IsUnencodingSound.pad`: soundness of unencoding passes to the
  padded circuit, with the bad region and the failure event of the image of the fault path.
* `FTQCLean.Tower.OutCirc.not_isMeas_pad`, `FTQCLean.Tower.OutCirc.out_notMem_pad`,
  `FTQCLean.Tower.OutCirc.stabTerm_mem_pad`: the hypotheses of one step of unencoding on the
  padded circuit.
* `FTQCLean.Tower.OutCirc.Prepares.pad`: the padded circuit prepares what the circuit prepares.
-/

open Finset SmallSetFlip CircuitMemory

namespace FTQCLean.Tower

namespace Frag

variable {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q) (W : Type) [Fintype W]
  [DecidableEq W] (own : W → P.Loc) (wq : W → Q) (key : W → ℕ)

open Noiseless in
/-- **The branch operator of a record of the padded fragment** (Gottesman, `arXiv:1310.2984v3`,
l.95: a wait is a location, the identity): `0` unless every wait records `0`, and otherwise the
branch operator of its part on the locations of the fragment. -/
theorem locOp_padAfter (s : P.Loc ⊕ W → F2) :
    (P.padAfter W own wq key).locOp s =
      if ∀ w, s (.inr w) = 0 then P.locOp fun l => s (.inl l) else 0 := by
  split_ifs with hs
  · have hL : ∀ L : List P.Loc,
        ((L.flatMap fun l => .inl l :: (P.waitsOf W own key l).map .inr).map fun x =>
          instrMat ((P.padAfter W own wq key).op x).instr (s x)).reverse.prod =
        (L.map fun l => instrMat (P.op l).instr (s (.inl l))).reverse.prod := by
      intro L
      induction L with
      | nil => rfl
      | cons l L ih =>
        have hw : (((P.waitsOf W own key l).map Sum.inr).map fun x =>
            instrMat ((P.padAfter W own wq key).op x).instr (s x)).reverse.prod = 1 := by
          refine List.prod_eq_one fun x hx => ?_
          obtain ⟨_, hy, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
          obtain ⟨w, -, rfl⟩ := List.mem_map.1 hy
          simp [hs w, instrMat, Op.instr, CliffordGate.toMatrix]
        rw [List.flatMap_cons, List.map_append, List.reverse_append, List.prod_append, ih,
          List.map_cons, List.reverse_cons, List.prod_append, hw, one_mul, List.map_cons,
          List.reverse_cons, List.prod_append]
    exact hL P.order
  · push Not at hs
    obtain ⟨w, hw⟩ := hs
    refine List.prod_eq_zero (List.mem_reverse.2 (List.mem_map.2
      ⟨.inr w, (P.padAfter W own wq key).mem_order _, ?_⟩))
    simp [hw, instrMat, Op.instr]

/-- **A record of the padded fragment of positive probability** (`Frag.recLaw_padAfter`): its
part on the locations of the fragment has positive probability, and every wait records `0`. -/
theorem recLaw_padAfter_ne_zero {s : P.Loc ⊕ W → F2}
    (hs : (P.padAfter W own wq key).recLaw s ≠ 0) :
    P.recLaw (s ∘ Sum.inl) ≠ 0 ∧ ∀ w, s (.inr w) = 0 := by
  rw [recLaw_padAfter] at hs
  split_ifs at hs with h
  · exact ⟨hs, h⟩
  · exact absurd rfl hs

end Frag

namespace OutCirc

variable {Out O : Type} (Y : OutCirc Out O) (W : Type) [Fintype W] [DecidableEq W]
  (own : W → Y.circ.Loc) (wq : W → Y.circ.Q) (key : W → ℕ)

/-- **A circuit padded with waits after their owners** (Gottesman, `arXiv:1310.2984v3`, l.95:
a wait is a location): the fragment with the wait `w` on the qubit `wq w` inserted directly after
its owner `own w`, the waits of one owner in nondecreasing order of `key` (`Frag.padAfter`), the
classical output of the original locations and the same output qubits. -/
noncomputable abbrev pad : OutCirc Out O where
  circ :=
    { Q := Y.circ.Q
      frag := Y.circ.frag.padAfter W own wq key
      post := fun s => Y.circ.post (s ∘ Sum.inl) }
  out := Y.out

variable {Y W own wq key}

/-- **The residual of the padded circuit** (Gottesman, `arXiv:1310.2984v3`, l.95: a wait is a
location), for the tracking rule `fr` read on the original locations and owners that are not
measurements: the residual of the faults absorbed into their owners, at the record of the
original locations. -/
theorem residual_pad (hm : ∀ w, ¬ (Y.circ.frag.op (own w)).kind.IsMeas)
    (fr : (Y.circ.Loc → F2) → Symp O F2) (F' : (Y.pad W own wq key).circ.Loc → Symp Y.circ.Q F2)
    (s : (Y.pad W own wq key).circ.Loc → F2) :
    (Y.pad W own wq key).residual (fun r => fr (r ∘ Sum.inl)) F' s =
      Y.residual fr (Y.circ.frag.absorb W own F') (s ∘ Sum.inl) := by
  simp only [residual, Frag.outFrame_padAfter, Frag.flip_padAfter _ _ _ _ _ hm]
  rfl

/-- **The residual of an input error in the padded circuit** (Gottesman, `arXiv:1310.2984v3`,
l.95: a wait is a location), for the tracking rule `fr` read on the original locations and owners
that are not measurements: the residual of the same input error in the circuit, at the record of
the original locations. -/
theorem stabTerm_pad (hm : ∀ w, ¬ (Y.circ.frag.op (own w)).kind.IsMeas)
    (fr : (Y.circ.Loc → F2) → Symp O F2) (v : Symp Y.circ.Q F2)
    (r : (Y.pad W own wq key).circ.Loc → F2) :
    (Y.pad W own wq key).stabTerm (fun r => fr (r ∘ Sum.inl)) v r =
      Y.stabTerm fr v (r ∘ Sum.inl) := by
  have h0 : Y.circ.frag.absorb W own 0 = 0 := funext fun l => by simp [Frag.absorb]
  simp only [stabTerm, Frag.outFrame_padAfter, Frag.flipIn_padAfter _ _ _ _ _ hm, h0]
  rfl

/-- **The residuals of `Z`-type input errors in the padded circuit** (Gottesman,
`arXiv:1310.2984v3`, l.95: a wait is a location): if the residual of every `Z`-type input error
lies in `S` at every record of positive probability of the circuit, so it does in the padded
circuit, for the tracking rule read on the original locations and owners that are not
measurements. -/
theorem stabTerm_mem_pad (hm : ∀ w, ¬ (Y.circ.frag.op (own w)).kind.IsMeas)
    {fr : (Y.circ.Loc → F2) → Symp O F2} {S : Submodule F2 (Symp O F2)}
    (hStab : ∀ v : Symp Y.circ.Q F2, Symp.x v = 0 → ∀ r, Y.circ.frag.recLaw r ≠ 0 →
      Y.stabTerm fr v r ∈ S) :
    ∀ v : Symp (Y.pad W own wq key).circ.Q F2, Symp.x v = 0 → ∀ r,
      (Y.pad W own wq key).circ.frag.recLaw r ≠ 0 →
        (Y.pad W own wq key).stabTerm (fun r => fr (r ∘ Sum.inl)) v r ∈ S := fun v hv r hr => by
  rw [stabTerm_pad hm]
  exact hStab v hv _ (Y.circ.frag.recLaw_padAfter_ne_zero W own wq key hr).1

/-- **No location of the padded circuit on an output qubit is a measurement** (Gottesman,
`arXiv:1310.2984v3`, l.95: a wait is a location, the identity), if none of the circuit is. -/
theorem not_isMeas_pad
    (hmeas : ∀ o L, Y.out o ∈ (Y.circ.frag.op L).support → ¬ (Y.circ.frag.op L).kind.IsMeas) :
    ∀ o L, (Y.pad W own wq key).out o ∈ ((Y.pad W own wq key).circ.frag.op L).support →
      ¬ ((Y.pad W own wq key).circ.frag.op L).kind.IsMeas
  | o, .inl l, h => hmeas o l h
  | _, .inr _, _ => id

/-- **Locations of a fault path of the padded circuit avoid the good output qubits** (Gottesman,
`arXiv:1310.2984v3`, l.95: a wait is a location). If, outside the failure event, no location of a
fault path of the circuit touches an output qubit outside the bad region, the same holds in the
padded circuit for the failure event and the bad region of the image of the fault path under
`Sum.elim id own`, when every wait acts on a qubit of its owner: a wait on an output qubit has its
owner in the image, on the same qubit. -/
theorem out_notMem_pad (hq : ∀ w, wq w ∈ (Y.circ.frag.op (own w)).support)
    {reg : Finset Y.circ.Loc → Finset O} {fail : Finset Y.circ.Loc → Prop}
    (hout : ∀ Ψ o, ¬ fail Ψ → o ∉ reg Ψ → ∀ L ∈ Ψ, Y.out o ∉ (Y.circ.frag.op L).support) :
    ∀ (Ψ' : Finset (Y.pad W own wq key).circ.Loc) o, ¬ fail (Ψ'.image (Sum.elim id own)) →
      o ∉ reg (Ψ'.image (Sum.elim id own)) → ∀ L ∈ Ψ',
        (Y.pad W own wq key).out o ∉ ((Y.pad W own wq key).circ.frag.op L).support := by
  rintro Ψ' o hf hr (l | w) hL hmem
  · exact hout _ o hf hr l (mem_image.2 ⟨_, hL, rfl⟩) hmem
  · obtain ⟨_, -, he⟩ := mem_map.1 hmem
    exact hout _ o hf hr (own w) (mem_image.2 ⟨_, hL, rfl⟩) (he ▸ hq w)

/-- **The padded circuit prepares what the circuit prepares** (Gottesman, `arXiv:1310.2984v3`,
l.95: a wait is a location, the identity): if the tracking rule `fr` prepares `ρ`, the tracking
rule of the padded circuit read on the original locations prepares `ρ`. A record where a wait
records `1` has branch operator and probability `0`; at the other records the branch operator is
that of the original locations (`Frag.locOp_padAfter`). -/
theorem Prepares.pad [Fintype O] {fr : (Y.circ.Loc → F2) → Symp O F2}
    {ρ : Matrix (O → F2) (O → F2) ℂ} (h : Y.Prepares fr ρ) :
    (Y.pad W own wq key).Prepares (fun r => fr (r ∘ Sum.inl)) ρ := by
  rw [prepares_iff] at h ⊢
  intro s
  rw [Frag.locOp_padAfter, Frag.recLaw_padAfter]
  split_ifs
  · exact h _
  · ext a b
    simp [outTrace]

end OutCirc

namespace Gadgets.Unenc

variable {G : Gadgets} {Out O : Type} {Y : OutCirc Out O}
  {W : Type} [Fintype W] [DecidableEq W] {own : W → Y.circ.Loc} {wq : W → Y.circ.Q}
  {key : W → ℕ}

/-- **Soundness of unencoding passes to the padded circuit** (Gottesman, `arXiv:1310.2984v3`,
l.95: a wait is a location; Section 6, lines 449–502). Let every wait act on a qubit of its owner
and let no owner be a measurement. If unencoding is sound for `Y` with tracking rule `fr`, bad
region `reg` and failure event `fail`, it is sound for the padded circuit with the tracking rule
read on the original locations, and the bad region and the failure event of the image of the
fault path under `Sum.elim id own`: admissible faults absorb to admissible faults on that image
(`Frag.adm_absorb`), a record of positive probability records `0` at the waits, and the residual
is the residual of the absorbed faults (`OutCirc.residual_pad`). -/
theorem IsUnencodingSound.pad {fr : (Y.circ.Loc → F2) → Symp O F2}
    {reg : Finset Y.circ.Loc → Finset O} {fail : Finset Y.circ.Loc → Prop}
    {S : Submodule F2 (Symp O F2)} (h : IsUnencodingSound Y fr reg fail S)
    (hq : ∀ w, wq w ∈ (Y.circ.frag.op (own w)).support)
    (hm : ∀ w, ¬ (Y.circ.frag.op (own w)).kind.IsMeas) :
    IsUnencodingSound (Y.pad W own wq key) (fun r => fr (r ∘ Sum.inl))
      (fun Φ' => reg (Φ'.image (Sum.elim id own)))
      (fun Φ' => fail (Φ'.image (Sum.elim id own))) S := by
  intro Φ' F' hF' hfail s hs
  rw [OutCirc.residual_pad hm]
  exact h _ _ (Y.circ.frag.adm_absorb W own wq hq hF') hfail _
    (Y.circ.frag.recLaw_padAfter_ne_zero W own wq key hs).1

end Gadgets.Unenc

end FTQCLean.Tower
