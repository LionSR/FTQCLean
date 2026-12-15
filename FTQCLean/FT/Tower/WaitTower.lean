/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PadSound
import FTQCLean.FT.Tower.PadCount
import FTQCLean.FT.Tower.UnencodeStab

/-!
# Towers of unencoding with wait locations

In Gottesman's model a wait is a location, faulty like every other one (`arXiv:1310.2984v3`,
l.95), and every qubit is exposed to the noise of a storage step at each time step at which no
other location acts on it; the error rate entering an error correction cycle includes the faults
of those steps (l.573–597). A tower of preparation and unencoding with storage steps alternates
one step of unencoding (`Gadgets.Unenc.step`) with the insertion of wait locations after their
owners (`OutCirc.pad`).

This file packages a circuit of such a tower with the data that its soundness and its counting
use (`Gadgets.Unenc.WaitTower`): the tracking rule, the bad region and the failure event of the
fault paths, the bad families of the locations of the base circuit and of the output qubits, the
locations of the output qubits, and the qubits that belong to each output qubit. The three
operations are the base circuit (`WaitTower.base`), one step of unencoding (`WaitTower.step`,
with the data of the level built as for `Gadgets.Unenc.lev` in `FT/Tower/UnencodeBad.lean` and
`FT/Tower/UnencodeSoundLevel.lean`), and padding with waits (`WaitTower.pad`, with the data read
through the map `Sum.elim id own` that sends a wait to its owner).

The invariants (`WaitTower.IsSound`) are those of one level of unencoding: well-formedness, the
hypotheses on the output qubits, soundness of unencoding, the residuals of `Z`-type input errors,
the witnesses of the failure event and of the bad region in the bad families, and the ownership
of the locations of the output qubits. They hold for the base circuit and are preserved by one
step of unencoding and by padding. The pad data is abstract here: no schedule is used.

## Main definitions

* `FTQCLean.Tower.Gadgets.Unenc.WaitTower`: a circuit of a tower with its bookkeeping.
* `FTQCLean.Tower.Gadgets.Unenc.WaitTower.base`, `WaitTower.step`, `WaitTower.pad`: the base
  circuit, one step of unencoding, padding with waits.
* `FTQCLean.Tower.Gadgets.Unenc.WaitTower.IsSound`: the invariants.
* `FTQCLean.Tower.Gadgets.Unenc.WaitTower.gadget`: the unencoding gadget of a sound tower.

## Main statements

* `FTQCLean.Tower.Gadgets.Unenc.stabTerm_step_of_not_anc`: the residual of a `Z` error on a
  qubit of one step of unencoding that is not an ancilla of a copy of the decoding gadget.
* `FTQCLean.Tower.Gadgets.Unenc.not_isMeas_out_step`: the outputs of one step are never measured.
* `FTQCLean.Tower.Gadgets.Unenc.WaitTower.IsSound.base`, `IsSound.step`, `IsSound.pad`: the
  invariants hold for the base circuit and pass to one step and to padding.
* `FTQCLean.Tower.Gadgets.Unenc.WaitTower.enumerator_failFam_step_pad`,
  `WaitTower.enumerator_regFam_step_pad`: the enumerators of one step followed by padding, in the
  form of the recurrences of `FT/Tower/PadCount.lean`; `WaitTower.enumerator_failFam_base` and
  `WaitTower.enumerator_regFam_base` start them.
* `FTQCLean.Tower.Gadgets.Unenc.WaitTower.IsSound.prob_fail_le`: the failure probability of a
  sound tower from a bound on the enumerators of its bad families.

**Scope restriction (unencoding semantics):** the hypotheses of soundness of unencoding are
those recorded in `docs/paper-gaps/gottesman_unencoding.tex`, as for
`Gadgets.Unenc.isUnencodingSound_lev_of_base`; padding further asks that every wait act on a
qubit of its owner, that no owner be a measurement and that the padded fragment be well formed.
-/

open Finset PauliFrame CircuitMemory

namespace FTQCLean.Tower

namespace Gadgets.Unenc

/-! ### One step: qubits that are not ancillas of the copies, and the outputs -/

section StabStep

variable {G : Gadgets} (U : G.Unenc) {Out O : Type} [Fintype O] [DecidableEq O]

/-- **The residual of a `Z` error on a qubit of one step of unencoding that is not an ancilla of
a copy of the decoding gadget** lies in `S` (Gottesman `arXiv:1310.2984v3`, Section 6,
lines 449–502), when unencoding is sound for `U.step Y` with a failure event and a bad region
that one fault at a location of the encoded circuit does not trigger. If the qubit is acted on,
its input error is one fault at its preparation (`Frag.QubitWF.exists_prep_fault`); the decoding
gadget prepares no qubit of its input block, so the preparation is a location of the encoded
circuit, and soundness puts the residual in `S` modulo the empty region. If the qubit is not
acted on, it is not an output qubit and the residual is zero. -/
theorem stabTerm_step_of_not_anc (hUW : U.IsWellFormed) {Y : OutCirc Out O}
    (hW : (U.step Y).circ.frag.WellFormed) {fr : ((U.step Y).circ.Loc → F2) → Symp O F2}
    {reg : Finset (U.step Y).circ.Loc → Finset O} {fail : Finset (U.step Y).circ.Loc → Prop}
    {S : Submodule F2 (Symp O F2)} (hsound : IsUnencodingSound (U.step Y) fr reg fail S)
    (hfail : ∀ x, ¬ fail {Sum.inl x}) (hreg : ∀ x, reg {Sum.inl x} = ∅)
    {q : (U.step Y).circ.Q} (hq : ∀ o a, q ≠ U.copyEmb Y o (Sum.inr a))
    {r : (U.step Y).circ.Loc → F2} (hr : (U.step Y).circ.frag.recLaw r ≠ 0) :
    (U.step Y).stabTerm fr (zAt q) r ∈ S := by
  have hWq := (Frag.wellFormed_iff _).1 hW q
  by_cases htouch : ∃ l, q ∈ ((U.step Y).circ.frag.op l).support
  · obtain ⟨L, F, hLq, hprep, hadm, hout, hflip⟩ := Frag.QubitWF.exists_prep_fault _ hWq htouch
    rw [OutCirc.stabTerm_eq_residual _ _ hout hflip]
    rcases L with x | ⟨o, y⟩
    · have h := hsound {Sum.inl x} F hadm (hfail x) r hr
      rw [hreg x, CircuitMemory.sympRegion_empty] at h
      exact h.mem_of_empty
    · obtain ⟨u, hu, he⟩ := mem_support_op_inr_iff.1 hLq
      rcases u with b | a
      · exact absurd hprep (hUW.block_not_prep y b hu)
      · exact absurd he.symm (hq o a)
  · simp only [not_exists] at htouch
    obtain ⟨h1, h2⟩ := Frag.outFrame_flipIn_of_untouched _ htouch
    rw [OutCirc.stabTerm, h1, h2, add_zero,
      comap_zAt_of_ne (U.step Y).out fun o h => hq o U.out h.symm, zero_add,
      ZModModule.add_self]
    exact S.zero_mem

/-- **The outputs of one step of unencoding are never measured**, if the output ancilla of the
decoding gadget is never measured (the step of `Gadgets.Unenc.not_isMeas_of_out_mem`, for any
circuit `Y`). -/
theorem not_isMeas_out_step (Y : OutCirc Out O)
    (hUmeas : ∀ y, Sum.inr U.out ∈ (U.frag.op y).support → ¬ (U.frag.op y).kind.IsMeas)
    (o : O) (L : (U.step Y).circ.frag.Loc) (hm : (U.step Y).out o ∈
      ((U.step Y).circ.frag.op L).support) : ¬ ((U.step Y).circ.frag.op L).kind.IsMeas := by
  rcases L with x | ⟨o', y⟩
  · rw [step_out] at hm
    exact absurd hm inr_notMem_support_op_inl
  · by_cases h : o' = o
    · subst h
      obtain ⟨u, hu, he⟩ := mem_support_op_inr_iff.1 hm
      rw [out_step_eq_copyEmb] at he
      exact hUmeas y ((U.copyEmb Y o').injective he ▸ hu)
    · exact absurd hm (U.copyEmb_notMem_support Y h y (Sum.inr U.out))

end StabStep

/-! ### The bundle -/

section Bundle

variable {Out O : Type}

/-- **A circuit of a tower of preparation and unencoding, with its bookkeeping** (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 449–502; l.95: a wait is a location), over a base circuit
`X`: the circuit with its output qubits, the tracking rule (the Pauli frame of the output read
from the record), the bad region and the failure event of the fault paths, the bad family of
every location of the base circuit and of every output qubit, the locations of every output
qubit, and the qubits that belong to every output qubit. -/
structure WaitTower (X : OutCirc Out O) where
  /-- The circuit with its output qubits. -/
  out : OutCirc Out O
  /-- The tracking rule. -/
  fr : (out.circ.Loc → F2) → Symp O F2
  /-- The bad region of a fault path. -/
  reg : Finset out.circ.Loc → Finset O
  /-- The failure event of a fault path. -/
  fail : Finset out.circ.Loc → Prop
  /-- The bad family of a location of the base circuit. -/
  failFam : X.circ.Loc → BadFamily out.circ.Loc
  /-- The bad family of an output qubit. -/
  regFam : O → BadFamily out.circ.Loc
  /-- The locations of an output qubit. -/
  locO : O → Finset out.circ.Loc
  /-- The qubits that belong to an output qubit. -/
  belongs : O → out.circ.Q → Prop

namespace WaitTower

/-- **The base of a tower** (Gottesman `arXiv:1310.2984v3`, Section 6, lines 449–502): the
circuit `X` itself, with no tracking rule, an empty bad region, the failure event of a nonempty
fault path, the bad family `{{L}}` of a location `L`, no bad family and no locations for an output
qubit, and the output qubit as the only qubit that belongs to it. -/
abbrev base (X : OutCirc Out O) : WaitTower X where
  out := X
  fr _ := 0
  reg _ := ∅
  fail Ψ := Ψ.Nonempty
  failFam L := {{L}}
  regFam _ := ∅
  locO _ := ∅
  belongs o q := q = X.out o

variable {G : Gadgets} {X : OutCirc Out O}

/-- **One step of unencoding of a tower** (Gottesman `arXiv:1310.2984v3`, Section 6,
lines 449–502; Aliferis–Gottesman–Preskill `quant-ph/0504218`, §5): the circuit `U.step` of the
circuit of the tower; the tracking rule of the decoding gadgets (`frStep`) plus the rule of the
tower on the decoded record; the bad region and the failure event of the reduced fault path
(`Unenc.down`), with the output qubits whose copy of the decoding gadget is faulty added to the
bad region; the bad families with every location replaced by `t + 1` locations of its extended
rectangle (`Unenc.exFam`), together with the single locations of the copy of an output qubit;
the extended rectangles of the locations of an output qubit and its copy; the qubits of the
encoded circuit that belong to the qubits of the output qubit (`Gadgets.ownEnc`) and those of its
copy. -/
noncomputable abbrev step [Fintype O] [DecidableEq O] (T : WaitTower X) (U : G.Unenc)
    (t : ℕ) (trX trZ : (U.frag.Loc → F2) → F2) : WaitTower X where
  out := U.step T.out
  fr r := U.frStep T.out trX trZ r + T.fr (G.decode T.out.circ fun l => r (Sum.inl l))
  reg Φ := T.reg (U.down t T.out Φ) ∪ U.copies T.out Φ
  fail Φ := T.fail (U.down t T.out Φ)
  failFam L := (T.failFam L).compDisj (U.exFam t T.out)
  regFam o := (T.regFam o).compDisj (U.exFam t T.out) ∪
    univ.image fun y : U.frag.Loc =>
      ({Sum.inr (o, y)} : Finset ((G.compile T.out.circ).Loc ⊕ O × U.frag.Loc))
  locO o := (((T.locO o).biUnion (G.exRec T.out.circ)).map Function.Embedding.inl :
      Finset ((G.compile T.out.circ).Loc ⊕ O × U.frag.Loc)) ∪
    univ.image fun y => Sum.inr (o, y)
  belongs o q := Sum.elim (G.ownEnc T.out.circ (T.belongs o)) (fun x => x.1 = o)
    (q : (G.compile T.out.circ).Q ⊕ O × (G.B ⊕ U.UAnc))

/-- **A tower padded with waits** (Gottesman `arXiv:1310.2984v3`, l.95: a wait is a location):
the circuit with the wait `w` on the qubit `wq w` inserted after its owner `own w`
(`OutCirc.pad`); the tracking rule on the record of the original locations; the bad region and
the failure event of the image of the fault path under `Sum.elim id own`; the bad families pulled
back along that map (`BadFamily.pull`); the locations whose image is a location of the output
qubit; the same qubits. -/
noncomputable abbrev pad (T : WaitTower X) (W : Type) [Fintype W] [DecidableEq W]
    (own : W → T.out.circ.Loc) (wq : W → T.out.circ.Q) (key : W → ℕ) : WaitTower X where
  out := T.out.pad W own wq key
  fr r := T.fr (r ∘ Sum.inl)
  reg Φ' := T.reg (Φ'.image (Sum.elim id own))
  fail Φ' := T.fail (Φ'.image (Sum.elim id own))
  failFam L := (T.failFam L).pull (Sum.elim id own)
  regFam o := (T.regFam o).pull (Sum.elim id own)
  locO o := univ.filter fun b => Sum.elim id own b ∈ T.locO o
  belongs := T.belongs

/-- **The invariants of a tower** (Gottesman `arXiv:1310.2984v3`, Section 6, lines 449–502),
modulo a space `S` of Pauli errors of the output:

* the circuit is well formed, its output qubits are acted on and never measured, and outside the
  failure event no location of a fault path touches an output qubit outside the bad region;
* without faults there is no failure and the bad region is empty;
* unencoding is sound, and the residual of every `Z`-type input error lies in `S`;
* the failure event and the bad region are witnessed by members of the bad families;
* the bad family of an output qubit lies in its locations, which act on qubits that belong to
  it, and every qubit belongs to at most one output qubit. -/
structure IsSound (T : WaitTower X) (S : Submodule F2 (Symp O F2)) : Prop where
  /-- The circuit is well formed. -/
  wf : T.out.circ.frag.WellFormed
  /-- Every output qubit is acted on. -/
  out_mem : ∀ o, ∃ L, T.out.out o ∈ (T.out.circ.frag.op L).support
  /-- No output qubit is measured. -/
  not_meas : ∀ o L, T.out.out o ∈ (T.out.circ.frag.op L).support →
    ¬ (T.out.circ.frag.op L).kind.IsMeas
  /-- Outside the failure event no location of the fault path touches a good output qubit. -/
  out_notMem : ∀ Ψ o, ¬ T.fail Ψ → o ∉ T.reg Ψ → ∀ L ∈ Ψ,
    T.out.out o ∉ (T.out.circ.frag.op L).support
  /-- Without faults there is no failure. -/
  fail_empty : ¬ T.fail ∅
  /-- Without faults the bad region is empty. -/
  reg_empty : T.reg ∅ = ∅
  /-- Unencoding is sound. -/
  sound : IsUnencodingSound T.out T.fr T.reg T.fail S
  /-- The residual of every `Z`-type input error lies in `S`. -/
  stab : ∀ v : Symp T.out.circ.Q F2, Symp.x v = 0 → ∀ r, T.out.circ.frag.recLaw r ≠ 0 →
    T.out.stabTerm T.fr v r ∈ S
  /-- The failure event is witnessed by the bad family of a location of the base circuit. -/
  fail_witness : ∀ Φ, T.fail Φ → ∃ L, ¬ (T.failFam L).Avoiding Φ
  /-- An output qubit in the bad region is witnessed by its bad family. -/
  reg_witness : ∀ Φ o, o ∈ T.reg Φ → ¬ (T.regFam o).Avoiding Φ
  /-- The bad family of an output qubit lies in its locations. -/
  regFam_subset : ∀ o, ∀ f ∈ T.regFam o, f ⊆ T.locO o
  /-- An output qubit belongs to itself. -/
  belongs_out : ∀ o, T.belongs o (T.out.out o)
  /-- A qubit belongs to at most one output qubit. -/
  belongs_unique : ∀ o o' q, T.belongs o q → T.belongs o' q → o = o'
  /-- The locations of an output qubit act on qubits that belong to it. -/
  belongs_of_mem_locO : ∀ o x, x ∈ T.locO o → ∀ i,
    T.belongs o ((T.out.circ.frag.op x).qubit i)

variable {T : WaitTower X} {S : Submodule F2 (Symp O F2)}

/-- **The locations of distinct output qubits of a sound tower are disjoint.** -/
theorem IsSound.disjoint_locO (hT : T.IsSound S) {o o' : O} (h : o ≠ o') :
    Disjoint (T.locO o) (T.locO o') :=
  disjoint_left.2 fun x hx hx' => h (hT.belongs_unique o o' _
    (hT.belongs_of_mem_locO o x hx ⟨0, Kind.arity_pos _⟩)
    (hT.belongs_of_mem_locO o' x hx' ⟨0, Kind.arity_pos _⟩))

/-- **The unencoding gadget of a sound tower** (link 7 of the constant-overhead chain; Gottesman
`arXiv:1310.2984v3`, Section 6, lines 449–502): the output qubit `o` has the locations `locO o`
and the bad family `regFam o`. -/
def gadget (T : WaitTower X) (hT : T.IsSound S) : UnencodeGadget T.out.circ.Loc O where
  loc := T.locO
  bad := T.regFam
  bad_subset := hT.regFam_subset
  disjoint _ _ h := hT.disjoint_locO h

/-- The bad region of a sound tower lies in the bad region of its unencoding gadget. -/
theorem IsSound.reg_subset [Fintype O] (hT : T.IsSound S)
    (Φ : Finset T.out.circ.Loc) :
    T.reg Φ ⊆ (T.gadget hT).region Φ :=
  fun o ho => mem_filter.2 ⟨mem_univ _, hT.reg_witness Φ o ho⟩

/-- Without faults and with no tracking rule the residual is zero. -/
private theorem base_residual_zero (X : OutCirc Out O) (s : X.circ.Loc → F2) :
    X.residual (fun _ => 0) 0 s = 0 := by
  have h0 : X.circ.frag.outFrame 0 0 = 0 := by
    have h := X.circ.frag.outFrame_add 0 0 0 0
    rw [add_zero, add_zero] at h
    exact add_eq_left.mp h.symm
  simp [OutCirc.residual, h0]

/-- **The invariants hold for the base circuit** (Gottesman `arXiv:1310.2984v3`, Section 6,
lines 449–502), if it is well formed, acts on every output qubit and never measures one, and the
final error on its outputs of every `Z`-type input error lies in `S`. -/
theorem IsSound.base (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (h0 : ∀ v : Symp X.circ.Q F2, Symp.x v = 0 →
      Symp.comap X.out (X.circ.frag.outFrame v 0) ∈ S) :
    (WaitTower.base X).IsSound S where
  wf := hX
  out_mem := hXout
  not_meas := hmeas
  out_notMem _ _ hf _ L hL _ := hf ⟨L, hL⟩
  fail_empty := not_nonempty_empty
  reg_empty := rfl
  sound Φ F hF hfail s _ := by
    have hF0 : F = 0 := funext fun l => hF.1 l fun hl => hfail ⟨l, hl⟩
    subst hF0
    refine ⟨0, S.zero_mem, fun q hq => absurd ?_ hq⟩
    rw [base_residual_zero, add_zero, Pi.zero_apply]
  stab v hv _ _ := by
    simpa [OutCirc.stabTerm] using h0 v hv
  fail_witness _ := fun ⟨L, hL⟩ => ⟨L, (BadFamily.not_avoiding_iff _ _).2
    ⟨{L}, mem_singleton_self _, singleton_subset_iff.2 hL⟩⟩
  reg_witness _ _ h := absurd h (notMem_empty _)
  regFam_subset _ _ h := absurd h (notMem_empty _)
  belongs_out _ := rfl
  belongs_unique _ _ _ h h' := X.out.injective (h.symm.trans h')
  belongs_of_mem_locO _ _ h := absurd h (notMem_empty _)

/-- **The invariants pass to one step of unencoding** (Gottesman `arXiv:1310.2984v3`, Section 6,
lines 449–502; FGL `1808.03821`, Lemma 5; Aliferis–Gottesman–Preskill, `quant-ph/0504218`, §5 and
§9), for `t ≥ 1`, gadgets fault tolerant for `t` errors for a code of distance at least `2 t + 1`
with logical action `IsFrameLogical` and frame-aware rules, a decoding gadget with the certificate
`IsDecoding`, well-formed gadgets and decoding gadget, logical gadgets `H` with
`H.SupportedIn R Rec`, and the records of the decoding gadget on encoded inputs in `RU`
(`Unenc.SupportedIn`). Soundness is `IsUnencodingSound.step`; the residual of a `Z` error on an
ancilla of a copy is zero (`stabTerm_step_anc`) and that on another qubit lies in `S` by
soundness (`stabTerm_step_of_not_anc`). -/
theorem IsSound.step [Fintype O] [DecidableEq O] {U : G.Unenc} {t : ℕ}
    {V : Submodule F2 (Symp G.B F2)}
    {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
    {Tk : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
    {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
    {lx lz : Symp G.B F2 →ₗ[F2] F2} {R : (k : Kind) → Set ((G.gate k).Loc → F2)}
    {Rec : Set (G.ec.Loc → F2)} {trX trZ : (U.frag.Loc → F2) → F2}
    {RU : Set (U.frag.Loc → F2)} (hT : T.IsSound S) (ht : 1 ≤ t)
    (hFT : G.IsFT t V w Tk ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w Tk ideal lx lz) (htr : G.IsTracked R Rec)
    (hU : U.IsDecoding V t lx lz trX trZ RU) (hG : G.IsWellFormed) (hUW : U.IsWellFormed)
    (H : G.IsLogical) (hS : H.SupportedIn R Rec) (hUS : U.SupportedIn H RU) :
    (T.step U t trX trZ).IsSound S := by
  have hRU := hUS.mem_step hT.wf hT.out_mem hT.not_meas
  have hW : (U.step T.out).circ.frag.WellFormed :=
    U.wellFormed_step hG hUW hT.wf hT.out_mem hT.not_meas
  have hsound : IsUnencodingSound (U.step T.out)
      (fun r => U.frStep T.out trX trZ r + T.fr (G.decode T.out.circ fun l => r (Sum.inl l)))
      (fun Φ => T.reg (U.down t T.out Φ) ∪ U.copies T.out Φ)
      (fun Φ => T.fail (U.down t T.out Φ)) S :=
    hT.sound.step hFT hd hlog htr hU hT.wf (H.simRel hT.wf).sum_decode_recLaw
      (fun s hs => hS.recordsIdeal H hT.wf s hs) hT.not_meas hT.out_notMem hRU hT.stab
  have hfail : ∀ x, ¬ T.fail (U.down t T.out {Sum.inl x}) := fun x => by
    rw [down_singleton_inl t U ht]
    exact hT.fail_empty
  have hreg : ∀ x, T.reg (U.down t T.out {Sum.inl x}) ∪ U.copies T.out {Sum.inl x} = ∅ :=
    fun x => by rw [down_singleton_inl t U ht, copies_singleton_inl U, hT.reg_empty, empty_union]
  refine
    { wf := hW
      out_mem := fun o => ?_
      not_meas := not_isMeas_out_step U T.out hUW.out_not_meas
      out_notMem := fun Ψ o _ ho L hL hm => ?_
      fail_empty := fun h => hT.fail_empty (cast (congrArg T.fail (down_empty t U T.out)) h)
      reg_empty := (congrArg₂ (· ∪ ·) ((congrArg T.reg (down_empty t U T.out)).trans
        hT.reg_empty) (copies_empty U T.out)).trans (empty_union _)
      sound := hsound
      stab := fun v hv r hr => ?_
      fail_witness := fun Φ h => ?_
      reg_witness := fun Φ o h => ?_
      regFam_subset := fun o f hf => ?_
      belongs_out := fun o => ?_
      belongs_unique := fun o o' q h h' => ?_
      belongs_of_mem_locO := fun o x hx i => ?_ }
  · obtain ⟨y, hy⟩ := hUW.out_mem
    exact ⟨Sum.inr (o, y), mem_support_op_inr_iff.2 ⟨_, hy, rfl⟩⟩
  · rcases L with x | ⟨o', y⟩
    · obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hm
      exact Sum.inl_ne_inr (hi.trans (U.step_out T.out o))
    · by_cases h : o' = o
      · subst h
        refine ho (mem_union_right _ ?_)
        simp only [copies, mem_filter, mem_univ, true_and]
        exact ⟨y, hL⟩
      · exact U.copyEmb_notMem_support T.out h y (Sum.inr U.out) hm
  · refine OutCirc.stabTerm_mem_of_zAt _ (fun q r hr => ?_) hv hr
    by_cases hq : ∃ o a, q = U.copyEmb T.out o (Sum.inr a)
    · obtain ⟨o, a, rfl⟩ := hq
      rw [stabTerm_step_anc hU T.fr o a (hRU r hr o)]
      exact S.zero_mem
    · simp only [not_exists] at hq
      exact stabTerm_step_of_not_anc U hUW hW hsound hfail hreg hq hr
  · obtain ⟨L, hL⟩ := hT.fail_witness _ h
    exact ⟨L, not_avoiding_compDisj_exFam t hL⟩
  · rcases mem_union.1 h with h | h
    · obtain ⟨f, hf, hfΦ⟩ := (BadFamily.not_avoiding_iff _ _).1
        (not_avoiding_compDisj_exFam t (hT.reg_witness _ o h))
      exact (BadFamily.not_avoiding_iff _ _).2 ⟨f, mem_union_left _ hf, hfΦ⟩
    · simp only [copies, mem_filter] at h
      obtain ⟨y, hy⟩ := h.2
      exact (BadFamily.not_avoiding_iff _ _).2 ⟨_, mem_union_right _ (mem_image.2
        ⟨y, mem_univ _, rfl⟩), singleton_subset_iff.2 hy⟩
  · rcases mem_union.1 hf with hf | hf
    · refine BadFamily.subset_of_mem_compDisj (fun g hg x hx h hh => ?_) f hf
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hh
      intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_map.1 hz
      exact mem_union_left _ (mem_map_of_mem _ (mem_biUnion.2
        ⟨x, hT.regFam_subset o g hg hx, (mem_powersetCard.1 hk).1 hw⟩))
    · obtain ⟨y, -, rfl⟩ := mem_image.1 hf
      exact singleton_subset_iff.2 (mem_union_right _ (mem_image.2 ⟨y, mem_univ _, rfl⟩))
  · have h : (U.step T.out).out o = .inr (o, .inr U.out) := U.step_out _ o
    simp only [h]
    exact rfl
  · rcases q with ((⟨q, b⟩ | ⟨L, a | ⟨j, e⟩⟩) | ⟨o'', u⟩)
    · exact hT.belongs_unique o o' q h h'
    · exact hT.belongs_unique o o' _ (h ⟨0, Kind.arity_pos _⟩) (h' ⟨0, Kind.arity_pos _⟩)
    · obtain ⟨i, hi, h⟩ := h
      obtain ⟨i', hi', h'⟩ := h'
      obtain rfl : i = i' := Fin.ext (hi.trans hi'.symm)
      exact hT.belongs_unique o o' _ h h'
    · exact h.symm.trans h'
  · rcases mem_union.1 hx with hx | hx
    · obtain ⟨z, hz, rfl⟩ := mem_map.1 hx
      obtain ⟨L, hL, hzL⟩ := mem_biUnion.1 hz
      exact G.ownEnc_encOp (hT.belongs_of_mem_locO o L hL) hzL i
    · obtain ⟨y, -, rfl⟩ := mem_image.1 hx
      exact U.elim_ownEnc_copy _ (hT.belongs_out o) y i

/-- **The invariants pass to padding with waits** (Gottesman `arXiv:1310.2984v3`, l.95: a wait is
a location), when every wait acts on a qubit of its owner, no owner is a measurement and the
padded fragment is well formed: soundness by `IsUnencodingSound.pad`, the residuals of `Z`-type
input errors by `OutCirc.stabTerm_mem_pad`, the output hypotheses by `OutCirc.not_isMeas_pad` and
`OutCirc.out_notMem_pad`, and the witnesses by `BadFamily.avoiding_pull_iff`. A wait on a qubit
belongs to the output qubit its owner belongs to. -/
theorem IsSound.pad {W : Type} [Fintype W] [DecidableEq W] {own : W → T.out.circ.Loc}
    {wq : W → T.out.circ.Q} {key : W → ℕ} (hT : T.IsSound S)
    (hq : ∀ w, wq w ∈ (T.out.circ.frag.op (own w)).support)
    (hm : ∀ w, ¬ (T.out.circ.frag.op (own w)).kind.IsMeas)
    (hW : (T.out.pad W own wq key).circ.frag.WellFormed) :
    (T.pad W own wq key).IsSound S where
  wf := hW
  out_mem o := let ⟨L, hL⟩ := hT.out_mem o; ⟨.inl L, hL⟩
  not_meas := OutCirc.not_isMeas_pad hT.not_meas
  out_notMem := OutCirc.out_notMem_pad hq hT.out_notMem
  fail_empty h := hT.fail_empty (cast (congrArg T.fail (image_empty (Sum.elim id own))) h)
  reg_empty := (congrArg T.reg (image_empty (Sum.elim id own))).trans hT.reg_empty
  sound := hT.sound.pad hq hm
  stab := OutCirc.stabTerm_mem_pad hm hT.stab
  fail_witness Φ' h := by
    obtain ⟨L, hL⟩ := hT.fail_witness _ h
    exact ⟨L, fun h' => hL ((BadFamily.avoiding_pull_iff _ _ _).1 h')⟩
  reg_witness Φ' o h h' := hT.reg_witness _ o h ((BadFamily.avoiding_pull_iff _ _ _).1 h')
  regFam_subset o := BadFamily.subset_of_mem_pull _ (hT.regFam_subset o)
  belongs_out := hT.belongs_out
  belongs_unique := hT.belongs_unique
  belongs_of_mem_locO o x hx i := by
    rcases x with l | w
    · exact hT.belongs_of_mem_locO o l (mem_filter.1 hx).2 i
    · obtain ⟨j, -, hj⟩ := mem_map.1 (hq w)
      have h := hT.belongs_of_mem_locO o (own w) (mem_filter.1 hx).2 j
      rw [hj] at h
      exact h

/-! ### Counting -/

/-- **The bad family of a location of the base circuit is the location itself**: its enumerator
at the rate `p` is `p`. -/
theorem enumerator_failFam_base (X : OutCirc Out O) (L : X.circ.Loc) (p : ℝ) :
    ((WaitTower.base X).failFam L).enumerator (fun _ => p) = p := by
  simp [BadFamily.enumerator_singleton]

/-- **The base circuit has no bad family of an output qubit**: its enumerator is `0`. -/
theorem enumerator_regFam_base (X : OutCirc Out O) (o : O) (p : ℝ) :
    ((WaitTower.base X).regFam o).enumerator (fun _ => p) = 0 := by
  simp [BadFamily.enumerator]

/-- **One padded level of a tower, for a location of the base circuit** (Gottesman
`arXiv:1310.2984v3`, l.95: a wait is a location; l.573–597): if every fibre of `Sum.elim id own`
has at most `k` points, the bad family of `L` after one step of unencoding and padding has
enumerator at the rate `p` at most that of the tower at the rate `p levelRatioW k p`. -/
theorem enumerator_failFam_step_pad [Fintype O] [DecidableEq O] (T : WaitTower X)
    (U : G.Unenc) (t : ℕ) (trX trZ : (U.frag.Loc → F2) → F2) (W : Type) [Fintype W]
    [DecidableEq W] (own : W → (T.step U t trX trZ).out.circ.Loc)
    (wq : W → (T.step U t trX trZ).out.circ.Q) (key : W → ℕ) {k : ℕ}
    (hk : ∀ l, #(univ.filter fun b => Sum.elim id own b = l) ≤ k) (L : X.circ.Loc) {p : ℝ}
    (hp : 0 ≤ p) :
    (((T.step U t trX trZ).pad W own wq key).failFam L).enumerator (fun _ => p) ≤
      (T.failFam L).enumerator fun _ => p * G.levelRatioW t k p :=
  U.enumerator_pull_compDisj_exFam_le t T.out (T.failFam L) (Sum.elim id own) hk hp

/-- **One padded level of a tower, for an output qubit** (Gottesman `arXiv:1310.2984v3`, l.95:
a wait is a location; l.573–597): if every fibre of `Sum.elim id own` has at most `k` points, the
bad family of `o` after one step of unencoding and padding has enumerator at the rate `p` at
most that of the tower at the rate `p levelRatioW k p`, plus `|U| k p` for the copy of the
decoding gadget of `o`. -/
theorem enumerator_regFam_step_pad [Fintype O] [DecidableEq O] (T : WaitTower X)
    (U : G.Unenc) (t : ℕ) (trX trZ : (U.frag.Loc → F2) → F2) (W : Type) [Fintype W]
    [DecidableEq W] (own : W → (T.step U t trX trZ).out.circ.Loc)
    (wq : W → (T.step U t trX trZ).out.circ.Q) (key : W → ℕ) {k : ℕ}
    (hk : ∀ l, #(univ.filter fun b => Sum.elim id own b = l) ≤ k) (o : O) {p : ℝ}
    (hp : 0 ≤ p) :
    (((T.step U t trX trZ).pad W own wq key).regFam o).enumerator (fun _ => p) ≤
      (T.regFam o).enumerator (fun _ => p * G.levelRatioW t k p) +
        Fintype.card U.frag.Loc * k * p :=
  U.enumerator_pull_union_copy_le t T.out (T.regFam o) o (Sum.elim id own) hk hp

/-- **The failure probability of a sound tower** (Gottesman `arXiv:1310.2984v3`, Theorem 14.6
with eq. (14.49); l.573–597): under fault paths with a local stochastic law of rate `p` on a
finite probability space, if the bad family of every location of the base circuit has enumerator
at most `b` at the rate `p`, the failure event has probability at most `|X| b`, `|X|` the number
of locations of the base circuit. -/
theorem IsSound.prob_fail_le (hT : T.IsSound S) [DecidablePred T.fail] {Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) {F : Ω → Finset T.out.circ.Loc} {p : ℝ} (hp : 0 ≤ p)
    (hF : SmallSetFlip.IsLocalStochasticSet w F p) {b : ℝ}
    (hb : ∀ L, (T.failFam L).enumerator (fun _ => p) ≤ b) :
    ∑ ω with T.fail (F ω), w ω ≤ Fintype.card X.circ.Loc * b := by
  classical
  set 𝒮 : BadFamily T.out.circ.Loc := univ.biUnion T.failFam
  calc ∑ ω with T.fail (F ω), w ω
      ≤ ∑ ω ∈ 𝒮.biUnion (fun f => univ.filter fun ω => f ⊆ F ω), w ω := by
        refine sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_) fun ω _ _ => hw0 ω
        obtain ⟨L, hL⟩ := hT.fail_witness (F ω) (mem_filter.1 hω).2
        obtain ⟨f, hf, hfF⟩ := (BadFamily.not_avoiding_iff _ _).1 hL
        exact mem_biUnion.2 ⟨f, mem_biUnion.2 ⟨L, mem_univ _, hf⟩,
          mem_filter.2 ⟨mem_univ _, hfF⟩⟩
    _ ≤ ∑ f ∈ 𝒮, ∑ ω with f ⊆ F ω, w ω := sum_biUnion_le_sum_of_nonneg _ _ _ hw0
    _ ≤ ∑ f ∈ 𝒮, ∏ _ ∈ f, p := sum_le_sum fun f _ => by rw [prod_const]; exact hF f
    _ ≤ ∑ L, (T.failFam L).enumerator fun _ => p :=
        BadFamily.enumerator_biUnion_le _ _ fun _ => hp
    _ ≤ ∑ _L : X.circ.Loc, b := sum_le_sum fun L _ => hb L
    _ = Fintype.card X.circ.Loc * b := by rw [sum_const, card_univ, nsmul_eq_mul]

end WaitTower

end Bundle

end Gadgets.Unenc

end FTQCLean.Tower
