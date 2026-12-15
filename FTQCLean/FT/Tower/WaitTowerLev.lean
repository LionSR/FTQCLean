/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.WaitTower
import FTQCLean.FT.Tower.SchedCompile
import FTQCLean.FT.Tower.UnencodePreparesStep
import FTQCLean.FT.Tower.UnencodeSize

/-!
# The wait-complete tower of preparation and unencoding

In Gottesman's model a wait is a location, faulty like every other one (`arXiv:1310.2984v3`,
l.95), and every qubit is exposed to the noise of a storage step at each time step at which no
other location acts on it; the error rate entering an error correction cycle includes the faults
of those steps (l.573–597). This file builds the tower of preparation and unencoding in which
every idle time step of a live qubit is a wait location, by the recursion "compile one level,
then complete with waits":

* level `0` is the base circuit `X` completed with waits along its sequential schedule
  (`Gadgets.Unenc.wcBase`), with the bookkeeping of `WaitTower.base`;
* level `n + 1` takes the tower of level `n` with its schedule `σ`, applies one step of
  unencoding (`WaitTower.step`), schedules it by `Frag.Sched.step U σ D hD` (the rectangles of
  one time step of `σ` in one window of `D` time steps, the copies of the decoding gadget after
  the last window), and inserts a wait at every idle slot of that schedule, owned by the last
  location on its qubit (`WaitTower.pad`); the new schedule is that of the wait completion.

The state of a level is the tower together with a schedule of its circuit
(`Gadgets.Unenc.levWS`), and every schedule of the recursion is wait complete for the outputs
(`Gadgets.Unenc.isWaitLevel_levWS`). Under the hypothesis that error correction touches every
qubit of its block and `|U| ≤ D`, every location owns, with itself, at most `k = 4 D` locations
of the completed circuit (`Frag.Sched.card_fibre_wc_step_le`), a constant of the gadgets. Each
level therefore multiplies the rate by `k` before the extended rectangles act: the rate ratio of
one level is `levelRatioW t k p = k C(A, t + 1) (k p) ^ t`, `A = G.exRecBound`, and the threshold
is where `levelRatioW t k p ≤ 1/2`; for `t = 1` this is the threshold without waits divided by
`k²`.

## Main definitions

* `FTQCLean.Tower.Gadgets.Unenc.wcBase`: the base circuit completed with waits.
* `FTQCLean.Tower.Gadgets.Unenc.levStepW`: one level, compile and complete with waits.
* `FTQCLean.Tower.Gadgets.Unenc.levWS`, `levW`, `schedW`: the levels with their schedules.
* `FTQCLean.Tower.Gadgets.Unenc.IsWaitLevel`: well-formedness, the output hypotheses and wait
  completeness of a level.

## Main statements

* `FTQCLean.Tower.Gadgets.Unenc.isSound_levW`: the invariants of `WaitTower.IsSound`.
* `FTQCLean.Tower.Gadgets.Unenc.enumerator_failFam_levW_le`,
  `FTQCLean.Tower.Gadgets.Unenc.enumerator_regFam_levW_le_two_mul`: the enumerators of the bad
  families, `p levelRatioW ^ (2 ^ n - 1)` and `2 |U| k p`.
* `FTQCLean.Tower.Gadgets.Unenc.prob_fail_levW_le`,
  `FTQCLean.Tower.Gadgets.Unenc.isLocalStochasticSet_region_levW`: the failure probability and
  the bad region under a local stochastic law.
* `FTQCLean.Tower.Gadgets.Unenc.prepares_levW`: every level prepares the state of the base.
* `FTQCLean.Tower.Gadgets.Unenc.card_levW_le`, `FTQCLean.Tower.Gadgets.Unenc.card_wcBase_loc_le`,
  `FTQCLean.Tower.Gadgets.Unenc.depth_schedW_le`: sizes and depth.

**Scope restriction (unencoding semantics):** the hypotheses of soundness of unencoding are
those recorded in `docs/paper-gaps/gottesman_unencoding.tex`, as for `WaitTower.IsSound.step`.
The schedule is a convention recorded in `FT/Tower/Sched.lean`: the semantics of a fragment is
sequential, and the schedule is sequential inside a rectangle and a copy of the decoding gadget.
-/

open Finset SmallSetFlip PauliFrame CircuitMemory

namespace FTQCLean.Tower

namespace Gadgets.Unenc

variable {G : Gadgets} {Out O : Type} [Fintype O] [DecidableEq O]

/-! ### The recursion -/

/-- **The base circuit completed with waits** (Gottesman `arXiv:1310.2984v3`, l.95: a wait is a
location): `X` with a wait at every idle slot of its sequential schedule, for its output qubits
(`Frag.Sched.wc`). -/
noncomputable abbrev wcBase (X : OutCirc Out O) : OutCirc Out O :=
  X.pad ((Frag.Sched.seq X.circ.frag).Wait (univ.map X.out))
    (Frag.Sched.seq X.circ.frag).own (Frag.Sched.seq X.circ.frag).wq
    (Frag.Sched.seq X.circ.frag).wt

variable (U : G.Unenc) (t : ℕ) (trX trZ : (U.frag.Loc → F2) → F2) (D : ℕ)
  (hD : G.rectBound ≤ D)

/-- **One level of the wait-complete tower** (Gottesman `arXiv:1310.2984v3`, l.95 and
l.573–597): from a tower with a schedule `σ` of its circuit, one step of unencoding scheduled by
`σ.step U D hD`, completed with a wait at every idle slot of that schedule for the outputs of the
step; the schedule of the completion. -/
noncomputable def levStepW {Xb : OutCirc Out O}
    (p : Σ T : WaitTower Xb, T.out.circ.frag.Sched) :
    Σ T : WaitTower Xb, T.out.circ.frag.Sched :=
  ⟨(p.1.step U t trX trZ).pad ((p.2.step U D hD).Wait (univ.map (U.step p.1.out).out))
      (p.2.step U D hD).own (p.2.step U D hD).wq (p.2.step U D hD).wt,
    (p.2.step U D hD).wcSched (univ.map (U.step p.1.out).out)⟩

/-- **The levels of the wait-complete tower with their schedules**: level `0` is the bookkeeping
of the base `wcBase X` with the completed sequential schedule, and level `n + 1` is one level
(`levStepW`) of level `n`. -/
noncomputable def levWS (X : OutCirc Out O) :
    ℕ → Σ T : WaitTower (wcBase X), T.out.circ.frag.Sched
  | 0 => ⟨WaitTower.base (wcBase X),
      (Frag.Sched.seq X.circ.frag).wcSched (univ.map X.out)⟩
  | n + 1 => U.levStepW t trX trZ D hD (levWS X n)

/-- **The wait-complete tower of level `n`** (Gottesman `arXiv:1310.2984v3`, l.95, Section 6,
lines 449–502). -/
noncomputable abbrev levW (X : OutCirc Out O) (n : ℕ) : WaitTower (wcBase X) :=
  (U.levWS t trX trZ D hD X n).1

/-- The schedule of the wait-complete tower of level `n`. -/
noncomputable abbrev schedW (X : OutCirc Out O) (n : ℕ) :
    (U.levW t trX trZ D hD X n).out.circ.frag.Sched :=
  (U.levWS t trX trZ D hD X n).2

/-- The level `n + 1` is one step of unencoding of level `n`, padded with the waits of the step
schedule. -/
theorem levW_succ (X : OutCirc Out O) (n : ℕ) :
    U.levW t trX trZ D hD X (n + 1) =
      ((U.levW t trX trZ D hD X n).step U t trX trZ).pad
        (((U.schedW t trX trZ D hD X n).step U D hD).Wait
          (univ.map (U.step (U.levW t trX trZ D hD X n).out).out))
        ((U.schedW t trX trZ D hD X n).step U D hD).own
        ((U.schedW t trX trZ D hD X n).step U D hD).wq
        ((U.schedW t trX trZ D hD X n).step U D hD).wt := rfl

/-! ### Well-formedness and wait completeness -/

/-- **A level fit for the next one**: the circuit is well formed, acts on every output qubit and
never measures one, and the schedule is wait complete for the outputs. -/
structure IsWaitLevel {Xb : OutCirc Out O} (p : Σ T : WaitTower Xb, T.out.circ.frag.Sched) :
    Prop where
  /-- The circuit is well formed. -/
  wf : p.1.out.circ.frag.WellFormed
  /-- Every output qubit is acted on. -/
  out_mem : ∀ o, ∃ L, p.1.out.out o ∈ (p.1.out.circ.frag.op L).support
  /-- No output qubit is measured. -/
  not_meas : ∀ o L, p.1.out.out o ∈ (p.1.out.circ.frag.op L).support →
    ¬ (p.1.out.circ.frag.op L).kind.IsMeas
  /-- The schedule is wait complete for the outputs. -/
  waitComplete : p.2.IsWaitComplete (univ.map p.1.out.out)

variable {U t trX trZ D hD}

omit [DecidableEq O] in
/-- The outputs of a circuit are never measured, as a statement on the set of output qubits. -/
private theorem not_isMeas_of_mem_map {Y : OutCirc Out O}
    (h : ∀ o L, Y.out o ∈ (Y.circ.frag.op L).support → ¬ (Y.circ.frag.op L).kind.IsMeas) :
    ∀ q ∈ univ.map Y.out, ∀ L, q ∈ (Y.circ.frag.op L).support →
      ¬ (Y.circ.frag.op L).kind.IsMeas := fun q hq L hL => by
  obtain ⟨o, -, rfl⟩ := mem_map.1 hq
  exact h o L hL

/-- **One level keeps a level fit** (Gottesman, Definition 10.1), for well-formed gadgets and
decoding gadget: one step of unencoding is well formed with outputs acted on and never measured
(`Gadgets.Unenc.wellFormed_step`, `Gadgets.Unenc.not_isMeas_out_step`), and so is its wait
completion (`Frag.Sched.wellFormed_wc`), which is wait complete (`Frag.Sched.isWaitComplete_wc`).
-/
theorem IsWaitLevel.levStepW (hG : G.IsWellFormed) (hUW : U.IsWellFormed) {Xb : OutCirc Out O}
    {p : Σ T : WaitTower Xb, T.out.circ.frag.Sched} (h : IsWaitLevel p) :
    IsWaitLevel (U.levStepW t trX trZ D hD p) := by
  have hW := U.wellFormed_step hG hUW h.wf h.out_mem h.not_meas
  have hm := not_isMeas_out_step U p.1.out hUW.out_not_meas
  exact
    { wf := (p.2.step U D hD).wellFormed_wc _ hW (not_isMeas_of_mem_map hm)
      out_mem := fun o => by
        obtain ⟨y, hy⟩ := hUW.out_mem
        exact ⟨.inl (Sum.inr (o, y)), mem_support_op_inr_iff.2 ⟨_, hy, rfl⟩⟩
      not_meas := OutCirc.not_isMeas_pad hm
      waitComplete := (p.2.step U D hD).isWaitComplete_wc _ }

variable (U t trX trZ D hD) in
/-- **Every level of the wait-complete tower is fit** for well-formed gadgets and decoding
gadget, if `X` is well formed, acts on every output qubit and never measures one. -/
theorem isWaitLevel_levWS (hG : G.IsWellFormed) (hUW : U.IsWellFormed) {X : OutCirc Out O}
    (hX : X.circ.frag.WellFormed) (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas) :
    ∀ n, IsWaitLevel (U.levWS t trX trZ D hD X n)
  | 0 =>
    { wf := (Frag.Sched.seq X.circ.frag).wellFormed_wc _ hX (not_isMeas_of_mem_map hmeas)
      out_mem := fun o => let ⟨L, hL⟩ := hXout o; ⟨.inl L, hL⟩
      not_meas := OutCirc.not_isMeas_pad hmeas
      waitComplete := (Frag.Sched.seq X.circ.frag).isWaitComplete_wc _ }
  | n + 1 => (isWaitLevel_levWS hG hUW hX hXout hmeas n).levStepW hG hUW

/-- **The fibres of one level** (Gottesman `arXiv:1310.2984v3`, l.95 and l.585–597): every
location of one step of unencoding of a fit level owns, with itself, at most `4 D` locations of
its wait completion, when error correction touches every qubit of its block and `|U| ≤ D`
(`Frag.Sched.card_fibre_wc_step_le`). -/
theorem IsWaitLevel.card_fibre_le (hU : Fintype.card U.frag.Loc ≤ D)
    (hec : ∀ b, ∃ e, (Sum.inl b : G.B ⊕ G.EAnc) ∈ (G.ec.op e).support) {Xb : OutCirc Out O}
    {p : Σ T : WaitTower Xb, T.out.circ.frag.Sched} (h : IsWaitLevel p)
    (l : (U.step p.1.out).circ.frag.Loc) :
    #{x | Sum.elim id ((p.2.step U D hD).own (out := univ.map (U.step p.1.out).out)) x = l} ≤
      4 * D :=
  Frag.Sched.card_fibre_wc_step_le (hD := hD) hU hec h.waitComplete h.wf h.not_meas l

/-! ### Soundness -/

omit [DecidableEq O] in
/-- `Z`-type input errors of the base completed with waits: their final error on the outputs is
that in `X`, since without faults the waits change nothing (`Frag.outFrame_padAfter`). -/
private theorem comap_outFrame_wcBase (X : OutCirc Out O) (v : Symp X.circ.Q F2) :
    Symp.comap (wcBase X).out ((wcBase X).circ.frag.outFrame v 0) =
      Symp.comap X.out (X.circ.frag.outFrame v 0) := by
  have h0 : X.circ.frag.absorb ((Frag.Sched.seq X.circ.frag).Wait (univ.map X.out))
      (Frag.Sched.seq X.circ.frag).own 0 = 0 := funext fun l => by simp [Frag.absorb]
  simp only [Frag.outFrame_padAfter, h0]

variable (U t trX trZ D hD) in
/-- **The wait-complete tower is sound at every level** (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 449–502, l.95), under the hypotheses of `WaitTower.IsSound.step` on the gadgets
and the decoding gadget (`t ≥ 1`), if `X` is well formed, acts on every output qubit and never
measures one, and the final error on its outputs of every `Z`-type input error lies in `S`: by
`WaitTower.IsSound.base` at level `0`, then `WaitTower.IsSound.step` and `WaitTower.IsSound.pad`
with the owners of the wait completion. -/
theorem isSound_levW {V : Submodule F2 (Symp G.B F2)}
    {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
    {Tk : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
    {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
    {lx lz : Symp G.B F2 →ₗ[F2] F2} {R : (k : Kind) → Set ((G.gate k).Loc → F2)}
    {Rec : Set (G.ec.Loc → F2)} {RU : Set (U.frag.Loc → F2)} (ht : 1 ≤ t)
    (hFT : G.IsFT t V w Tk ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w Tk ideal lx lz) (htr : G.IsTracked R Rec)
    (hU : U.IsDecoding V t lx lz trX trZ RU) (hG : G.IsWellFormed) (hUW : U.IsWellFormed)
    (H : G.IsLogical) (hS : H.SupportedIn R Rec) (hUS : U.SupportedIn H RU)
    {X : OutCirc Out O} (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    {S : Submodule F2 (Symp O F2)}
    (h0 : ∀ v : Symp X.circ.Q F2, Symp.x v = 0 →
      Symp.comap X.out (X.circ.frag.outFrame v 0) ∈ S) :
    ∀ n, (U.levW t trX trZ D hD X n).IsSound S
  | 0 => by
    have h := isWaitLevel_levWS U t trX trZ D hD hG hUW hX hXout hmeas 0
    exact WaitTower.IsSound.base h.wf h.out_mem h.not_meas fun v hv => by
      rw [comap_outFrame_wcBase]
      exact h0 v hv
  | n + 1 => by
    have hT := (isSound_levW ht hFT hd hlog htr hU hG hUW H hS hUS hX hXout hmeas h0 n).step
      ht hFT hd hlog htr hU hG hUW H hS hUS
    have hm := not_isMeas_out_step U (U.levW t trX trZ D hD X n).out hUW.out_not_meas
    exact hT.pad (Frag.Sched.wq_mem_support_own)
      (Frag.Sched.own_not_isMeas hT.wf (not_isMeas_of_mem_map hm))
      ((isWaitLevel_levWS U t trX trZ D hD hG hUW hX hXout hmeas (n + 1)).wf)

/-! ### Counting -/

variable (U t trX trZ D hD) in
/-- **The doubly exponential bound for the wait-complete tower** (Gottesman
`arXiv:1310.2984v3`, l.95 and l.573–597): for `t ≥ 1`, the bad family of a location `L` of the
base `wcBase X` at level `n` has enumerator at most `p levelRatioW t (4 D) p ^ (2 ^ n - 1)` at the
rate `p`, when `levelRatioW t (4 D) p ≤ 1`; each level multiplies the rate by at most `4 D`
(`IsWaitLevel.card_fibre_le`) before its extended rectangles act. -/
theorem enumerator_failFam_levW_le (ht : 1 ≤ t) (hG : G.IsWellFormed) (hUW : U.IsWellFormed)
    (hU : Fintype.card U.frag.Loc ≤ D)
    (hec : ∀ b, ∃ e, (Sum.inl b : G.B ⊕ G.EAnc) ∈ (G.ec.op e).support) {X : OutCirc Out O}
    (hX : X.circ.frag.WellFormed) (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ) (L : (wcBase X).circ.Loc) {p : ℝ} (hp : 0 ≤ p)
    (hc : G.levelRatioW t (4 * D) p ≤ 1) :
    ((U.levW t trX trZ D hD X n).failFam L).enumerator (fun _ => p) ≤
      p * G.levelRatioW t (4 * D) p ^ (2 ^ n - 1) :=
  le_mul_pow_of_le_comp (E := fun n p => ((U.levW t trX trZ D hD X n).failFam L).enumerator
      fun _ => p) (fun _ hp => G.levelRatioW_nonneg t _ hp)
    (fun _ hp hc => G.levelRatioW_mul_le t ht _ hp hc)
    (fun p _ => le_of_eq (WaitTower.enumerator_failFam_base _ L p))
    (fun n _ hp => WaitTower.enumerator_failFam_step_pad _ U t trX trZ _ _ _ _
      ((isWaitLevel_levWS U t trX trZ D hD hG hUW hX hXout hmeas n).card_fibre_le hU hec) L hp)
    n hp hc

variable (U t trX trZ D hD) in
/-- **The bad family of every output qubit of the wait-complete tower has enumerator at most
`2 |U| (4 D) p`** at the rate `p`, at every level `n`, when `levelRatioW t (4 D) p ≤ 1/2`
(Gottesman `arXiv:1310.2984v3`, l.95 and l.573–597; Section 6, line 455: the error rate per
physical qubit of the unencoded block is a constant times `p`). -/
theorem enumerator_regFam_levW_le_two_mul (ht : 1 ≤ t) (hG : G.IsWellFormed)
    (hUW : U.IsWellFormed) (hU : Fintype.card U.frag.Loc ≤ D)
    (hec : ∀ b, ∃ e, (Sum.inl b : G.B ⊕ G.EAnc) ∈ (G.ec.op e).support) {X : OutCirc Out O}
    (hX : X.circ.frag.WellFormed) (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ) (o : O) {p : ℝ} (hp : 0 ≤ p) (hc : G.levelRatioW t (4 * D) p ≤ 1 / 2) :
    ((U.levW t trX trZ D hD X n).regFam o).enumerator (fun _ => p) ≤
      2 * (Fintype.card U.frag.Loc * (4 * D : ℕ)) * p :=
  le_two_mul_of_le_comp_add (R := fun n p => ((U.levW t trX trZ D hD X n).regFam o).enumerator
      fun _ => p) (by positivity) (fun _ hp => G.levelRatioW_nonneg t _ hp)
    (fun _ hp hc => G.levelRatioW_mul_le t ht _ hp hc)
    (fun p _ => le_of_eq (WaitTower.enumerator_regFam_base _ o p))
    (fun n _ hp => WaitTower.enumerator_regFam_step_pad _ U t trX trZ _ _ _ _
      ((isWaitLevel_levWS U t trX trZ D hD hG hUW hX hXout hmeas n).card_fibre_le hU hec) o hp)
    n hp hc

variable (U t trX trZ D hD) in
/-- **The failure probability of the wait-complete tower** (Gottesman `arXiv:1310.2984v3`,
Theorem 14.6 with eq. (14.49); l.95 and l.573–597): under fault paths with a local stochastic law
of rate `p` on a finite probability space, for `t ≥ 1` and `levelRatioW t (4 D) p ≤ 1`, the
failure event of a sound level `n` has probability at most
`|wcBase X| p levelRatioW t (4 D) p ^ (2 ^ n - 1)`, `|wcBase X|` the number of locations of the
base completed with waits. -/
theorem prob_fail_levW_le (ht : 1 ≤ t) (hG : G.IsWellFormed) (hUW : U.IsWellFormed)
    (hU : Fintype.card U.frag.Loc ≤ D)
    (hec : ∀ b, ∃ e, (Sum.inl b : G.B ⊕ G.EAnc) ∈ (G.ec.op e).support) {X : OutCirc Out O}
    (hX : X.circ.frag.WellFormed) (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ) {S : Submodule F2 (Symp O F2)} (hT : (U.levW t trX trZ D hD X n).IsSound S)
    [DecidablePred (U.levW t trX trZ D hD X n).fail] {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) {F : Ω → Finset (U.levW t trX trZ D hD X n).out.circ.Loc} {p : ℝ}
    (hp : 0 ≤ p) (hF : IsLocalStochasticSet w F p) (hc : G.levelRatioW t (4 * D) p ≤ 1) :
    ∑ ω with (U.levW t trX trZ D hD X n).fail (F ω), w ω ≤
      Fintype.card (wcBase X).circ.Loc * (p * G.levelRatioW t (4 * D) p ^ (2 ^ n - 1)) :=
  hT.prob_fail_le hw0 hp hF fun L =>
    enumerator_failFam_levW_le U t trX trZ D hD ht hG hUW hU hec hX hXout hmeas n L hp hc

variable (U t trX trZ D hD) in
/-- **The bad region of the wait-complete tower is local stochastic of rate `2 |U| (4 D) p`**
(Gottesman `arXiv:1310.2984v3`, Section 7, line 573: local stochastic noise on the unencoded
block; l.95), at every level of a sound tower, under fault paths with a local stochastic law of
rate `p` on a finite probability space, for `t ≥ 1` and `levelRatioW t (4 D) p ≤ 1/2`. -/
theorem isLocalStochasticSet_region_levW (ht : 1 ≤ t) (hG : G.IsWellFormed)
    (hUW : U.IsWellFormed) (hU : Fintype.card U.frag.Loc ≤ D)
    (hec : ∀ b, ∃ e, (Sum.inl b : G.B ⊕ G.EAnc) ∈ (G.ec.op e).support) {X : OutCirc Out O}
    (hX : X.circ.frag.WellFormed) (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ) {S : Submodule F2 (Symp O F2)} (hT : (U.levW t trX trZ D hD X n).IsSound S)
    {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    {F : Ω → Finset (U.levW t trX trZ D hD X n).out.circ.Loc} {p : ℝ} (hp : 0 ≤ p)
    (hF : IsLocalStochasticSet w F p) (hc : G.levelRatioW t (4 * D) p ≤ 1 / 2) :
    IsLocalStochasticSet w (fun ω => ((U.levW t trX trZ D hD X n).gadget hT).region (F ω))
      (2 * (Fintype.card U.frag.Loc * (4 * D : ℕ)) * p) :=
  ((U.levW t trX trZ D hD X n).gadget hT).isLocalStochasticSet_region hw0 hp hF fun o =>
    enumerator_regFam_levW_le_two_mul U t trX trZ D hD ht hG hUW hU hec hX hXout hmeas n o hp hc

/-! ### Preparation -/

variable (U t trX trZ D hD) in
/-- **Every level of the wait-complete tower prepares the state of the base** (Gottesman,
`arXiv:1310.2984v3`, Section 6, lines 449–502 and Figure `fig:FTprep`; l.95: a wait is the
identity): if `X` prepares `ρ` without tracking, every level prepares `ρ` with the tracking rule
of the tower, by `Gadgets.Unenc.prepares_step` and `OutCirc.Prepares.pad`. -/
theorem prepares_levW (H : G.IsLogical) (hUl : U.IsLogicalDecoding H trX trZ)
    (hG : G.IsWellFormed) (hUW : U.IsWellFormed) {X : OutCirc Out O}
    (hX : X.circ.frag.WellFormed) (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    {ρ : Matrix (O → F2) (O → F2) ℂ} (h0 : X.Prepares 0 ρ) :
    ∀ n, (U.levW t trX trZ D hD X n).out.Prepares (U.levW t trX trZ D hD X n).fr ρ
  | 0 => by
    have h := OutCirc.Prepares.pad (Y := X)
      (W := (Frag.Sched.seq X.circ.frag).Wait (univ.map X.out))
      (own := (Frag.Sched.seq X.circ.frag).own) (wq := (Frag.Sched.seq X.circ.frag).wq)
      (key := (Frag.Sched.seq X.circ.frag).wt) (fr := 0) h0
    exact h
  | n + 1 => by
    have h := isWaitLevel_levWS U t trX trZ D hD hG hUW hX hXout hmeas n
    have h1 := prepares_step H hUl h.wf h.out_mem h.not_meas
      (prepares_levW H hUl hG hUW hX hXout hmeas h0 n)
    have h2 := OutCirc.Prepares.pad
      (W := ((U.schedW t trX trZ D hD X n).step U D hD).Wait
        (univ.map (U.step (U.levW t trX trZ D hD X n).out).out))
      (own := ((U.schedW t trX trZ D hD X n).step U D hD).own)
      (wq := ((U.schedW t trX trZ D hD X n).step U D hD).wq)
      (key := ((U.schedW t trX trZ D hD X n).step U D hD).wt) h1
    exact h2

/-! ### Sizes and depth -/

/-- The sequential schedule has depth at most the number of locations. -/
private theorem depth_seq_le {Q : Type} [DecidableEq Q] (P : Frag Q) :
    (Frag.Sched.seq P).depth ≤ Fintype.card P.Loc := by
  refine Finset.sup_le fun l _ => Nat.succ_le_of_lt ((P.step l).isLt.trans_le ?_)
  exact P.length_flat ▸ P.nodup.length_le_card

omit [DecidableEq O] in
/-- **The locations of the base completed with waits**: at most `|Q| |Loc| + |Loc|`, since the
sequential schedule has depth at most `|Loc|` and every idle slot is a pair of a qubit and a time
step. -/
theorem card_wcBase_loc_le (X : OutCirc Out O) :
    Fintype.card (wcBase X).circ.Loc ≤
      Fintype.card X.circ.Q * Fintype.card X.circ.Loc + Fintype.card X.circ.Loc := by
  set σ := Frag.Sched.seq X.circ.frag
  have hd : σ.depth ≤ Fintype.card X.circ.Loc := depth_seq_le X.circ.frag
  have hW : Fintype.card (σ.Wait (univ.map X.out)) ≤
      Fintype.card X.circ.Q * Fintype.card X.circ.Loc := by
    rw [Fintype.card_coe]
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ hd
  have e : Fintype.card (wcBase X).circ.Loc =
      Fintype.card (X.circ.Loc ⊕ σ.Wait (univ.map X.out)) :=
    Fintype.card_congr (Equiv.refl _)
  rw [e, Fintype.card_sum]
  omega

/-- **One level multiplies the qubits plus the locations by at most `k sizeConst`**, if every
fibre of the owner map has at most `k ≥ 1` points: padding keeps the qubits and multiplies the
locations by at most `k`. -/
theorem card_levStepW_le {Xb : OutCirc Out O} (p : Σ T : WaitTower Xb, T.out.circ.frag.Sched)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hk : ∀ l, #{x | Sum.elim id
      ((p.2.step U D hD).own (out := univ.map (U.step p.1.out).out)) x = l} ≤ k) :
    Fintype.card (U.levStepW t trX trZ D hD p).1.out.circ.Q +
        Fintype.card (U.levStepW t trX trZ D hD p).1.out.circ.Loc ≤
      k * U.sizeConst * (Fintype.card p.1.out.circ.Q + Fintype.card p.1.out.circ.Loc) := by
  have hL : Fintype.card (U.levStepW t trX trZ D hD p).1.out.circ.Loc ≤
      k * Fintype.card (U.step p.1.out).circ.Loc := by
    refine (card_le_mul_card_image (univ : Finset (U.levStepW t trX trZ D hD p).1.out.circ.Loc)
      k fun l _ => hk l).trans (Nat.mul_le_mul_left _ (card_le_univ _))
  have hQ : Fintype.card (U.levStepW t trX trZ D hD p).1.out.circ.Q =
      Fintype.card (U.step p.1.out).circ.Q := rfl
  have hs := U.card_step_le p.1.out
  calc _ ≤ k * (Fintype.card (U.step p.1.out).circ.Q +
          Fintype.card (U.step p.1.out).circ.Loc) := by
        rw [hQ, mul_add]
        exact add_le_add (Nat.le_mul_of_pos_left _ hk1) hL
    _ ≤ k * (U.sizeConst * (Fintype.card p.1.out.circ.Q + Fintype.card p.1.out.circ.Loc)) :=
        Nat.mul_le_mul_left _ hs
    _ = _ := by ring

variable (U t trX trZ D hD) in
/-- **The size of the wait-complete tower**: at level `n` the qubits plus the locations are at
most `(|Q| + |Loc|) (4 D sizeConst) ^ n`, `|Q| + |Loc|` those of the base completed with waits
(`card_wcBase_loc_le`), when error correction touches every qubit of its block and `|U| ≤ D`. -/
theorem card_levW_le (hG : G.IsWellFormed) (hUW : U.IsWellFormed)
    (hU : Fintype.card U.frag.Loc ≤ D)
    (hec : ∀ b, ∃ e, (Sum.inl b : G.B ⊕ G.EAnc) ∈ (G.ec.op e).support) {X : OutCirc Out O}
    (hX : X.circ.frag.WellFormed) (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ) :
    Fintype.card (U.levW t trX trZ D hD X n).out.circ.Q +
        Fintype.card (U.levW t trX trZ D hD X n).out.circ.Loc ≤
      (Fintype.card (wcBase X).circ.Q + Fintype.card (wcBase X).circ.Loc) *
        (4 * D * U.sizeConst) ^ n := by
  have hD1 : 1 ≤ 4 * D := by
    obtain ⟨y, -⟩ := hUW.out_mem
    have := Fintype.card_pos_iff.2 ⟨y⟩
    omega
  induction n with
  | zero => rw [pow_zero, mul_one]; exact le_rfl
  | succ n ih =>
    calc _ ≤ 4 * D * U.sizeConst * (Fintype.card (U.levW t trX trZ D hD X n).out.circ.Q +
          Fintype.card (U.levW t trX trZ D hD X n).out.circ.Loc) :=
          card_levStepW_le _ hD1
            ((isWaitLevel_levWS U t trX trZ D hD hG hUW hX hXout hmeas n).card_fibre_le hU hec)
      _ ≤ 4 * D * U.sizeConst * ((Fintype.card (wcBase X).circ.Q +
          Fintype.card (wcBase X).circ.Loc) * (4 * D * U.sizeConst) ^ n) :=
          Nat.mul_le_mul_left _ ih
      _ = _ := by ring

variable (U t trX trZ D hD) in
/-- **The depth of the wait-complete tower**: the schedule of level `n` has depth at most
`(D + |U|) ^ n (|Loc| + 1)`, `|Loc|` the number of locations of `X`, since one level has depth
at most `D` times the depth before plus `|U|` (`Frag.Sched.depth_step_le`) and the wait completion
keeps the depth (`Frag.Sched.depth_wcSched`). -/
theorem depth_schedW_le (X : OutCirc Out O) (n : ℕ) :
    (U.schedW t trX trZ D hD X n).depth ≤
      (D + Fintype.card U.frag.Loc) ^ n * (Fintype.card X.circ.Loc + 1) := by
  induction n with
  | zero =>
    have h : (U.schedW t trX trZ D hD X 0).depth = (Frag.Sched.seq X.circ.frag).depth :=
      (Frag.Sched.seq X.circ.frag).depth_wcSched _
    rw [h, pow_zero, one_mul]
    exact (depth_seq_le X.circ.frag).trans (Nat.le_succ _)
  | succ n ih =>
    have h : (U.schedW t trX trZ D hD X (n + 1)).depth =
        ((U.schedW t trX trZ D hD X n).step U D hD).depth :=
      ((U.schedW t trX trZ D hD X n).step U D hD).depth_wcSched _
    rw [h]
    set a := (D + Fintype.card U.frag.Loc) ^ n * (Fintype.card X.circ.Loc + 1)
    have hua : Fintype.card U.frag.Loc ≤ Fintype.card U.frag.Loc * a := by
      rcases Nat.eq_zero_or_pos (Fintype.card U.frag.Loc) with hu | hu
      · rw [hu, zero_mul]
      · exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.succ_pos _))
    calc _ ≤ D * (U.schedW t trX trZ D hD X n).depth + Fintype.card U.frag.Loc :=
          Frag.Sched.depth_step_le _ _ _ _
      _ ≤ D * a + Fintype.card U.frag.Loc * a :=
          add_le_add (Nat.mul_le_mul_left _ ih) hua
      _ = _ := by rw [pow_succ]; ring

end Gadgets.Unenc

end FTQCLean.Tower
