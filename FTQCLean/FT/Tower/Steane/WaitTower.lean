/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.WaitTowerLev
import FTQCLean.FT.Tower.Steane.ECTouch
import FTQCLean.FT.Tower.Steane.CSSTowerPrepares
import FTQCLean.FT.SingleShotPairDelivers

/-!
# The wait-complete Steane tower of ancilla pairs

In Gottesman's model a wait is a location, faulty like every other one (`arXiv:1310.2984v3`,
l.95), and the error rate entering an error correction cycle includes the faults of the storage
steps (l.573–597). The Steane tower `Steane.steanePT` contains no wait locations. This file builds
the Steane tower of ancilla pairs in which every idle qubit has a wait location at every time step
between its first and its last location, and every output qubit at every time step from its first
location to the end: the wait-complete tower `Gadgets.Unenc.levW` with the Steane gadgets, the
Steane decoding gadget `steaneUnenc` and its majority rules, at `t = 1` and with the rectangle
bound `D = 307` (`steane_rectBound`).

The price of the waits is a constant of the gadgets, `padConst = 4 · 307`: every location of a
level owns, with itself, at most `padConst` locations after the waits are inserted
(`Gadgets.Unenc.IsWaitLevel.card_fibre_le`, with `steane_ec_touch` and the `20` locations of the
decoding gadget). The threshold becomes `pairThreshold / padConst²`, the constant of the bad
families of the output qubits `40 · padConst`, and the failure probability
`|wcBase X| p (C(A, 2) padConst² p) ^ (2 ^ n - 1)`, with `|wcBase X|` the number of locations of
the base circuit completed with waits.

Conventions, as in `FT/Tower/Sched.lean`: the schedule of a level is data carried beside the
circuit (`Steane.steaneSchedW`), compatible with the order of the circuit on every qubit; the
semantics of a circuit is sequential along its order, and the schedule is sequential inside a
rectangle and inside a copy of the decoding gadget; a qubit that is not an output is discarded at
its last location and has no wait after it. The headline constant-overhead theorems do not yet
use this tower: they use `Steane.steanePT`.

## Main definitions

* `FTQCLean.Tower.Steane.padConst`, `FTQCLean.Tower.Steane.pairThresholdW`: the constant `4 · 307`
  and the threshold `pairThreshold / padConst²`.
* `FTQCLean.Tower.Steane.steaneLevW`, `FTQCLean.Tower.Steane.steaneSchedW`: the wait-complete
  Steane tower of level `n` over a base `X` and its schedule.
* `FTQCLean.Tower.Steane.steanePTW`, `FTQCLean.Tower.Steane.steaneFailW`: the tower as a tower of
  ancilla pairs and its failure event.

## Main statements

* `FTQCLean.Tower.Steane.steanePTW_quality`: the quality of the tower, with threshold
  `pairThreshold / padConst²` and constant `40 · padConst`.
* `FTQCLean.Tower.Steane.isWaitComplete_steaneSchedW`,
  `FTQCLean.Tower.Steane.depth_steaneSchedW_le`: the schedule is wait complete for the output
  qubits, of depth at most `327 ^ n (|X| + 1)`.
* `FTQCLean.Tower.Steane.steane_prepares_levW`, `FTQCLean.Tower.Steane.delivers_steanePTW`,
  `FTQCLean.Tower.Steane.isOutput_steanePTW`: the tower prepares and delivers the state of `X`.
* `FTQCLean.Tower.Steane.card_steanePTW_le`: the qubits plus the locations grow by at most
  `4 · 307 · 391` per level.

**Scope restriction (unencoding semantics):** the hypotheses of soundness of unencoding are those
recorded in `docs/paper-gaps/gottesman_unencoding.tex`, as for `Gadgets.Unenc.isSound_levW`.
-/

open Finset SmallSetFlip CircuitMemory

namespace FTQCLean.Tower

namespace Gadgets.Unenc.WaitTower

variable {Out O : Type} {X : OutCirc Out O}

open Classical in
/-- **The unencoding gadget of a tower**: that of `WaitTower.gadget` if the tower is sound modulo
some space, and the gadget with no locations otherwise. Its locations and bad families do not
depend on the space (`WaitTower.soundGadget_eq`). -/
noncomputable def soundGadget (T : WaitTower X) : UnencodeGadget T.out.circ.Loc O :=
  if h : ∃ S, T.IsSound S then T.gadget h.choose_spec else
    { loc := fun _ => ∅
      bad := fun _ => ∅
      bad_subset := fun _ _ hf => absurd hf (notMem_empty _)
      disjoint := fun _ _ _ => disjoint_empty_left _ }

/-- The unencoding gadget of a sound tower is `WaitTower.gadget`. -/
theorem soundGadget_eq {T : WaitTower X} {S : Submodule F2 (Symp O F2)} (hT : T.IsSound S) :
    T.soundGadget = T.gadget hT := by
  unfold soundGadget
  split_ifs with h
  · rfl
  · exact absurd ⟨S, hT⟩ h

end Gadgets.Unenc.WaitTower

namespace Steane

open Gadgets.Unenc

/-! ### Constants -/

/-- **The constant of the waits of the Steane tower**, `4 · 307`: with `307` the largest
rectangle of the Steane gadgets (`steane_rectBound`), at least the `20` locations of the decoding
gadget (`card_steaneUnenc_loc`), every location of a level owns, with itself, at most `padConst`
locations of the level completed with waits (Gottesman `arXiv:1310.2984v3`, l.95 and
l.573–597). -/
def padConst : ℕ := 4 * 307

/-- **The threshold of the wait-complete Steane tower**, `pairThreshold / padConst²`: each level
multiplies the rate by at most `padConst` before its extended rectangles act, and `C(A, 2) p`
becomes `C(A, 2) padConst² p`. -/
noncomputable def pairThresholdW : ℝ := pairThreshold / padConst ^ 2

theorem padConst_pos : 0 < (padConst : ℝ) := by
  rw [padConst]
  norm_num

theorem pairThresholdW_pos : 0 < pairThresholdW := by
  rw [pairThresholdW]
  have := padConst_pos
  have := pairThreshold_pos
  positivity

/-- Below the threshold the wait-complete Steane tower contracts:
`levelRatioW 1 (4 · 307) p ≤ 1/2`. -/
theorem levelRatioW_le_of_le_pairThresholdW {p : ℝ} (hp : p ≤ pairThresholdW) :
    steane.levelRatioW 1 (4 * 307) p ≤ 1 / 2 := by
  rw [Gadgets.levelRatioW_one]
  refine towerRatio_le_half (le_trans ?_ pairThreshold_le_steaneThreshold)
  have h := (le_div_iff₀' (pow_pos padConst_pos 2)).1 hp
  exact_mod_cast h

/-! ### The tower -/

variable {Out O : Type} [Fintype O] [DecidableEq O]

/-- **The wait-complete Steane tower of level `n`** over the base `X` (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 449–502; l.95: a wait is a location):
`Gadgets.Unenc.levW` for the Steane gadgets and the decoding gadget `steaneUnenc` with its
majority rules, at `t = 1` and with the rectangle bound `307`. -/
noncomputable abbrev steaneLevW (X : OutCirc Out O) (n : ℕ) : WaitTower (wcBase X) :=
  steaneUnenc.levW 1 decTrX decTrZ 307 steane_rectBound.le X n

/-- **The schedule of the wait-complete Steane tower of level `n`**: the time step of every
location, sequential inside a rectangle and a copy of the decoding gadget. -/
noncomputable abbrev steaneSchedW (X : OutCirc Out O) (n : ℕ) :
    (steaneLevW X n).out.circ.frag.Sched :=
  steaneUnenc.schedW 1 decTrX decTrZ 307 steane_rectBound.le X n

/-- **The wait-complete Steane tower is sound at every level** (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 449–502, l.95), if `X` is well formed, acts on every output qubit and never
measures one, and the final error on its outputs of every `Z`-type input error lies in `S`:
`Gadgets.Unenc.isSound_levW` with every certificate of the Steane gadgets discharged. -/
theorem isSound_steaneLevW {X : OutCirc Out O} (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    {S : Submodule F2 (Symp O F2)}
    (h0 : ∀ v : Symp X.circ.Q F2, Symp.x v = 0 →
      Symp.comap X.out (X.circ.frag.outFrame v 0) ∈ S) (n : ℕ) :
    (steaneLevW X n).IsSound S :=
  steaneUnenc.isSound_levW 1 decTrX decTrZ 307 steane_rectBound.le le_rfl
    steaneCertificate.isFT steaneCertificate.dist steaneCertificate.frameLogical
    steaneCertificate.tracked steaneUnenc_isDecoding steaneCertificate.wellFormed
    steaneUnenc_isWellFormed steaneLogical
    (steaneCertificate.cert.supportedIn_of steaneCertificate.tracked steaneCertificate.R
      steaneCertificate.Rec steaneCertificate.cert_R steaneCertificate.cert_Rec)
    steaneLogical_supportedIn hX hXout hmeas h0 n

variable {P : Type} [Fintype P] [DecidableEq P]

/-- **The wait-complete Steane tower of ancilla pairs of level `n`** over the preparation `X` of a
pair (Gottesman `arXiv:1310.2984v3`, Section 6, lines 441–502; l.95: every idle qubit has a wait
location between its first and its last location): the circuit of `steaneLevW X n`, its tracking
rule, and its unencoding gadget (`WaitTower.soundGadget`). The price of the waits is the threshold
`pairThreshold / padConst²` and the constant `40 · padConst` (`steanePTW_quality`). -/
noncomputable abbrev steanePTW (X : OutCirc Out (P ⊕ P)) (n : ℕ) : PairTower Out P where
  out := (steaneLevW X n).out
  fr := (steaneLevW X n).fr
  gadget := (steaneLevW X n).soundGadget

/-- **The failure event of the wait-complete Steane tower of level `n`**: the logical failure
event of the reduced fault path (`WaitTower.fail`). -/
noncomputable abbrev steaneFailW (X : OutCirc Out (P ⊕ P)) (n : ℕ) :
    Finset (steanePTW X n).out.circ.Loc → Prop :=
  (steaneLevW X n).fail

/-- The unencoding gadget of a sound wait-complete Steane tower. -/
theorem gadget_steanePTW {X : OutCirc Out (P ⊕ P)} {n : ℕ} {S : Submodule F2 (Symp (P ⊕ P) F2)}
    (hT : (steaneLevW X n).IsSound S) : (steanePTW X n).gadget = (steaneLevW X n).gadget hT :=
  WaitTower.soundGadget_eq hT

open Classical in
/-- **The wait-complete Steane tower delivers ancilla pairs** (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 441–502, and l.95: every idle qubit has a wait location between its first and
its last location; FGL `arXiv:1808.03821`, Lemma 5). Let the preparation `X` be well formed, act
on every output qubit and never measure one, and let `Sp` contain the images of the `Z`-type input
errors of `X`. Then the wait-complete Steane tower of level `n` has quality modulo `Sp` for its
failure event `steaneFailW X n`, with threshold `pairThreshold / padConst²`, constant
`40 · padConst` (the decoding gadget has `20` locations, and every location owns at most
`padConst` locations with the waits), and failure probability
`|wcBase X| p (C(A, 2) padConst² p) ^ (2 ^ n - 1)`, `|wcBase X|` the number of locations of the
base completed with waits. Compared with `steanePT_quality`, the threshold is divided by
`padConst²` and the constant multiplied by `padConst`. -/
theorem steanePTW_quality {X : OutCirc Out (P ⊕ P)} (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ) {Sp : Submodule F2 ((P ⊕ P) ⊕ (P ⊕ P) → F2)}
    (h0 : ∀ v : Symp X.circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap X.out (X.circ.frag.outFrame v 0)) ∈ Sp) :
    (steanePTW X n).Quality Sp (steaneFailW X n) pairThresholdW (40 * padConst)
      (fun p => Fintype.card (wcBase X).circ.Loc *
        (p * steane.levelRatio 1 (padConst ^ 2 * p) ^ (2 ^ n - 1))) := by
  have hT := isSound_steaneLevW hX hXout hmeas (S := Sp.comap (pairSymp (Q := P)).toLinearMap)
    h0 n
  have hU : Fintype.card steaneUnenc.frag.Loc ≤ 307 := by
    rw [card_steaneUnenc_loc]
    norm_num
  have hk : ((4 * 307 : ℕ) : ℝ) = padConst := rfl
  refine ⟨?_, fun o p hp hθ => ?_, fun hμ0 hp hθ hΦ => ?_⟩
  · rw [gadget_steanePTW hT]
    exact hT.sound.mono hT.reg_subset
  · rw [gadget_steanePTW hT]
    have h := enumerator_regFam_levW_le_two_mul steaneUnenc 1 decTrX decTrZ 307
      steane_rectBound.le le_rfl steaneCertificate.wellFormed steaneUnenc_isWellFormed hU
      steane_ec_touch hX hXout hmeas n o hp (levelRatioW_le_of_le_pairThresholdW hθ)
    refine h.trans_eq ?_
    rw [card_steaneUnenc_loc, hk]
    push_cast
    ring
  · have h := prob_fail_levW_le steaneUnenc 1 decTrX decTrZ 307 steane_rectBound.le le_rfl
      steaneCertificate.wellFormed steaneUnenc_isWellFormed hU steane_ec_touch hX hXout hmeas n
      hT hμ0 hp hΦ ((levelRatioW_le_of_le_pairThresholdW hθ).trans (by norm_num))
    rw [Gadgets.levelRatioW_one, hk] at h
    exact h

/-! ### Wait completeness and depth -/

/-- **The schedule of the wait-complete Steane tower is wait complete for its output qubits**
(Gottesman `arXiv:1310.2984v3`, l.95: a time step in which a qubit experiences nothing is a wait
location): a qubit acted on before a time step has a location at that time step if it is acted
on after it, or if it is an output qubit and the time step is before the depth. The schedule is
data (`steaneSchedW`), sequential inside a rectangle; a qubit that is not an output has no wait
after its last location. -/
theorem isWaitComplete_steaneSchedW (X : OutCirc Out (P ⊕ P)) (n : ℕ) :
    (steaneSchedW X n).IsWaitComplete (univ.map (steanePTW X n).out.out) := by
  cases n with
  | zero => exact (Frag.Sched.seq X.circ.frag).isWaitComplete_wc _
  | succ n =>
    exact ((steaneSchedW X n).step steaneUnenc 307 steane_rectBound.le).isWaitComplete_wc _

/-- **The depth of the wait-complete Steane tower**: the schedule of level `n` has depth at most
`327 ^ n (|X| + 1)`, `|X|` the number of locations of `X` (`depth_schedW_le` with the rectangle
bound `307` and the `20` locations of the decoding gadget). -/
theorem depth_steaneSchedW_le (X : OutCirc Out O) (n : ℕ) :
    (steaneSchedW X n).depth ≤ 327 ^ n * (Fintype.card X.circ.Loc + 1) := by
  have h := steaneUnenc.depth_schedW_le 1 decTrX decTrZ 307 steane_rectBound.le X n
  rwa [card_steaneUnenc_loc] at h

/-! ### Preparation and output -/

/-- **The wait-complete Steane tower prepares the state of its logical circuit** (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 449–502 and Figure `fig:FTprep`; l.95: a wait is the
identity): if `X`, well formed with output qubits that are acted on and never measured, prepares
`ρ` with no correction, then at every level `n` the wait-complete Steane tower prepares `ρ` with
its tracking rule (`Gadgets.Unenc.prepares_levW` with the certificates of the Steane gadgets). -/
theorem steane_prepares_levW {X : OutCirc Out O} (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    {ρ : Matrix (O → F2) (O → F2) ℂ} (h0 : X.Prepares 0 ρ) (n : ℕ) :
    (steaneLevW X n).out.Prepares (steaneLevW X n).fr ρ :=
  steaneUnenc.prepares_levW 1 decTrX decTrZ 307 steane_rectBound.le steaneLogical
    steaneUnenc_isLogicalDecoding_steaneLogical steaneCertificate.wellFormed
    steaneUnenc_isWellFormed hX hXout hmeas h0 n

/-- **The wait-complete Steane tower of a CSS-state preparation prepares the CSS state** at every
level (`steane_prepares_levW` with `cssState_prepares`). -/
theorem steane_cssState_prepares_levW {R : Type} [Fintype R] [DecidableEq R]
    (V : LinearCode F2 R) (ℓ : ℕ) :
    (steaneLevW (cssState V) ℓ).out.Prepares (steaneLevW (cssState V) ℓ).fr
      (CSSInput.cssRho V) :=
  steane_prepares_levW (cssState_wellFormed V) (cssState_out_mem V) (cssState_not_isMeas V)
    (cssState_prepares V) ℓ

/-- **The wait-complete Steane tower delivers the state of its preparation**: its residual is
that of its circuit, and its circuit prepares the state (`steane_prepares_levW`). -/
theorem delivers_steanePTW {X : OutCirc Out (P ⊕ P)} (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    {ρ : Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ} (h0 : X.Prepares 0 ρ) (n : ℕ) :
    (steanePTW X n).Delivers (steanePTW X n).out.towerOut ρ :=
  .of_outCirc rfl (steane_prepares_levW hX hXout hmeas h0 n).delivers

/-- **The output states of the wait-complete Steane tower are a family of outputs** when the
prepared state is a density matrix (`PairTower.isOutput_towerOut`). -/
theorem isOutput_steanePTW {X : OutCirc Out (P ⊕ P)} (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    {ρ : Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ} (h0 : X.Prepares 0 ρ)
    (hρ : MTower.IsDensity ρ) (n : ℕ) :
    (steanePTW X n).IsOutput (steanePTW X n).out.towerOut :=
  PairTower.isOutput_towerOut (steane_prepares_levW hX hXout hmeas h0 n) hρ

/-! ### Sizes -/

/-- **The size of the wait-complete Steane tower**: at level `n` the qubits plus the locations
are at most `(|Q| + |Q| |Loc| + |Loc|) (4 · 307 · 391) ^ n`, `|Q|` and `|Loc|` those of `X`: the
base completed with waits has at most `|Q| |Loc| + |Loc|` locations (`card_wcBase_loc_le`), and
one level multiplies the qubits plus the locations by at most `padConst` times the growth
constant `391` of the Steane unencoding tower (`card_levW_le`, `steaneUnenc_sizeConst`). -/
theorem card_steanePTW_le {X : OutCirc Out O} (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ) :
    Fintype.card (steaneLevW X n).out.circ.Q + Fintype.card (steaneLevW X n).out.circ.Loc ≤
      (Fintype.card X.circ.Q + (Fintype.card X.circ.Q * Fintype.card X.circ.Loc +
        Fintype.card X.circ.Loc)) * (4 * 307 * 391) ^ n := by
  have hU : Fintype.card steaneUnenc.frag.Loc ≤ 307 := by
    rw [card_steaneUnenc_loc]
    norm_num
  have h := steaneUnenc.card_levW_le 1 decTrX decTrZ 307 steane_rectBound.le
    steaneCertificate.wellFormed steaneUnenc_isWellFormed hU steane_ec_touch hX hXout hmeas n
  rw [steaneUnenc_sizeConst] at h
  have hQ : Fintype.card (wcBase X).circ.Q = Fintype.card X.circ.Q :=
    Fintype.card_congr (Equiv.refl _)
  rw [hQ] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left (card_wcBase_loc_le X) _))

end Steane

end FTQCLean.Tower
