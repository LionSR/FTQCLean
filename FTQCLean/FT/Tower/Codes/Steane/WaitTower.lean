/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Unencode.WaitTowerLev
import FTQCLean.FT.Tower.Codes.Steane.ECTouch
import FTQCLean.FT.Tower.Codes.Steane.UnencodeDecodeState
import FTQCLean.FT.Tower.CSS.States.StateVector
import FTQCLean.FT.ConstantOverhead.SingleShot.PairDelivers
import FTQCLean.FT.ConstantOverhead.HGP.Overhead.BudgetArith

/-!
# The Steane tower of ancilla pairs

Gottesman (`arXiv:1310.2984v3`, Section 6, lines 441–502) prepares the ancillas of the logical
gates by a circuit simulated in a concatenated code and decoded level by level. In his model a
wait is a location, faulty like every other one (l.95), and the error rate entering an error
correction cycle includes the faults of the storage steps (l.573–597). The Steane tower of this
library is the wait-complete tower `Gadgets.Unenc.levW` with the Steane gadgets, the Steane
decoding gadget `steaneUnenc` and its majority rules, at `t = 1` and with the rectangle bound
`D = 307` (`steane_rectBound`): every idle qubit has a wait location at every time step between
its first and its last location, and every output qubit at every time step from its first
location to the end of the schedule of the tower.

The price of the waits is a constant of the gadgets, `padConst = 4 · 307`: every location of a
level owns, with itself, at most `padConst` locations after the waits are inserted
(`Gadgets.Unenc.IsWaitLevel.card_fibre_le`, with `steane_ec_touch` and the `20` locations of the
decoding gadget). The threshold is `1 / (2 C(A, 2) padConst²)`, with `A` the size of an extended
rectangle of the Steane gadgets, the constant of the bad families of the output qubits
`40 · padConst`, and the failure probability `|wcBase X| p (C(A, 2) padConst² p) ^ (2 ^ n - 1)`,
with `|wcBase X|` the number of locations of the base circuit completed with waits.

Every consumer refers to the Steane tower through the names of this file: the circuit `tower X n`,
its tracking rule, failure event, unencoding gadget, schedule and bad family, the contraction
ratio, the constants, and the theorems below.

Conventions, as in `FT/Tower/Scheduling/Sched.lean`: the schedule of a level is data carried beside
the circuit (`Steane.towerSched`), compatible with the order of the circuit on every qubit; the
semantics of a circuit is sequential along its order, and the schedule is sequential inside a
rectangle and inside a copy of the decoding gadget; the level-`0` circuit is scheduled one
location per time step; a qubit that is not an output is discarded at its last location and has
no wait after it.

## Main definitions

* `FTQCLean.Tower.Steane.tower`, `FTQCLean.Tower.Steane.towerFr`,
  `FTQCLean.Tower.Steane.towerFail`, `FTQCLean.Tower.Steane.towerGadget`,
  `FTQCLean.Tower.Steane.towerSched`, `FTQCLean.Tower.Steane.towerBad`: the Steane tower of level
  `n` over a preparation `X`, its tracking rule, its failure event, its unencoding gadget, its
  schedule and the bad family of its failure event.
* `FTQCLean.Tower.Steane.towerRatio`, `FTQCLean.Tower.Steane.towerBase`,
  `FTQCLean.Tower.Steane.towerBaseSize`: the contraction ratio, the prefactor of the failure bound
  and the size factor.
* `FTQCLean.Tower.Steane.padConst`, `FTQCLean.Tower.Steane.steaneThreshold`,
  `FTQCLean.Tower.Steane.steaneBadConst`: the constant of the waits, the threshold and the
  constant of the bad families of the Steane towers; `FTQCLean.Tower.Steane.pairThreshold`,
  `FTQCLean.Tower.Steane.badConst`: the threshold and the constant shared by the towers of a
  menu, related to them by `slotPadConst`; `FTQCLean.Tower.Steane.towerGrowthLog`,
  `FTQCLean.Tower.Steane.pairBudgetExp`, `FTQCLean.Tower.Steane.slotBudgetExp`: the exponents of
  the size bounds.
* `FTQCLean.Tower.Steane.steanePT`: the Steane tower as a tower of pairs, with its schedule.

## Main statements

* `FTQCLean.Tower.Steane.tower_isUnencodingSound`, `FTQCLean.Tower.Steane.sum_towerFail_le`,
  `FTQCLean.Tower.Steane.enumerator_towerBad_le`,
  `FTQCLean.Tower.Steane.enumerator_towerGadget_bad_le`, `FTQCLean.Tower.Steane.tower_prepares`:
  soundness, failure probability, enumerators and preparation of the Steane tower.
* `FTQCLean.Tower.Steane.isWaitComplete_towerSched`, `FTQCLean.Tower.Steane.depth_towerSched_le`:
  the schedule is wait complete for the output qubits, of depth at most `327 ^ n (|X| + 1)`.
* `FTQCLean.Tower.Steane.card_tower_le`, `FTQCLean.Tower.Steane.towerBase_le_of_isTowerPrep`: the
  size of the tower and the prefactor of its failure bound for a preparation fit for a tower.
* `FTQCLean.Tower.Steane.steanePT_quality`: the quality of the tower of pairs, with threshold
  `steaneThreshold` and constant `steaneBadConst`.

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

/-! ### The constants -/

/-- **The constant of the waits of the Steane tower**, `4 · 307`: with `307` the largest
rectangle of the Steane gadgets (`steane_rectBound`), at least the `20` locations of the decoding
gadget (`card_steaneUnenc_loc`), every location of a level owns, with itself, at most `padConst`
locations of the level completed with waits (Gottesman `arXiv:1310.2984v3`, l.95 and
l.573–597). -/
def padConst : ℕ := 4 * 307

/-- **The threshold of the Steane towers**, `1 / (2 C(A, 2) padConst²)` with `A` the size of an
extended rectangle of the Steane gadgets: each level multiplies the rate by at most `padConst`
before its extended rectangles act, and below the threshold `C(A, 2) padConst² p ≤ 1/2`. -/
noncomputable def steaneThreshold : ℝ :=
  1 / (2 * (steane.exRecBound.choose 2 : ℝ) * padConst ^ 2)

/-- **The constant of the bad families of the output qubits of a Steane tower**,
`40 · padConst`: twice the `20` locations of the decoding gadget, each owning at most `padConst`
locations with the waits. -/
def steaneBadConst : ℕ := 40 * padConst

/-- **The factor between the Steane tier and the menu tier of the constants**, `5`: a slot tower
inserts the waits of the pair qubits during the slot measurements, and every location owns fewer
than `5` of them (`card_own_slotTail_lt`). The towers of a menu share one threshold
`pairThreshold = steaneThreshold / slotPadConst` and one constant
`badConst = steaneBadConst · slotPadConst`. -/
def slotPadConst : ℕ := 5

/-- **The threshold of the towers of a menu**, `steaneThreshold / slotPadConst`. -/
noncomputable def pairThreshold : ℝ :=
  steaneThreshold / slotPadConst

/-- **The constant of the bad families of the towers of a menu**,
`steaneBadConst · slotPadConst`. -/
def badConst : ℕ := steaneBadConst * slotPadConst

/-- **The growth exponent of the Steane tower**: one level multiplies the qubits plus the
locations by at most `4 · 307 · 391 ≤ 2 ^ towerGrowthLog` (`towerGrowth_pow_le`). -/
def towerGrowthLog : ℕ := 19

/-- **The exponent of the tower budget of a pair ancilla**: the tower budget of every exponent
`e ≥ pairBudgetExp` bounds the size and the depth of the tower of a pair ancilla. -/
def pairBudgetExp : ℕ := 25

/-- **The exponent of the tower budget of a slot tower**: the tower budget of every exponent
`e ≥ slotBudgetExp` bounds the size and the depth of a slot tower with the concatenated 15-bit
code. -/
def slotBudgetExp : ℕ := 37

/-! ### The relations among the exponents

Every relation among `towerGrowthLog`, `pairBudgetExp` and `slotBudgetExp` used elsewhere is one
of the following. -/

/-- **The depth exponent fits the growth exponent**: the depth of the Steane tower grows by at
most `327 ≤ 2 ^ 9` per level (`waitDepthGrowth_pow_le`), and `9 ≤ towerGrowthLog`. -/
theorem nine_le_towerGrowthLog : 9 ≤ towerGrowthLog := by
  rw [towerGrowthLog]
  norm_num

/-- **The growth exponent of the Steane tower fits the tower budget of a pair ancilla**:
`towerGrowthLog + 6 ≤ pairBudgetExp`, the factor `X ^ towerGrowthLog` of the size of the tower
within the factor `X ^ (e - 6)` of the tower budget of exponent `e ≥ pairBudgetExp`. -/
theorem towerGrowthLog_add_six_le_pairBudgetExp : towerGrowthLog + 6 ≤ pairBudgetExp := by
  rw [towerGrowthLog, pairBudgetExp]

/-- **The growth exponent of the Steane tower and the slots fit the tower budget of a slot
tower**: `towerGrowthLog + 18 ≤ slotBudgetExp`, the factor `X ^ (towerGrowthLog + 12)` of the
size of a slot tower within the factor `X ^ (e - 6)` of the tower budget of exponent
`e ≥ slotBudgetExp`. -/
theorem towerGrowthLog_add_eighteen_le_slotBudgetExp : towerGrowthLog + 18 ≤ slotBudgetExp := by
  rw [towerGrowthLog, slotBudgetExp]

/-- The exponent of the tower budget of a slot tower is at least that of a pair ancilla. -/
theorem pairBudgetExp_le_slotBudgetExp : pairBudgetExp ≤ slotBudgetExp := by
  rw [pairBudgetExp, slotBudgetExp]
  norm_num

theorem padConst_pos : 0 < (padConst : ℝ) := by
  rw [padConst]
  norm_num

theorem slotPadConst_pos : 0 < slotPadConst := by
  rw [slotPadConst]
  norm_num

theorem badConst_pos : 0 < badConst := by
  rw [badConst, steaneBadConst, padConst, slotPadConst]
  norm_num

theorem steaneBadConst_le_badConst : steaneBadConst ≤ badConst :=
  Nat.le_mul_of_pos_right _ slotPadConst_pos

theorem steaneThreshold_pos : 0 < steaneThreshold := by
  rw [steaneThreshold, cast_choose_exRecBound]
  have := padConst_pos
  positivity

theorem pairThreshold_pos : 0 < pairThreshold := by
  rw [pairThreshold]
  exact div_pos steaneThreshold_pos (Nat.cast_pos.2 slotPadConst_pos)

theorem pairThreshold_le_steaneThreshold : pairThreshold ≤ steaneThreshold := by
  rw [pairThreshold]
  exact div_le_self steaneThreshold_pos.le (Nat.one_le_cast.2 slotPadConst_pos)

/-! ### The contraction ratio -/

/-- **The contraction ratio of the Steane tower** at rate `p`, `C(A, 2) padConst² p` with `A` the
size of an extended rectangle of the Steane gadgets (Gottesman, Theorem 14.6 with eq. (14.49); the
rate is multiplied by `padConst` at each level before its extended rectangles act). -/
noncomputable abbrev towerRatio (p : ℝ) : ℝ :=
  steane.levelRatio 1 (padConst ^ 2 * p)

/-- Below the threshold the Steane tower contracts: `towerRatio p ≤ 1/2`. -/
theorem towerRatio_le_half {p : ℝ} (hθ : p ≤ steaneThreshold) : towerRatio p ≤ 1 / 2 := by
  have hk := padConst_pos
  rw [steaneThreshold, cast_choose_exRecBound, le_div_iff₀ (by positivity)] at hθ
  have e : towerRatio p = (steane.exRecBound.choose 2 : ℝ) * ((padConst : ℝ) ^ 2 * p) := by
    simp only [towerRatio, Gadgets.levelRatio, pow_one]
  rw [e, cast_choose_exRecBound]
  linarith

theorem towerRatio_nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ towerRatio p :=
  steane.levelRatio_nonneg 1 (mul_nonneg (by positivity) hp)

/-- Below the threshold the wait-complete Steane tower contracts:
`levelRatioW 1 (4 · 307) p ≤ 1/2`. -/
theorem levelRatioW_le_of_le_steaneThreshold {p : ℝ} (hp : p ≤ steaneThreshold) :
    steane.levelRatioW 1 (4 * 307) p ≤ 1 / 2 := by
  rw [Gadgets.levelRatioW_one]
  exact towerRatio_le_half hp

/-! ### The tower -/

section Tower

variable {Out O : Type} [Fintype O] [DecidableEq O]

/-- **The wait-complete Steane tower of level `n` with its bookkeeping** over the base `X`
(Gottesman `arXiv:1310.2984v3`, Section 6, lines 449–502; l.95: a wait is a location):
`Gadgets.Unenc.levW` for the Steane gadgets and the decoding gadget `steaneUnenc` with its
majority rules, at `t = 1` and with the rectangle bound `307`. -/
noncomputable abbrev steaneLevW (X : OutCirc Out O) (n : ℕ) : WaitTower (wcBase X) :=
  steaneUnenc.levW 1 decTrX decTrZ 307 steane_rectBound.le X n

/-- **The Steane tower of level `n`** over the preparation `X` (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 441–502, and l.95): `X` completed with waits, simulated in the Steane code
concatenated `n` times and decoded level by level, every level completed with waits. -/
noncomputable abbrev tower (X : OutCirc Out O) (n : ℕ) : OutCirc Out O :=
  (steaneLevW X n).out

/-- **The tracking rule of the Steane tower**: the Pauli frame of the output read from the
records, with the majority rules `decTrX`, `decTrZ` of the decoding gadget. -/
noncomputable abbrev towerFr (X : OutCirc Out O) (n : ℕ) :
    ((tower X n).circ.Loc → F2) → Symp O F2 :=
  (steaneLevW X n).fr

/-- **The failure event of the Steane tower**: some location of `X` completed with waits is
effectively faulty after the `n` level reductions (`WaitTower.fail`). -/
noncomputable def towerFail (X : OutCirc Out O) (n : ℕ) : Finset (tower X n).circ.Loc → Prop :=
  (steaneLevW X n).fail

/-- The failure event is decidable (classically). -/
noncomputable instance instDecidablePredTowerFail (X : OutCirc Out O) (n : ℕ) :
    DecidablePred (towerFail X n) :=
  Classical.decPred _

/-- **The unencoding gadget of the Steane tower**: the locations and the bad family of each
output qubit (FGL `arXiv:1808.03821`, Lemma 5), `WaitTower.soundGadget`. -/
noncomputable abbrev towerGadget (X : OutCirc Out O) (n : ℕ) :
    UnencodeGadget (tower X n).circ.Loc O :=
  (steaneLevW X n).soundGadget

/-- **The schedule of the Steane tower**: the time step of every location of `tower X n`,
sequential inside a rectangle and a copy of the decoding gadget, with a wait at every idle time
step (`isWaitComplete_towerSched`). -/
noncomputable abbrev towerSched (X : OutCirc Out O) (n : ℕ) : (tower X n).circ.frag.Sched :=
  steaneUnenc.schedW 1 decTrX decTrZ 307 steane_rectBound.le X n

/-- **The bad family of the failure event of the Steane tower**: the union over the locations of
`X` completed with waits of the bad families of the logical locations (Gottesman, Section 14.3,
Lemma 14.5). -/
noncomputable abbrev towerBad (X : OutCirc Out O) (n : ℕ) : BadFamily (tower X n).circ.Loc :=
  univ.biUnion (steaneLevW X n).failFam

/-- **The prefactor of the failure bound of the Steane tower over `X`**: the number of locations
of `X` completed with waits. -/
noncomputable abbrev towerBase (X : OutCirc Out O) : ℕ :=
  Fintype.card (wcBase X).circ.Loc

end Tower

/-- **The size factor of the Steane tower over a preparation on `m` output qubits**: `(m + 1)³`,
a bound on the qubits plus the locations of a preparation fit for a tower completed with waits
(`SingleShotSpace.waitBase_le`). -/
def towerBaseSize (m : ℕ) : ℕ := (m + 1) ^ 3

theorem towerBaseSize_eq (m : ℕ) : towerBaseSize m = (m + 1) ^ 3 := rfl

/-! ### The facade theorems -/

section Facade

variable {Out O : Type} [Fintype O] [DecidableEq O] {X : OutCirc Out O}

/-- **The wait-complete Steane tower is sound at every level** (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 449–502, l.95), if `X` is well formed, acts on every output qubit and never
measures one, and the final error on its outputs of every `Z`-type input error lies in `S`:
`Gadgets.Unenc.isSound_levW` with every certificate of the Steane gadgets discharged. -/
theorem isSound_steaneLevW (hX : X.circ.frag.WellFormed)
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

/-- The decoding gadget of the Steane code has at most `307` locations. -/
theorem card_steaneUnenc_loc_le : Fintype.card steaneUnenc.frag.Loc ≤ 307 := by
  rw [card_steaneUnenc_loc]
  norm_num

/-- **The Steane tower is sound** (Gottesman `arXiv:1310.2984v3`, Section 6, lines 449–502, and
l.95; FGL `arXiv:1808.03821`, Lemma 5). Let the preparation `X` be well formed, act on every
output qubit and never measure one, and let `S` contain the images of the `Z`-type input errors
of `X`. Then outside the failure event of the Steane tower of level `n`, the residual of its
output lies in the bad region of its unencoding gadget modulo `S`. -/
theorem tower_isUnencodingSound (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ) {S : Submodule F2 (Symp O F2)}
    (h0 : ∀ v : Symp X.circ.Q F2, Symp.x v = 0 →
      Symp.comap X.out (X.circ.frag.outFrame v 0) ∈ S) :
    Gadgets.Unenc.IsUnencodingSound (tower X n) (towerFr X n) (towerGadget X n).region
      (towerFail X n) S := by
  have hT := isSound_steaneLevW hX hXout hmeas h0 n
  have e : towerGadget X n = (steaneLevW X n).gadget hT := WaitTower.soundGadget_eq hT
  rw [e]
  exact hT.sound.mono hT.reg_subset

/-- **The Steane tower of a CSS state is sound modulo its stabilizers** (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 449–502; FGL `arXiv:1808.03821`, Lemma 5): for every code
`V` on `R`, outside the failure event of the Steane tower of level `n` over `cssState V`, its
residual lies in the bad region of its unencoding gadget modulo `cssPhase V`. The images of the
`Z`-type input errors of `cssState V` lie in `cssPhase V` (`cssState_mem`) and have nonzero `X`
part in general, so `cssPhase V` cannot be replaced by its `Z`-type operators in this
argument. -/
theorem tower_cssState_isUnencodingSound {R : Type} [Fintype R] [DecidableEq R]
    (V : LinearCode F2 R) (n : ℕ) :
    Gadgets.Unenc.IsUnencodingSound (tower (cssState V) n) (towerFr (cssState V) n)
      (towerGadget (cssState V) n).region (towerFail (cssState V) n)
      (SingleShotBlocks.BlockCSS.cssPhase V) :=
  tower_isUnencodingSound (cssState_wellFormed _) (cssState_out_mem _) (cssState_not_isMeas _) n
    fun v hv => SingleShotBlocks.BlockCSS.mem_cssPhase.2 (cssState_mem _ v hv)

/-- **No output qubit of the Steane tower of a CSS state is measured**, at every level. -/
theorem tower_cssState_not_isMeas {R : Type} [Fintype R] [DecidableEq R] (V : LinearCode F2 R)
    (n : ℕ) (o : R) (L : (tower (cssState V) n).circ.Loc)
    (h : (tower (cssState V) n).out o ∈ ((tower (cssState V) n).circ.frag.op L).support) :
    ¬ ((tower (cssState V) n).circ.frag.op L).kind.IsMeas :=
  (isSound_steaneLevW (cssState_wellFormed V) (cssState_out_mem V) (cssState_not_isMeas V)
    (S := ⊤) (fun _ _ => Submodule.mem_top) n).not_meas o L h

/-- **The failure event of the Steane tower has a witness in its bad family**, if `X` is well
formed, acts on every output qubit and never measures one. -/
theorem not_avoiding_towerBad_of_fail (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ) {Φ : Finset (tower X n).circ.Loc} (h : towerFail X n Φ) :
    ¬ (towerBad X n).Avoiding Φ := by
  obtain ⟨L, hL⟩ := (isSound_steaneLevW hX hXout hmeas (S := ⊤)
    (fun _ _ => Submodule.mem_top) n).fail_witness Φ h
  obtain ⟨f, hf, hfΦ⟩ := (BadFamily.not_avoiding_iff _ _).1 hL
  exact (BadFamily.not_avoiding_iff _ _).2 ⟨f, mem_biUnion.2 ⟨L, mem_univ _, hf⟩, hfΦ⟩

/-- **The doubly exponential bound** (Gottesman, Theorem 14.6 with eq. (14.49); AGP
`quant-ph/0504218`, §5; `arXiv:1310.2984v3`, l.95): below the threshold, the bad family of the
failure event of the Steane tower of level `n` has enumerator at most
`towerBase X · p r(p) ^ (2 ^ n - 1)` at rate `p`, with `towerBase X` the number of locations of
`X` completed with waits and `r` the contraction ratio, if `X` is well formed, acts on every
output qubit and never measures one. -/
theorem enumerator_towerBad_le (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hθ : p ≤ steaneThreshold) :
    (towerBad X n).enumerator (fun _ => p) ≤ towerBase X * (p * towerRatio p ^ (2 ^ n - 1)) := by
  refine (BadFamily.enumerator_biUnion_le _ _ fun _ => hp).trans ?_
  refine (sum_le_sum fun L _ => enumerator_failFam_levW_le steaneUnenc 1 decTrX decTrZ 307
    steane_rectBound.le le_rfl steaneCertificate.wellFormed steaneUnenc_isWellFormed
    card_steaneUnenc_loc_le steane_ec_touch hX hXout hmeas n L hp
    ((levelRatioW_le_of_le_steaneThreshold hθ).trans (by norm_num))).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, Gadgets.levelRatioW_one]
  rfl

/-- **The failure probability of the Steane tower** (Gottesman, Theorem 14.6 with eq. (14.49);
AGP `quant-ph/0504218`, §5; `arXiv:1310.2984v3`, l.95 and l.573–597): under faults with a local
stochastic law of rate `p` below the threshold, the failure event of the Steane tower of level `n`
has probability at most `towerBase X · p r(p) ^ (2 ^ n - 1)`, if `X` is well formed, acts on
every output qubit and never measures one. -/
theorem sum_towerFail_le (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ) {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    {Φ : Ω → Finset (tower X n).circ.Loc} {p : ℝ} (hp : 0 ≤ p) (hθ : p ≤ steaneThreshold)
    (hΦ : IsLocalStochasticSet μ Φ p) :
    ∑ ω with towerFail X n (Φ ω), μ ω ≤ towerBase X * (p * towerRatio p ^ (2 ^ n - 1)) := by
  have hT := isSound_steaneLevW hX hXout hmeas (S := ⊤) (fun _ _ => Submodule.mem_top) n
  classical
  have h := prob_fail_levW_le steaneUnenc 1 decTrX decTrZ 307 steane_rectBound.le le_rfl
    steaneCertificate.wellFormed steaneUnenc_isWellFormed card_steaneUnenc_loc_le steane_ec_touch
    hX hXout hmeas n hT hμ hp hΦ
    ((levelRatioW_le_of_le_steaneThreshold hθ).trans (by norm_num))
  rw [Gadgets.levelRatioW_one] at h
  convert h using 1 <;> rfl

/-- **The bad families of the unencoding gadget of the Steane tower** have enumerator at most
`steaneBadConst p` at rate `p` below the threshold (Gottesman `arXiv:1310.2984v3`, Section 6,
line 455, and l.95; FGL `arXiv:1808.03821`, Lemma 5): the decoding gadget has `20` locations, and
every location owns at most `padConst` locations with the waits; if `X` is well formed, acts on
every output qubit and never measures one. -/
theorem enumerator_towerGadget_bad_le (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ) (o : O) {p : ℝ} (hp : 0 ≤ p) (hθ : p ≤ steaneThreshold) :
    ((towerGadget X n).bad o).enumerator (fun _ => p) ≤ steaneBadConst * p := by
  have hT := isSound_steaneLevW hX hXout hmeas (S := ⊤) (fun _ _ => Submodule.mem_top) n
  have e : towerGadget X n = (steaneLevW X n).gadget hT := WaitTower.soundGadget_eq hT
  rw [e]
  have h := enumerator_regFam_levW_le_two_mul steaneUnenc 1 decTrX decTrZ 307
    steane_rectBound.le le_rfl steaneCertificate.wellFormed steaneUnenc_isWellFormed
    card_steaneUnenc_loc_le steane_ec_touch hX hXout hmeas n o hp
    (levelRatioW_le_of_le_steaneThreshold hθ)
  refine h.trans_eq ?_
  rw [card_steaneUnenc_loc, steaneBadConst, padConst]
  push_cast
  ring

/-- **The Steane tower prepares the state of its preparation** (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 449–502 and Figure `fig:FTprep`; l.95: a wait is the identity): if the well
formed preparation `X` prepares `ρ` with the zero frame, acts on every output qubit and never
measures one, the Steane tower of every level `n` prepares `ρ` with its tracking rule
(`Gadgets.Unenc.prepares_levW` with the certificates of the Steane gadgets). -/
theorem tower_prepares (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    {ρ : Matrix (O → F2) (O → F2) ℂ} (h0 : X.Prepares 0 ρ) (n : ℕ) :
    (tower X n).Prepares (towerFr X n) ρ :=
  steaneUnenc.prepares_levW 1 decTrX decTrZ 307 steane_rectBound.le steaneLogical
    steaneUnenc_isLogicalDecoding_steaneLogical steaneCertificate.wellFormed
    steaneUnenc_isWellFormed hX hXout hmeas h0 n

/-- **The Steane tower of a CSS state prepares the CSS state** at every level
(`tower_prepares` with `cssState_prepares`). -/
theorem tower_cssState_prepares {R : Type} [Fintype R] [DecidableEq R] (V : LinearCode F2 R)
    (n : ℕ) : (tower (cssState V) n).Prepares (towerFr (cssState V) n) (CSSInput.cssRho V) :=
  tower_prepares (cssState_wellFormed V) (cssState_out_mem V) (cssState_not_isMeas V)
    (cssState_prepares V) n

variable (X) in
/-- **The schedule of the Steane tower is wait complete for its output qubits** (Gottesman
`arXiv:1310.2984v3`, l.95: a time step in which a qubit experiences nothing is a wait location):
a qubit acted on before a time step has a location at that time step if it is acted on after it,
or if it is an output qubit and the time step is before the depth. The schedule is data
(`towerSched`), sequential inside a rectangle; a qubit that is not an output has no wait after its
last location. -/
theorem isWaitComplete_towerSched (n : ℕ) :
    (towerSched X n).IsWaitComplete (univ.map (tower X n).out) := by
  cases n with
  | zero => exact (Frag.Sched.seq X.circ.frag).isWaitComplete_wc _
  | succ n =>
    exact ((towerSched X n).step steaneUnenc 307 steane_rectBound.le).isWaitComplete_wc _

variable (X) in
/-- **The depth of the Steane tower**: the schedule of level `n` has depth at most
`327 ^ n (|X| + 1)`, `|X|` the number of locations of `X` (`depth_schedW_le` with the rectangle
bound `307` and the `20` locations of the decoding gadget). -/
theorem depth_towerSched_le (n : ℕ) :
    (towerSched X n).depth ≤ 327 ^ n * (Fintype.card X.circ.Loc + 1) := by
  have h := steaneUnenc.depth_schedW_le 1 decTrX decTrZ 307 steane_rectBound.le X n
  rwa [card_steaneUnenc_loc] at h

omit [DecidableEq O] in
/-- **The prefactor of the failure bound of the Steane tower over a preparation fit for a
tower** on `m` output qubits is at most `(m + 1) (m + m²)`: the base completed with waits has at
most `|Q| |Loc| + |Loc|` locations (`card_wcBase_loc_le`), with `|Q| ≤ m` and `|Loc| ≤ m + m²`
(`OutCirc.IsTowerPrep`). -/
theorem towerBase_le_of_isTowerPrep (hX : X.IsTowerPrep) :
    towerBase X ≤ (Fintype.card O + 1) * (Fintype.card O + Fintype.card O ^ 2) := by
  have h1 := card_wcBase_loc_le X
  have h2 := Nat.mul_le_mul (Nat.succ_le_succ hX.card_q_le) hX.card_loc_le
  rw [Nat.succ_mul] at h2
  exact h1.trans h2

/-- **The size of the Steane tower of a preparation fit for a tower** at the level
`towerLevel β N`: for a preparation on `m` output qubits, at most
`towerBaseSize m (2 ((β + 1) ⌈log₂ N⌉ + 1)) ^ towerGrowthLog` qubits plus locations, with
`towerBaseSize m = (m + 1)³` (Gottesman `arXiv:1310.2984v3`, Sections 6–7: the ancilla factory
is `o(k)`; l.95: the waits are locations). The base completed with waits has at most
`|Q| + |Q| |Loc| + |Loc| ≤ (m + 1)³` qubits plus locations (`card_wcBase_loc_le`,
`SingleShotSpace.waitBase_le`), and one level multiplies them by at most
`padConst · 391 ≤ 2 ^ towerGrowthLog` (`card_levW_le`, `steaneUnenc_sizeConst`). -/
theorem card_tower_le (hX : X.IsTowerPrep) (β N : ℕ) :
    Fintype.card (tower X (towerLevel β N)).circ.Q +
        Fintype.card (tower X (towerLevel β N)).circ.Loc ≤
      towerBaseSize (Fintype.card O) * (2 * ((β + 1) * Nat.clog 2 N + 1)) ^ towerGrowthLog := by
  have h := steaneUnenc.card_levW_le 1 decTrX decTrZ 307 steane_rectBound.le
    steaneCertificate.wellFormed steaneUnenc_isWellFormed card_steaneUnenc_loc_le steane_ec_touch
    hX.wellFormed hX.out_mem hX.not_isMeas (towerLevel β N)
  rw [steaneUnenc_sizeConst] at h
  have hQ : Fintype.card (wcBase X).circ.Q = Fintype.card X.circ.Q :=
    Fintype.card_congr (Equiv.refl _)
  rw [hQ] at h
  refine h.trans (Nat.mul_le_mul ?_ ?_)
  · calc Fintype.card X.circ.Q + Fintype.card (wcBase X).circ.Loc
        ≤ Fintype.card X.circ.Q + (Fintype.card X.circ.Q * Fintype.card X.circ.Loc +
            Fintype.card X.circ.Loc) := Nat.add_le_add_left (card_wcBase_loc_le X) _
      _ ≤ towerBaseSize (Fintype.card O) := by
        rw [towerBaseSize, ← add_assoc]
        exact SingleShotSpace.waitBase_le hX.card_q_le hX.card_loc_le
  · rw [towerGrowthLog]
    exact (SingleShotSpace.towerGrowth_pow_le _).trans
      (Nat.pow_le_pow_left (two_pow_towerLevel_le β N) _)

end Facade

/-! ### The Steane tower as a tower of pairs -/

variable {Out P : Type} [Fintype P] [DecidableEq P]

/-- **The Steane tower of level `n`** over the preparation `X` of a pair (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 441–502; l.95: every idle qubit has a wait location): the
circuit `tower X n`, its tracking rule `towerFr X n`, its unencoding gadget `towerGadget X n` and
its schedule `towerSched X n`, wait complete for the output qubits. -/
noncomputable abbrev steanePT (X : OutCirc Out (P ⊕ P)) (n : ℕ) : PairTower Out P where
  out := tower X n
  fr := towerFr X n
  gadget := towerGadget X n
  sched := towerSched X n

/-- **The Steane tower delivers ancilla pairs** (Gottesman `arXiv:1310.2984v3`, Section 6,
lines 441–502, and l.95: every idle qubit has a wait location; FGL `arXiv:1808.03821`, Lemma 5).
Let the preparation `X` be well formed, act on every output qubit and never measure one, and let
`Sp` contain the images of the `Z`-type input errors of `X`. Then the Steane tower of level `n`
has quality modulo `Sp` for its failure event `towerFail X n`, with threshold
`steaneThreshold = 1 / (2 C(A, 2) padConst²)` (`A` the size of an extended rectangle of the Steane
gadgets), constant `steaneBadConst = 40 · padConst` (the decoding gadget has `20` locations, and
every location owns at most `padConst` locations with the waits), and failure probability
`towerBase X · p (C(A, 2) padConst² p) ^ (2 ^ n - 1)`, `towerBase X` the number of locations of
`X` completed with waits. -/
theorem steanePT_quality {X : OutCirc Out (P ⊕ P)} (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ) {Sp : Submodule F2 ((P ⊕ P) ⊕ (P ⊕ P) → F2)}
    (h0 : ∀ v : Symp X.circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap X.out (X.circ.frag.outFrame v 0)) ∈ Sp) :
    (steanePT X n).Quality Sp (towerFail X n) steaneThreshold steaneBadConst
      (fun p => towerBase X * (p * towerRatio p ^ (2 ^ n - 1))) :=
  ⟨tower_isUnencodingSound hX hXout hmeas n (S := Sp.comap (pairSymp (Q := P)).toLinearMap) h0,
    fun o _ hp hθ => enumerator_towerGadget_bad_le hX hXout hmeas n o hp hθ,
    fun hμ hp hθ hΦ => sum_towerFail_le hX hXout hmeas n hμ hp hθ hΦ⟩

end Steane

end FTQCLean.Tower
