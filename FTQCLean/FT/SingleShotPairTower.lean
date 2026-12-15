/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.UnencodeSupply
import FTQCLean.FT.Tower.UnencodeSize
import FTQCLean.FT.Tower.Steane.CSSTowerPrepares
import FTQCLean.FT.Tower.CSSPhase
import FTQCLean.FT.Tower.Sched

/-!
# Towers that deliver ancilla pairs

Gottesman (`arXiv:1310.2984v3`, Section 6, lines 441–449) performs the logical gates by
teleportation through an ancilla encoded in two blocks of the code, and prepares that ancilla by a
circuit simulated in a concatenated code and then decoded level by level, which leaves "a small
probability of complete failure of the ancilla, plus local stochastic noise" on its physical qubits
(Section 7, line 573). A tower of this kind is described here by four pieces of data and one
quality statement, so that the single-shot engine can take ancilla pairs from any such tower.

## Main definitions

* `FTQCLean.Tower.PairTower`: a circuit with output qubits on two blocks `P ⊕ P`, its tracking
  rule (the Pauli frame of the output read from the records), its unencoding gadget (the bad
  family of the locations that decode each output qubit), the residual error of its output as
  a function of the faults and the ideal record, by default the residual of the circuit, and the
  schedule of its circuit, by default the sequential one.
* `FTQCLean.Tower.PairTower.Quality`: what the tower delivers, modulo a subspace `Sp` of pairs of
  Pauli errors. Outside a failure event of the fault paths, the residual error of the output lies
  in the bad region of the gadget modulo `Sp`; below the threshold `θ` the bad family of every
  output qubit has enumerator at most `c p` at rate `p`, and under local stochastic fault paths of
  rate `p` the failure event has probability at most `φ p`.
* `FTQCLean.Tower.Steane.tower`, `FTQCLean.Tower.Steane.towerFr`,
  `FTQCLean.Tower.Steane.towerFail`, `FTQCLean.Tower.Steane.towerGadget`,
  `FTQCLean.Tower.Steane.towerSched`, `FTQCLean.Tower.Steane.towerBad`: the Steane tower of level
  `n` over a preparation `X`, its tracking rule, its failure event, its unencoding gadget, its
  schedule and the bad family of its failure event.
  Every consumer refers to the Steane tower through these names and the theorems below.
* `FTQCLean.Tower.Steane.towerRatio`, `FTQCLean.Tower.Steane.towerBase`,
  `FTQCLean.Tower.Steane.towerBaseSize`: the contraction ratio, the prefactor of the failure bound
  and the size factor.
* `FTQCLean.Tower.Steane.steaneThreshold`, `FTQCLean.Tower.Steane.steaneBadConst`: the threshold
  `1 / (2 C(A, 2))` and the constant of the bad families of the Steane towers;
  `FTQCLean.Tower.Steane.pairThreshold`, `FTQCLean.Tower.Steane.badConst`: the threshold and the
  constant shared by the towers of a menu, related to them by `slotPadConst`;
  `FTQCLean.Tower.Steane.towerGrowthLog`, `FTQCLean.Tower.Steane.pairBudgetExp`,
  `FTQCLean.Tower.Steane.slotBudgetExp`: the exponents of the size bounds.
* `FTQCLean.Tower.Steane.steanePT`: the Steane tower as a tower of pairs.

## Main statements

* `FTQCLean.Tower.PairTower.Quality.mono`: the quality is monotone in its parameters.
* `FTQCLean.Tower.Steane.tower_isUnencodingSound`, `FTQCLean.Tower.Steane.sum_towerFail_le`,
  `FTQCLean.Tower.Steane.enumerator_towerBad_le`,
  `FTQCLean.Tower.Steane.enumerator_towerGadget_bad_le`, `FTQCLean.Tower.Steane.tower_prepares`,
  `FTQCLean.Tower.Steane.card_tower_le`: soundness, failure probability, enumerators, preparation
  and size of the Steane tower.
* `FTQCLean.Tower.Steane.steanePT_quality`: the Steane tower has this quality with threshold
  `steaneThreshold`, constant `steaneBadConst` and failure probability
  `|X| p r(p) ^ (2 ^ n - 1)`, `r` the contraction ratio, modulo every subspace `Sp` that contains
  the images of the `Z`-type input errors of `X`.
-/

open Finset SmallSetFlip CircuitMemory

namespace FTQCLean.Tower

/-- **A tower that delivers an ancilla pair** on two blocks `P ⊕ P` (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 441–449): a circuit with its output qubits, the tracking
rule that reads the Pauli frame of the output from the records, the unencoding gadget, which
gives each output qubit a bad family of locations, and the residual error of the output with
faults `F` at the ideal record `s`. The residual is by default that of the circuit; a tower whose
output is measured further may carry another one, the error left on the output after these
measurements. The tower also carries a schedule of its circuit, by default the sequential one. -/
structure PairTower (Out P : Type) where
  /-- The circuit with its output qubits. -/
  out : OutCirc Out (P ⊕ P)
  /-- The tracking rule: the Pauli frame of the output as a function of the records. -/
  fr : (out.circ.Loc → F2) → Symp (P ⊕ P) F2
  /-- The unencoding gadget: the locations and bad family of each output qubit. -/
  gadget : UnencodeGadget out.circ.Loc (P ⊕ P)
  /-- The residual error of the output, with faults `F` at the ideal record `s`: by default the
  residual of the circuit, the error at the output corrected by the frame of the noisy record
  relative to the frame of the ideal record (`OutCirc.residual`). -/
  res : (out.circ.Loc → Symp out.circ.Q F2) → (out.circ.Loc → F2) → Symp (P ⊕ P) F2 :=
    out.residual fr
  /-- The schedule of the circuit (Gottesman `arXiv:1310.2984v3`, l.95: every location takes one
  time step): the time step of every location, by default its position in the order of the
  circuit (`Frag.Sched.seq`). A protocol runs the tower on this schedule. -/
  sched : out.circ.frag.Sched := Frag.Sched.seq _

variable {Out P : Type} [Fintype P] [DecidableEq P]

/-- **The quality of a tower that delivers an ancilla pair** (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 441–449, and Section 7, line 573: a small probability of complete failure of the
ancilla, plus local stochastic noise), modulo a subspace `Sp` of pairs of Pauli errors, for a
failure event `fail` of the fault paths, a threshold `θ`, a constant `c` and a failure bound `φ`:

* outside the failure event, for all faults on the fault path and every ideal record of positive
  probability, the residual error of the output, read as a pair of Pauli errors, lies in the bad
  region of the gadget modulo `Sp`;
* at every rate `0 ≤ p ≤ θ` the bad family of every output qubit has enumerator at most `c p`;
* at every rate `0 ≤ p ≤ θ`, under fault paths with a local stochastic law of rate `p` on a
  finite probability space, the failure event has probability at most `φ p`. -/
structure PairTower.Quality (Z : PairTower Out P)
    (Sp : Submodule F2 ((P ⊕ P) ⊕ (P ⊕ P) → F2)) (fail : Finset Z.out.circ.Loc → Prop)
    [DecidablePred fail] (θ c : ℝ) (φ : ℝ → ℝ) : Prop where
  /-- Outside the failure event the residual lies in the bad region modulo `Sp`. -/
  sound : ∀ (Φ : Finset Z.out.circ.Loc) (F : Z.out.circ.Loc → Symp Z.out.circ.Q F2),
    Z.out.circ.frag.Adm Φ F → ¬ fail Φ → ∀ s, Z.out.circ.frag.recLaw s ≠ 0 →
      IsSupportedMod (Sp.comap (pairSymp (Q := P)).toLinearMap) (Z.res F s)
        (sympRegion (Z.gadget.region Φ))
  /-- Below the threshold the bad family of every output qubit has enumerator at most `c p`. -/
  enumerator_bad_le : ∀ (o : P ⊕ P) {p : ℝ}, 0 ≤ p → p ≤ θ →
    (Z.gadget.bad o).enumerator (fun _ => p) ≤ c * p
  /-- Below the threshold the failure event of local stochastic fault paths has probability at
  most `φ p`. -/
  fail_le : ∀ {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {Φ : Ω → Finset Z.out.circ.Loc}
    {p : ℝ}, (∀ ω, 0 ≤ μ ω) → 0 ≤ p → p ≤ θ → IsLocalStochasticSet μ Φ p →
      ∑ ω with fail (Φ ω), μ ω ≤ φ p

omit [DecidableEq P] in
/-- **The quality is monotone**: it holds for a larger subspace, a smaller threshold, a larger
constant and a larger failure bound on the rates `0 ≤ p ≤ θ'`. -/
theorem PairTower.Quality.mono {Z : PairTower Out P}
    {Sp Sp' : Submodule F2 ((P ⊕ P) ⊕ (P ⊕ P) → F2)} {fail : Finset Z.out.circ.Loc → Prop}
    [DecidablePred fail] {θ θ' c c' : ℝ} {φ φ' : ℝ → ℝ} (h : Z.Quality Sp fail θ c φ)
    (hSp : Sp ≤ Sp') (hθ : θ' ≤ θ) (hc : c ≤ c') (hφ : ∀ p, 0 ≤ p → p ≤ θ' → φ p ≤ φ' p) :
    Z.Quality Sp' fail θ' c' φ' where
  sound Φ F hF hf s hs := by
    obtain ⟨x, hx, hP⟩ := h.sound Φ F hF hf s hs
    exact ⟨x, Submodule.comap_mono hSp hx, hP⟩
  enumerator_bad_le o p hp hpθ :=
    (h.enumerator_bad_le o hp (hpθ.trans hθ)).trans (mul_le_mul_of_nonneg_right hc hp)
  fail_le hμ hp hpθ hΦ := (h.fail_le hμ hp (hpθ.trans hθ) hΦ).trans (hφ _ hp hpθ)

namespace Steane

/-! ### The Steane tower

Every consumer refers to the Steane tower through the declarations of this section: the circuit
`tower X n`, its tracking rule, failure event, unencoding gadget, schedule and bad family, the
contraction ratio, and the constants. -/

section Tower

variable {Out O : Type} [Fintype O] [DecidableEq O]

/-- **The Steane tower of level `n`** over the preparation `X` (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 441–502): `X` simulated in the Steane code concatenated `n` times and decoded
level by level. -/
noncomputable abbrev tower (X : OutCirc Out O) (n : ℕ) : OutCirc Out O :=
  steaneUnenc.lev X n

/-- **The tracking rule of the Steane tower**: the Pauli frame of the output read from the
records, with the majority rules `decTrX`, `decTrZ` of the decoding gadget. -/
noncomputable abbrev towerFr (X : OutCirc Out O) (n : ℕ) :
    ((tower X n).circ.Loc → F2) → Symp O F2 :=
  steaneUnenc.frLev X decTrX decTrZ n

/-- **The failure event of the Steane tower**: some location of `X` is effectively faulty after
the `n` level reductions. -/
abbrev towerFail (X : OutCirc Out O) (n : ℕ) : Finset (tower X n).circ.Loc → Prop :=
  steaneUnenc.fail 1 X n

/-- **The unencoding gadget of the Steane tower**: the locations and the bad family of each
output qubit (FGL `arXiv:1808.03821`, Lemma 5). -/
noncomputable abbrev towerGadget (X : OutCirc Out O) (n : ℕ) :
    UnencodeGadget (tower X n).circ.Loc O :=
  steaneUnenc.unencodeGadget 1 X n

/-- **The schedule of the Steane tower**: the time step of every location of `tower X n`, here
the sequential schedule (`Frag.Sched.seq`), one location per time step in the order of the
circuit. -/
noncomputable def towerSched (X : OutCirc Out O) (n : ℕ) : (tower X n).circ.frag.Sched :=
  Frag.Sched.seq _

/-- **The bad family of the failure event of the Steane tower**: the union over the locations of
`X` of the bad families of the logical locations (Gottesman, Section 14.3, Lemma 14.5). -/
noncomputable abbrev towerBad (X : OutCirc Out O) (n : ℕ) : BadFamily (tower X n).circ.Loc :=
  univ.biUnion (steaneUnenc.failFam 1 X n)

/-- **The contraction ratio of the Steane tower** at rate `p`, `C(A, 2) p` with `A` the size of
an extended rectangle of the Steane gadgets (Gottesman, Theorem 14.6 with eq. (14.49)). -/
noncomputable abbrev towerRatio (p : ℝ) : ℝ :=
  steane.levelRatio 1 p

/-- **The prefactor of the failure bound of the Steane tower over `X`**: the number of locations
of `X`. -/
abbrev towerBase (X : OutCirc Out O) : ℕ :=
  Fintype.card X.circ.Loc

/-- **The size factor of the Steane tower over a preparation on `m` output qubits**: `2 m + m²`,
a bound on the qubits plus the locations of a preparation fit for a tower. -/
def towerBaseSize (m : ℕ) : ℕ := 2 * m + m ^ 2

theorem towerBaseSize_eq (m : ℕ) : towerBaseSize m = 2 * m + m ^ 2 := rfl

end Tower

/-! ### The constants -/

/-- **The threshold of the Steane towers**, `1 / (2 C(A, 2))` with `A` the size of an extended
rectangle of the Steane gadgets: below it `C(A, 2) p ≤ 1/2`. -/
noncomputable def steaneThreshold : ℝ :=
  1 / (2 * (steane.exRecBound.choose 2 : ℝ))

/-- **The constant of the bad families of the output qubits of a Steane tower**, `40`: twice the
`20` locations of the decoding gadget. -/
def steaneBadConst : ℕ := 40

/-- **The factor between the Steane tier and the menu tier of the constants**, `1`: the towers of
a menu share one threshold `pairThreshold = steaneThreshold / slotPadConst` and one constant
`badConst = steaneBadConst · slotPadConst`. -/
def slotPadConst : ℕ := 1

/-- **The threshold of the towers of a menu**, `steaneThreshold / slotPadConst`
(`pairThreshold_eq`), that is `1 / (2 C(A, 2))`. -/
noncomputable def pairThreshold : ℝ :=
  steaneThreshold / slotPadConst

/-- **The constant of the bad families of the towers of a menu**,
`steaneBadConst · slotPadConst`. -/
def badConst : ℕ := steaneBadConst * slotPadConst

/-- **The growth exponent of the Steane tower**: one level multiplies the qubits plus the
locations by at most `391 ≤ 2 ^ towerGrowthLog`. -/
def towerGrowthLog : ℕ := 9

/-- **The exponent of the tower budget of a pair ancilla**: the tower budget of every exponent
`e ≥ pairBudgetExp` bounds the size of the tower of a pair ancilla. -/
def pairBudgetExp : ℕ := 13

/-- **The exponent of the tower budget of a slot tower**: the tower budget of every exponent
`e ≥ slotBudgetExp` bounds the size of a slot tower with the concatenated 15-bit code. -/
def slotBudgetExp : ℕ := 21

theorem steaneBadConst_eq : steaneBadConst = 40 := rfl

theorem slotPadConst_eq : slotPadConst = 1 := rfl

theorem towerGrowthLog_eq : towerGrowthLog = 9 := rfl

theorem pairBudgetExp_eq : pairBudgetExp = 13 := rfl

theorem slotBudgetExp_eq : slotBudgetExp = 21 := rfl

/-! ### The relations among the exponents

Every relation among `towerGrowthLog`, `pairBudgetExp` and `slotBudgetExp` used elsewhere is one
of the following. -/

/-- **The growth exponent of the Steane tower fits the tower budget of a pair ancilla**:
`towerGrowthLog + 4 ≤ pairBudgetExp`, the factor `X ^ towerGrowthLog` of the size of the tower
within the factor `X ^ (e - 4)` of the tower budget of exponent `e ≥ pairBudgetExp`. -/
theorem towerGrowthLog_add_four_le_pairBudgetExp : towerGrowthLog + 4 ≤ pairBudgetExp := by
  rw [towerGrowthLog_eq, pairBudgetExp_eq]

/-- **The growth exponent of the Steane tower and the slots fit the tower budget of a slot
tower**: `towerGrowthLog + 12 ≤ slotBudgetExp`, the factor `X ^ (towerGrowthLog + 8)` of the size
of a slot tower within the factor `X ^ (e - 4)` of the tower budget of exponent
`e ≥ slotBudgetExp`. -/
theorem towerGrowthLog_add_twelve_le_slotBudgetExp : towerGrowthLog + 12 ≤ slotBudgetExp := by
  rw [towerGrowthLog_eq, slotBudgetExp_eq]

/-- The exponent of the tower budget of a slot tower is at least that of a pair ancilla. -/
theorem pairBudgetExp_le_slotBudgetExp : pairBudgetExp ≤ slotBudgetExp := by
  rw [pairBudgetExp_eq, slotBudgetExp_eq]
  norm_num

theorem steaneBadConst_pos : 0 < steaneBadConst := by
  rw [steaneBadConst]
  norm_num

theorem slotPadConst_pos : 0 < slotPadConst := by
  rw [slotPadConst]
  norm_num

theorem badConst_pos : 0 < badConst :=
  Nat.mul_pos steaneBadConst_pos slotPadConst_pos

theorem steaneBadConst_le_badConst : steaneBadConst ≤ badConst :=
  Nat.le_mul_of_pos_right _ slotPadConst_pos

theorem steaneThreshold_pos : 0 < steaneThreshold := by
  rw [steaneThreshold, cast_choose_exRecBound]
  norm_num

theorem pairThreshold_eq : pairThreshold = steaneThreshold / slotPadConst := rfl

theorem pairThreshold_pos : 0 < pairThreshold := by
  rw [pairThreshold_eq]
  exact div_pos steaneThreshold_pos (Nat.cast_pos.2 slotPadConst_pos)

theorem pairThreshold_le_steaneThreshold : pairThreshold ≤ steaneThreshold := by
  rw [pairThreshold_eq]
  exact div_le_self steaneThreshold_pos.le (Nat.one_le_cast.2 slotPadConst_pos)

/-- Below the threshold the Steane tower contracts: `towerRatio p ≤ 1/2`. -/
theorem towerRatio_le_half {p : ℝ} (hθ : p ≤ steaneThreshold) : towerRatio p ≤ 1 / 2 := by
  rw [steaneThreshold, cast_choose_exRecBound] at hθ
  have e : towerRatio p = (steane.exRecBound.choose 2 : ℝ) * p := by
    simp only [towerRatio, Gadgets.levelRatio, pow_one]
  rw [e, cast_choose_exRecBound]
  rw [le_div_iff₀ (by norm_num)] at hθ
  linarith

theorem towerRatio_nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ towerRatio p :=
  steane.levelRatio_nonneg 1 hp

/-! ### The facade theorems -/

section Facade

variable {Out O : Type} [Fintype O] [DecidableEq O] {X : OutCirc Out O}

/-- **The Steane tower is sound** (Gottesman `arXiv:1310.2984v3`, Section 6, lines 449–502; FGL
`arXiv:1808.03821`, Lemma 5). Let the preparation `X` be well formed, act on every output qubit
and never measure one, and let `S` contain the images of the `Z`-type input errors of `X`. Then
outside the failure event of the Steane tower of level `n`, the residual of its output lies in
the bad region of its unencoding gadget modulo `S`. -/
theorem tower_isUnencodingSound (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ) {S : Submodule F2 (Symp O F2)}
    (h0 : ∀ v : Symp X.circ.Q F2, Symp.x v = 0 →
      Symp.comap X.out (X.circ.frag.outFrame v 0) ∈ S) :
    Gadgets.Unenc.IsUnencodingSound (tower X n) (towerFr X n) (towerGadget X n).region
      (towerFail X n) S :=
  (steaneUnenc.isUnencodingSound_lev_of_base 1 X steaneCertificate.isFT
    steaneCertificate.dist steaneCertificate.frameLogical steaneCertificate.tracked
    steaneUnenc_isDecoding steaneCertificate.wellFormed steaneUnenc_isWellFormed hX hXout
    steaneLogical
    (steaneCertificate.cert.supportedIn_of steaneCertificate.tracked steaneCertificate.R
      steaneCertificate.Rec steaneCertificate.cert_R steaneCertificate.cert_Rec)
    steaneLogical_supportedIn hmeas n le_rfl h0).mono
    (steaneUnenc.region_subset 1 X n)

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

variable (X)

/-- **The failure event of the Steane tower has a witness in its bad family.** -/
theorem not_avoiding_towerBad_of_fail (n : ℕ) {Φ : Finset (tower X n).circ.Loc}
    (h : towerFail X n Φ) : ¬ (towerBad X n).Avoiding Φ := by
  obtain ⟨L, hL⟩ := steaneUnenc.exists_not_avoiding_failFam 1 n _ h
  obtain ⟨f, hf, hfΦ⟩ := (BadFamily.not_avoiding_iff _ _).1 hL
  exact (BadFamily.not_avoiding_iff _ _).2 ⟨f, mem_biUnion.2 ⟨L, mem_univ _, hf⟩, hfΦ⟩

/-- **The doubly exponential bound** (Gottesman, Theorem 14.6 with eq. (14.49); AGP
`quant-ph/0504218`, §5): below the threshold, the bad family of the failure event of the Steane
tower of level `n` has enumerator at most `|X| p r(p) ^ (2 ^ n - 1)` at rate `p`, with `|X|` the
number of locations of `X` and `r` the contraction ratio. -/
theorem enumerator_towerBad_le (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hθ : p ≤ steaneThreshold) :
    (towerBad X n).enumerator (fun _ => p) ≤ towerBase X * (p * towerRatio p ^ (2 ^ n - 1)) := by
  refine (BadFamily.enumerator_biUnion_le _ _ fun _ => hp).trans ?_
  refine (sum_le_sum fun L _ => steaneUnenc.enumerator_failFam_le 1 X le_rfl n L hp
    ((towerRatio_le_half hθ).trans (by norm_num))).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- **The failure probability of the Steane tower** (Gottesman, Theorem 14.6 with eq. (14.49);
AGP `quant-ph/0504218`, §5): under faults with a local stochastic law of rate `p` below the
threshold, the failure event of the Steane tower of level `n` has probability at most
`|X| p r(p) ^ (2 ^ n - 1)`. -/
theorem sum_towerFail_le (n : ℕ) {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    {Φ : Ω → Finset (tower X n).circ.Loc} {p : ℝ} (hp : 0 ≤ p) (hθ : p ≤ steaneThreshold)
    (hΦ : IsLocalStochasticSet μ Φ p) :
    ∑ ω with towerFail X n (Φ ω), μ ω ≤ towerBase X * (p * towerRatio p ^ (2 ^ n - 1)) :=
  steaneUnenc.prob_fail_le 1 X hμ n hp hΦ le_rfl ((towerRatio_le_half hθ).trans (by norm_num))

/-- **The bad families of the unencoding gadget of the Steane tower** have enumerator at most
`steaneBadConst p` at rate `p` below the threshold (Gottesman `arXiv:1310.2984v3`, Section 6,
line 455; FGL `arXiv:1808.03821`, Lemma 5): the decoding gadget has `20` locations. -/
theorem enumerator_towerGadget_bad_le (n : ℕ) (o : O) {p : ℝ} (hp : 0 ≤ p)
    (hθ : p ≤ steaneThreshold) :
    ((towerGadget X n).bad o).enumerator (fun _ => p) ≤ steaneBadConst * p := by
  have h := steaneUnenc.enumerator_regFam_le_two_mul 1 X n o hp (towerRatio_le_half hθ)
  rw [card_steaneUnenc_loc] at h
  exact h.trans_eq (by rw [steaneBadConst]; norm_num)

/-- **The Steane tower prepares the state of its preparation** (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 449–502): if the well formed preparation `X` prepares `ρ` with the zero frame,
acts on every output qubit and never measures one, the Steane tower of every level `n` prepares
`ρ` with its tracking rule. -/
theorem tower_prepares {X : OutCirc Out O} (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    {ρ : Matrix (O → F2) (O → F2) ℂ} (h0 : X.Prepares 0 ρ) (n : ℕ) :
    (tower X n).Prepares (towerFr X n) ρ :=
  steane_prepares_lev hX hXout hmeas h0 n

/-- **The Steane tower of a CSS state prepares the CSS state** at every level
(`tower_prepares` with `cssState_prepares`). -/
theorem tower_cssState_prepares {R : Type} [Fintype R] [DecidableEq R] (V : LinearCode F2 R)
    (n : ℕ) : (tower (cssState V) n).Prepares (towerFr (cssState V) n) (CSSInput.cssRho V) :=
  tower_prepares (cssState_wellFormed V) (cssState_out_mem V) (cssState_not_isMeas V)
    (cssState_prepares V) n

/-- **The size of the Steane tower of a preparation fit for a tower** at the level
`towerLevel β N`: for a preparation on `m` output qubits, at most
`towerBaseSize m (2 ((β + 1) ⌈log₂ N⌉ + 1)) ^ towerGrowthLog` qubits plus locations
(Gottesman `arXiv:1310.2984v3`, Sections 6–7: the ancilla factory is `o(k)`). -/
theorem card_tower_le {X : OutCirc Out O} (hX : X.IsTowerPrep) (β N : ℕ) :
    Fintype.card (tower X (towerLevel β N)).circ.Q +
        Fintype.card (tower X (towerLevel β N)).circ.Loc ≤
      towerBaseSize (Fintype.card O) * (2 * ((β + 1) * Nat.clog 2 N + 1)) ^ towerGrowthLog :=
  card_lev_le_of_isTowerPrep hX β N

end Facade

/-! ### The Steane tower as a tower of pairs -/

variable {Out P : Type} [Fintype P] [DecidableEq P]

/-- **The Steane tower of level `n`** over the preparation `X` of a pair: the circuit `tower X n`,
its tracking rule `towerFr X n`, its unencoding gadget `towerGadget X n` and its schedule
`towerSched X n`. -/
noncomputable abbrev steanePT (X : OutCirc Out (P ⊕ P)) (n : ℕ) : PairTower Out P where
  out := tower X n
  fr := towerFr X n
  gadget := towerGadget X n
  sched := towerSched X n

/-- **The Steane tower delivers ancilla pairs** (Gottesman `arXiv:1310.2984v3`, Section 6,
lines 441–502; FGL `arXiv:1808.03821`, Lemma 5). Let the preparation `X` be well formed, act on
every output qubit and never measure one, and let `Sp` contain the images of the `Z`-type input
errors of `X`. Then the Steane tower of level `n` has quality modulo `Sp` for its failure event
`towerFail X n`, with threshold `steaneThreshold = 1 / (2 C(A, 2))` (`A` the size of an extended
rectangle of the Steane gadgets; below it `C(A, 2) p ≤ 1/2`), constant `steaneBadConst`
(twice the `20` locations of the decoding gadget), and failure probability
`|X| p (C(A, 2) p) ^ (2 ^ n - 1)`, `|X|` the number of locations of `X`. -/
theorem steanePT_quality {X : OutCirc Out (P ⊕ P)} (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ) {Sp : Submodule F2 ((P ⊕ P) ⊕ (P ⊕ P) → F2)}
    (h0 : ∀ v : Symp X.circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap X.out (X.circ.frag.outFrame v 0)) ∈ Sp) :
    (steanePT X n).Quality Sp (towerFail X n) steaneThreshold steaneBadConst
      (fun p => towerBase X * (p * towerRatio p ^ (2 ^ n - 1))) :=
  ⟨tower_isUnencodingSound hX hXout hmeas n (S := Sp.comap (pairSymp (Q := P)).toLinearMap) h0,
    fun o _ hp hθ => enumerator_towerGadget_bad_le X n o hp hθ,
    fun hμ hp hθ hΦ => sum_towerFail_le X n hμ hp hθ hΦ⟩

end Steane

end FTQCLean.Tower
