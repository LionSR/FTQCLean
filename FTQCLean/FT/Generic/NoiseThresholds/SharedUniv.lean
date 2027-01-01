/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.NoiseThresholds.SharedThreshold
import FTQCLean.FT.Generic.Stabilizer.Univ

/-!
# Universal computation with an environment shared by the gadgets of all levels

Theorem 14.7 for the noise of Definition 14.1 with one environment for all the locations that lie in
no gadget of error correction of any level, the gadgets of error correction reaching the
environments of their own block only (`FTQCLean.FT.Generic.NoiseThresholds.SharedThreshold`), with
no hypothesis on distillation: the distillation program of a Clifford + `T` word tolerates noise
with one environment shared by all its locations. The thresholds are those of the theorems for
block-local noise. The environment blocks of the circuit (`Kit.ESpec`), their state and the set of
the locations that reach them are arbitrary, and the number of rounds and the level do not depend on
them.

## Main statements

* `Kit.threshold_shared_cliffordT`, `Kit.threshold_shared_gateSet`: for a kit over the qubit
  alphabet; `SteaneKit.steane_threshold_shared_cliffordT`: for the Steane kit and `p ≤ 1 / 525000`.
* `StabKit.threshold_regs_shared_cliffordT`, `StabKit.threshold_regs_shared_gateSet`: with all
  logical qubits of a stabilizer code above the tower of a code with one logical qubit.
* `StabKit.statDist_tower_regs_shared_le`, `StabKit.statDist_tower_regs_shared_le_of_sharedTol`,
  `StabKit.threshold_tower_regs_shared_cliffordT`, `StabKit.threshold_tower_regs_shared_gateSet`:
  with all logical qubits of a stabilizer code at every level, below `StabKit.towThreshold`.

Circuits in time steps, whose operations are chosen by the records and which have a wait location on
every idle qubit, are treated in `FTQCLean.FT.Generic.Stabilizer.Adaptive`. A word is run one gate
after another here.

**Correction (the environments of error correction):** Theorems 14.6 and 14.7 are printed for
one environment shared by all the locations, gadgets of error correction included. Lemma 14.5 then
fails (`FTQCLean.FT.ExRec.SharedEnvironment.Env146Order`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 14.1, Theorems 10.4, 13.3, 14.6, 14.7 and 15.1, eq. (14.61),
Sections 13.3–13.5 and 14.3.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip KitMeas MemEC MemTower FProg SteaneKit MagicRealize

/-! ### One gadget table at all levels -/

namespace Kit

variable {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb]
  [Nonempty W] [Fintype Sc] [DecidableEq Sc] (K : Kit (alphabet True) (alphabet True) W Sc Rb)
  {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℕ}

/-- **Theorem 14.7 for a kit over the qubit alphabet with a shared environment, Clifford + `T`
words** (Gottesman, Theorems 10.4 and 14.7 with Definition 14.1 and Sections 13.3–13.5): under the
hypotheses of `Kit.threshold_cliffordT` and for the same rates, for noise whose locations in no
gadget of error correction share one environment. -/
theorem threshold_shared_cliffordT (hK : K.IsFTF t isInj) (hF : K.FragLocal isInj isInj)
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < K.univThreshold t (1 / 105))
    (gl : List (RGate ι)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ e : ESpec (alphabet True) (ι → F2), e.spec = cliffordTSpec gl r →
      ∀ (I : Type) [Fintype I] (ν : AdvNoise (K.elevel e l).noisy I),
        (∀ L, ν.rate L ≤ p) → statDist ν.out (wordLaw gl) ≤ ε := by
  obtain ⟨h1, h2⟩ := K.lt_univThreshold ht hp0 hp
  obtain ⟨r, hr⟩ := exists_sharedTol_cliffordTSpec gl (x := K.injRate t p) (by linarith)
    (half_pos hε)
  obtain ⟨l₀, h⟩ := K.exists_level_statDist_elevel_le hK hF ht hp0 h1 hr (half_pos hε)
  exact ⟨r, l₀, fun l hl e he I _ ν hν => (h l hl e he I ν hν).trans (add_halves ε).le⟩

/-- **Theorem 14.7 for a kit over the qubit alphabet with a shared environment, circuits over a
finite gate set** (Gottesman, Theorems 10.4 and 14.7 with Definition 14.1, Sections 13.3–13.5,
Section 15.1.1 and Theorem 15.1): under the hypotheses of `Kit.threshold_gateSet` and for the same
rates, for noise whose locations in no gadget of error correction share one environment.

Circuits of instruments chosen by the records, with intermediate measurements, under the same noise
(`Kit.ESpec`), are those of `StabKit.threshold_kit_instrument` and
`StabKit.threshold_stabCode_instrument` (`FTQCLean.FT.Generic.Stabilizer.Adaptive`). -/
theorem threshold_shared_gateSet (hK : K.IsFTF t isInj) (hF : K.FragLocal isInj isInj)
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < K.univThreshold t (1 / 105))
    {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)]
    [∀ g, Nonempty (κ g)] (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ)
    (c : List (Σ g, κ g ↪ ι)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate ι)) (r l₀ : ℕ), ∀ l, l₀ ≤ l → ∀ e : ESpec (alphabet True) (ι → F2),
      e.spec = cliffordTSpec gl r → ∀ (I : Type) [Fintype I]
        (ν : AdvNoise (K.elevel e l).noisy I),
        (∀ L, ν.rate L ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε := by
  obtain ⟨gl, hgl⟩ := exists_word_statDist_le U c hε
  obtain ⟨r, l₀, h⟩ := K.threshold_shared_cliffordT hK hF ht hp0 hp gl (half_pos hε)
  exact ⟨gl, r, l₀, fun l hl e he I _ ν hν => hgl _ (h l hl e he I ν hν)⟩

end Kit

namespace SteaneKit

open Kit

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Theorem 14.7 for the Steane kit with a shared environment, Clifford + `T` words** (Gottesman,
Theorems 10.4 and 14.7 with Definition 14.1 and Sections 13.3–13.5): the statement of
`SteaneKit.steane_threshold_cliffordT`, for every physical rate `p ≤ 1 / 525000`, for noise whose
locations in no gadget of error correction share one environment. -/
theorem steane_threshold_shared_cliffordT {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 525000)
    (gl : List (RGate ι)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ e : ESpec (alphabet True) (ι → F2), e.spec = cliffordTSpec gl r →
      ∀ (I : Type) [Fintype I] (ν : AdvNoise ((steaneKit True).elevel e l).noisy I),
        (∀ L, ν.rate L ≤ p) → statDist ν.out (wordLaw gl) ≤ ε := by
  obtain ⟨r, hr⟩ := exists_sharedTol_cliffordTSpec gl (steane_injRate_lt hp) (half_pos hε)
  rw [← steane_injRate] at hr
  obtain ⟨l₀, h⟩ := (steaneKit True).exists_level_statDist_elevel_le steane_isFTF steane_fragLocal
    le_rfl hp0 (by rw [steane_fragThreshold]; exact hp.trans_lt (by norm_num)) hr (half_pos hε)
  exact ⟨r, l₀, fun l hl e he I _ ν hν => (h l hl e he I ν hν).trans (add_halves ε).le⟩

end SteaneKit

namespace StabKit

open Kit

variable {κ : Type} [Fintype κ] [DecidableEq κ] {ι ι' : Type} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] {S : StabCode ι} {S' : StabCode ι'} {t t' : ℕ}

/-! ### One level of registers -/

/-- **Theorem 14.7 for all logical qubits of a stabilizer code with a shared environment,
Clifford + `T` words** (Gottesman, Theorems 10.4, 13.3 and 14.7 with Definition 14.1 and Sections
13.3–13.5): under the hypotheses of `StabKit.threshold_regs_stabCode_instrument` and for the same
rates, for noise whose locations in no gadget of error correction share one environment. -/
theorem threshold_regs_shared_cliffordT (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (hk' : S'.numLogical = 1) (ht : 1 ≤ t') (hd' : S'.DistGE (2 * t' + 1)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < (stabTable hk' hd' True).univThreshold t' (1 / 105)) (j₀ : Fin S.numLogical)
    (gl : List (RGate κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ e, e.spec = (wordSpec gl r).toReg j₀ → ∀ (I : Type) [Fintype I]
      (ν : AdvNoise ((stabTable hk' hd' True).elevel ((stabRegTable hk t True).eft e) l).noisy I),
      (∀ L, ν.rate L ≤ p) → statDist ν.out (wordLaw gl) ≤ ε := by
  obtain ⟨h1, h2⟩ := (stabTable hk' hd' True).lt_univThreshold ht hp0 hp
  obtain ⟨x, hx1, hx2⟩ := exists_between h2
  obtain ⟨r, hr⟩ := exists_sharedTol_wordSpec gl (x := x) (by linarith) (half_pos hε)
  obtain ⟨l₀, h⟩ := (stabTable hk' hd' True).exists_level_statDist_etop_le (stabRegTable hk t True)
    (stabRegTable_isFTF hk hd True) (stabRegTable_fragLocal hk t True)
    (stabTable_isFTF hk' hd' True) (stabTable_fragLocal hk' hd' True) ht hp0 h1 (hr.toReg j₀) hx1
    (half_pos hε)
  exact ⟨r, l₀, fun l hl e he I _ ν hν => (h l hl e he I ν hν).trans (add_halves ε).le⟩

/-- **Theorem 14.7 for all logical qubits of a stabilizer code with a shared environment, circuits
over a finite gate set** (Gottesman, Theorems 10.4, 13.3 and 14.7 with Definition 14.1,
Sections 13.3–13.5, Section 15.1.1 and Theorem 15.1): under the hypotheses of
`StabKit.threshold_regs_stabCode_instrument` and for the same rates, for noise whose locations in no
gadget of error correction share one environment. -/
theorem threshold_regs_shared_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (hk' : S'.numLogical = 1) (ht : 1 ≤ t') (hd' : S'.DistGE (2 * t' + 1)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < (stabTable hk' hd' True).univThreshold t' (1 / 105)) (j₀ : Fin S.numLogical)
    {G : Type} [Finite G] {η : G → Type} [∀ g, Fintype (η g)] [∀ g, DecidableEq (η g)]
    [∀ g, Nonempty (η g)] (U : ∀ g, Matrix.unitaryGroup (η g → F2) ℂ)
    (c : List (Σ g, η g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r l₀ : ℕ), ∀ l, l₀ ≤ l → ∀ e, e.spec = (wordSpec gl r).toReg j₀ →
      ∀ (I : Type) [Fintype I]
        (ν : AdvNoise ((stabTable hk' hd' True).elevel ((stabRegTable hk t True).eft e) l).noisy I),
        (∀ L, ν.rate L ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε := by
  obtain ⟨gl, hgl⟩ := exists_word_statDist_le U c hε
  obtain ⟨r, l₀, h⟩ := threshold_regs_shared_cliffordT hk hd hk' ht hd' hp0 hp j₀ gl (half_pos hε)
  exact ⟨gl, r, l₀, fun l hl e he I _ ν hν => hgl _ (h l hl e he I ν hν)⟩

/-! ### Registers at every level -/

/-- **Theorem 14.7 with all logical qubits of a stabilizer code at every level and a shared
environment** (Gottesman, Section 14.3 with Definition 14.1). Let `S` have a logical qubit and
distance at least `2 t + 1`, `t ≥ 1`. A circuit of Clifford gates, preparations and measurements
with `N` locations on registers of `k ^ L` qubits, with environment blocks, is simulated by `L`
levels of the concatenation of `S` with itself. Noise of a rate `p ≤ StabKit.towThreshold S t`, for
which the locations in no gadget of error correction share the environment of the environment
blocks, gives an outcome distribution within `N p / 2 ^ L` of the ideal one. -/
theorem statDist_tower_regs_shared_le {Out : Type} [Fintype Out] [DecidableEq Out]
    (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t) {u : Prop} (hu : ¬u) {L : ℕ}
    (e : ESpec (towA S.numLogical u L) Out) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towThreshold S t)
    {I : Type} [Fintype I] (ν : AdvNoise (elevSeq (towK hk t u) L e).noisy I)
    (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out e.spec.noisy.ideal ≤ ((e.spec.n + 2 : ℕ) : ℝ) * (p / 2 ^ L) :=
  statDist_elevSeq_le_of_isFT (towK_isFT hk hd hu) ht (one_le_size S t) (one_le_growth hk)
    (recSize_towK_le_real hk t u) hp0 hp e ν hν

/-- **Theorem 14.7 with all logical qubits of a stabilizer code at every level, with the magic state
and a shared environment** (Gottesman, Theorem 14.7 with Definition 14.1 and Section 13.5): the
bound of `StabKit.statDist_tower_regs_le_of_fragTol` for a circuit with environment blocks that
tolerates faults of the preparations of the magic state with one shared environment. -/
theorem statDist_tower_regs_shared_le_of_sharedTol {Out : Type} [Fintype Out] [DecidableEq Out]
    (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t) {u : Prop} {L : ℕ}
    {e : ESpec (towA S.numLogical u L) Out} {p x η : ℝ} {τ : Out → ℝ}
    (hs : e.spec.SharedTol (towInj S.numLogical u L) x η τ) (hp0 : 0 ≤ p)
    (hp : p ≤ towThreshold S t) (hx : 4 * (6 * wL S t) * p ≤ x) {I : Type} [Fintype I]
    (ν : AdvNoise (elevSeq (towK hk t u) L e).noisy I) (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out τ ≤ ((e.spec.n + 2 : ℕ) : ℝ) * (p / 2 ^ L) + η :=
  statDist_elevSeq_le (towK_isFTF hk hd u) (towK_fragLocal hk t u) ht (one_le_size S t)
    (one_le_growth hk) (recSize_towK_le_real hk t u) hp0 hp hs hx ν hν

/-- **Theorem 14.7 with all logical qubits of a stabilizer code at every level and a shared
environment, Clifford + `T` words** (Gottesman, Theorems 10.4, 13.3 and 14.7 with Definition 14.1
and Sections 13.3–13.5 and 14.3): under the hypotheses of `StabKit.threshold_tower_regs_instrument`
and for the same rates `p ≤ StabKit.towThreshold S t`, for noise whose locations in no gadget of
error correction of any level share one environment. -/
theorem threshold_tower_regs_shared_cliffordT (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towThreshold S t) (gl : List (RGate κ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r L₀ : ℕ, ∀ L ≥ L₀, ∀ (j₀ : Lam S.numLogical L)
      (e : ESpec (towA S.numLogical True (L + 1)) (κ → F2)),
      e.spec = towSpec (wordSpec gl r) L j₀ → ∀ (I : Type) [Fintype I]
        (ν : AdvNoise (elevSeq (towK hk t True) (L + 1) e).noisy I),
        (∀ l, ν.rate l ≤ p) → statDist ν.out (wordLaw gl) ≤ ε := by
  obtain ⟨r, hr⟩ := exists_sharedTol_wordSpec gl (injRate_tower_lt hk ht hp) (half_pos hε)
  obtain ⟨L₀, h⟩ := exists_level_mul_le ((wordSpec gl r).n + 2) p (half_pos hε)
  refine ⟨r, L₀, fun L hL j₀ e he I _ ν hν => ?_⟩
  have h1 : (towSpec (wordSpec gl r) L j₀).SharedTol (towInj S.numLogical True (L + 1)) _ (ε / 2)
    (wordLaw gl) := hr.toReg j₀
  rw [← he] at h1
  have h2 := statDist_tower_regs_shared_le_of_sharedTol hk hd ht h1 hp0 hp le_rfl ν hν
  have hn : e.spec.n = (wordSpec gl r).n := congrArg KSpec.n he
  rw [hn] at h2
  exact (h2.trans (add_le_add (h L hL) le_rfl)).trans (add_halves ε).le

/-- **Theorem 14.7 with all logical qubits of a stabilizer code at every level and a shared
environment, circuits over a finite gate set** (Gottesman, Theorems 10.4, 13.3 and 14.7 with
Definition 14.1, Sections 13.3–13.5 and 14.3, Section 15.1.1 and Theorem 15.1): under the hypotheses
of `StabKit.threshold_tower_regs_instrument` and for the same rates, for noise whose locations in no
gadget of error correction of any level share one environment. -/
theorem threshold_tower_regs_shared_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towThreshold S t)
    {G : Type} [Finite G] {η : G → Type} [∀ g, Fintype (η g)] [∀ g, DecidableEq (η g)]
    [∀ g, Nonempty (η g)] (U : ∀ g, Matrix.unitaryGroup (η g → F2) ℂ)
    (c : List (Σ g, η g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (j₀ : Lam S.numLogical L)
      (e : ESpec (towA S.numLogical True (L + 1)) (κ → F2)),
      e.spec = towSpec (wordSpec gl r) L j₀ → ∀ (I : Type) [Fintype I]
        (ν : AdvNoise (elevSeq (towK hk t True) (L + 1) e).noisy I),
        (∀ l, ν.rate l ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε := by
  obtain ⟨gl, hgl⟩ := exists_word_statDist_le U c hε
  obtain ⟨r, L₀, h⟩ := threshold_tower_regs_shared_cliffordT hk hd ht hp0 hp gl (half_pos hε)
  exact ⟨gl, r, L₀, fun L hL j₀ e he I _ ν hν => hgl _ (h L hL j₀ e he I ν hν)⟩

end StabKit

end HilbertMB
