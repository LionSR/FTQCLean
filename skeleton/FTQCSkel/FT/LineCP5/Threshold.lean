/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.Prepared
import FTQCLean.FT.Tower.CoherentChannelNoise
import FTQCLean.FT.Tower.PhaseCodeCausal

/-!
# Fault tolerance on a single line with a distance-5 code under completely positive noise

Gottesman, Section 15.2.2 (p. 284): with nearest-neighbour gates on a single line of qubits, a
faulty SWAP gate creates two errors in a block, and a code correcting two errors is
concatenated. This file proves the threshold of the `[[25, 1, 5]]` line tower
(`BS5Line.lineTower`) for the noise of Theorem 15.5: coherent non-Markovian noise with a shared
bath (`QCoh.QNoise`) and, as a special case, independent completely positive noise at every
location (`QCoh.ChanNoise`, eq. (15.33) in Kraus form), on the quantum circuit started in
`|0…0⟩`. Nothing is assumed of the levels: a fault of a SWAP location is any operator on its two
qubits.

## Main statements

* `BS5Line.toS`, `BS5Line.bornLaw_toS`: a CSS circuit as a Clifford circuit, with the same Born
  law.
* `BS5Line.wrongProbQ_line_le`, `BS5Line.exists_level_wrongProbQ_line` (**Theorem 15.5 on a
  single line**): for amplitudes `q ≤ 10⁻⁶⁰` the outcomes that the ideal logical circuit never
  produces have probability at most `((1 + q / 2 ^ m) ^ T - 1)²` at the level `m`.
* `BS5Line.exists_level_statDist_line_det`: a statistical distance for a logical circuit with a
  deterministic outcome.
* `BS5Line.exists_level_wrongProb_chan_line`, `BS5Line.exists_level_statDist_chan_line_det`:
  the same for independent completely positive noise.
* `BS5Line.memC`, `BS5Line.memLine`, `BS5Line.exists_level_statDist_chan_memLine` (**the memory
  on a single line**): a qubit prepared, stored for `T` time steps and measured gives the outcome
  `0` up to `ε` at all high levels, under every independent completely positive noise of
  amplitude at most `10⁻⁶⁰`.

## Restrictions

* CSS logical circuits (preparations, `CNOT`s on neighbours of the line, measurements) whose
  qubits are prepared first; the statistical distance is proved for deterministic outcomes, the
  general statement is on impossible outcomes.
* The closeness of a location to the ideal one is the amplitude form of `QCoh.ChanNoise`, not
  the diamond norm of eq. (15.31).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 16.3, Section 15.8.2 (eqs. (15.31)-(15.38)), Section 15.8.3
(Theorem 15.5, Lemma 15.7).
-/

open Finset QCoh BS5Inj CSSLine
open CSSTower (Circuit Op Fault)

namespace BS5Line

section Embed

variable {Out : Type}

/-- **A CSS circuit as a Clifford circuit**: no location is a Hadamard or a phase gate. -/
def toS (C : Circuit Out) : STower.Circuit Out :=
  { toHCircuit := { toCircuit := C, had := fun _ => false }, ph := fun _ => false,
    dg := fun _ => false }

theorem isCSS_toS (C : Circuit Out) : PhaseInput.IsCSS (toS C) := fun _ => ⟨rfl, rfl⟩

-- SKEL unit=g15.l5_thm size=S route=Kraus operators and records agree, as PhaseCausal.recDistI_css
/-- **The Born law of a CSS circuit as a Clifford circuit** is its Born law. -/
theorem bornLaw_toS [DecidableEq Out] (C : Circuit Out) (F : C.L → Fault) :
    (toS C).bornLaw F = C.bornLaw F := by
  sorry

end Embed

section Threshold

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Nontrivial H]

-- SKEL unit=g15.l5_thm size=M route=as QCoh.wrongProbQ_tower_le, with norm_sum_cbadLine_ne_le
/-- **Theorem 15.5 on a single line, the bound** (Gottesman, Section 15.2.2 with Theorem 15.5).
Let `X` be a CSS circuit with `T` locations whose `CNOT`s act on neighbours of a line and whose
qubits are prepared first, and let the level `m` of its `[[25, 1, 5]]` line tower undergo
coherent non-Markovian noise with a shared bath of amplitude `q ≤ 10⁻⁶⁰` per location. From
`|0⟩ ⊗ |0…0⟩ ⊗ h₀`, the final state gives an outcome that the ideal circuit never produces with
probability at most `(((1 + q_m) ^ T - 1) ‖h₀‖) ^ 2`, `q_m = cohRate q m ≤ q / 2 ^ m`. -/
theorem wrongProbQ_line_le [Finite Out] (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) (m : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60)
    (N : QNoise (toS (lineTower X m).C) H q) (h₀ : H) :
    wrongProbQ (toS X.C) (toS (lineTower X m).C) (N.evolution (initVec _ _ h₀)) ≤
      (((1 + cohRate q m) ^ Fintype.card X.C.L - 1) * ‖h₀‖) ^ 2 := by
  sorry

-- SKEL unit=g15.l5_thm size=S route=wrongProbQ_line_le, cohRate_le, limit as in LineAmplitude
/-- **Theorem 15.5 on a single line, the threshold**: for every amplitude `q ≤ 10⁻⁶⁰` and every
`ε > 0`, from some level on, the line tower under every coherent non-Markovian noise of
amplitude `q` gives an impossible outcome with probability at most `ε ^ 2 ‖h₀‖ ^ 2`. -/
theorem exists_level_wrongProbQ_line [Finite Out] (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ (N : QNoise (toS (lineTower X m).C) H q) (h₀ : H),
      wrongProbQ (toS X.C) (toS (lineTower X m).C) (N.evolution (initVec _ _ h₀)) ≤
        ε ^ 2 * ‖h₀‖ ^ 2 := by
  sorry

-- SKEL unit=g15.l5_thm size=S route=as QCoh.exists_level_statDist_le_det
/-- **Theorem 15.5 on a single line as a statistical distance, for a deterministic outcome**:
if the ideal logical circuit has one outcome, the outcome distribution of every high level of
the line tower, under isometric coherent noise of amplitude `q ≤ 10⁻⁶⁰`, is within `ε` of it. -/
theorem exists_level_statDist_line_det [Fintype Out] (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {o : Out}
    (hdet : ∀ o', o' ≠ o → X.C.bornLaw 0 o' = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : QNoise (toS (lineTower X m).C) H q, N.IsIsometric →
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (readQ (toS (lineTower X m).C)) (N.evolution (initVec _ _ h₀)))
          (X.C.bornLaw 0) ≤ ε := by
  sorry

end Threshold

section Channel

variable {Out : Type} [Fintype Out] [DecidableEq Out] {K : Type} [Fintype K]

-- SKEL unit=g15.l5_thm size=S route=exists_level_wrongProbQ_line on toQNoise, outDistQ_toQNoise
/-- **The single line under independent completely positive noise** (Gottesman, Section 15.2.2
with Section 15.8.2): for every amplitude `q ≤ 10⁻⁶⁰` and every `ε > 0`, from some level on,
every independent noise whose locations are within `q` of the ideal ones (eq. (15.33) in Kraus
form; a faulty SWAP location is any operation on its two qubits) gives an outcome that the ideal
logical circuit never produces with probability at most `ε`. -/
theorem exists_level_wrongProb_chan_line (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : ChanNoise (toS (lineTower X m).C) K q,
      ∑ o with X.C.bornLaw 0 o = 0, N.law o ≤ ε := by
  sorry

-- SKEL unit=g15.l5_thm size=S route=exists_level_statDist_line_det, toQNoise_isIsometric
/-- **The single line under independent completely positive noise, deterministic outcome**:
the outcome distribution of every high level is within statistical distance `ε` of the ideal
one. -/
theorem exists_level_statDist_chan_line_det (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {o : Out}
    (hdet : ∀ o', o' ≠ o → X.C.bornLaw 0 o' = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : ChanNoise (toS (lineTower X m).C) K q,
      statDist N.law (X.C.bornLaw 0) ≤ ε := by
  sorry

end Channel

/-! ### The memory on a single line -/

section Memory

/-- The locations of the memory: a preparation, `T` waits, a measurement. -/
def memOp (T : ℕ) (i : Fin (T + 2)) : Op Unit :=
  if i = 0 then .prep () else if i = Fin.last (T + 1) then .meas () else .wait ()

/-- **The memory circuit**: one qubit prepared in `|0⟩`, stored for `T` time steps and measured
in the `Z` basis; the outcome is the measured bit. -/
def memC (T : ℕ) : Circuit Bool where
  Q := Unit
  L := Fin (T + 2)
  prog := List.ofFn fun i : Fin (T + 2) => (i, memOp T i)
  nodup := by
    rw [List.map_ofFn]
    exact List.nodup_ofFn.mpr fun _ _ h => h
  complete l := by
    rw [List.map_ofFn]
    exact (List.mem_ofFn' _ _).mpr ⟨l, rfl⟩
  basis := fun _ => false
  readout := fun r => r (Fin.last (T + 1))

/-- The memory circuit on a line of one site. -/
def memLine (T : ℕ) : LinePlaced Bool where
  C := memC T
  N := 1
  e := Equiv.ofUnique Unit (Fin 1)

theorem lineNN_memLine (T : ℕ) : LineNN (memLine T).e (memLine T).C.prog :=
  fun _ _ a b h => absurd (Subsingleton.elim (α := Unit) a b) h

theorem firstPrep_memLine (T : ℕ) (a : (memLine T).C.Q) : FirstPrep (memLine T).C.prog a := by
  change FirstPrep (List.ofFn fun i : Fin (T + 2) => (i, memOp T i)) a
  cases a
  rw [List.ofFn_succ]
  simp [FirstPrep, memOp, Op.supp]

-- SKEL unit=g15.l5_thm size=M route=the frame of the qubit is clear after every prefix of the run
/-- The ideal memory always gives the outcome `0`. -/
theorem outcome_memC (T : ℕ) (ω : (memC T).L → Bool) : (memC T).outcome 0 ω = false := by
  sorry

variable {K : Type} [Fintype K]

-- SKEL unit=g15.l5_thm size=S route=exists_level_statDist_chan_line_det, bornLaw_zero, outcome_memC
/-- **The memory on a single line under completely positive noise** (Gottesman, Section 15.2.2
with Section 15.8.2). A qubit is prepared, stored for `T` time steps and measured. For every
amplitude `q ≤ 10⁻⁶⁰` and every `ε > 0`, from some level `m₀` on, the level `m` of its
`[[25, 1, 5]]` tower on a single line (all gates on neighbours, `lineNN_lineTower`), under every
independent noise whose locations are within `q` of the ideal ones, gives the outcome `0` up to
statistical distance `ε`. -/
theorem exists_level_statDist_chan_memLine (T : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (hq' : q ≤ 1 / 10 ^ 60) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : ChanNoise (toS (lineTower (memLine T) m).C) K q,
      statDist N.law (PauliFrame.pointDistOn false) ≤ ε := by
  sorry

end Memory

end BS5Line
