/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.RandomGram
import FTQCSkel.FT.LineCP5.RandomWalk

/-!
# The statistical-distance threshold on a single line, for random outcomes

Gottesman, Section 15.2.2 (p. 284) with Theorem 15.5 (Section 15.8.3) and Section 15.8.2: the
single line of qubits with nearest-neighbour gates, the distance-5 Bacon–Shor code, and
independent completely positive noise, or coherent non-Markovian noise with a shared bath. The
first stage (`FTQCSkel.FT.LineCP5.Threshold`) bounds the probability of an outcome that the
ideal circuit never produces; this file bounds the statistical distance to the ideal outcome
distribution, for circuits whose outcome is random.

The proof is the Gram form of Lemma 14.5 (`QCoh.SimData`): the Gram matrix of two fault runs on
good fault paths, read through the decoder, is a multiple of the ideal distribution. Its two
inputs are Lemma 14.5 on the decoded records (`BS5Line.push_recDist_line`) and the lift of
spacetime stabilizers through one level of the line tower (`BS5Line.liftStab_line`): through the
compact `FT(C)` by bare logical operators (`BS5Line.spath_ftC`) and through the SWAP conversion
(`CSSLine.spath_conv`).

## Main statements

* `BS5Line.noAtt_subset_ancZ`: an occupant of a walk without charged location is an ancilla
  site, and the walk is that of a `CNOT` of a transversal gadget.
* `BS5Line.liftStab_line` (**Lemma 15.7 in Gram form, one level of the line tower**).
* `BS5Line.simData_lineTower`: the line tower simulates its logical circuit on good paths.
* `BS5Line.statDist_line_le`, `BS5Line.exists_level_statDist_line` (**Theorem 15.5 on a single
  line as a statistical distance**, coherent noise with a bath).
* `BS5Line.exists_level_statDist_chan_line` (**the single line under independent completely
  positive noise, random outcomes**).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 15.8.2, Section 15.8.3 (Theorem 15.5, Lemma 15.7),
Section 14.1 (Lemma 14.5, Theorem 14.6).
-/

open Finset QCoh BS5Tower BS5Inj CSSLine
open CSSTower (Op Lnk Circuit wir Fault)

namespace BS5Line

section Occupant

variable {Out : Type} {N : ℕ}

-- SKEL unit=g15.lr_thm size=M route=as BS5Line.attOK: data occupants have a location of the cell
/-- **An occupant without charged location is an ancilla site of a transversal gadget**: on
the line of the compact `FT(C)`, an occupant of the walk of a `CNOT` with no location of the
same cell acting on it next or before is an ancilla site, and the `CNOT` lies in a transversal
gadget. -/
theorem noAtt_subset_ancZ (C : Circuit Out) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    (y : (ftC false C).L × Op (C.Q × Fin 26)) (hy : y ∈ (ftC false C).prog) :
    noAtt (LineBitTower.linePath (e26 e)) (ftC false C).prog SameCell y ⊆ ancZ C y := by
  sorry

end Occupant

section Lift

variable {Out : Type} [Fintype Out] [DecidableEq Out] {N : ℕ}

-- SKEL unit=g15.lr_thm size=M route=spath_of_achain, spath_ftC, spath_conv, exists_achain_of_spath
/-- **Lemma 15.7 in Gram form, one level of the line tower.** Let `C` be a CSS circuit whose
qubits are prepared first and whose `CNOT`s act on neighbours of the line. Every spacetime
stabilizer of `C` avoiding a set `Ψ` of locations lifts, for any two fault paths of the line
circuit of `FT(C)` whose bad locations lie in `Ψ`, to a spacetime stabilizer of that circuit
avoiding both paths, whose record flip the decoder turns into the record flip of the
stabilizer of `C`. -/
theorem liftStab_line (C : Circuit Out) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    (hC : ∀ q, FirstPrep C.prog q) (Ψ : Finset C.L) (V : PFrame C.L C.Q)
    (hV : Stab (toS C) Ψ V) (Φ Φ' : Finset (lineConv (ftC false C) (e26 e)).L)
    (h : (lineLevelReduction C e hNN).bad Φ ∪ (lineLevelReduction C e hNN).bad Φ' ⊆ Ψ) :
    ∃ V' : PFrame (lineConv (ftC false C) (e26 e)).L (lineConv (ftC false C) (e26 e)).Q,
      Stab (toS (lineConv (ftC false C) (e26 e))) (Φ ∪ Φ') V' ∧
        ∀ r : (lineConv (ftC false C) (e26 e)).L → Bool,
          decStep C e (r + regRec (lineConv (ftC false C) (e26 e)).prog V'.flip) =
            decStep C e r + regRec C.prog V.flip := by
  sorry

-- SKEL unit=g15.lr_thm size=S route=induction on m as QCoh.exists_stab_of_lift; QCoh.baseStab
/-- **Spacetime stabilizers of the line tower**: for two fault paths of the level `m` whose
level-`0` fault paths are empty and every period `t` of the ideal record distribution of the
logical circuit, a spacetime stabilizer of the level `m` avoiding both paths shifts the decoded
record by `t`. -/
theorem exists_stab_lineTower (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ q, FirstPrep X.C.prog q) :
    ∀ (m : ℕ) (Φ Φ' : Finset (lineTower X m).C.L), cbadLine X h0 m Φ = ∅ →
      cbadLine X h0 m Φ' = ∅ → ∀ t : X.C.L → Bool, IsPeriod ((toS X.C).recDist 0) t →
        ∃ V : PFrame (lineTower X m).C.L (lineTower X m).C.Q,
          Stab (toS (lineTower X m).C) (Φ ∪ Φ') V ∧
            ∀ r, decLine X m (r + regRec (lineTower X m).C.prog V.flip) = decLine X m r + t := by
  sorry

-- SKEL unit=g15.lr_thm size=S route=readout_lineTower, push_recDist_line, exists_stab_lineTower
/-- **The line tower simulates its logical circuit on good fault paths**: the readout factors
through the decoder, Pauli faults on a fault path whose level-`0` fault path is empty give the
ideal decoded records, and spacetime stabilizers avoiding two such paths realize every period
of the ideal record distribution. -/
theorem simData_lineTower (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ q, FirstPrep X.C.prog q) (m : ℕ) :
    SimData (toS X.C) (toS (lineTower X m).C) (decLine X m)
      fun Φ => cbadLine X h0 m Φ = ∅ := by
  sorry

end Lift

section Threshold

variable {Out : Type} [Fintype Out] [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Nontrivial H]

-- SKEL unit=g15.lr_thm size=S route=SimData.statDist_le, norm_sum_cbadLine_ne_le, bornLaw_toS
/-- **Theorem 15.5 on a single line as a statistical distance, the bound** (Gottesman,
Section 15.2.2 with Theorem 15.5). Let `X` be a CSS circuit with `T` locations whose `CNOT`s act
on neighbours of a line and whose qubits are prepared first, and let the level `m` of its
`[[25, 1, 5]]` line tower undergo isometric coherent noise with a shared bath of amplitude
`q ≤ 10⁻⁶⁰` per location, with outcome-independent ideal bath dynamics. From
`|0⟩ ⊗ |0…0⟩ ⊗ h₀` with `‖h₀‖ = 1`, the outcome distribution is within `ε (2 + 3 ε)` of the
ideal outcome distribution of `X`, where `ε = (1 + q_m) ^ T - 1`, `q_m = cohRate q m`. -/
theorem statDist_line_le (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) (m : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60)
    (N : QNoise (toS (lineTower X m).C) H q) (hN : N.IsIsometric) (hB : N.BathIndep) (h₀ : H)
    (hn₀ : ‖h₀‖ = 1) :
    statDist (outDistQ (readQ (toS (lineTower X m).C)) (N.evolution (initVec _ _ h₀)))
        (X.C.bornLaw 0) ≤
      ((1 + cohRate q m) ^ Fintype.card X.C.L - 1) *
        (2 + 3 * ((1 + cohRate q m) ^ Fintype.card X.C.L - 1)) := by
  sorry

-- SKEL unit=g15.lr_thm size=S route=statDist_line_le, cohRate_le, limit as in LineAmplitude
/-- **Theorem 15.5 on a single line as a statistical distance, the threshold**: for every
amplitude `q ≤ 10⁻⁶⁰` and every `ε > 0`, from some level on, the outcome distribution of the
line tower under every isometric coherent noise of amplitude `q` with outcome-independent ideal
bath dynamics is within `ε` of the ideal outcome distribution of the logical circuit. -/
theorem exists_level_statDist_line (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : QNoise (toS (lineTower X m).C) H q, N.IsIsometric →
      N.BathIndep → ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (readQ (toS (lineTower X m).C)) (N.evolution (initVec _ _ h₀)))
          (X.C.bornLaw 0) ≤ ε := by
  sorry

end Threshold

section Channel

variable {Out : Type} [Fintype Out] [DecidableEq Out] {K : Type} [Fintype K]

-- SKEL unit=g15.lr_thm size=S route=exists_level_statDist_line on toQNoise, as chan_le on main
/-- **The single line under independent completely positive noise** (Gottesman, Section 15.2.2
with Section 15.8.2 and Theorem 15.5). Let `X` be a CSS circuit whose `CNOT`s act on neighbours
of a line and whose qubits are prepared first. For every amplitude `q ≤ 10⁻⁶⁰` and every
`ε > 0`, from some level of the `[[25, 1, 5]]` line tower on, every independent noise whose
locations are within `q` of the ideal ones (eq. (15.33) in Kraus form; a faulty SWAP location
is any operation on its two qubits) gives an outcome distribution within statistical distance
`ε` of the ideal one. -/
theorem exists_level_statDist_chan_line (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : ChanNoise (toS (lineTower X m).C) K q,
      statDist N.law (X.C.bornLaw 0) ≤ ε := by
  sorry

end Channel

end BS5Line
