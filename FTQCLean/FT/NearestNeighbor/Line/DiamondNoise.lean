/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.Line.Threshold
import FTQCLean.FT.Tower.Coherent.ChannelNoise

/-!
# Independent noise in Kraus form with outcome-dependent environment amplitudes

Gottesman's independent error model (Section 15.8.2) purifies every noisy location with its
own environment (eq. (15.33)). `QCoh.ChanNoise` states the closeness of a location to the ideal
one with one environment amplitude per Kraus label. A location that prepares or measures is an
instrument, and the purification of the ideal instrument obtained from a diamond-norm bound
(eq. (15.31)) has an environment state for each recorded bit. This file states the Kraus form
with amplitudes depending on the recorded bit (`QCoh.KNoise`), a class of coherent noise with a
shared bath, and proves the threshold of the `[[25, 1, 5]]` tower on a single line for it.

## Main definitions

* `QCoh.KNoise`: independent noise in Kraus form; `QCoh.ChanNoise.toKNoise`.
* `QCoh.KNoise.lawOn`, `QCoh.KNoise.law`: the outcome distribution, on an input vector and on
  `|0…0⟩`; it is the Born rule over Kraus labels and records (`QCoh.QNoise.lawOn_ofInstruments`).

## Main statements

* `BS5Line.exists_level_wrongProb_knoise_line`, `BS5Line.exists_level_statDist_knoise_line_det`
  (**the single line under independent noise in Kraus form**).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 15.8.2 (eqs. (15.31)-(15.38)), Theorem 15.5.
-/

open Matrix Finset
open scoped InnerProductSpace MatrixOrder ComplexOrder

namespace QCoh

open CSSTower HTower STower CoherentTower

section Model

variable {Out : Type}

/-- **Independent noise on a Clifford circuit, in Kraus form with outcome-dependent
amplitudes** (Gottesman §15.8.2, eq. (15.33)), as a class of coherent noise: every location `l`
performs an instrument with the Kraus operators `M l k b` on its qubits (`k` a Kraus label, `b`
the recorded bit), trace preserving, and there are amplitudes `c l k b` such that
`∑_{k, b} (M l k b - c l k b K_b)ᴴ (M l k b - c l k b K_b) ≤ q²`: the purification
`∑_{k, b} M_{k b} ⊗ |k⟩` of the location is within `q` of the purification
`∑_b K_b ⊗ |c_b⟩` of the ideal instrument, whose environment state may depend on the recorded
bit. The noise with given `M` and `c` is `QCoh.QNoise.ofInstruments`; `QCoh.ChanNoise` is the
case of amplitudes independent of `b`. -/
abbrev KNoise (D : STower.Circuit Out) (K : Type) [Fintype K] (q : ℝ) : Type :=
  {N : QNoise D (Bath K) q // N.IsKraus}

/-- Independent noise with amplitudes independent of the recorded bit. -/
def ChanNoise.toKNoise {D : STower.Circuit Out} {K : Type} [Fintype K] {q : ℝ}
    (N : ChanNoise D K q) : KNoise D K q :=
  ⟨N.val, N.property.1⟩

namespace KNoise

variable {D : STower.Circuit Out} {K : Type} [Fintype K] {q : ℝ}

/-- **The outcome distribution of the circuit with independent noise on the input `φ`**, read
out through `f`. It is the Born rule over Kraus labels and records
(`QCoh.QNoise.lawOn_ofInstruments`). -/
noncomputable def lawOn [DecidableEq Out] (N : KNoise D K q) (φ : (D.Q → F2) → ℂ)
    (f : (D.L → Bool) → Out) : Out → ℝ :=
  N.val.lawOn φ f

/-- **The outcome distribution of the circuit with independent noise**, from `|0…0⟩`
(`QCoh.QNoise.law_ofInstruments`). -/
noncomputable def law [DecidableEq Out] (N : KNoise D K q) : Out → ℝ :=
  N.val.law

theorem law_toKNoise [DecidableEq Out] (N : ChanNoise D K q) : N.toKNoise.law = N.law := rfl

/-- **Independent noise is isometric**: every location preserves the norm of the states whose
cell is clear. -/
theorem isIsometric (N : KNoise D K q) : N.val.IsIsometric :=
  N.property.isIsometric

end KNoise

end Model

end QCoh

namespace BS5Line

open STower.Circuit (ofCSS ofCSS_bornLaw)

open QCoh CSSLine BS5Inj
open CSSTower (Circuit)

section Channel

variable {Out : Type} [Fintype Out] [DecidableEq Out] {K : Type} [Fintype K]

/-- **The single line under independent completely positive noise in Kraus form** (Gottesman,
Section 15.2.2 with Section 15.8.2): for every amplitude `q ≤ 10⁻⁶⁰` and every `ε > 0`, from
some level on, every independent noise whose locations are within `q` of the ideal ones
(eq. (15.33) in Kraus form, the environment of the ideal location depending on the recorded
bit) gives an outcome that the ideal logical circuit never produces with probability at most
`ε`. -/
theorem exists_level_wrongProb_knoise_line (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : KNoise (ofCSS (lineTower X m).C) K q,
      ∑ o with X.C.bornLaw 0 o = 0, N.law o ≤ ε := by
  obtain ⟨m₀, hm₀⟩ :=
    exists_level_wrongProbQ_line (H := Bath K) X h0 hP hq hq' (Real.sqrt_pos.mpr hε)
  refine ⟨m₀, fun m hm N => (sum_law_eq_wrongProbQ X.C N.val).trans_le ?_⟩
  have h := hm₀ m hm N.val (bathVac K)
  rwa [norm_bathVac, one_pow, mul_one, Real.sq_sqrt hε.le] at h

/-- **The single line under independent noise in Kraus form, deterministic outcome**: the
outcome distribution of every high level is within statistical distance `ε` of the ideal
one. -/
theorem exists_level_statDist_knoise_line_det (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ a, FirstPrep X.C.prog a) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {o : Out}
    (hdet : ∀ o', o' ≠ o → X.C.bornLaw 0 o' = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : KNoise (ofCSS (lineTower X m).C) K q,
      statDist N.law (X.C.bornLaw 0) ≤ ε := by
  obtain ⟨m₀, hm₀⟩ := exists_level_statDist_line_det (H := Bath K) X h0 hP hq hq' hdet hε
  exact ⟨m₀, fun m hm N => hm₀ m hm N.val N.isIsometric (bathVac K) (norm_bathVac K)⟩

end Channel

end BS5Line
