/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Matrix.FinTwo
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The double check with `T` gates and its Clifford proxy

The double check of Gidney–Shutty–Jones (arXiv:2409.17595, §3, figure `cat-check-d3`) applies
`T†` to the data, measures `X^{⊗n}` through a folded GHZ state and applies `T` again, so that the
data undergo the measurement of `T X^{⊗n} T† = H_XY^{⊗n}`. `GHZDoubleCheckTri7.lean` and
`GHZDoubleCheckTri7Full.lean` analyse the Clifford form, with `S†` and `S` in place of `T†` and
`T`, which measures `S X^{⊗n} S† = Y^{⊗n}`. This file proves the single-qubit algebra relating
the two circuits and locates where the reduction of the fault analysis stops.

* `tM_mul_tM`, `tM_eq`, `conjTranspose_tM_eq`: `T² = S`, `T = T† S` and `T† = S† T`.
* `conj_eq_conj_proxy`: `T K T† = T† (S K S†) T` for every `K`. On the data register, where
  `T†` is the first gate and `T` the last, the `T` circuit is the Clifford proxy conjugated by
  the transversal `T`: same core, same measurements, input `T ψ` in place of `ψ`.
* `tM_mul_xM_mul_conjTranspose`, `hxyM_eq`: `T X T† = H_XY` with
  `H_XY = ω̄ ((1 + i)/2 · X + (1 − i)/2 · Z X)`, a superposition with equal weights of the two
  Pauli operators `X` and `Z X`, whereas the proxy has `S X S† = i Z X`, one Pauli operator.
* `tM_conj_hxyM`: `T H_XY T† = Y`: the observable of the `T` circuit is the proxy's `Ȳ` read
  through the same conjugation.

**Why the single-fault theorem does not transfer.** The proxy theorem
(`GHZDoubleCheck.single_fault_detected_or_harmless`, `undetected_harmful_iff`) says that every
single Pauli fault flips a detector or leaves the output `Ȳ` unflipped. In the `T` circuit,
(i) a Pauli fault in the core whose propagated data part has `X` support `A` reaches the output,
by `hxyM_eq` on each qubit of `A`, as a superposition of the `2^{|A|}` Pauli operators obtained
by multiplying by `Z` on subsets of `A`; the proxy follows one of them, and the others are not
single faults of the proxy model; (ii) the observable `H̄_XY` is not a Pauli operator and an
undetected residual logical `X̄` or `Ȳ` does not flip it but makes its outcome uniformly random,
so "does not flip the observable" is the wrong notion of harmless. The fault model needed is an
arbitrary operator at one location, and the property needed is that the postselected output is
proportional to the ideal output. That property is linear in the fault operator and so reduces
to the Pauli basis at each location of the `T` circuit itself, but there it requires every
undetected Pauli component to act as a stabilizer, a different enumeration over the expanded
components, together with a Hilbert-space semantics of the flat circuit with `T` layers. For
Pauli faults of the Clifford core between the `T†` and `T` layers both are in
`FTQCLean.Stabilizer.Measurement.GHZDoubleCheckTFaults`: there the `T` check is `T_D K T_D†` with
`K` the library's Kraus operator of the core, a core fault reaches the output as `T_D P T_D†` with
`P` its Clifford propagation, and `GHZDoubleCheckT.tCheck_single_fault` enumerates the faults.
**Scope restriction (Clifford proxy):** the noiseless action of the `T` check on code states,
faults before `T†` or after `T`, and the postselection statistics are not formalized; recorded
in `docs/paper-gaps/gsj24_transversal_hxy.tex`.

Source: C. Gidney, N. Shutty, C. Jones, *Magic state cultivation: growing T states as cheap as
CNOT gates*, arXiv:2409.17595, §3 and the figure `cat-check-d3`.
-/

open Matrix Complex ComplexConjugate

namespace GHZDoubleCheckT

variable {ω : ℂ}

/-- `H_XY = T X T†`, the matrix with off-diagonal entries `ω̄` and `ω`. -/
def hxyM (ω : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, conj ω; ω, 0]

/-- `T² = S` (GSJ, arXiv:2409.17595, §3). -/
theorem tM_mul_tM (hω : ω ^ 2 = I) : Matrix.diagPhase ω * Matrix.diagPhase ω
    = Matrix.diagPhase Complex.I := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagPhase, ← hω, sq]

/-- `T = T† S`. -/
theorem tM_eq (hω : ω ^ 2 = I) (hu : conj ω * ω = 1) :
    Matrix.diagPhase ω = (Matrix.diagPhase ω)ᴴ * (Matrix.diagPhase Complex.I) := by
  have h : conj ω * (ω * ω) = ω := by rw [← mul_assoc, hu, one_mul]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagPhase, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, ← hω, sq, h]

/-- `T† = S† T`. -/
theorem conjTranspose_tM_eq (hω : ω ^ 2 = I) (hu : conj ω * ω = 1) :
    (Matrix.diagPhase ω)ᴴ = (Matrix.diagPhase Complex.I)ᴴ * Matrix.diagPhase ω := by
  conv_lhs => rw [tM_eq hω hu]
  rw [conjTranspose_mul, conjTranspose_conjTranspose]

/-- Conjugation by `T` is conjugation by `S` followed by `T† · T`: `T K T† = T† (S K S†) T`.
Applied qubitwise, the `T` form of the double check (arXiv:2409.17595, figure
`cat-check-d3`) is its Clifford proxy conjugated by the transversal `T`. -/
theorem conj_eq_conj_proxy (hω : ω ^ 2 = I) (hu : conj ω * ω = 1)
    (K : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.diagPhase ω * K * (Matrix.diagPhase ω)ᴴ
      = (Matrix.diagPhase ω)ᴴ * ((Matrix.diagPhase Complex.I) * K * (Matrix.diagPhase Complex.I)ᴴ)
        * Matrix.diagPhase ω := by
  calc Matrix.diagPhase ω * K * (Matrix.diagPhase ω)ᴴ
    = (Matrix.diagPhase ω)ᴴ * (Matrix.diagPhase Complex.I) * K * ((Matrix.diagPhase Complex.I)ᴴ
      * Matrix.diagPhase ω) := by
        rw [← tM_eq hω hu, ← conjTranspose_tM_eq hω hu]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- `T X T† = H_XY`. -/
theorem tM_mul_xM_mul_conjTranspose : Matrix.diagPhase ω * FinTwo.pauliX * (Matrix.diagPhase ω)ᴴ
    = hxyM ω := by
  ext i j; fin_cases i <;> fin_cases j <;> 
    simp [Matrix.diagPhase, FinTwo.pauliX_eq, hxyM, Matrix.mul_apply, Fin.sum_univ_two,
      conjTranspose_apply]

/-- `H_XY = ω̄ ((1 + i)/2 · X + (1 − i)/2 · Z X)`: the image of a Pauli `X` fault under
conjugation by `T` is a superposition of two Pauli operators. -/
theorem hxyM_eq (hω : ω ^ 2 = I) (hu : conj ω * ω = 1) :
    hxyM ω = conj ω • ((((1 + I) / 2 : ℂ)) • FinTwo.pauliX + (
      ((1 - I) / 2 : ℂ)) • (FinTwo.pauliZ * FinTwo.pauliX)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hxyM, FinTwo.pauliX_eq,
    FinTwo.pauliZ_eq]
  · ring
  · linear_combination (conj ω) * hω - ω * hu

/-- `T H_XY T† = Y`: the observable `H_XY` of the `T` circuit corresponds to the proxy's `Y`. -/
theorem tM_conj_hxyM (hω : ω ^ 2 = I) : Matrix.diagPhase ω * hxyM ω * (Matrix.diagPhase ω)ᴴ
    = FinTwo.pauliY := by
  have h1 : ω * ω = I := by rw [← sq, hω]
  have h2 : conj ω * conj ω = -I := by
    rw [← map_mul, h1, conj_I]
  ext i j; fin_cases i <;> fin_cases j <;> 
    simp [Matrix.diagPhase, hxyM, FinTwo.pauliY_eq, Matrix.mul_apply, Fin.sum_univ_two,
      conjTranspose_apply, h1, h2]

end GHZDoubleCheckT
