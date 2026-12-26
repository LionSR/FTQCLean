/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.QuditBCH

/-!
# Quantum BCH codes

Let `n = 2^m - 1`, `h = ⌈m / 2⌉` and let `α` be a primitive element of `𝔽_{2^m}`. If
`δ ≤ 2^h - 1`, the binary narrow-sense BCH code of designed distance `δ` contains its dual (Steane;
Aly, Klappenecker and Sarvepalli). This is the case `q = 2` of `QuditBCH.dual_le`. By Frobenius the
even powers of `α` cost no parity checks (`binaryBCH_params`), so the CSS construction gives

`[[2^m - 1, ≥ 2^m - 1 - 2 m t, ≥ 2t + 1]]` for `2t + 1 ≤ 2^{⌈m/2⌉} - 1`

(`QuantumBCH.exists_quantumBCH`). For `m = 3` this is the Steane code; for `m = 7, t = 7` it is
a `[[127, ≥ 29, ≥ 15]]` code.

## References

* A. M. Steane, *Enlargement of Calderbank–Shor–Steane quantum codes*, IEEE Trans. Inf. Theory
  45 (1999).
* S. A. Aly, A. Klappenecker and P. K. Sarvepalli, *On quantum and classical BCH codes*, IEEE
  Trans. Inf. Theory 53 (2007), Theorem 2.
-/

open Module

namespace CyclicCode.QuantumBCH

variable {m : ℕ}

open QuditStabCode in
/-- **Quantum BCH codes.** For `m ≥ 2` and `2t + 1 ≤ 2^{⌈m/2⌉} - 1` there is a qubit
stabilizer code on `n = 2^m - 1` qubits with at least `n - 2mt` logical qubits and distance at
least `2t + 1`. -/
theorem exists_quantumBCH (hm : 2 ≤ m) {t : ℕ} (ht : 2 * t + 2 ≤ 2 ^ ((m + 1) / 2)) :
    ∃ (n : ℕ) (_ : NeZero n) (Q : QuditStabCode 2 (ZMod n)),
      n = 2 ^ m - 1 ∧ n - 2 * (t * m) ≤ Q.numLogical ∧ 2 * t + 1 ≤ Q.distance := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨α, hα⟩ := QuantumHamming.exists_primitive m (by omega)
  have hdual := QuditBCH.dual_le hm hα (δ := 2 * t + 1) (by omega)
  obtain ⟨hk, hd⟩ := binaryBCH_params hα t
  obtain ⟨hQ1, hQ2⟩ := quantum_params (p := 2) hdual (d := 2 * t + 1) hd
  refine ⟨2 ^ m - 1, inferInstance, _, rfl, ?_, hQ2⟩
  rw [GaloisField.finrank 2 (by omega : m ≠ 0)] at hk
  generalize finrank F2 (gen (2 ^ m - 1) (bchGen F2 α 1 (2 * t + 1))) = K at hk hQ1
  omega

end CyclicCode.QuantumBCH
