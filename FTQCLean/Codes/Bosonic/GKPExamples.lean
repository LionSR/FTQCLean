/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.GKPConcat
import FTQCLean.Codes.Bosonic.GKPOptimal
import FTQCLean.Codes.Bosonic.GKPStabilizer
import FTQCLean.Codes.Quantum.Small.CanonicalCodes

/-!
# Concatenated GKP codes from small stabilizer codes

Instances of Construction A (`FTQCLean.Codes.Bosonic.GKPStabilizer` and
`FTQCLean.Codes.Bosonic.GKPQudit`) for the small codes of the library. Concatenating a stabilizer
code of distance `d` on qudits of dimension `p` with the square GKP code on every mode gives a GKP
code with distance at least `√(d/p)` (arXiv:2109.14645v3, §5.1, eq. (65)):

* the five-qubit code `[[5, 1, 3]]`, the Steane code `[[7, 1, 3]]` and the Shor code `[[9, 1, 3]]`
  give GKP qubit codes with distance at least `√(3/2)`;
* the `[[4, 2, 2]]` code gives a GKP code with `4` levels and distance at least `1`;
* the qutrit code `[[3, 1, 2]]_3` gives a GKP qutrit code with distance at least `√(2/3)`;
* the five-qudit code `[[5, 1, 3]]_p` (`p` an odd prime) gives a GKP qudit code with `p` levels
  and distance at least `√(3/p)`.

The multi-mode qubit codes beat every single-mode GKP qubit code: `√(3/2)` exceeds the optimal
single-mode distance `3^{-1/4}` of the hexagonal code (`GKP.hexCode_distGE_optimal`).

With the hexagonal code on every mode instead (`FTQCLean.Codes.Bosonic.GKPConcat`) the same three
qubit codes give distance at least `3^{1/4}`, which exceeds `√(3/2)`.
-/

namespace GKP

/-! ### Qubit codes -/

/-- The GKP code of the five-qubit code encodes one qubit. -/
theorem fiveQubit_relIndex :
    FiveQubit513.cyclic.gkp.toAddSubgroup.relIndex
      (symplecticDual FiveQubit513.cyclic.gkp).toAddSubgroup = 4 := by
  rw [StabCode.relIndex_gkp, FiveQubit513.numLogical_cyclic]; norm_num

/-- The GKP code of the five-qubit code has distance at least `√(3/2)`. -/
theorem fiveQubit_distGE : DistGE FiveQubit513.cyclic.gkp (Real.sqrt (3 / 2)) := by
  simpa only [Nat.cast_ofNat] using StabCode.distGE_gkp FiveQubit513.distGE_cyclic

/-- The GKP code of the Steane code encodes one qubit. -/
theorem steane_relIndex :
    Steane713.code.gkp.toAddSubgroup.relIndex
      (symplecticDual Steane713.code.gkp).toAddSubgroup = 4 := by
  rw [StabCode.relIndex_gkp, Steane713.numLogical_code]; norm_num

/-- The GKP code of the Steane code has distance at least `√(3/2)`. -/
theorem steane_distGE : DistGE Steane713.code.gkp (Real.sqrt (3 / 2)) := by
  simpa only [Nat.cast_ofNat] using StabCode.distGE_gkp Steane713.distGE_code

/-- The GKP code of the Shor code encodes one qubit. -/
theorem shor_relIndex :
    Shor913.code.gkp.toAddSubgroup.relIndex
      (symplecticDual Shor913.code.gkp).toAddSubgroup = 4 := by
  rw [StabCode.relIndex_gkp, Shor913.numLogical_code]; norm_num

/-- The GKP code of the Shor code has distance at least `√(3/2)`. -/
theorem shor_distGE : DistGE Shor913.code.gkp (Real.sqrt (3 / 2)) := by
  simpa only [Nat.cast_ofNat] using StabCode.distGE_gkp Shor913.distGE_code

/-- The GKP code of the `[[4, 2, 2]]` code has `4` levels: `[Λ^⊥ : Λ] = 4²`. -/
theorem code422_relIndex :
    Code422.code.gkp.toAddSubgroup.relIndex
      (symplecticDual Code422.code.gkp).toAddSubgroup = 16 := by
  rw [StabCode.relIndex_gkp, Code422.numLogical_code]; norm_num

/-- The GKP code of the `[[4, 2, 2]]` code has distance at least `1`. -/
theorem code422_distGE : DistGE Code422.code.gkp 1 := by
  have := StabCode.distGE_gkp Code422.distGE_code
  norm_num at this
  exact this

/-- Concatenation beats one mode: the distance bound `√(3/2)` of the five-qubit, Steane and Shor
GKP codes exceeds the largest distance `3^{-1/4}` of a single-mode GKP qubit code. -/
theorem hexCode_dist_lt_sqrt_three_halves :
    (Real.sqrt (Real.sqrt 3))⁻¹ < Real.sqrt (3 / 2) := by
  have h1 : (Real.sqrt (Real.sqrt 3))⁻¹ < 1 := by
    rw [inv_lt_one₀ (Real.sqrt_pos.2 sqrt_three_pos)]
    rw [Real.lt_sqrt (by norm_num), one_pow, Real.lt_sqrt (by norm_num)]
    norm_num
  have h2 : 1 < Real.sqrt (3 / 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-! ### Concatenation with the hexagonal code -/

/-- `√3 · 3^{-1/4} = 3^{1/4}`. -/
theorem sqrt_three_mul_inv_sqrt_sqrt_three :
    Real.sqrt 3 * (Real.sqrt (Real.sqrt 3))⁻¹ = Real.sqrt (Real.sqrt 3) := by
  have hs : 0 < Real.sqrt (Real.sqrt 3) := Real.sqrt_pos.2 sqrt_three_pos
  have h2 : Real.sqrt 3 = Real.sqrt (Real.sqrt 3) ^ 2 :=
    (Real.sq_sqrt (Real.sqrt_nonneg 3)).symm
  calc Real.sqrt 3 * (Real.sqrt (Real.sqrt 3))⁻¹
      = Real.sqrt (Real.sqrt 3) ^ 2 * (Real.sqrt (Real.sqrt 3))⁻¹ := by rw [← h2]
    _ = Real.sqrt (Real.sqrt 3) := by rw [sq, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]

/-- The five-qubit code concatenated with the hexagonal GKP code encodes one qubit. -/
theorem fiveQubit_hexConcat_relIndex :
    (FiveQubit513.cyclic.gkpConcat hexCode).toAddSubgroup.relIndex
      (symplecticDual (FiveQubit513.cyclic.gkpConcat hexCode)).toAddSubgroup = 4 := by
  rw [StabCode.relIndex_gkpConcat hexCode_numLevels, FiveQubit513.numLogical_cyclic]; norm_num

/-- The five-qubit code concatenated with the hexagonal GKP code has distance at least
`3^{1/4} = √3 · 3^{-1/4}` (`StabCode.distGE_hexConcat`). -/
theorem fiveQubit_hexConcat_distGE :
    DistGE (FiveQubit513.cyclic.gkpConcat hexCode) (Real.sqrt (Real.sqrt 3)) := by
  have h := StabCode.distGE_hexConcat FiveQubit513.distGE_cyclic
  rwa [Nat.cast_ofNat, sqrt_three_mul_inv_sqrt_sqrt_three] at h

/-- The Steane code concatenated with the hexagonal GKP code has distance at least `3^{1/4}`. -/
theorem steane_hexConcat_distGE :
    DistGE (Steane713.code.gkpConcat hexCode) (Real.sqrt (Real.sqrt 3)) := by
  have h := StabCode.distGE_hexConcat Steane713.distGE_code
  rwa [Nat.cast_ofNat, sqrt_three_mul_inv_sqrt_sqrt_three] at h

/-- The Shor code concatenated with the hexagonal GKP code has distance at least `3^{1/4}`. -/
theorem shor_hexConcat_distGE :
    DistGE (Shor913.code.gkpConcat hexCode) (Real.sqrt (Real.sqrt 3)) := by
  have h := StabCode.distGE_hexConcat Shor913.distGE_code
  rwa [Nat.cast_ofNat, sqrt_three_mul_inv_sqrt_sqrt_three] at h

/-- The hexagonal base beats the square base: for a distance-`3` qubit code the bound `3^{1/4}`
of the hexagonal concatenation exceeds the bound `√(3/2)` of the square one
(`fiveQubit_distGE`). -/
theorem sqrt_three_halves_lt_sqrt_sqrt_three :
    Real.sqrt (3 / 2) < Real.sqrt (Real.sqrt 3) := by
  apply Real.sqrt_lt_sqrt (by norm_num)
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-! ### Qudit codes -/

/-- The GKP code of the qutrit code `[[3, 1, 2]]_3` has `3` levels: `[Λ^⊥ : Λ] = 3²`. -/
theorem qutrit312_relIndex :
    Qutrit312.code.gkp.toAddSubgroup.relIndex
      (symplecticDual Qutrit312.code.gkp).toAddSubgroup = 9 := by
  rw [QuditStabCode.relIndex_gkp, Qutrit312.numLogical_code]; norm_num

/-- The GKP code of the qutrit code `[[3, 1, 2]]_3` has distance at least `√(2/3)`. -/
theorem qutrit312_distGE : DistGE Qutrit312.code.gkp (Real.sqrt (2 / 3)) := by
  simpa only [Nat.cast_ofNat] using QuditStabCode.distGE_gkp Qutrit312.distGE_code

/-- The GKP code of the five-qudit code `[[5, 1, 3]]_p` has `p` levels: `[Λ^⊥ : Λ] = p²`. -/
theorem fiveQudit_relIndex (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    (FiveQudit513.code p hp).gkp.toAddSubgroup.relIndex
      (symplecticDual (FiveQudit513.code p hp).gkp).toAddSubgroup = p ^ 2 := by
  rw [QuditStabCode.relIndex_gkp, FiveQudit513.numLogical_code, pow_one]

/-- The GKP code of the five-qudit code `[[5, 1, 3]]_p` has distance at least `√(3/p)`. -/
theorem fiveQudit_distGE (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    DistGE (FiveQudit513.code p hp).gkp (Real.sqrt (3 / p)) := by
  simpa only [Nat.cast_ofNat] using QuditStabCode.distGE_gkp (FiveQudit513.distGE_code p hp)

end GKP
