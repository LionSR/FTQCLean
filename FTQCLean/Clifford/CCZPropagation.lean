/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Hierarchy

/-!
# Propagation of a Pauli `X` through `CCZ`

The controlled-`Z` gate is the Pauli sum `CZ = ½(II + ZI + IZ − ZZ)`, and conjugating `X ⊗ I ⊗ I`
by `CCZ` gives `X ⊗ CZ = ½(XII + XZI + XIZ − XZZ)`: an `X` error before a `CCZ` becomes a
superposition of four Pauli strings after it.

**Local fix (coefficient `½`):** arXiv:2312.03982v1, Methods, paragraph "Clifford and non-Clifford
gates, and universality", prints the coefficient `1/4` in both identities. The correct coefficient
is `½`, as printed in arXiv:2403.03272v2, Fig. 5(a). The printed version is false
(`ccz_conj_X_ne_quarter`). Documented in `docs/paper-gaps/bluvstein24_ccz_coefficient.tex`.

## Main statements

* `Clifford.cz_eq_pauli_sum`: `CZ_{ab} = ½(1 + Z_a + Z_b − Z_a Z_b)`.
* `Clifford.ccz_conj_X`: `CCZ (X_a) CCZ† = X_a CZ_{bc}`.
* `Clifford.ccz_conj_X_eq_pauli_sum`: `CCZ (X_a) CCZ† = ½(X_a + X_a Z_b + X_a Z_c − X_a Z_b Z_c)`.
* `Clifford.ccz_conj_X_ne_quarter`: the coefficient `1/4` is wrong.
-/

open Matrix

namespace Clifford

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem toMatrix_Z_eq_diagonal (j : ι) :
    Pauli.toMatrix (Pauli.Z j) = diagonal fun s : ι → F2 => (-1 : ℂ) ^ (s j).val := by
  ext t s
  rw [Pauli.toMatrix_Z_apply, diagonal_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- **Pauli expansion of `CZ`** (arXiv:2312.03982v1, Methods, "Clifford and non-Clifford gates,
and universality"; with the coefficient corrected): `CZ_{ab} = ½(II + Z_a + Z_b − Z_a Z_b)`.

**Local fix (coefficient `½`):** the source prints `1/4`; see
`docs/paper-gaps/bluvstein24_ccz_coefficient.tex`. The identity also holds for `a = b`, where both
sides are `Z_a`. -/
theorem cz_eq_pauli_sum (a b : ι) :
    cz a b = (1 / 2 : ℂ) • (1 + Pauli.toMatrix (Pauli.Z a) + Pauli.toMatrix (Pauli.Z b) -
      Pauli.toMatrix (Pauli.Z a) * Pauli.toMatrix (Pauli.Z b)) := by
  rw [cz, toMatrix_Z_eq_diagonal, toMatrix_Z_eq_diagonal, diagonal_mul_diagonal, ← diagonal_one]
  simp only [diagonal_add, diagonal_sub, ← diagonal_smul]
  congr 1
  funext s
  simp only [Pi.smul_apply, smul_eq_mul]
  rcases F2.eq_zero_or_eq_one (s a) with ha | ha <;>
    rcases F2.eq_zero_or_eq_one (s b) with hb | hb <;>
    simp only [ha, hb, show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl] <;>
    norm_num

/-- Conjugation of `X_a` by `CCZ_{abc}` is `X_a CZ_{bc}` (arXiv:2403.03272v2, Fig. 5(a);
arXiv:2312.03982v1, Methods). -/
theorem ccz_conj_X {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) :
    ccz a b c * Pauli.toMatrix (Pauli.X a) * (ccz a b c)ᴴ =
      Pauli.toMatrix (Pauli.X a) * cz b c := by
  rw [ccz_mul_toMatrix_X hab hac, ccz_conjTranspose, Matrix.mul_assoc, ccz_mul_self,
    Matrix.mul_one]

/-- **Propagation of `X ⊗ I ⊗ I` through `CCZ`** (arXiv:2403.03272v2, Fig. 5(a); arXiv:2312.03982v1,
Methods, "Clifford and non-Clifford gates, and universality", with the coefficient corrected):
`CCZ (X_a) CCZ† = ½(X_a + X_a Z_b + X_a Z_c − X_a Z_b Z_c)`.

**Local fix (coefficient `½`):** arXiv:2312.03982v1 prints `1/4`; see
`docs/paper-gaps/bluvstein24_ccz_coefficient.tex`. -/
theorem ccz_conj_X_eq_pauli_sum {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) :
    ccz a b c * Pauli.toMatrix (Pauli.X a) * (ccz a b c)ᴴ =
      (1 / 2 : ℂ) • (Pauli.toMatrix (Pauli.X a) +
        Pauli.toMatrix (Pauli.X a) * Pauli.toMatrix (Pauli.Z b) +
        Pauli.toMatrix (Pauli.X a) * Pauli.toMatrix (Pauli.Z c) -
        Pauli.toMatrix (Pauli.X a) * Pauli.toMatrix (Pauli.Z b) * Pauli.toMatrix (Pauli.Z c)) := by
  rw [ccz_conj_X hab hac, cz_eq_pauli_sum, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add,
    Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]

/-- **The printed coefficient `1/4` is wrong.** The identity
`CCZ (X_a) CCZ† = ¼(X_a + X_a Z_b + X_a Z_c − X_a Z_b Z_c)` of arXiv:2312.03982v1, Methods, fails
for every three distinct qubits. -/
theorem ccz_conj_X_ne_quarter {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) :
    ccz a b c * Pauli.toMatrix (Pauli.X a) * (ccz a b c)ᴴ ≠
      (1 / 4 : ℂ) • (Pauli.toMatrix (Pauli.X a) +
        Pauli.toMatrix (Pauli.X a) * Pauli.toMatrix (Pauli.Z b) +
        Pauli.toMatrix (Pauli.X a) * Pauli.toMatrix (Pauli.Z c) -
        Pauli.toMatrix (Pauli.X a) * Pauli.toMatrix (Pauli.Z b) * Pauli.toMatrix (Pauli.Z c)) := by
  intro h
  set S := Pauli.toMatrix (Pauli.X a) + Pauli.toMatrix (Pauli.X a) * Pauli.toMatrix (Pauli.Z b) +
    Pauli.toMatrix (Pauli.X a) * Pauli.toMatrix (Pauli.Z c) -
    Pauli.toMatrix (Pauli.X a) * Pauli.toMatrix (Pauli.Z b) * Pauli.toMatrix (Pauli.Z c)
  have h2 := ccz_conj_X_eq_pauli_sum (b := b) hab hac
  rw [h] at h2
  -- `¼ S = ½ S` forces `S = 0`, but `S = 2 X_a CZ_{bc}` is invertible.
  have hS : S = 0 := by
    have : (1 / 4 : ℂ) • S - (1 / 2 : ℂ) • S = 0 := sub_eq_zero.2 h2
    rw [← sub_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  have hX : Pauli.toMatrix (Pauli.X a) * cz b c = 0 := by
    rw [← ccz_conj_X hab hac, ccz_conj_X_eq_pauli_sum hab hac]
    change (1 / 2 : ℂ) • S = 0
    rw [hS, smul_zero]
  have hinv :
      (Pauli.toMatrix (Pauli.X a) * cz b c) * (cz b c * Pauli.toMatrix (Pauli.X a)) = 1 := by
    have hcz : cz b c * cz b c = 1 := by
      rw [cz, diagonal_mul_diagonal]
      convert diagonal_one with s
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (cz b c), hcz, Matrix.one_mul,
      Pauli.toMatrix_mul_self_of_isHermitian (Pauli.isHermitian_X a)]
  rw [hX, Matrix.zero_mul] at hinv
  exact zero_ne_one hinv

end Clifford
