/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Register.REncoder
import FTQCLean.Codes.Quantum.BinaryHamming
import FTQCLean.Codes.Quantum.CSSReindex

/-!
# The `[[15, 7, 3]]` quantum Hamming code `Q_4` with an explicit logical basis

The quantum Hamming code `Q_4` of Yamasaki–Koashi (arXiv:2207.08826v3, Section "Concatenated
code constructed from a sequence of quantum Hamming codes", the first code `Q_{r_1}` with
`r_1 = 4` when the tower starts at `r = 4`), with its qubits numbered `0, …, 14`: qubit `j` is
the column `j + 1` of the binary Hamming matrix (bit `i` of `j + 1` is the entry of row `i`).

The seven logical qubits are read along the masks `428, 689, 794, 2198, 2339, 2573, 3008`
(`Q15.lvec`): `X̄_a = X^{L_a}`, `Z̄_a = Z^{L_a}`. The masks are orthonormal, orthogonal to the
simplex code, and of weight `1 mod 4`, so the transversal phase gate is the logical phase gate
on every logical qubit (Gottesman, Section 11.4). With a dual basis of the code (`Q15.hh`,
`Q15.phi`, found by `tools/hamming_design/dualbasis.py`) the stabilizer coset of every logical
configuration is cut out by the four Hamming checks and the seven logical parities
(`Q15.add_lword_mem_iff`), which is the description of the register encoder used by the numeric
certificates.

## Main definitions and results

* `Q15.equiv`: the numbering of the qubits of `Q_4`; `Q15.code`: `Q_4` on `Fin 15`.
* `Q15.mem_C_X`: the stabilizer vectors are the combinations of the rows of `Q15.hmat`.
* `Q15.distance_code`, `Q15.isSelfDual_code`: `Q_4` is a self-dual code of distance `3`.
* `Q15.add_lword_mem_iff`, `Q15.renc_isometry`: the register encoder of `Q_4`.
* `Q15.hammingNorm_lvec`: the logical masks have weight `1 mod 4`.
-/

namespace FTQCLean.Tower.Hamming.Q15

open BinaryHamming FTQCLean.Tower.CSS Matrix

/-- Bit `i` of a natural number as an element of `F₂`. -/
def bit (m i : ℕ) : F2 := if m.testBit i then 1 else 0

/-- The column `j + 1` of the binary Hamming matrix with four rows, a nonzero vector of `F₂^4`
(Yamasaki–Koashi, arXiv:2207.08826v3, the qubits of `Q_4`). -/
def col (j : Fin 15) : Qubit 4 :=
  ⟨fun i => bit (j.val + 1) i.val, by revert j; decide⟩

theorem col_bijective : Function.Bijective col := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · have h : ∀ j j' : Fin 15, col j = col j' → j = j' := by decide
    exact fun j j' => h j j'
  · rw [card_qubit, Fintype.card_fin]
    rfl

/-- The numbering of the qubits of `Q_4` along the columns of the Hamming matrix. -/
noncomputable def equiv : Fin 15 ≃ Qubit 4 :=
  Equiv.ofBijective col col_bijective

/-- The quantum Hamming code `Q_4 = CSS(C_4^⊥, C_4^⊥)` on the qubits `Fin 15` (Yamasaki–Koashi,
arXiv:2207.08826v3, Section "Concatenated code constructed from a sequence of quantum Hamming
codes"; Steane, PRA 54, 4741 (1996)). -/
noncomputable def code : CSSCode (Fin 15) :=
  (css 4 (by norm_num)).reindex equiv.symm

/-- The binary Hamming matrix with four rows, its columns numbered as the qubits of `Q15.code`. -/
def hmat : Matrix (Fin 4) (Fin 15) F2 := Matrix.of fun i j => bit (j.val + 1) i.val

/-- The `X`-type (equally `Z`-type) stabilizer vectors of `Q_4` are the combinations of the rows
of the Hamming matrix (Yamasaki–Koashi, arXiv:2207.08826v3, the code `C_r^⊥`). -/
theorem mem_C_X (y : Fin 15 → F2) : y ∈ code.C_X ↔ ∃ c, c ᵥ* hmat = y := by
  have hH : hmat = (binaryHammingMatrix (Fin 4)).submatrix (Equiv.refl _) equiv := by
    ext i j
    rfl
  rw [code, CSSCode.mem_reindex_C_X]
  change _ ∈ simplex 4 ↔ _
  rw [simplex_eq, ← LinearCode.mem_ofGenerator, hH, LinearCode.mem_ofGenerator_submatrix]

/-- `Q_4` is self-dual: `C_X = C_Z`. -/
theorem C_Z_eq : code.C_Z = code.C_X := rfl

/-- `Q_4` has distance `3` (Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_rate`). -/
theorem distance_code : code.toStabCode.distance = 3 := by
  rw [code, CSSCode.distance_reindex, distance_css]

/-- The logical masks of `Q_4`, as numbers whose bit `j` is the entry at qubit `j`. -/
def lg : Fin 7 → ℕ := ![428, 689, 794, 2198, 2339, 2573, 3008]

/-- The logical vectors `L_a` of `Q_4`: `X̄_a = X^{L_a}`, `Z̄_a = Z^{L_a}`. -/
def lvec (a : Fin 7) (j : Fin 15) : F2 := bit (lg a) j.val

/-- The vectors `h_i` of the dual basis: `H h_i = e_i` and `L h_i = 0`. -/
def hh : Matrix (Fin 15) (Fin 4) F2 :=
  Matrix.of fun j i => bit (![414, 685, 2227, 203] i) j.val

/-- The functionals `φ_k` of the dual basis: `φ_k · H_l = δ_{kl}`, `φ_k · L_a = 0`,
`φ_k · h_i = 0`. -/
def phi : Matrix (Fin 4) (Fin 15) F2 :=
  Matrix.of fun k j => bit (![24576, 20480, 17408, 13312] k) j.val

theorem hmat_mul_transpose : hmat * hmatᵀ = 0 := by
  ext i k
  simp only [Matrix.zero_apply]
  revert i k
  decide

theorem hmat_mul_lmat_transpose : hmat * (lmat lvec)ᵀ = 0 := by
  ext i k
  simp only [Matrix.zero_apply]
  revert i k
  decide

theorem lmat_mul_transpose : lmat lvec * (lmat lvec)ᵀ = 1 := by
  ext i k
  simp only [Matrix.one_apply]
  revert i k
  decide

/-- The dual-basis identity `1 = Hᵀ Φ + h H + Lᵀ L` over `F₂`. -/
theorem dualBasis_id : hmatᵀ * phi + hh * hmat + (lmat lvec)ᵀ * lmat lvec = 1 := by
  ext i k
  simp only [Matrix.add_apply, Matrix.one_apply]
  revert i k
  decide

/-- **The stabilizer cosets of `Q_4`**: `y` lies in the coset of the logical configuration `x`
exactly when it satisfies the four Hamming checks and its seven logical parities are `x`. -/
theorem add_lword_mem_iff (y : Fin 15 → F2) (x : Fin 7 → F2) :
    y + lword lvec x ∈ code.C_X ↔ hmat *ᵥ y = 0 ∧ lmat lvec *ᵥ y + x = 0 :=
  renc_checks_of_dualBasis hmat (mem_C_X) hmat_mul_transpose hmat_mul_lmat_transpose
    lmat_mul_transpose phi hh dualBasis_id y x

/-- No nonzero combination of the logical vectors is a stabilizer vector. -/
theorem lword_mem_imp (x : Fin 7 → F2) (h : lword lvec x ∈ code.C_X) : x = 0 := by
  have h' := (add_lword_mem_iff 0 x).1 (by rwa [zero_add])
  simpa [Matrix.mulVec_zero] using h'.2

/-- **The register encoder of `Q_4` is an isometry** (Gottesman, Section 5.1). -/
theorem renc_isometry (f : Symp (Fin 15) F2) :
    (renc code lvec f)ᴴ * renc code lvec f = 1 :=
  CSS.renc_isometry (C := code) lword_mem_imp f

/-- The logical masks have weight `1 mod 4`, so the transversal phase gate acts as the logical
phase gate on every logical qubit (Gottesman, Section 11.4). -/
theorem hammingNorm_lvec (a : Fin 7) : hammingNorm (lvec a) % 4 = 1 := by
  revert a
  decide

end FTQCLean.Tower.Hamming.Q15
