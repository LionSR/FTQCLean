/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Hamming.Q15Code
import FTQCLean.FT.Tower.CSS.Logical
import FTQCLean.FT.Tower.Certificates.Tracking

/-!
# The decoders of the `[[15, 7, 3]]` quantum Hamming code `Q_4`

The code-specific part of the checks of a register gadget set for `Q_4` (the decoder fields of
`FTQCLean.Tower.CSS.RChecks`, stated on the block `Fin 15`): the logical vectors `L_a` lie in
the normalizer, and the decoder of the logical qubit `a`,

`dec_a(u) = (u + e(H u)) · L_a`,

with `e(s)` the word of weight at most one with syndrome `s` (`Q15.rep1`), reads the shared
syndrome `H u` (`Q15.ruleDec`), ignores the stabilizers, reads the logical bit `l · L_a` of a
string `l` of the normalizer, and corrects one error on it (Yamasaki–Koashi, arXiv:2207.08826v3,
the decoding of `Q_r` by its Hamming syndrome; Gottesman, Section 5.2). The code has distance
three. As `Q_4` is self-dual, the same decoder serves the `Z`- and the `X`-outcomes.

## Main results

* `Q15.lvec_mem_dual`, `Q15.dec_add_mem`, `Q15.dec_logical`, `Q15.dec_add_of_le_one`,
  `Q15.dec_eq_eval`, `Q15.distGE_code`.
-/

namespace FTQCLean.Tower.Hamming.Q15

open BinaryHamming FTQCLean.Tower.CSS FTQCLean.Tower Matrix

/-- The number `∑_i s_i 2^i` of a syndrome. -/
def num (s : Fin 4 → F2) : ℕ := ∑ i, (s i).val * 2 ^ i.val

/-- The word of weight at most one with syndrome `s`: the qubit `j` with `j + 1 = num s`, and
`0` for the zero syndrome (Gottesman, Section 5.2, decoding of the Hamming code). -/
def rep1 (s : Fin 4 → F2) : Fin 15 → F2 := fun j => if j.val + 1 = num s then 1 else 0

theorem rep1_zero : rep1 0 = 0 := by decide

theorem hmat_mulVec_rep1 (s : Fin 4 → F2) : hmat *ᵥ rep1 s = s := by
  revert s
  decide

theorem rep1_single (j : Fin 15) (b : F2) : rep1 (hmat *ᵥ Pi.single j b) = Pi.single j b := by
  revert j b
  decide

theorem hmat_mulVec_lvec (a : Fin 7) : hmat *ᵥ lvec a = 0 := by
  revert a
  decide

/-- The logical vectors commute with the stabilizers: `L_a ∈ C_X^⊥`. -/
theorem lvec_mem_dual (a : Fin 7) : lvec a ∈ code.C_X.dual := by
  rw [LinearCode.mem_dual]
  intro x hx
  obtain ⟨v, rfl⟩ := (mem_C_X x).1 hx
  rw [← dotProduct_mulVec, hmat_mulVec_lvec, dotProduct_zero]

/-- A string of the normalizer has zero syndrome. -/
theorem hmat_mulVec_of_mem_dual {l : Fin 15 → F2} (hl : l ∈ code.C_X.dual) : hmat *ᵥ l = 0 := by
  funext i
  have hrow : hmat i ∈ code.C_X := (mem_C_X _).2 ⟨Pi.single i 1, by
    ext j
    simp [vecMul, dotProduct, Pi.single_apply]⟩
  exact (LinearCode.mem_dual.1 hl) _ hrow

/-- The decoder of the logical qubit `a`: `(u + e(H u)) · L_a` (Gottesman, Section 5.2). -/
def dec (a : Fin 7) (u : Fin 15 → F2) : F2 := (u + rep1 (hmat *ᵥ u)) ⬝ᵥ lvec a

/-- The decoder of the logical qubit `a` read through the syndrome `H u`, shared by the logical
qubits. -/
def ruleDec (a : Fin 7) : SynRule (Fin 15 → F2) (Fin 4 → F2) F2 where
  lin := (dotL (lvec a)).toAddMonoidHom
  syn := (mulVecLin hmat).toAddMonoidHom
  corr s := rep1 s ⬝ᵥ lvec a
  corr_zero := by rw [rep1_zero, zero_dotProduct]

/-- The decoders read the shared syndrome. -/
theorem ruleDec_syn (a : Fin 7) : (ruleDec a).syn = (mulVecLin hmat).toAddMonoidHom := rfl

/-- The decoders are their rules. -/
theorem dec_eq_eval (a : Fin 7) (u : Fin 15 → F2) : dec a u = (ruleDec a).eval u := by
  rw [dec, SynRule.eval, add_dotProduct]
  rfl

/-- The decoders ignore the stabilizers. -/
theorem dec_add_mem (a : Fin 7) {c : Fin 15 → F2} (hc : c ∈ code.C_X) (u : Fin 15 → F2) :
    dec a (c + u) = dec a u := by
  have h1 : hmat *ᵥ c = 0 := hmat_mulVec_of_mem_dual (code.orth hc)
  have h2 : c ⬝ᵥ lvec a = 0 := LinearCode.mem_dual.1 (lvec_mem_dual a) c hc
  rw [dec, dec, mulVec_add, h1, zero_add, add_assoc, add_dotProduct, h2, zero_add]

/-- The decoders read the logical bit of a string of the normalizer. -/
theorem dec_logical (a : Fin 7) {l : Fin 15 → F2} (hl : l ∈ code.C_X.dual) :
    dec a l = dotL (lvec a) l := by
  rw [dec, hmat_mulVec_of_mem_dual hl, rep1_zero, add_zero]
  rfl

/-- The decoders correct one error on a string of the normalizer. -/
theorem dec_add_of_le_one (a : Fin 7) {l : Fin 15 → F2} (hl : l ∈ code.C_X.dual)
    {d : Fin 15 → F2} (hd : hammingNorm d ≤ 1) : dec a (l + d) = dec a l := by
  have key : rep1 (hmat *ᵥ d) = d := by
    rcases eq_zero_or_exists_eq_single_of_hammingNorm_le_one hd with rfl | ⟨j, b, rfl⟩
    · rw [mulVec_zero, rep1_zero]
    · exact rep1_single j b
  have hdd : d + d = 0 := funext fun j => CharTwo.add_self_eq_zero (d j)
  rw [dec, dec, mulVec_add, hmat_mulVec_of_mem_dual hl, zero_add, key, rep1_zero, add_zero,
    add_assoc, hdd, add_zero]

/-- `Q_4` has distance at least three. -/
theorem distGE_code : code.toStabCode.DistGE 3 :=
  StabCode.le_distance_iff.1 (by rw [distance_code]; rfl)

end FTQCLean.Tower.Hamming.Q15
