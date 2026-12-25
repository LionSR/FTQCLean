/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.SplitLength
import FTQCLean.Codes.Quantum.TransversalT.SplitProj33
import FTQCLean.Codes.Quantum.TransversalT.SplitProj41

/-!
# Transversal `T` at distance 5 without Z stabilizers of weight at most 2: 49 qubits

**Theorem** (`fortyNine_le_card`). Let a CSS code with transversal `T` acting as a non-Clifford
gate (`IsTransversalTCode`) have X and Z distances at least 5, and suppose no nonzero Z
stabilizer or logical, `u ∈ D^⊥` with `x · u = 0`, has weight 1 or 2. Then `n ≥ 49`. The
Hilbert-space form is `fortyNine_le_card_of_transversalT`, where the extra hypothesis reads:
every nonzero Z stabilizer has weight at least 3.

The linear program is feasible at length 49, so the method gives nothing more. A 49-qubit
distance-5 triorthogonal code is known (Bravyi and Haah, Phys. Rev. A 86, 052329), and the
computer classification of Wills, Jain and Singh (arXiv:2609.30860, Table 2) finds no distance-5
generalised triorthogonal code shorter than 49. Whether a 49-qubit code satisfies the exact
hypotheses here (transversal `T` without Clifford correction, stabilizer weights divisible by 8)
is not checked; if one does, 49 is the exact minimum.

The extra hypothesis says that the columns of a generator matrix of `D + ⟨x⟩` are nonzero and
pairwise distinct, the "projective" condition of the classification of Wills, Jain and Singh
(arXiv:2609.30860, §I). Their class allows Clifford corrections; this theorem needs `T^{⊗n}` to
preserve the code exactly. It is not implied by the other hypotheses: a weight-2 Z stabilizer
`Z_i Z_j` ties qubits `i` and `j`, on which `T ⊗ T` acts as `S` on the pair. Without it the bound
is `n ≥ 33` (`thirtyThree_le_card`). A weight-1 Z stabilizer is a qubit fixed in `|0⟩` and could
be removed.

## Proof

The split linear program of `SplitLP.lean`, with the constraints that the split dual counts
vanish for even `s` and `1 ≤ s + t ≤ 2`, is infeasible at every length from 33 to 48
(`SplitProj33.lean`, `SplitProj41.lean`); below 33 the bound `thirtyThree_le_card` applies.
Padding by qubits in `|0⟩` would add a weight-1 Z stabilizer, so each length is refuted
separately.
-/

open Finset

namespace TransversalT

/-- The split linear program with no dual words of weight 1 or 2 in `y^⊥` is infeasible at
distance 5 and every length from 33 to 48. -/
theorem false_proj_5 {w N : ℕ} (hw : w % 2 = 1) (hdw : 5 ≤ w) (h33 : 33 ≤ w + N)
    (h48 : w + N ≤ 48) (L : SplitData w N 5)
    (hP : ∀ s t, s % 2 = 0 → 1 ≤ s + t → s + t ≤ 2 → L.E s t = 0) : False := by
  obtain ⟨n, hn⟩ : ∃ n, w + N = n := ⟨_, rfl⟩
  have h1 : 33 ≤ n := hn ▸ h33
  have h2 : n ≤ 48 := hn ▸ h48
  interval_cases n
  · exact false_p33_5 hw hdw hn L hP
  · exact false_p34_5 hw hdw hn L hP
  · exact false_p35_5 hw hdw hn L hP
  · exact false_p36_5 hw hdw hn L hP
  · exact false_p37_5 hw hdw hn L hP
  · exact false_p38_5 hw hdw hn L hP
  · exact false_p39_5 hw hdw hn L hP
  · exact false_p40_5 hw hdw hn L hP
  · exact false_p41_5 hw hdw hn L hP
  · exact false_p42_5 hw hdw hn L hP
  · exact false_p43_5 hw hdw hn L hP
  · exact false_p44_5 hw hdw hn L hP
  · exact false_p45_5 hw hdw hn L hP
  · exact false_p46_5 hw hdw hn L hP
  · exact false_p47_5 hw hdw hn L hP
  · exact false_p48_5 hw hdw hn L hP

variable {ι : Type*} [Fintype ι] {D : LinearCode (ZMod 2) ι} {x : ι → ZMod 2} {r d : ℕ}

/-- **A CSS code with transversal `T`, distance 5 and no Z stabilizer of weight 1 or 2 has at
least 49 qubits.** -/
theorem fortyNine_le_card (h : IsTransversalTCode D x r d) (hd : 5 ≤ d)
    (hZS : ∀ u ∈ D.dual, x ⬝ᵥ u = 0 → u ≠ 0 → 3 ≤ hammingNorm u) :
    49 ≤ Fintype.card ι := by
  classical
  by_contra hn
  have h33 := thirtyThree_le_card h hd
  obtain ⟨w, hw, hdw, hwn, L, hL⟩ := exists_splitData' h
  exact false_proj_5 hw (by omega) (show 33 ≤ w + (Fintype.card ι - w) by omega) (by omega)
    (L.ofLE hd) (hL hZS)

/-- **Distance 5 without Z stabilizers of weight 1 or 2: at least 49 qubits**, for a CSS code on
whose code space transversal `T` acts as a non-Clifford gate. -/
theorem fortyNine_le_card_of_transversalT [DecidableEq ι] {C : CSSCode ι}
    (hT : ∀ ψ ∈ C.toStabCode.codeSpace, (Clifford.transversalT ι).mulVec ψ ∈
      C.toStabCode.codeSpace)
    (hNC : ¬ ∃ c : ℂ, ∀ ψ ∈ C.toStabCode.codeSpace,
      ((Clifford.transversalT ι) ^ 4).mulVec ψ = c • ψ)
    (hX : C.XDistGE 5) (hZ : C.ZDistGE 5) (hZS : ∀ z ∈ C.C_Z, z ≠ 0 → 3 ≤ hammingNorm z) :
    49 ≤ Fintype.card ι := by
  obtain ⟨x, r, h⟩ := isTransversalTCode_of_transversalT hT hNC hX hZ
  refine fortyNine_le_card h le_rfl fun u hu _ hu0 => ?_
  by_cases huZ : u ∈ C.C_Z
  · exact hZS u huZ hu0
  · by_contra hlt
    exact huZ (hZ u hu (by omega))

end TransversalT
