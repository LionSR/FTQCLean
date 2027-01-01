/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Decoding.ClusterSearch
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode

/-!
# Distances of 2D color codes by growing clusters

The search `ClusterSearch.grow` for a 2D color code with one logical qubit on an odd number of
qubits. The code has no symmetry that the search could use, so the clusters grow from every qubit
in turn, each search leaving out the qubits of the earlier ones. The matrix of the search
(`ColorComplex2D.clusterMatrix`) is the check matrix with its rows in the opposite order, so that
the search, which branches on the flipped check of largest row, branches on the flipped check of
smallest index, followed by the all-ones row, whose bit is the logical parity.

The logical operators of such a code have odd weight (`ColorComplex2D.odd_hammingNorm_one_add`),
so an even lower bound on the distance improves by one.

## Main statements

* `ColorComplex2D.xDistGE_of_grow`: a lower bound on the `X`-distance from a run of the search.
* `ColorComplex2D.xDistGE_succ_of_even`: an even lower bound on the `X`-distance improves by one.
-/

open Matrix ClusterSearch

namespace ColorComplex2D

section Odd

variable {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]

/-- On an odd number of qubits, every vector of the logical coset `1 + C_X` has odd weight. -/
theorem odd_hammingNorm_one_add (K : ColorComplex2D V F) (hodd : Odd (Fintype.card V))
    {y : V → F2} (hy : y ∈ K.toCSSCode.C_X) : Odd (hammingNorm (1 + y)) := by
  have heven := K.even_hammingNorm_C_X hy
  have hadd := hammingNorm_add_add_two_mul (1 : V → F2) y
  have hw : hammingNorm (1 : V → F2) = Fintype.card V := by rw [hammingNorm]; simp
  rw [hw] at hadd
  obtain ⟨m, hm⟩ := hodd
  obtain ⟨r, hr⟩ := heven
  rw [Nat.odd_iff]
  omega

/-- **An even lower bound improves by one**: the logical operators of a color code with one
logical qubit on an odd number of qubits have odd weight. -/
theorem xDistGE_succ_of_even (K : ColorComplex2D V F) (hodd : Odd (Fintype.card V))
    (hk : K.toStabCode.numLogical = 1) {d : ℕ} (hd : Even d) (h : K.toCSSCode.XDistGE d) :
    K.toCSSCode.XDistGE (d + 1) := by
  rw [xDistGE_iff_one_add K hodd hk] at h ⊢
  intro y hy
  have h1 := h y hy
  obtain ⟨m, hm⟩ := K.odd_hammingNorm_one_add hodd hy
  obtain ⟨r, hr⟩ := hd
  omega

end Odd

variable {n N : ℕ}

/-- The matrix of the search: the checks in the opposite order, then the all-ones row. -/
def clusterMatrix (K : ColorComplex2D (Fin n) (Fin N)) : Matrix (Fin (N + 1)) (Fin n) F2 :=
  Matrix.of fun r i => Fin.addCases (fun j => K.checkMatrix (Fin.rev j) i) (fun _ => 1) r

theorem clusterMatrix_mulVec_castAdd (K : ColorComplex2D (Fin n) (Fin N)) (v : Fin n → F2)
    (j : Fin N) : (K.clusterMatrix *ᵥ v) (Fin.castAdd 1 j) = (K.checkMatrix *ᵥ v) (Fin.rev j) := by
  simp [clusterMatrix, mulVec, dotProduct]

theorem clusterMatrix_mulVec_natAdd (K : ColorComplex2D (Fin n) (Fin N)) (v : Fin n → F2)
    (j : Fin 1) : (K.clusterMatrix *ᵥ v) (Fin.natAdd N j) = (1 : Fin n → F2) ⬝ᵥ v := by
  simp [clusterMatrix, mulVec, dotProduct]

/-- **The `X`-distance of a color code from the search.** The search, from every qubit, with the
codes `col` of the qubits under `clusterMatrix`, the qubits `nbr c` of each check `c` of the
search, at most `w` flipped checks per qubit, and the all-ones vector of code `2 ^ N` (no
syndrome and odd parity), shows that the `X`-logical operators have weight at least `D + 2`. -/
theorem xDistGE_of_grow (K : ColorComplex2D (Fin n) (Fin N)) (hk : K.toStabCode.numLogical = 1)
    {col : ℕ → ℕ} {nbr : ℕ → List ℕ} {w D : ℕ}
    (hcol : ∀ i : Fin n, matrixCode K.clusterMatrix (Pi.single i 1) = col i)
    (hone : maskCode col n (2 ^ n - 1) = 2 ^ N)
    (hnbr : ∀ (i : Fin n) (c : ℕ), c < N → (col i).testBit c = true → i.val ∈ nbr c)
    (hw : ∀ i : Fin n, SyndromeSearch.pop N (col i &&& (2 ^ N - 1)) ≤ w)
    (hS : branch (grow col nbr (2 ^ N - 1) w D) col (List.range n) 0 = true) :
    K.toCSSCode.XDistGE (D + 2) := by
  refine xDistGE_of_matrix K.toCSSCode (Equiv.refl _) (k := 1) K.clusterMatrix (fun v => ?_)
    (fun v hv j => ?_) hk hcol (fun _ => 2 ^ n - 1) (fun _ => ?_) (fun i j => ?_) hnbr hw hS
    (fun v hv hX => ?_)
  · rw [ColorComplex2D.toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    simp only [Equiv.refl_symm, Equiv.coe_refl, Function.comp_id, clusterMatrix_mulVec_castAdd]
    constructor
    · intro h
      funext f
      simpa using h (Fin.rev f)
    · intro h j
      rw [h]
      rfl
  · have hone' := K.one_mem_dual_C_X
    rw [LinearCode.mem_dual] at hone'
    simpa [clusterMatrix_mulVec_natAdd, dotProduct_comm] using hone' v hv
  · rw [hone, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]
  · rw [hone, Subsingleton.elim i j]
    simp [Nat.testBit_two_pow_self]
  · refine ⟨v, hv, hX, rfl, ?_⟩
    have hv0 : v ≠ 0 := fun h => hX (h ▸ K.toCSSCode.C_X.zero_mem)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
    exact ⟨i, List.mem_range.2 i.isLt, by simpa using hi⟩

end ColorComplex2D
