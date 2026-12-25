/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.GKPEquivalence

/-!
# Encoded Clifford gates of the square GKP code

The square code with `d` levels on each mode has stabilizer lattice `√d ℤ^{2n}` and logical lattice
`(1/√d) ℤ^{2n}`. An integral symplectic matrix `S` preserves both. It takes the logical vector
`v/√d` to `S v/√d`, so it acts on the encoded Pauli operators as the Clifford gate with symplectic
matrix `S` modulo `d` (Gottesman, Kitaev and Preskill, arXiv:quant-ph/0008040v3, §IX). We give the
matrices of the SUM, Fourier and phase gates, eq. (104).

The statements are about lattices. The signs of the encoded Pauli operators and the shift `c` in
the phase gate, which matters for odd `d`, are not treated.
-/

open Matrix

namespace GKP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem J_map_intCast : (J ι ℤ).map (Int.cast : ℤ → ℝ) = J ι ℝ :=
  Matrix.map_J ι (Int.castRingHom ℝ)

/-- An integral symplectic matrix is symplectic over `ℝ`. -/
theorem map_mem_symplecticGroup {S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ} (hS : S ∈ symplecticGroup ι ℤ) :
    S.map (Int.cast : ℤ → ℝ) ∈ symplecticGroup ι ℝ := by
  rw [SymplecticGroup.mem_iff] at hS ⊢
  rw [← J_map_intCast, ← transpose_map, ← map_intCast_mul, ← map_intCast_mul, hS]

/-- An integral symplectic matrix preserves the lattice of the square code
(arXiv:quant-ph/0008040v3, §IX). -/
theorem mem_squareCode_iff_mulVec {S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ} (hS : S ∈ symplecticGroup ι ℤ)
    {d : ℕ} (hd : 0 < d) (y : Symp ι ℝ) :
    y ∈ (squareCode ι d hd).carrier ↔
      S.map (Int.cast : ℤ → ℝ) *ᵥ y ∈ (squareCode ι d hd).carrier := by
  have hR := map_mem_symplecticGroup hS
  rw [Code.mem_symp_iff _ hR]
  have h : ((squareCode ι d hd).symp _ hR).carrier = (squareCode ι d hd).carrier := by
    refine Lattice.carrier_eq_of_unimodular (U := Sᵀ) ?_ ?_
    · rw [det_transpose]
      exact SymplecticGroup.symplectic_det hS
    · change (Real.sqrt d • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) * (S.map (Int.cast : ℤ → ℝ))ᵀ =
        Sᵀ.map (Int.cast : ℤ → ℝ) * (Real.sqrt d • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ))
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, transpose_map]
  rw [h]

/-- An integral symplectic matrix preserves the logical lattice of the square code. -/
theorem mem_symplecticDual_squareCode_iff_mulVec {S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ}
    (hS : S ∈ symplecticGroup ι ℤ) {d : ℕ} (hd : 0 < d) (y : Symp ι ℝ) :
    y ∈ symplecticDual (squareCode ι d hd).carrier ↔
      S.map (Int.cast : ℤ → ℝ) *ᵥ y ∈ symplecticDual (squareCode ι d hd).carrier :=
  mem_symplecticDual_iff_of_symp (map_mem_symplecticGroup hS) (mem_squareCode_iff_mulVec hS hd) y

omit [DecidableEq ι] in
/-- The action on the logical vectors `v/√d`. -/
theorem map_mulVec_inv_sqrt_smul (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) (d : ℕ) (v : Symp ι ℤ) :
    S.map (Int.cast : ℤ → ℝ) *ᵥ ((Real.sqrt d)⁻¹ • fun i => (v i : ℝ)) =
      (Real.sqrt d)⁻¹ • fun i => ((S *ᵥ v) i : ℝ) := by
  rw [mulVec_smul]
  congr 1
  funext i
  simp [mulVec, dotProduct]

/-- The lattice of the square code is `√d ℤ^{2n}`. -/
theorem mem_squareCode_iff {d : ℕ} (hd : 0 < d) {y : Symp ι ℝ} :
    y ∈ (squareCode ι d hd).carrier ↔ ∀ i, ∃ k : ℤ, y i = Real.sqrt d * k := by
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, rfl⟩ := hv
      intro i
      change ∃ k : ℤ, (squareLattice ι d hd).gen j i = _
      rw [squareLattice_gen_apply]
      by_cases hij : i = j
      · subst hij; exact ⟨1, by simp⟩
      · exact ⟨0, by rw [Pi.single_eq_of_ne hij]; simp⟩
    | zero => exact fun i => ⟨0, by simp⟩
    | add v w _ _ hv hw =>
      intro i
      obtain ⟨a, ha⟩ := hv i
      obtain ⟨b, hb⟩ := hw i
      exact ⟨a + b, by rw [Pi.add_apply, ha, hb]; push_cast; ring⟩
    | smul c v _ hv =>
      intro i
      obtain ⟨a, ha⟩ := hv i
      exact ⟨c * a, by rw [Pi.smul_apply, ha, zsmul_eq_mul]; push_cast; ring⟩
  · intro h
    choose k hk using h
    have : y = ∑ i, k i • ((squareLattice ι d hd).gen i : Symp ι ℝ) := by
      funext j
      refine Eq.trans ?_ (Finset.sum_apply j _ fun i =>
        k i • ((squareLattice ι d hd).gen i : Symp ι ℝ)).symm
      rw [Finset.sum_eq_single j]
      · rw [Pi.smul_apply, squareLattice_gen_apply, Pi.single_eq_same, hk, zsmul_eq_mul, mul_comm]
      · intro i _ hij
        rw [Pi.smul_apply, squareLattice_gen_apply, Pi.single_eq_of_ne hij.symm, smul_zero]
      · simp
    rw [this]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Two logical vectors `v/√d`, `w/√d` are equal modulo the stabilizer lattice if and only if
`v ≡ w` modulo `d`. So `S` acts on the encoded Pauli operators through `S` modulo `d`. -/
theorem inv_sqrt_smul_sub_mem_iff {d : ℕ} (hd : 0 < d) (v w : Symp ι ℤ) :
    ((Real.sqrt d)⁻¹ • (fun i => (v i : ℝ)) - (Real.sqrt d)⁻¹ • (fun i => (w i : ℝ)) : Symp ι ℝ) ∈
      (squareCode ι d hd).carrier ↔ ∀ i, (d : ℤ) ∣ v i - w i := by
  have hs : Real.sqrt d ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hd)
  have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  have key : ∀ (i : ι ⊕ ι) (k : ℤ),
      (Real.sqrt d)⁻¹ * (v i : ℝ) - (Real.sqrt d)⁻¹ * (w i : ℝ) = Real.sqrt d * k ↔
        v i - w i = d * k := by
    intro i k
    rw [← mul_sub, inv_mul_eq_iff_eq_mul₀ hs, ← mul_assoc, hsq]
    exact_mod_cast Iff.rfl
  rw [mem_squareCode_iff]
  exact forall_congr' fun i => exists_congr fun k => key i k

/-! ### The generators -/

/-- The SUM gate: `q₂ → q₁ + q₂`, `p₁ → p₁ - p₂` (arXiv:quant-ph/0008040v3, eq. (104)). -/
def sumGate : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  fromBlocks !![1, 0; 1, 1] 0 0 !![1, -1; 0, 1]

/-- The Fourier gate: `q → p`, `p → -q` (arXiv:quant-ph/0008040v3, eq. (104)). -/
def fourierGate : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ := fromBlocks 0 1 (-1) 0

/-- The phase gate without the shift: `q → q`, `p → p - q`
(arXiv:quant-ph/0008040v3, eq. (104)). -/
def phaseGate : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ := fromBlocks 1 0 (-1) 1

theorem sumGate_mem : sumGate ∈ symplecticGroup (Fin 2) ℤ := by
  rw [SymplecticGroup.mem_iff]; decide

theorem fourierGate_mem : fourierGate ∈ symplecticGroup (Fin 1) ℤ := by
  rw [SymplecticGroup.mem_iff]; decide

theorem phaseGate_mem : phaseGate ∈ symplecticGroup (Fin 1) ℤ := by
  rw [SymplecticGroup.mem_iff]; decide

end GKP
