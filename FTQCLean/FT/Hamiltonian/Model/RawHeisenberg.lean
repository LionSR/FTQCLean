/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicTower.DistCoarse

/-!
# The ideal Heisenberg operators on the raw register

The ideal level-`0` circuit of the scheduled tower with injected magic states determines, for
every character `a` of the logical records, a Heisenberg operator on its qubits. This file pulls
that operator back to the raw register (`QHam.SMagic.heisR`): it is the Fourier transform of the
ideal effects `gR` over the records (`QHam.SMagic.sum_chiR_gR`), and for a live character it is a
Pauli operator, a Hermitian involution that commutes with the placement of the raw register
(`QHam.SMagic.heisR_live`). These operators enter the Fourier argument for Lemma 15.7 (p. 312) in
Gram form, `QHam.SMagic.gram_coarse_rw`.

The rest of the file is linear algebra for that argument: conjugation of sums, the compression of
a Pauli operator to a placed register, eigenvectors along an intertwiner, and involutions one of
whose spectral projectors annihilates a matrix.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

/-- Conjugation by a fixed matrix commutes with linear combinations. -/
theorem sum_smul_conj {K X Y : Type} [Fintype K] [Fintype X]
    (c : K → ℂ) (V : Matrix X Y ℂ) (G : K → Matrix X X ℂ) :
    ∑ k, c k • (Vᴴ * G k * V) = Vᴴ * (∑ k, c k • G k) * V := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- A bit vector vanishing off the range of an injective map is the extension by `0` of its
restriction to the range. -/
theorem eq_ext_comp {R Q : Type} {ι : R → Q} (hι : Function.Injective ι) {b : Q → F2}
    (hb : ∀ z ∉ Set.range ι, b z = 0) : b = ext ι (b ∘ ι) := by
  funext z
  by_cases hz : z ∈ Set.range ι
  · obtain ⟨r, rfl⟩ := hz
    exact (congrFun (ext_comp hι (b ∘ ι)) r).symm
  · rw [hb z hz, ext_off _ hz]

/-- **A Hermitian Pauli operator supported on a placed register restricts to it**: it commutes
with the placement `V` of the register, as its compression `Vᴴ W V`, which is a Hermitian
involution. -/
theorem pmatO_isoM_of_zero {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q]
    {ι : R → Q} (hι : Function.Injective ι) {H : PW Q} (hH : H ≠ none)
    (hz : ∀ w, H = some w → ∀ q ∉ Set.range ι, w.2.1 q = false ∧ w.2.2 q = false)
    (hWh : (pmatO H)ᴴ = pmatO H) :
    pmatO H * isoM ι = isoM ι * ((isoM ι)ᴴ * pmatO H * isoM ι) ∧
      ((isoM ι)ᴴ * pmatO H * isoM ι)ᴴ = (isoM ι)ᴴ * pmatO H * isoM ι ∧
      (isoM ι)ᴴ * pmatO H * isoM ι * ((isoM ι)ᴴ * pmatO H * isoM ι) = 1 := by
  obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.mp hH
  have hWW : pmatO (some w) * pmatO (some w) = 1 := pmat4_mul_self_of_herm hWh
  have hWX : pmatO (some w) * isoM ι = isoM ι *
      (Pauli.phaseChar w.1 • pmat (toF w.2.1 ∘ ι) (toF w.2.2 ∘ ι)) := by
    have e1 := eq_ext_comp hι (b := toF w.2.1) fun z hz' => by simp [toF, (hz w rfl z hz').1]
    have e2 := eq_ext_comp hι (b := toF w.2.2) fun z hz' => by simp [toF, (hz w rfl z hz').2]
    change (Pauli.phaseChar w.1 • pmat (toF w.2.1) (toF w.2.2)) * isoM ι = _
    rw [Matrix.smul_mul, Matrix.mul_smul]
    nth_rewrite 1 [e1, e2]
    rw [pmat_ext_mul_isoM hι]
  have hR : (isoM ι)ᴴ * pmatO (some w) * isoM ι =
      Pauli.phaseChar w.1 • pmat (toF w.2.1 ∘ ι) (toF w.2.2 ∘ ι) := by
    rw [Matrix.mul_assoc, hWX, ← Matrix.mul_assoc, isoM_iso hι, Matrix.one_mul]
  refine ⟨by rw [hR]; exact hWX, ?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hWh, Matrix.mul_assoc]
  · nth_rewrite 2 [hR]
    rw [Matrix.mul_assoc, ← hWX, Matrix.mul_assoc, ← Matrix.mul_assoc (pmatO (some w)), hWW,
      Matrix.one_mul, isoM_iso hι]

/-- A Pauli matrix is unitary: `X^a Z^b (X^a Z^b)ᴴ = 1`. -/
theorem pmat_mul_conjTranspose_self {Q : Type} [Fintype Q] [DecidableEq Q] (a b : Q → F2) :
    pmat a b * (pmat a b)ᴴ = 1 := by
  have h := Pauli.toMatrix_mem_unitaryGroup (⟨a, b, 0⟩ : Pauli Q)
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at h
  exact h

/-- **Eigenvectors move along an intertwiner**: if `W' V = V W` and `W x = μ x`, then
`W' (V x) = μ (V x)`. -/
theorem mulVec_eigen_of_intertwine {X Y : Type} [Fintype X] [Fintype Y] {W' : Matrix X X ℂ}
    {V : Matrix X Y ℂ} {W : Matrix Y Y ℂ} (h : W' * V = V * W) {x : Y → ℂ} {μ : ℂ}
    (hx : W *ᵥ x = μ • x) : W' *ᵥ (V *ᵥ x) = μ • (V *ᵥ x) := by
  rw [mulVec_mulVec, h, ← mulVec_mulVec, hx, mulVec_smul]

/-- **An involution acts on a matrix by a sign once one spectral projector kills it**: if
`W² = 1` and the projector `(1 + μ W) / 2` annihilates `G` for the sign `μ = -c`, then
`W G = c G`. -/
theorem mul_eq_smul_of_hproj {n : Type} [Fintype n] [DecidableEq n] {W G : Matrix n n ℂ}
    (hWW : W * W = 1) {c : ℝ} (hc : c = 1 ∨ c = -1)
    (kill : ∀ μ : ℝ, (μ = 1 ∨ μ = -1) → c = -μ → hproj W μ * G = 0) :
    W * G = (c : ℂ) • G := by
  have hsplit : W * G = hproj W 1 * G - hproj W (-1) * G := by
    calc W * G = W * ((hproj W 1 + hproj W (-1)) * G) := by rw [hproj_add, Matrix.one_mul]
      _ = (W * hproj W 1) * G + (W * hproj W (-1)) * G := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = hproj W 1 * G - hproj W (-1) * G := by
          rw [mul_hproj hWW (by norm_num), mul_hproj hWW (by norm_num), Matrix.smul_mul,
            Matrix.smul_mul, one_smul, neg_one_smul, sub_eq_add_neg]
  have hB : G = hproj W 1 * G + hproj W (-1) * G := by
    rw [← Matrix.add_mul, hproj_add, Matrix.one_mul]
  rcases hc with h | h
  · have h1 : hproj W (-1) * G = 0 := by
      have := kill (-1) (Or.inr rfl) (by rw [h]; norm_num)
      simpa using this
    rw [hsplit, h1, sub_zero, h, Complex.ofReal_one, one_smul]
    conv_rhs => rw [hB, h1, add_zero]
  · have h1 : hproj W 1 * G = 0 := by
      have := kill 1 (Or.inl rfl) (by rw [h])
      simpa using this
    rw [hsplit, h1, zero_sub, h]
    conv_rhs => rw [hB, h1, zero_add]
    simp

/-- An entry of a conjugated matrix: `(Uᴴ T U)(y, y') = ⟨U y, T U y'⟩`. -/
theorem conj_apply_bv {Q : Type} [Fintype Q] [DecidableEq Q]
    (U T : Matrix (Q → F2) (Q → F2) ℂ) (y y' : Q → F2) :
    (Uᴴ * T * U) y y' = star (U *ᵥ bv y) ⬝ᵥ (T *ᵥ (U *ᵥ bv y')) := by
  rw [← star_bv_dot_mulVec_bv (Uᴴ * T * U) y y', ← mulVec_mulVec, ← mulVec_mulVec,
    ← star_mulVec_dot]

namespace SMagic

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R] {𝓜 : Type}
  [SMagic 𝓜 A R] (M : 𝓜)

/-- **The ideal Heisenberg operator of the record character `a` on the raw register**: the
Heisenberg evolution of `a` through the slice `κ'` of the level `0`, pulled back along the
placement of the raw register. -/
noncomputable def heisR (κ' a : A.C.L → Bool) :
    Matrix (R → F2) (R → F2) ℂ :=
  (isoM (jlev0 M).ι)ᴴ *
    @id (Matrix ((jlev0 M).B.Q → F2) ((jlev0 M).B.Q → F2) ℂ)
      (pmatO (((lv0 M).slice κ').heis 0 a)) *
    isoM (jlev0 M).ι

/-- **The Fourier transform of the ideal effects on the raw register** is the raw Heisenberg
operator. -/
theorem sum_chiR_gR (κ' a : A.C.L → Bool) :
    ∑ κ, (chiR a κ : ℂ) • gR M κ' κ = heisR M κ' a := by
  unfold gR heisR
  rw [sum_smul_conj]
  exact congrArg (fun X : Matrix ((jlev0 M).B.Q → F2)
    ((jlev0 M).B.Q → F2) ℂ =>
      (isoM (jlev0 M).ι)ᴴ * X * isoM (jlev0 M).ι)
    (sum_chiR_gE ((lv0 M).slice κ') a)

/-- **A live raw Heisenberg operator is a Pauli operator on the raw register**: the ideal
Heisenberg operator of a live character commutes with the placement of the raw register, as the
raw Heisenberg operator, which is a Hermitian involution. -/
theorem heisR_live (κ' a : A.C.L → Bool)
    (ha : ((lv0 M).slice κ').heis 0 a ≠ none) :
    @id (Matrix ((jlev0 M).B.Q → F2) ((jlev0 M).B.Q → F2) ℂ)
        (pmatO (((lv0 M).slice κ').heis 0 a)) * isoM (jlev0 M).ι =
      isoM (jlev0 M).ι * heisR M κ' a ∧
    (heisR M κ' a)ᴴ = heisR M κ' a ∧ heisR M κ' a * heisR M κ' a = 1 := by
  set C := (lv0 M).slice κ'
  have hg := jgood_lev0 M
  exact pmatO_isoM_of_zero hg.inj ha
    (sback_fixP C.basis C.had C.ph C.dg a 0 C.prog _ _
      (jlev0 M).range_subset_regT (hg.pf κ')).2 (heis_conjTranspose C a)

end SMagic

end QHam
