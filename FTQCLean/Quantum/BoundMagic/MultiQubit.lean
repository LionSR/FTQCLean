/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagic.Main
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Multi-qubit bound magic and Reichardt's pure-state stabilizer characterization

`FTQCLean.Quantum.BoundMagic.Main` proves Kitzinger–Eisert–Kunjwal's corollary (arXiv:2611.34872)
for single-qubit targets and notes that extending it to arbitrary multi-qubit pure non-stabilizer
targets requires Reichardt's reduction (quant-ph/0411036, quant-ph/0608085) of any pure
non-stabilizer `m`-qubit state to a single-qubit non-stabilizer state under Clifford unitaries
and postselected Pauli measurements.

This file formalizes that multi-qubit reduction and its full consequences for `BoundMagic`:

* **Pure-state uniqueness and compactness of `pptOutputs`**:
  `BoundMagic.eq_proj_of_isState_of_re_braket_eq_one` proves that a density matrix `ρ` satisfies
  `Re ⟨ψ|ρ|ψ⟩ = 1` for a unit vector `ψ` iff `ρ = |ψ⟩⟨ψ|`; `BoundMagic.isCompact_pptOutputs`
  proves that `pptOutputs κ` is compact for every finite register `κ`, yielding a uniform
  fidelity gap `∃ ε > 0, ∀ ρ ∈ boundSet κ, Re ⟨ψ|ρ|ψ⟩ ≤ 1 - ε` whenever `|ψ⟩⟨ψ| ∉ boundSet κ`.
* **Structural characterization of pure stabilizer states**:
  `BoundMagic.pureStab_stabilizer_shift` shows that any two computational-basis configurations
  `a, b` in the support of a pure stabilizer state `ψ` are linked by a stabilizer Pauli with
  `X`-part `a + b`, immediately yielding constant nonzero amplitude norm, fourth-root-of-unity
  amplitude ratios, and affine-subspace support (`pureStab_amp_props`).
* **Multi-qubit Reichardt reduction and pure states of `B_m`**:
  `BoundMagic.proj_mem_boundSet_iff_pureStab` proves by induction on `Fintype.card κ` (using
  `B_1 = STAB_1`, Hadamard and CNOT Cliffords, and computational-basis postselection) that for
  **every** finite register `κ` and unit vector `ψ`, `|ψ⟩⟨ψ| ∈ boundSet κ ↔ |ψ⟩⟨ψ| ∈ pureStab κ`.
  Equivalently, every pure non-stabilizer `m`-qubit state lies strictly outside `B_m` and enjoys
  a uniform fidelity gap `BoundMagic.exists_fidelity_gap_mem_boundSet`.
* **Full multi-qubit bound magic theorem**:
  `BoundMagic.bound_magic_all` and `BoundMagic.bound_magic_exact_all` establish that for every
  odd `n ≥ 3`, the state `ρ_B ∉ STAB_n` cannot be distilled (asymptotically or exactly, even
  with arbitrary postselection) to **any** pure non-stabilizer target state on **any** finite
  qubit register `κ`.
-/

open Finset Matrix Module
open scoped ComplexOrder

namespace BoundMagic

universe u

/-! ### Projectors, fidelity, and pure-state uniqueness -/

section BasicHelpers

variable {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ']

/-- The rank-one operator `|ψ⟩⟨ψ|` of a vector `ψ`. -/
def proj {α : Type*} (ψ : α → ℂ) : Matrix α α ℂ := vecMulVec ψ (star ψ)

theorem proj_mulVec {α : Type*} [Fintype α] (ψ v : α → ℂ) :
    proj ψ *ᵥ v = (star ψ ⬝ᵥ v) • ψ := by
  funext i
  simp only [proj, mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Pi.star_apply, sum_mul]
  exact sum_congr rfl fun j _ => by ring

theorem proj_mulVec_rect {α β : Type*} [Fintype α] (A : Matrix β α ℂ) (v : α → ℂ) :
    proj (A *ᵥ v) = A * proj v * Aᴴ := by
  rw [proj, proj, star_mulVec, mul_vecMulVec, vecMulVec_mul]

theorem conjTranspose_proj {α : Type*} (ψ : α → ℂ) : (proj ψ)ᴴ = proj ψ := by
  ext a b
  simp [proj, conjTranspose_apply, vecMulVec_apply, mul_comm]

theorem proj_mul_proj {α : Type*} [Fintype α] {ψ : α → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    proj ψ * proj ψ = proj ψ := by
  ext a b
  simp only [proj, Matrix.mul_apply, vecMulVec_apply]
  calc ∑ k, ψ a * star (ψ k) * (ψ k * star (ψ b))
      = ψ a * star (ψ b) * (star ψ ⬝ᵥ ψ) := by
        simp only [dotProduct, Pi.star_apply, mul_sum]
        exact sum_congr rfl fun k _ => by ring
    _ = ψ a * star (ψ b) := by rw [hψ, mul_one]

theorem trace_proj {α : Type*} [Fintype α] (ψ : α → ℂ) : (proj ψ).trace = star ψ ⬝ᵥ ψ := by
  simp [proj, Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct, mul_comm]

theorem trace_proj_mul_proj {α : Type*} [Fintype α] {ψ : α → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (ρ : Matrix α α ℂ) : (proj ψ * ρ * proj ψ).trace = star ψ ⬝ᵥ ρ *ᵥ ψ := by
  have hmul : proj ψ * ρ * proj ψ = (star ψ ⬝ᵥ ρ *ᵥ ψ) • proj ψ := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, proj, vecMulVec_apply,
      dotProduct, mulVec, Pi.star_apply, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring
  rw [hmul, trace_smul, trace_proj, hψ, smul_eq_mul, mul_one]

theorem zeroState_eq_proj : zeroState κ = proj (ketZero κ) := by
  ext a b
  simp only [zeroState, proj, ketZero, Matrix.single_apply, vecMulVec_apply, Pi.star_apply,
    Pi.single_apply]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, eq_comm]

theorem fidelity_conj_isometry {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {A : Matrix β α ℂ} (hA : Aᴴ * A = 1) (X : Matrix α α ℂ) (v : α → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (A * X * Aᴴ) *ᵥ (A *ᵥ v) = star v ⬝ᵥ X *ᵥ v := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  simp only [← Matrix.mul_assoc]
  rw [hA, Matrix.one_mul, Matrix.mul_assoc X, hA, Matrix.mul_one]

theorem dotProduct_mulVec_of_isometry {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {A : Matrix β α ℂ} (hA : Aᴴ * A = 1) (v : α → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ v := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hA, one_mulVec]

theorem posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero {α : Type*} [Fintype α]
    {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) {u : α → ℂ} (hu : star u ⬝ᵥ ρ *ᵥ u = 0) :
    ρ *ᵥ u = 0 := by
  by_contra hne
  let v := ρ *ᵥ u
  have hv_pos : 0 < (star v ⬝ᵥ v).re := by
    have hsum : (star v ⬝ᵥ v).re = ∑ x, Complex.normSq (v x) := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
      exact sum_congr rfl fun x _ => by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [hsum]
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hne
    exact sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨x₀, mem_univ x₀, Complex.normSq_pos.2 hx₀⟩
  have hvb_nn : 0 ≤ (star v ⬝ᵥ ρ *ᵥ v).re :=
    (Complex.nonneg_iff.1 (hρ.dotProduct_mulVec_nonneg v)).1
  let a : ℝ := (star v ⬝ᵥ v).re
  let b : ℝ := (star v ⬝ᵥ ρ *ᵥ v).re
  let t : ℝ := a / (b + 1)
  have ht_pos : 0 < t := div_pos hv_pos (by linarith)
  let w : α → ℂ := u - (t : ℂ) • v
  have hw_nn : 0 ≤ (star w ⬝ᵥ ρ *ᵥ w).re :=
    (Complex.nonneg_iff.1 (hρ.dotProduct_mulVec_nonneg w)).1
  have huv : star u ⬝ᵥ ρ *ᵥ v = star v ⬝ᵥ v := by
    have h1 : star v = star u ᵥ* ρ := by rw [show v = ρ *ᵥ u from rfl, star_mulVec, hρ.1.eq]
    rw [dotProduct_mulVec, ← h1]
  have hvu : star v ⬝ᵥ ρ *ᵥ u = star v ⬝ᵥ v := rfl
  have hexp : star w ⬝ᵥ ρ *ᵥ w =
      (-2 * (t : ℂ)) * (star v ⬝ᵥ v) + ((t : ℂ) * (t : ℂ)) * (star v ⬝ᵥ ρ *ᵥ v) := by
    have hstar : star w = star u - (t : ℂ) • star v := by
      funext x; simp [w]
    rw [hstar, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hu, huv, hvu]
    ring
  have hre : (star w ⬝ᵥ ρ *ᵥ w).re = -2 * t * a + t * t * b := by
    have h1 : (-2 * (t : ℂ)) = ((-2 * t : ℝ) : ℂ) := by push_cast; ring
    have h2 : ((t : ℂ) * (t : ℂ)) = ((t * t : ℝ) : ℂ) := by push_cast; ring
    rw [hexp, h1, h2, Complex.add_re, Complex.mul_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, a, b]
  have hneg : -2 * t * a + t * t * b < 0 := by
    have hb1 : 0 < b + 1 := by linarith
    have hlt : t * b < a := by
      rw [show t * b = a * b / (b + 1) by simp only [t]; ring, div_lt_iff₀ hb1]
      nlinarith
    nlinarith
  linarith

/-- For any density matrix `ρ` and unit vector `ψ`, `Re ⟨ψ|ρ|ψ⟩ ≤ 1`. -/
theorem re_braket_le_one_of_isState {ρ : Op κ} (hρ : IsState ρ) {ψ : (κ → F2) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) : (star ψ ⬝ᵥ ρ *ᵥ ψ).re ≤ 1 := by
  let P : Op κ := proj ψ
  let Q : Op κ := 1 - P
  have hPP : P * P = P := proj_mul_proj hψ
  have hQQ : Q * Q = Q := by
    simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hPP]
    abel
  have hQH : Qᴴ = Q := by simp [Q, P, conjTranspose_proj]
  have htr : ρ.trace = (P * ρ * P).trace + (Q * ρ * Q).trace := by
    have h1 : (P * ρ * P).trace = (P * ρ).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPP]
    have h2 : (Q * ρ * Q).trace = (Q * ρ).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQQ]
    rw [h1, h2, ← trace_add, ← Matrix.add_mul]
    simp [Q]
  rw [hρ.2, trace_proj_mul_proj hψ] at htr
  have hQpsd : (Q * ρ * Q).PosSemidef := by
    simpa [hQH] using hρ.1.conjTranspose_mul_mul_same Q
  have hQnn : 0 ≤ (Q * ρ * Q).trace.re := (Complex.nonneg_iff.1 hQpsd.trace_nonneg).1
  have hre := congrArg Complex.re htr
  rw [Complex.one_re, Complex.add_re] at hre
  linarith

/-- **Pure-state uniqueness**: a density matrix `ρ` satisfies `Re ⟨ψ|ρ|ψ⟩ = 1` for a unit vector
`ψ` if and only if `ρ = |ψ⟩⟨ψ|`. -/
theorem eq_proj_of_isState_of_re_braket_eq_one {ρ : Op κ} (hρ : IsState ρ) {ψ : (κ → F2) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (h1 : (star ψ ⬝ᵥ ρ *ᵥ ψ).re = 1) : ρ = proj ψ := by
  let P : Op κ := proj ψ
  let Q : Op κ := 1 - P
  have hPP : P * P = P := proj_mul_proj hψ
  have hQQ : Q * Q = Q := by
    simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hPP]
    abel
  have hQH : Qᴴ = Q := by simp [Q, P, conjTranspose_proj]
  have htr : ρ.trace = (P * ρ * P).trace + (Q * ρ * Q).trace := by
    have ha : (P * ρ * P).trace = (P * ρ).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPP]
    have hb : (Q * ρ * Q).trace = (Q * ρ).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQQ]
    rw [ha, hb, ← trace_add, ← Matrix.add_mul]
    simp [Q]
  rw [hρ.2, trace_proj_mul_proj hψ] at htr
  have hQpsd : (Q * ρ * Q).PosSemidef := by
    simpa [hQH] using hρ.1.conjTranspose_mul_mul_same Q
  have hQtr : (Q * ρ * Q).trace = 0 := by
    have hre := congrArg Complex.re htr
    rw [Complex.one_re, Complex.add_re, h1] at hre
    have him := (Complex.nonneg_iff.1 hQpsd.trace_nonneg).2
    apply Complex.ext
    · rw [Complex.zero_re]; linarith
    · rw [Complex.zero_im]; exact him.symm
  have hQRQ : Q * ρ * Q = 0 := hQpsd.trace_eq_zero_iff.1 hQtr
  have hRQ : ρ * Q = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro s
    rw [zero_mulVec, ← mulVec_mulVec]
    refine posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero hρ.1 ?_
    have hdot : star (Q *ᵥ Pi.single s 1) ⬝ᵥ ρ *ᵥ (Q *ᵥ Pi.single s 1) =
        star (Pi.single s 1) ⬝ᵥ (Q * ρ * Q) *ᵥ Pi.single s 1 := by
      rw [star_mulVec, ← dotProduct_mulVec, hQH, mulVec_mulVec, mulVec_mulVec]
    rw [hdot, hQRQ, zero_mulVec, dotProduct_zero]
  have hQR : Q * ρ = 0 := by
    have h := congrArg conjTranspose hRQ
    rwa [conjTranspose_mul, hQH, hρ.1.1.eq, conjTranspose_zero] at h
  have hdecomp : ρ = P * ρ * P := by
    calc ρ = (P + Q) * ρ * (P + Q) := by simp [Q]
      _ = P * ρ * P + (P * (ρ * Q) + (Q * ρ) * P + (Q * ρ) * Q) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      _ = P * ρ * P := by rw [hRQ, hQR]; simp
  have hPRP : P * ρ * P = (star ψ ⬝ᵥ ρ *ᵥ ψ) • P := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, P, proj, vecMulVec_apply,
      dotProduct, mulVec, Pi.star_apply, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring
  have hbraket : star ψ ⬝ᵥ ρ *ᵥ ψ = 1 :=
    Complex.ext h1 (Complex.nonneg_iff.1 (hρ.1.dotProduct_mulVec_nonneg ψ)).2.symm
  rw [hdecomp, hPRP, hbraket, one_smul]

/-- Pure states in `STAB_n` are exactly the pure stabilizer states `pureStab`. -/
theorem proj_mem_stabSet_iff_pureStab {ψ : (κ → F2) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    proj ψ ∈ stabSet κ ↔ proj ψ ∈ pureStab κ := by
  constructor
  · intro hmem
    rw [stabSet, _root_.convexHull_eq] at hmem
    obtain ⟨ι', t, w, z, hw0, hw1, hz, hcomb⟩ := hmem
    have hstate : ∀ i ∈ t, IsState (z i) := fun i hi =>
      isState_of_mem_boundSet (stabSet_subset_boundSet (subset_convexHull ℝ _ (hz i hi)))
    have hsum1 : ∑ i ∈ t, w i * (star ψ ⬝ᵥ z i *ᵥ ψ).re = 1 := by
      have h0 : (star ψ ⬝ᵥ proj ψ *ᵥ ψ).re = 1 := by
        rw [proj_mulVec, hψ, one_smul, hψ, Complex.one_re]
      rw [← hcomb, t.centerMass_eq_of_sum_1 z hw1] at h0
      simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, ← Complex.coe_smul,
        smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at h0
      exact h0
    have hdiff : ∑ i ∈ t, w i * (1 - (star ψ ⬝ᵥ z i *ᵥ ψ).re) = 0 := by
      have e : ∀ i ∈ t, w i * (1 - (star ψ ⬝ᵥ z i *ᵥ ψ).re) =
          w i - w i * (star ψ ⬝ᵥ z i *ᵥ ψ).re := fun _ _ => by ring
      rw [sum_congr rfl e, sum_sub_distrib, hw1, hsum1, sub_self]
    have hex : ∃ i ∈ t, 0 < w i := by
      by_contra h
      push Not at h
      have hz' : ∑ i ∈ t, w i = 0 := sum_eq_zero fun i hi => le_antisymm (h i hi) (hw0 i hi)
      linarith
    obtain ⟨i₀, hi₀, hwpos⟩ := hex
    have hterm0 : w i₀ * (1 - (star ψ ⬝ᵥ z i₀ *ᵥ ψ).re) = 0 :=
      (sum_eq_zero_iff_of_nonneg fun i hi =>
        mul_nonneg (hw0 i hi) (by linarith [re_braket_le_one_of_isState (hstate i hi) hψ])).1
        hdiff i₀ hi₀
    have hre1 : (star ψ ⬝ᵥ z i₀ *ᵥ ψ).re = 1 := by
      rcases mul_eq_zero.1 hterm0 with h | h <;> linarith
    have heq : z i₀ = proj ψ := eq_proj_of_isState_of_re_braket_eq_one (hstate i₀ hi₀) hψ hre1
    rw [← heq]
    exact hz i₀ hi₀
  · exact fun h => subset_convexHull ℝ (pureStab κ) h

/-- Two Pauli matrices that are scalar multiples of each other have the same label. -/
theorem eq_of_pauli_eq_smul {v w : Symp κ F2} {c : ℂ} (h : pauli v = c • pauli w) : v = w := by
  have h0 : pauli v (Symp.x v) 0 = (c • pauli w) (Symp.x v) 0 :=
    congrFun (congrFun h (Symp.x v)) 0
  simp only [pauli_apply, zero_add, dotProduct_zero, ZMod.val_zero, pow_zero, mul_one,
    ↓reduceIte, Matrix.smul_apply, smul_eq_mul] at h0
  have hne : Complex.I ^ (((Pauli.numY v : ℕ) : ZMod 4)).val ≠ 0 :=
    pow_ne_zero _ Complex.I_ne_zero
  have hx : Symp.x v = Symp.x w := by
    by_contra hxne
    simp only [hxne, ↓reduceIte, mul_zero] at h0
    exact hne h0
  have hc : c * Complex.I ^ (((Pauli.numY w : ℕ) : ZMod 4)).val =
      Complex.I ^ (((Pauli.numY v : ℕ) : ZMod 4)).val := by
    simp only [hx, ↓reduceIte] at h0
    exact h0.symm
  refine Symp.ext_xz hx (funext fun j => ?_)
  have hj := congrFun (congrFun h (Pi.single j 1 + Symp.x v)) (Pi.single j 1)
  simp only [pauli_apply, hx, ↓reduceIte, Matrix.smul_apply, smul_eq_mul] at hj
  have hmul : c * (Complex.I ^ (((Pauli.numY w : ℕ) : ZMod 4)).val *
      (-1) ^ (Symp.z w ⬝ᵥ Pi.single j 1).val) =
      Complex.I ^ (((Pauli.numY v : ℕ) : ZMod 4)).val *
      (-1) ^ (Symp.z w ⬝ᵥ Pi.single j 1).val := by rw [← mul_assoc, hc]
  rw [hmul] at hj
  have hpow := mul_left_cancel₀ hne hj
  have hd : ∀ z : κ → F2, z ⬝ᵥ Pi.single j (1 : F2) = z j := fun z => by
    simp [dotProduct, Pi.single_apply]
  rw [hd, hd] at hpow
  rcases F2.eq_zero_or_eq_one (Symp.z v j) with hv | hv <;>
    rcases F2.eq_zero_or_eq_one (Symp.z w j) with hw | hw
  · rw [hv, hw]
  · rw [hv, hw] at hpow; norm_num [show (1 : F2).val = 1 from rfl] at hpow
  · rw [hv, hw] at hpow; norm_num [show (1 : F2).val = 1 from rfl] at hpow
  · rw [hv, hw]

omit [DecidableEq κ] [DecidableEq κ'] in
theorem conjTranspose_relabelMat (e : κ ≃ κ') : (relabelMat e)ᴴ = relabelMat e.symm := by
  classical
  ext s t
  simp only [conjTranspose_apply, relabelMat, Matrix.of_apply]
  have hiff : s = t ∘ e ↔ t = s ∘ e.symm :=
    ⟨fun h => by funext i; simp [h], fun h => by funext i; simp [h]⟩
  simp only [hiff]
  split_ifs <;> simp

omit [Fintype κ'] [DecidableEq κ'] in
theorem relabelMat_mulVec_apply (e : κ ≃ κ') (φ : (κ → F2) → ℂ) (t : κ' → F2) :
    (relabelMat e *ᵥ φ) t = φ (t ∘ e) := by
  rw [mulVec, dotProduct, sum_eq_single (t ∘ e)]
  · simp [relabelMat]
  · intro s _ hs; simp [relabelMat, hs]
  · simp

theorem zeroState_eq_relabel (e : κ ≃ κ') :
    relabelMat e * zeroState κ * (relabelMat e)ᴴ = zeroState κ' := by
  ext t t'
  rw [relabelMat_mul_mul_conjTranspose_apply, zeroState, zeroState, Matrix.single_apply,
    Matrix.single_apply]
  have hz : ∀ u : κ' → F2, (0 : κ → F2) = u ∘ e ↔ (0 : κ' → F2) = u := fun u =>
    ⟨fun h => funext fun j => by simpa using congrFun h (e.symm j),
     fun h => by rw [← h]; rfl⟩
  simp only [hz]

theorem tensorOp_zeroState : tensorOp (zeroState ι) (zeroState κ) = zeroState (ι ⊕ κ) := by
  have h0 : Sum.elim (0 : ι → F2) (0 : κ → F2) = 0 := by funext x; cases x <;> rfl
  rw [zeroState, zeroState, zeroState, ← h0, single_elim]

theorem proj_mem_pureStab_of_isEmpty [IsEmpty κ] {ψ : (κ → F2) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    proj ψ ∈ pureStab κ := by
  have h1 : IsClifford (1 : Op κ) := ⟨by simp, by simp, fun v => ⟨v, Or.inl (by simp)⟩⟩
  refine ⟨1, h1, ?_⟩
  rw [Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
  have h0 : star (ψ 0) * ψ 0 = 1 := by
    rw [← hψ, dotProduct, sum_eq_single (0 : κ → F2)
      (fun s _ hs => absurd (Subsingleton.elim s 0) hs) (fun h => absurd (mem_univ 0) h)]
    rfl
  ext s t
  rw [Subsingleton.elim s 0, Subsingleton.elim t 0]
  simp only [proj, vecMulVec_apply, Pi.star_apply, zeroState, Matrix.single_apply,
    and_self, ↓reduceIte]
  rw [mul_comm, h0]

end BasicHelpers

/-! ### Compactness of `pptOutputs` and fidelity gaps on `B_n` -/

section Compactness

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem continuous_finset_sum_aux {X Y ι' : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [AddCommMonoid Y] [ContinuousAdd Y]
    (s : Finset ι') {f : ι' → X → Y} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact sum_insert ha
    rw [hfun]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

private theorem continuous_pptRates (b : Symp κ F2) :
    Continuous (fun p : Symp κ F2 → ℝ => pptRates p b) := by
  unfold pptRates
  fun_prop

private theorem isCompact_isPPTPauli : IsCompact {p : Symp κ F2 → ℝ | IsPPTPauli p} := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Symp κ F2 => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : {p : Symp κ F2 → ℝ | IsPPTPauli p} ⊆
      Set.pi Set.univ fun _ : Symp κ F2 => Set.Icc (0 : ℝ) 1 := by
    intro p hp v _
    refine ⟨hp.nonneg v, ?_⟩
    rw [← hp.sum_eq_one]
    exact single_le_sum (fun w _ => hp.nonneg w) (mem_univ v)
  have heq : {p : Symp κ F2 → ℝ | IsPPTPauli p} =
      (⋂ v : Symp κ F2, {p : Symp κ F2 → ℝ | 0 ≤ p v}) ∩
      {p : Symp κ F2 → ℝ | ∑ v, p v = 1} ∩
      (⋂ b : Symp κ F2, {p : Symp κ F2 → ℝ | 0 ≤ pptRates p b}) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro hp
      exact ⟨⟨hp.nonneg, hp.sum_eq_one⟩, (isPPTPauli_iff hp.nonneg hp.sum_eq_one).1 hp⟩
    · rintro ⟨⟨hnn, hsum⟩, hq⟩
      exact (isPPTPauli_iff hnn hsum).2 hq
  have hclosed : IsClosed {p : Symp κ F2 → ℝ | IsPPTPauli p} := by
    rw [heq]
    refine ((isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)).inter
      (isClosed_eq (continuous_finset_sum_aux _ fun v _ => continuous_apply v)
        continuous_const)).inter
      (isClosed_iInter fun b => isClosed_le continuous_const (continuous_pptRates b))
  exact hbox.of_isClosed_subset hclosed hsub

private theorem norm_entry_le_one_of_isState {ω : Op κ} (hω : IsState ω) (a b : κ → F2) :
    ‖ω a b‖ ≤ 1 := by
  have hdiag : ∀ x : κ → F2, 0 ≤ (ω x x).re ∧ (ω x x).im = 0 := fun x => by
    have hx := Complex.nonneg_iff.1 (hω.1.dotProduct_mulVec_nonneg (Pi.single x 1))
    have heq : star (Pi.single x (1 : ℂ)) ⬝ᵥ ω *ᵥ Pi.single x 1 = ω x x := by
      simp [dotProduct, mulVec, Pi.single_apply]
    rw [heq] at hx
    exact ⟨hx.1, hx.2.symm⟩
  have hsum_diag : ∑ x : κ → F2, (ω x x).re = 1 := by
    have h := congrArg Complex.re hω.2
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using h
  have hdiag_le : ∀ x : κ → F2, (ω x x).re ≤ 1 := fun x => by
    rw [← hsum_diag]
    exact single_le_sum (fun y _ => (hdiag y).1) (mem_univ x)
  by_cases hab : a = b
  · subst hab
    have hre : ω a a = ((ω a a).re : ℂ) := Complex.ext rfl (hdiag a).2
    rw [hre, Complex.norm_real, Real.norm_of_nonneg (hdiag a).1]
    exact hdiag_le a
  · by_cases hz : ω a b = 0
    · simp [hz]
    · have hnorm_pos : 0 < ‖ω a b‖ := norm_pos_iff.2 hz
      let c : ℂ := -(star (ω a b)) / (‖ω a b‖ : ℂ)
      let u : (κ → F2) → ℂ := Pi.single a 1 + c • Pi.single b 1
      have hu_nn : 0 ≤ (star u ⬝ᵥ ω *ᵥ u).re :=
        (Complex.nonneg_iff.1 (hω.1.dotProduct_mulVec_nonneg u)).1
      have hba : ω b a = star (ω a b) := by
        have := congrFun (congrFun hω.1.1.eq b) a
        simpa [conjTranspose_apply] using this.symm
      have hc_norm : c * star c = 1 := by
        simp only [c, star_div₀, star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj,
          div_mul_div_comm, neg_mul_neg]
        have hnz : (‖ω a b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hnorm_pos.ne'
        have hmul : (starRingEnd ℂ) (ω a b) * ω a b = (‖ω a b‖ : ℂ) * (‖ω a b‖ : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]; push_cast; rfl
        rw [hmul, div_self (mul_ne_zero hnz hnz)]
      have hcw : c * ω a b = -(‖ω a b‖ : ℂ) := by
        simp only [c]
        have hnz : (‖ω a b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hnorm_pos.ne'
        have hmul : star (ω a b) * ω a b = (‖ω a b‖ : ℂ) * (‖ω a b‖ : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]
          push_cast; rfl
        field_simp [hnz]
        linear_combination -hmul
      have hstar_cw : star c * ω b a = -(‖ω a b‖ : ℂ) := by
        rw [hba, ← star_mul', hcw, star_neg, Complex.star_def, Complex.conj_ofReal]
      have hquad : star u ⬝ᵥ ω *ᵥ u = ω a a + ω b b - 2 * (‖ω a b‖ : ℂ) := by
        have hst : star u = Pi.single a 1 + star c • Pi.single b 1 := by
          funext x
          simp only [u, Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add,
            star_mul', Pi.single_apply]
          by_cases hx : x = a <;> by_cases hxb : x = b <;> simp [hx, hxb]
        have hsingle : ∀ x y : κ → F2,
            Pi.single x (1 : ℂ) ⬝ᵥ ω *ᵥ Pi.single y 1 = ω x y := fun x y => by
          simp [dotProduct, mulVec, Pi.single_apply]
        rw [hst, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
          smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          hsingle, hsingle, hsingle, hsingle, ← mul_assoc, hc_norm, one_mul, hcw, hstar_cw]
        ring
      rw [hquad, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im] at hu_nn
      have hpair : (ω a a).re + (ω b b).re ≤ 1 := by
        have hsp : (ω a a).re + (ω b b).re = ∑ x ∈ ({a, b} : Finset (κ → F2)), (ω x x).re :=
          (sum_pair (f := fun x => (ω x x).re) hab).symm
        rw [hsp, ← hsum_diag]
        exact sum_le_univ_sum_of_nonneg fun x => (hdiag x).1
      linarith

omit [Fintype κ] [DecidableEq κ] in
private theorem continuous_entry (a b : κ → F2) : Continuous (fun ω : Op κ => ω a b) := by
  change Continuous (fun ω : (κ → F2) → (κ → F2) → ℂ => ω a b)
  exact (continuous_apply b).comp (continuous_apply a)

private theorem isCompact_isState : IsCompact {ω : Op κ | IsState ω} := by
  have hbox : IsCompact
      (Set.pi Set.univ fun _ : κ → F2 => Set.pi Set.univ fun _ : κ → F2 =>
        Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have hsub : {ω : Op κ | IsState ω} ⊆
      Set.pi Set.univ fun _ : κ → F2 => Set.pi Set.univ fun _ : κ → F2 =>
        Metric.closedBall (0 : ℂ) 1 := by
    intro ω hω a _ b _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_entry_le_one_of_isState hω a b
  have hcont_dot : ∀ u : (κ → F2) → ℂ, Continuous (fun ω : Op κ => star u ⬝ᵥ ω *ᵥ u) := fun u => by
    have heq : (fun ω : Op κ => star u ⬝ᵥ ω *ᵥ u) =
        fun ω => ∑ a, ∑ b, star (u a) * (ω a b * u b) := by
      funext ω; simp only [dotProduct, mulVec, Pi.star_apply, mul_sum]
    rw [heq]
    refine continuous_finset_sum_aux _ fun a _ => continuous_finset_sum_aux _ fun b _ => ?_
    exact continuous_const.mul ((continuous_entry a b).mul continuous_const)
  have hclosed_psd : IsClosed {ω : Op κ | ω.PosSemidef} := by
    have heq : {ω : Op κ | ω.PosSemidef} =
        (⋂ a : κ → F2, ⋂ b : κ → F2, {ω : Op κ | star (ω b a) = ω a b}) ∩
        (⋂ u : (κ → F2) → ℂ, {ω : Op κ | 0 ≤ (star u ⬝ᵥ ω *ᵥ u).re} ∩
          {ω : Op κ | (star u ⬝ᵥ ω *ᵥ u).im = 0}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro h
        refine ⟨fun a b => by
          simpa [conjTranspose_apply] using congrFun (congrFun h.1.eq a) b, fun u => ?_⟩
        have hu := Complex.nonneg_iff.1 (h.dotProduct_mulVec_nonneg u)
        exact ⟨hu.1, hu.2.symm⟩
      · rintro ⟨hH, hpos⟩
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          (Matrix.ext fun a b => by simpa [conjTranspose_apply] using hH a b) fun u => ?_
        exact Complex.nonneg_iff.2 ⟨(hpos u).1, (hpos u).2.symm⟩
    rw [heq]
    refine (isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_star.comp (continuous_entry b a)) (continuous_entry a b)).inter
      (isClosed_iInter fun u =>
        (isClosed_le continuous_const (Complex.continuous_re.comp (hcont_dot u))).inter
        (isClosed_eq (Complex.continuous_im.comp (hcont_dot u)) continuous_const))
  have hclosed_tr : IsClosed {ω : Op κ | ω.trace = 1} :=
    isClosed_eq (continuous_finset_sum_aux _ fun a _ => continuous_entry a a) continuous_const
  exact hbox.of_isClosed_subset (hclosed_psd.inter hclosed_tr) hsub

/-- The set `pptOutputs κ` of outputs of PPT Pauli channels on states is compact. -/
theorem isCompact_pptOutputs : IsCompact (pptOutputs κ) := by
  have hcont : Continuous (fun q : (Symp κ F2 → ℝ) × Op κ => pauliChannel q.fst q.snd) := by
    change Continuous (fun (q : (Symp κ F2 → ℝ) × Op κ) (a b : κ → F2) =>
      pauliChannel q.fst q.snd a b)
    rw [continuous_pi_iff]
    intro a
    rw [continuous_pi_iff]
    intro b
    have heq : (fun q : (Symp κ F2 → ℝ) × Op κ => pauliChannel q.fst q.snd a b) =
        fun q => ∑ v : Symp κ F2, (q.fst v : ℂ) *
          (∑ c : κ → F2, ∑ d : κ → F2, pauli v a c * q.snd c d * pauli v d b) := by
      funext q
      simp only [pauliChannel, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, sum_mul]
      exact sum_congr rfl fun v _ => by rw [Finset.sum_comm]
    rw [heq]
    refine continuous_finset_sum_aux _ fun v _ => ?_
    refine (Complex.continuous_ofReal.comp ((continuous_apply v).comp continuous_fst)).mul ?_
    refine continuous_finset_sum_aux _ fun c _ => continuous_finset_sum_aux _ fun d _ => ?_
    exact (continuous_const.mul ((continuous_entry c d).comp continuous_snd)).mul continuous_const
  have himg : pptOutputs κ =
      (fun q : (Symp κ F2 → ℝ) × Op κ => pauliChannel q.fst q.snd) ''
        ({p : Symp κ F2 → ℝ | IsPPTPauli p} ×ˢ {ω : Op κ | IsState ω}) := by
    ext ρ
    simp only [pptOutputs, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
    exact ⟨fun ⟨p, ω, hp, hω, h⟩ => ⟨p, ω, ⟨hp, hω⟩, h.symm⟩,
      fun ⟨p, ω, ⟨hp, hω⟩, h⟩ => ⟨p, ω, hp, hω, h.symm⟩⟩
  rw [himg]
  exact (isCompact_isPPTPauli.prod isCompact_isState).image hcont

/-- Whenever a pure state `|ψ⟩⟨ψ|` does not lie in `B_κ`, there is a uniform fidelity gap `ε > 0`
such that `Re ⟨ψ|ρ|ψ⟩ ≤ 1 - ε` for every `ρ ∈ B_κ`. -/
theorem exists_fidelity_gap_of_proj_not_mem_boundSet {ψ : (κ → F2) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hnot : proj ψ ∉ boundSet κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ boundSet κ, (star ψ ⬝ᵥ ρ *ᵥ ψ).re ≤ 1 - ε := by
  let f : Op κ → ℝ := fun ρ => (star ψ ⬝ᵥ ρ *ᵥ ψ).re
  have hf_cont : Continuous f := by
    have heq : f = fun ρ => (∑ a, ∑ b, star (ψ a) * (ρ a b * ψ b)).re := by
      funext ρ; simp only [f, dotProduct, mulVec, Pi.star_apply, mul_sum]
    rw [heq]
    refine Complex.continuous_re.comp ?_
    refine continuous_finset_sum_aux _ fun a _ => continuous_finset_sum_aux _ fun b _ => ?_
    exact continuous_const.mul ((continuous_entry a b).mul continuous_const)
  have hne : (pptOutputs κ).Nonempty := ⟨_, zeroState_mem_pptOutputs⟩
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_max⟩ := isCompact_pptOutputs.exists_isMaxOn hne hf_cont.continuousOn
  have hρ₀_state : IsState ρ₀ := isState_of_mem_boundSet (subset_boundSet hρ₀_mem)
  have hρ₀_lt : f ρ₀ < 1 := by
    rcases lt_or_eq_of_le (re_braket_le_one_of_isState hρ₀_state hψ) with hlt | heq
    · exact hlt
    · exfalso
      have hproj : ρ₀ = proj ψ := eq_proj_of_isState_of_re_braket_eq_one hρ₀_state hψ heq
      exact hnot (hproj ▸ subset_boundSet hρ₀_mem)
  refine ⟨1 - f ρ₀, by linarith, ?_⟩
  have hconv : Convex ℝ {ρ : Op κ | f ρ ≤ f ρ₀} := by
    intro X hX Y hY a b ha hb hab
    change (star ψ ⬝ᵥ (a • X + b • Y) *ᵥ ψ).re ≤ f ρ₀
    have e : (star ψ ⬝ᵥ (a • X + b • Y) *ᵥ ψ).re = a * f X + b * f Y := by
      simp only [f, Matrix.add_mulVec, dotProduct_add, Complex.add_re, ← Complex.coe_smul,
        smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [e]
    change f X ≤ f ρ₀ at hX
    change f Y ≤ f ρ₀ at hY
    nlinarith
  have hle : ∀ ρ ∈ boundSet κ, f ρ ≤ f ρ₀ :=
    convexHull_min (fun ρ hρ => hρ₀_max hρ) hconv
  intro ρ hρ
  have := hle ρ hρ
  change f ρ ≤ 1 - (1 - f ρ₀)
  linarith

end Compactness

/-! ### Multi-qubit Clifford closure operations and fan-out CNOT -/

section CliffordOps

variable {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ']

theorem IsClifford.one : IsClifford (1 : Op κ) where
  conjTranspose_mul_self := by simp
  mul_conjTranspose_self := by simp
  conj_pauli v := ⟨v, Or.inl (by simp)⟩

theorem IsClifford.labelMap_injective {U : Op κ} (hU : IsClifford U) :
    Function.Injective hU.labelMap := by
  intro v₁ v₂ hEq
  have h1 := hU.choose_spec v₁
  have h2 := hU.choose_spec v₂
  change U * pauli v₁ * Uᴴ = pauli (hU.labelMap v₁) ∨
    U * pauli v₁ * Uᴴ = -pauli (hU.labelMap v₁) at h1
  change U * pauli v₂ * Uᴴ = pauli (hU.labelMap v₂) ∨
    U * pauli v₂ * Uᴴ = -pauli (hU.labelMap v₂) at h2
  rw [hEq] at h1
  have hconj : ∃ s : ℂ, U * pauli v₁ * Uᴴ = s • (U * pauli v₂ * Uᴴ) := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ⟨1, by rw [h1, h2, one_smul]⟩
    · exact ⟨-1, by rw [h1, h2, neg_one_smul, neg_neg]⟩
    · exact ⟨-1, by rw [h1, h2, neg_one_smul]⟩
    · exact ⟨1, by rw [h1, h2, one_smul]⟩
  obtain ⟨s, hs⟩ := hconj
  have hpauli : pauli v₁ = s • pauli v₂ := by
    have := congrArg (fun M => Uᴴ * M * U) hs
    simp only [Matrix.mul_smul, Matrix.smul_mul] at this
    have hsimp : ∀ M : Op κ, Uᴴ * (U * M * Uᴴ) * U = M := fun M => by
      simp only [← Matrix.mul_assoc, hU.conjTranspose_mul_self, Matrix.one_mul]
      rw [Matrix.mul_assoc M, hU.conjTranspose_mul_self, Matrix.mul_one]
    rwa [hsimp, hsimp] at this
  exact eq_of_pauli_eq_smul hpauli

theorem IsClifford.conjTranspose {U : Op κ} (hU : IsClifford U) : IsClifford Uᴴ where
  conjTranspose_mul_self := by rw [conjTranspose_conjTranspose]; exact hU.mul_conjTranspose_self
  mul_conjTranspose_self := by rw [conjTranspose_conjTranspose]; exact hU.conjTranspose_mul_self
  conj_pauli w := by
    obtain ⟨v, hv⟩ := Finite.surjective_of_injective hU.labelMap_injective w
    have hspec := hU.choose_spec v
    change U * pauli v * Uᴴ = pauli (hU.labelMap v) ∨
      U * pauli v * Uᴴ = -pauli (hU.labelMap v) at hspec
    rw [hv] at hspec
    have hsimp : Uᴴ * (U * pauli v * Uᴴ) * U = pauli v := by
      simp only [← Matrix.mul_assoc, hU.conjTranspose_mul_self, Matrix.one_mul]
      rw [Matrix.mul_assoc (pauli v), hU.conjTranspose_mul_self, Matrix.mul_one]
    refine ⟨v, ?_⟩
    rw [conjTranspose_conjTranspose]
    rcases hspec with h | h
    · left; rw [← h, hsimp]
    · right
      have := congrArg (fun M => Uᴴ * M * U) h
      rw [hsimp, Matrix.mul_neg, Matrix.neg_mul] at this
      exact neg_eq_iff_eq_neg.1 this.symm

theorem IsClifford.tensor {U : Op ι} {V : Op κ} (hU : IsClifford U) (hV : IsClifford V) :
    IsClifford (tensorOp U V) where
  conjTranspose_mul_self := by
    rw [conjTranspose_tensorOp, tensorOp_mul, hU.conjTranspose_mul_self,
      hV.conjTranspose_mul_self, tensorOp_one]
  mul_conjTranspose_self := by
    rw [conjTranspose_tensorOp, tensorOp_mul, hU.mul_conjTranspose_self,
      hV.mul_conjTranspose_self, tensorOp_one]
  conj_pauli u := by
    obtain ⟨w₁, h₁⟩ := hU.conj_pauli (leftSymp u)
    obtain ⟨w₂, h₂⟩ := hV.conj_pauli (rightSymp u)
    refine ⟨joinSymp w₁ w₂, ?_⟩
    rw [← joinSymp_left_right u, pauli_joinSymp, conjTranspose_tensorOp, tensorOp_mul,
      tensorOp_mul, pauli_joinSymp]
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rw [h₁, h₂]
    · left; rfl
    · right; ext c c'; simp [tensorOp_apply]
    · right; ext c c'; simp [tensorOp_apply]
    · left; ext c c'; simp [tensorOp_apply]

theorem IsClifford.relabel (e : κ ≃ κ') {U : Op κ} (hU : IsClifford U) :
    IsClifford (relabelMat e * U * (relabelMat e)ᴴ) where
  conjTranspose_mul_self := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (relabelMat e)ᴴ (relabelMat e), conjTranspose_relabelMat_mul,
      Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hU.conjTranspose_mul_self, Matrix.one_mul,
      relabelMat_mul_conjTranspose]
  mul_conjTranspose_self := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (relabelMat e)ᴴ (relabelMat e), conjTranspose_relabelMat_mul,
      Matrix.one_mul, ← Matrix.mul_assoc U Uᴴ, hU.mul_conjTranspose_self, Matrix.one_mul,
      relabelMat_mul_conjTranspose]
  conj_pauli w := by
    obtain ⟨v', hv'⟩ := hU.conj_pauli (relabelSymp e.symm w)
    refine ⟨relabelSymp e v', ?_⟩
    have hstep : (relabelMat e * U * (relabelMat e)ᴴ) * pauli w *
        (relabelMat e * U * (relabelMat e)ᴴ)ᴴ =
        relabelMat e * (U * pauli (relabelSymp e.symm w) * Uᴴ) * (relabelMat e)ᴴ := by
      have hw : (relabelMat e)ᴴ * pauli w * relabelMat e = pauli (relabelSymp e.symm w) := by
        rw [conjTranspose_relabelMat]
        simpa [conjTranspose_relabelMat] using relabelMat_mul_pauli e.symm w
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← hw]
      simp only [Matrix.mul_assoc]
    rw [hstep]
    rcases hv' with hv' | hv' <;> rw [hv']
    · left; exact relabelMat_mul_pauli e v'
    · right; rw [Matrix.mul_neg, Matrix.neg_mul, relabelMat_mul_pauli e v']

/-- Fan-out CNOT permutation on `κ ⊕ Unit`: `|a, b⟩ ↦ |a + b • x₀, b⟩`. -/
def cnotMap (x₀ : κ → F2) (c : κ ⊕ Unit → F2) : κ ⊕ Unit → F2 :=
  Sum.elim (c ∘ Sum.inl + (c (Sum.inr ())) • x₀) (c ∘ Sum.inr)

omit [Fintype κ] [DecidableEq κ] in
theorem cnotMap_invol (x₀ : κ → F2) (c : κ ⊕ Unit → F2) : cnotMap x₀ (cnotMap x₀ c) = c := by
  funext s; cases s with
  | inl i =>
    simp only [cnotMap, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, add_assoc]
    rw [CharTwo.add_self_eq_zero, add_zero]
  | inr u => cases u; rfl

omit [Fintype κ] [DecidableEq κ] in
theorem cnotMap_add (x₀ : κ → F2) (c₁ c₂ : κ ⊕ Unit → F2) :
    cnotMap x₀ (c₁ + c₂) = cnotMap x₀ c₁ + cnotMap x₀ c₂ := by
  funext s; cases s with
  | inl i =>
    simp only [cnotMap, Sum.elim_inl, Pi.add_apply, Function.comp_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  | inr u => cases u; rfl

/-- Transpose of `cnotMap x₀` with respect to the `F2` dot product. -/
def cnotMapT (x₀ : κ → F2) (z : κ ⊕ Unit → F2) : κ ⊕ Unit → F2 :=
  Sum.elim (z ∘ Sum.inl) (fun _ => z (Sum.inr ()) + (z ∘ Sum.inl) ⬝ᵥ x₀)

omit [DecidableEq κ] in
theorem dotProduct_cnotMap (x₀ : κ → F2) (z c : κ ⊕ Unit → F2) :
    z ⬝ᵥ cnotMap x₀ c = cnotMapT x₀ z ⬝ᵥ c := by
  simp only [dotProduct, Fintype.sum_sum_type, cnotMap, cnotMapT, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_unique, PUnit.default_eq_unit, Function.comp_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mul_add, sum_add_distrib, add_mul, sum_mul]
  rw [add_assoc]
  congr 1
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun i _ => by ring

/-- The fan-out CNOT unitary matrix `|a, b⟩ ↦ |a + b • x₀, b⟩` on `κ ⊕ Unit`. -/
def cnotOp (x₀ : κ → F2) : Op (κ ⊕ Unit) :=
  Matrix.of fun t s => if t = cnotMap x₀ s then 1 else 0

omit [DecidableEq κ] in
theorem conjTranspose_cnotOp (x₀ : κ → F2) : (cnotOp x₀)ᴴ = cnotOp x₀ := by
  classical
  ext t s
  simp only [conjTranspose_apply, cnotOp, Matrix.of_apply]
  have hiff : s = cnotMap x₀ t ↔ t = cnotMap x₀ s :=
    ⟨fun h => by rw [h, cnotMap_invol], fun h => by rw [h, cnotMap_invol]⟩
  simp only [hiff]
  split_ifs <;> simp

theorem cnotOp_mul_self (x₀ : κ → F2) : cnotOp x₀ * cnotOp x₀ = 1 := by
  ext t s
  simp only [Matrix.mul_apply, cnotOp, Matrix.of_apply, Matrix.one_apply]
  rw [sum_eq_single (cnotMap x₀ s)]
  · have hiff : t = cnotMap x₀ (cnotMap x₀ s) ↔ t = s := by rw [cnotMap_invol]
    simp only [hiff, ↓reduceIte, mul_one]
  · intro b _ hb; simp [hb]
  · simp

theorem cnotOp_mulVec_apply (x₀ : κ → F2) (φ : (κ ⊕ Unit → F2) → ℂ) (t : κ ⊕ Unit → F2) :
    (cnotOp x₀ *ᵥ φ) t = φ (cnotMap x₀ t) := by
  rw [mulVec, dotProduct, sum_eq_single (cnotMap x₀ t)]
  · simp [cnotOp, cnotMap_invol]
  · intro s _ hs
    have hne : t ≠ cnotMap x₀ s := fun h => hs (by rw [h, cnotMap_invol])
    simp [cnotOp, hne]
  · simp

private theorem phaseY_mul_star_phaseY_cases {α : Type*} [Fintype α]
    (v w : Symp α F2) :
    let c : ℂ := phaseY v * star (phaseY w)
    c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I := by
  have hI : ∀ k : ℕ, Complex.I ^ k = 1 ∨ Complex.I ^ k = -1 ∨
      Complex.I ^ k = Complex.I ∨ Complex.I ^ k = -Complex.I := fun k => by
    induction k with
    | zero => left; simp
    | succ k ih =>
      rw [pow_succ]
      rcases ih with h | h | h | h <;> rw [h]
      · right; right; left; simp
      · right; right; right; simp
      · right; left; exact Complex.I_mul_I
      · left; rw [neg_mul, Complex.I_mul_I, neg_neg]
  dsimp only [phaseY]
  rcases hI (((Pauli.numY v : ℕ) : ZMod 4)).val with h1 | h1 | h1 | h1 <;>
    rcases hI (((Pauli.numY w : ℕ) : ZMod 4)).val with h2 | h2 | h2 | h2 <;>
    rw [h1, h2] <;> simp [Complex.I_mul_I]

/-- Fan-out CNOT `cnotOp x₀` is a Clifford unitary on `κ ⊕ Unit`. -/
theorem isClifford_cnotOp (x₀ : κ → F2) : IsClifford (cnotOp x₀) where
  conjTranspose_mul_self := by rw [conjTranspose_cnotOp, cnotOp_mul_self]
  mul_conjTranspose_self := by rw [conjTranspose_cnotOp, cnotOp_mul_self]
  conj_pauli v := by
    let w : Symp (κ ⊕ Unit) F2 := Symp.mk (cnotMap x₀ (Symp.x v)) (cnotMapT x₀ (Symp.z v))
    let c : ℂ := phaseY v * star (phaseY w)
    have hstar_w : star (phaseY w) * phaseY w = 1 := by
      have h : ∀ k : ℕ, star (Complex.I ^ k) * Complex.I ^ k = 1 := fun k => by
        rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I,
          neg_neg, one_pow]
      exact h _
    have hconj : cnotOp x₀ * pauli v * (cnotOp x₀)ᴴ = c • pauli w := by
      ext t s
      rw [conjTranspose_cnotOp, Matrix.smul_apply, smul_eq_mul]
      have hmul : (cnotOp x₀ * pauli v * cnotOp x₀) t s =
          pauli v (cnotMap x₀ t) (cnotMap x₀ s) := by
        simp only [Matrix.mul_apply, cnotOp, Matrix.of_apply]
        rw [sum_eq_single (cnotMap x₀ s)]
        · rw [sum_eq_single (cnotMap x₀ t)]
          · simp [cnotMap_invol]
          · intro a _ ha
            have hne : t ≠ cnotMap x₀ a := fun h => ha (by rw [h, cnotMap_invol])
            simp [hne]
          · simp
        · intro b _ hb; simp [hb]
        · simp
      rw [hmul, pauli_apply, pauli_apply]
      have hcond : cnotMap x₀ t = cnotMap x₀ s + Symp.x v ↔ t = s + cnotMap x₀ (Symp.x v) := by
        constructor
        · intro h
          have := congrArg (cnotMap x₀) h
          rwa [cnotMap_invol, cnotMap_add, cnotMap_invol] at this
        · intro h
          rw [h, cnotMap_add, cnotMap_invol]
      simp only [w, Symp.x_mk, Symp.z_mk, hcond, ← dotProduct_cnotMap]
      split_ifs with h
      · change phaseY v * (-1) ^ (Symp.z v ⬝ᵥ cnotMap x₀ s).val =
          (phaseY v * star (phaseY w)) * (phaseY w * (-1) ^ (Symp.z v ⬝ᵥ cnotMap x₀ s).val)
        calc phaseY v * (-1) ^ (Symp.z v ⬝ᵥ cnotMap x₀ s).val
            = phaseY v * (star (phaseY w) * phaseY w) *
                (-1) ^ (Symp.z v ⬝ᵥ cnotMap x₀ s).val := by rw [hstar_w, mul_one]
          _ = _ := by ring
      · simp
    have hHerm : (c • pauli w)ᴴ = c • pauli w := by
      rw [← hconj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_pauli, Matrix.mul_assoc]
    rw [conjTranspose_smul, conjTranspose_pauli] at hHerm
    have hc_real : star c = c := by
      have hne : pauli w ≠ 0 := fun h0 => by
        have h1 := congrFun (congrFun (pauli_mul_self w) 0) 0
        rw [h0, Matrix.zero_mul] at h1
        norm_num at h1
      obtain ⟨t, s, hts⟩ : ∃ t s, pauli w t s ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (Matrix.ext hall)
      have he := congrFun (congrFun hHerm t) s
      simp only [Matrix.smul_apply, smul_eq_mul] at he
      exact mul_right_cancel₀ hts he
    refine ⟨w, ?_⟩
    rw [hconj]
    have hcases : c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I :=
      phaseY_mul_star_phaseY_cases v w
    rcases hcases with h | h | h | h
    · left; rw [h, one_smul]
    · right; rw [h, neg_one_smul]
    · exfalso; rw [h, Complex.star_def, Complex.conj_I] at hc_real
      have := congrArg Complex.im hc_real; norm_num at this
    · exfalso; rw [h, star_neg, Complex.star_def, Complex.conj_I, neg_neg] at hc_real
      have := congrArg Complex.im hc_real; norm_num at this

end CliffordOps

/-! ### Structural properties of pure stabilizer states -/

section PureStabStructure

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem pauli_mul_pauli_eq_smul (v₁ v₂ : Symp κ F2) :
    ∃ c : ℂ, pauli v₁ * pauli v₂ = c • pauli (v₁ + v₂) := by
  let p := Pauli.herm v₁ * Pauli.herm v₂
  let q := Pauli.herm (v₁ + v₂)
  have hsymp : p.toSymp = q.toSymp := by simp [p, q, Pauli.toSymp_herm]
  have hx : p.x = q.x := congrArg Symp.x hsymp
  have hz : p.z = q.z := congrArg Symp.z hsymp
  refine ⟨Pauli.phaseChar (p.phase - q.phase), ?_⟩
  change Pauli.toMatrix (Pauli.herm v₁) * Pauli.toMatrix (Pauli.herm v₂) =
    Pauli.phaseChar (p.phase - q.phase) • Pauli.toMatrix q
  rw [← map_mul]
  change Pauli.toMatrix p = Pauli.phaseChar (p.phase - q.phase) • Pauli.toMatrix q
  ext t s
  simp only [Pauli.toMatrix_apply, Matrix.smul_apply, smul_eq_mul, hx, hz]
  split_ifs with hcond
  · rw [← Pauli.phaseChar_apply, ← Pauli.phaseChar_apply, ← mul_assoc,
      ← AddChar.map_add_eq_mul, sub_add_cancel]
  · simp

theorem IsClifford.labelMap_add {U : Op κ} (hU : IsClifford U) (v₁ v₂ : Symp κ F2) :
    hU.labelMap (v₁ + v₂) = hU.labelMap v₁ + hU.labelMap v₂ := by
  obtain ⟨c, hc⟩ := pauli_mul_pauli_eq_smul v₁ v₂
  obtain ⟨c', hc'⟩ := pauli_mul_pauli_eq_smul (hU.labelMap v₁) (hU.labelMap v₂)
  have hprod : U * (pauli v₁ * pauli v₂) * Uᴴ =
      (U * pauli v₁ * Uᴴ) * (U * pauli v₂ * Uᴴ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU.conjTranspose_mul_self, Matrix.one_mul]
  have hL : ∃ s₁ : ℂ, s₁ ≠ 0 ∧ U * pauli (v₁ + v₂) * Uᴴ = s₁ • pauli (hU.labelMap (v₁ + v₂)) := by
    rcases hU.choose_spec (v₁ + v₂) with h | h
    · exact ⟨1, one_ne_zero, by simpa [IsClifford.labelMap] using h⟩
    · exact ⟨-1, neg_ne_zero.2 one_ne_zero, by simpa [IsClifford.labelMap] using h⟩
  have hR : ∃ s₂ : ℂ, (U * pauli v₁ * Uᴴ) * (U * pauli v₂ * Uᴴ) =
      s₂ • pauli (hU.labelMap v₁ + hU.labelMap v₂) := by
    have hs1 : U * pauli v₁ * Uᴴ = pauli (hU.labelMap v₁) ∨
        U * pauli v₁ * Uᴴ = -pauli (hU.labelMap v₁) := hU.choose_spec v₁
    have hs2 : U * pauli v₂ * Uᴴ = pauli (hU.labelMap v₂) ∨
        U * pauli v₂ * Uᴴ = -pauli (hU.labelMap v₂) := hU.choose_spec v₂
    rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2
    · exact ⟨c', by rw [h1, h2, hc']⟩
    · exact ⟨-c', by rw [h1, h2, Matrix.mul_neg, hc', neg_smul]⟩
    · exact ⟨-c', by rw [h1, h2, Matrix.neg_mul, hc', neg_smul]⟩
    · exact ⟨c', by rw [h1, h2, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hc']⟩
  obtain ⟨s₁, hs₁, hL⟩ := hL
  obtain ⟨s₂, hR⟩ := hR
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hc
    have h1 : (pauli v₁ * pauli v₂) * (pauli v₂ * pauli v₁) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pauli v₂), pauli_mul_self, Matrix.one_mul,
        pauli_mul_self]
    rw [hc, Matrix.zero_mul] at h1
    have h00 := congrFun (congrFun h1 0) 0
    norm_num at h00
  have heq : (c * s₁) • pauli (hU.labelMap (v₁ + v₂)) =
      s₂ • pauli (hU.labelMap v₁ + hU.labelMap v₂) := by
    calc (c * s₁) • pauli (hU.labelMap (v₁ + v₂))
        = c • (s₁ • pauli (hU.labelMap (v₁ + v₂))) := (smul_smul c s₁ _).symm
      _ = c • (U * pauli (v₁ + v₂) * Uᴴ) := by rw [← hL]
      _ = U * (c • pauli (v₁ + v₂)) * Uᴴ := by rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = U * (pauli v₁ * pauli v₂) * Uᴴ := by rw [← hc]
      _ = s₂ • pauli (hU.labelMap v₁ + hU.labelMap v₂) := by rw [hprod, hR]
  have hfinal : pauli (hU.labelMap (v₁ + v₂)) =
      ((c * s₁)⁻¹ * s₂) • pauli (hU.labelMap v₁ + hU.labelMap v₂) := by
    have := congrArg ((c * s₁)⁻¹ • ·) heq
    rw [smul_smul, smul_smul, inv_mul_cancel₀ (mul_ne_zero hc_ne hs₁), one_smul] at this
    exact this
  exact eq_of_pauli_eq_smul hfinal

theorem IsClifford.labelMap_form {U : Op κ} (hU : IsClifford U) (v₁ v₂ : Symp κ F2) :
    Symp.form (hU.labelMap v₁) (hU.labelMap v₂) = Symp.form v₁ v₂ := by
  have hcomm : U * (pauli v₁ * pauli v₂ * pauli v₁) * Uᴴ =
      (U * pauli v₁ * Uᴴ) * (U * pauli v₂ * Uᴴ) * (U * pauli v₁ * Uᴴ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU.conjTranspose_mul_self, Matrix.one_mul,
      ← Matrix.mul_assoc Uᴴ U, hU.conjTranspose_mul_self, Matrix.one_mul]
  rw [pauli_mul_pauli_mul_pauli, Matrix.mul_smul, Matrix.smul_mul] at hcomm
  have hR : (U * pauli v₁ * Uᴴ) * (U * pauli v₂ * Uᴴ) * (U * pauli v₁ * Uᴴ) =
      chi (hU.labelMap v₁) (hU.labelMap v₂) • (U * pauli v₂ * Uᴴ) := by
    have hs1 : U * pauli v₁ * Uᴴ = pauli (hU.labelMap v₁) ∨
        U * pauli v₁ * Uᴴ = -pauli (hU.labelMap v₁) := hU.choose_spec v₁
    have hs2 : U * pauli v₂ * Uᴴ = pauli (hU.labelMap v₂) ∨
        U * pauli v₂ * Uᴴ = -pauli (hU.labelMap v₂) := hU.choose_spec v₂
    rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2
    · rw [h1, h2]; exact pauli_mul_pauli_mul_pauli _ _
    · rw [h1, h2, Matrix.mul_neg, Matrix.neg_mul, pauli_mul_pauli_mul_pauli, smul_neg]
    · rw [h1, h2, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      exact pauli_mul_pauli_mul_pauli _ _
    · rw [h1, h2]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, pauli_mul_pauli_mul_pauli, smul_neg]
  rw [hR] at hcomm
  have hne : U * pauli v₂ * Uᴴ ≠ 0 := fun h0 => by
    have h1 := congrArg (fun M => M * M) h0
    have hsq : (U * pauli v₂ * Uᴴ) * (U * pauli v₂ * Uᴴ) = 1 := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU.conjTranspose_mul_self, Matrix.one_mul,
        ← Matrix.mul_assoc (pauli v₂), pauli_mul_self, Matrix.one_mul, hU.mul_conjTranspose_self]
    rw [hsq, Matrix.zero_mul] at h1
    have h00 := congrFun (congrFun h1 0) 0
    norm_num at h00
  obtain ⟨t, s, hts⟩ : ∃ t s, (U * pauli v₂ * Uᴴ) t s ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Matrix.ext hall)
  have hchi : chi v₁ v₂ = chi (hU.labelMap v₁) (hU.labelMap v₂) := by
    have he := congrFun (congrFun hcomm t) s
    simp only [Matrix.smul_apply, smul_eq_mul] at he
    exact mul_right_cancel₀ hts he
  unfold chi at hchi
  rcases F2.eq_zero_or_eq_one (Symp.form v₁ v₂) with h1 | h1 <;>
    rcases F2.eq_zero_or_eq_one (Symp.form (hU.labelMap v₁) (hU.labelMap v₂)) with h2 | h2
  · rw [h1, h2]
  · rw [h1, h2] at hchi; norm_num [show (1 : F2).val = 1 from rfl] at hchi
  · rw [h1, h2] at hchi; norm_num [show (1 : F2).val = 1 from rfl] at hchi
  · rw [h1, h2]

/-- **Pure stabilizer shift lemma**: if `|w⟩⟨w| = U |0…0⟩⟨0…0| U†` for a Clifford unitary `U`,
then for any two computational-basis configurations `a, b` with `w a ≠ 0` and `w b ≠ 0`, there is
a Pauli label `v` with `Symp.x v = a + b` such that `σ_v |w⟩ = ± |w⟩`. -/
theorem pureStab_stabilizer_shift {U : Op κ} (hU : IsClifford U) {w : (κ → F2) → ℂ}
    (hw1 : star w ⬝ᵥ w = 1) (hproj : proj w = U * zeroState κ * Uᴴ)
    {a b : κ → F2} (ha : w a ≠ 0) (hb : w b ≠ 0) :
    ∃ v : Symp κ F2, Symp.x v = a + b ∧ (pauli v *ᵥ w = w ∨ pauli v *ᵥ w = -w) := by
  have hstab : ∀ z : κ → F2,
      pauli (hU.labelMap (Symp.mk 0 z)) *ᵥ w = w ∨
      pauli (hU.labelMap (Symp.mk 0 z)) *ᵥ w = -w := fun z => by
    have hPZ : pauli (Symp.mk 0 z) * zeroState κ = zeroState κ := by
      rw [pauli_of_x_eq_zero, zeroState]
      ext t s
      simp only [diagonal_mul, Matrix.single_apply]
      split_ifs with h
      · rw [← h.1, dotProduct_zero, ZMod.val_zero, pow_zero, one_mul]
      · simp
    have hconj : (U * pauli (Symp.mk 0 z) * Uᴴ) * proj w = proj w := by
      rw [hproj]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU.conjTranspose_mul_self, Matrix.one_mul,
        ← Matrix.mul_assoc (pauli _), hPZ]
    have hact := congrArg (fun M => M *ᵥ w) hconj
    rw [← mulVec_mulVec, proj_mulVec, hw1, one_smul] at hact
    rcases hU.choose_spec (Symp.mk 0 z) with h | h
    · left; change U * pauli (Symp.mk 0 z) * Uᴴ = pauli (hU.labelMap (Symp.mk 0 z)) at h
      rwa [h] at hact
    · right; change U * pauli (Symp.mk 0 z) * Uᴴ = -pauli (hU.labelMap (Symp.mk 0 z)) at h
      rw [h, Matrix.neg_mulVec] at hact
      exact neg_eq_iff_eq_neg.1 hact
  have hmk_add : ∀ z₁ z₂ : κ → F2,
      Symp.mk (0 : κ → F2) (z₁ + z₂) = Symp.mk 0 z₁ + Symp.mk 0 z₂ := fun z₁ z₂ => by
    refine Symp.ext_xz ?_ ?_ <;> simp
  have hlab0 : hU.labelMap 0 = 0 := by
    have := hU.labelMap_add 0 0; rw [add_zero] at this
    funext s; have hs := congrFun this s; simp only [Pi.add_apply] at hs
    rcases F2.eq_zero_or_eq_one (hU.labelMap 0 s) with h | h
    · exact h
    · rw [h] at hs; simp [CharTwo.add_self_eq_zero] at hs
  have hmk0 : Symp.mk (0 : κ → F2) 0 = 0 := by refine Symp.ext_xz ?_ ?_ <;> simp
  let f : (κ → F2) →ₗ[F2] (κ → F2) :=
    { toFun := fun z => Symp.x (hU.labelMap (Symp.mk 0 z))
      map_add' := fun z₁ z₂ => by rw [hmk_add, hU.labelMap_add, map_add]
      map_smul' := fun c z => by
        rcases F2.eq_zero_or_eq_one c with rfl | rfl
        · simp only [zero_smul, RingHom.id_apply]; rw [hmk0, hlab0, map_zero]
        · simp }
  let K : Submodule F2 (κ → F2) := LinearMap.ker f
  let A : Submodule F2 (κ → F2) := LinearMap.range f
  let g : K →ₗ[F2] (κ → F2) :=
    { toFun := fun z => Symp.z (hU.labelMap (Symp.mk 0 z.val))
      map_add' := fun z₁ z₂ => by
        change Symp.z (hU.labelMap (Symp.mk 0 (z₁.val + z₂.val))) = _
        rw [hmk_add, hU.labelMap_add, map_add]
      map_smul' := fun c z => by
        rcases F2.eq_zero_or_eq_one c with rfl | rfl
        · simp only [zero_smul, RingHom.id_apply]
          change Symp.z (hU.labelMap (Symp.mk 0 0)) = 0
          rw [hmk0, hlab0, map_zero]
        · simp }
  have hg_inj : Function.Injective g := fun z₁ z₂ hEq => Subtype.ext <| by
    have hx1 : Symp.x (hU.labelMap (Symp.mk 0 z₁.val)) = 0 := z₁.property
    have hx2 : Symp.x (hU.labelMap (Symp.mk 0 z₂.val)) = 0 := z₂.property
    have hlab : hU.labelMap (Symp.mk 0 z₁.val) = hU.labelMap (Symp.mk 0 z₂.val) :=
      Symp.ext_xz (hx1.trans hx2.symm) hEq
    exact congrArg Symp.z (hU.labelMap_injective hlab)
  let B : Submodule F2 (κ → F2) := LinearMap.range g
  let evalB : (κ → F2) →ₗ[F2] Module.Dual F2 B :=
    { toFun := fun x =>
        { toFun := fun y => y.val ⬝ᵥ x
          map_add' := fun y₁ y₂ => add_dotProduct y₁.val y₂.val x
          map_smul' := fun c y => smul_dotProduct c y.val x }
      map_add' := fun x₁ x₂ => LinearMap.ext fun y => dotProduct_add y.val x₁ x₂
      map_smul' := fun c x => LinearMap.ext fun y => dotProduct_smul c y.val x }
  have hevalB_surj : Function.Surjective evalB := fun φ => by
    obtain ⟨π, hπ⟩ := B.subtype.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    let φ' : (κ → F2) →ₗ[F2] F2 := φ.comp π
    refine ⟨fun i => φ' (Pi.single i 1), LinearMap.ext fun y => ?_⟩
    have hy : y.val = ∑ i : κ, y.val i • Pi.single i (1 : F2) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have h1 : φ' y.val = y.val ⬝ᵥ (fun i => φ' (Pi.single i 1)) := by
      conv_lhs => rw [hy]
      simp [map_sum, dotProduct]
    have h2 : φ' y.val = φ y := by
      change φ (π (B.subtype y)) = φ y
      rw [show π (B.subtype y) = (π.comp B.subtype) y from rfl, hπ, LinearMap.id_apply]
    exact h1.symm.trans h2
  have hA_le : A ≤ LinearMap.ker evalB := by
    rintro x ⟨z₁, rfl⟩
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun ⟨y, hy⟩ => ?_
    obtain ⟨⟨z₂, hz₂⟩, rfl⟩ := hy
    have hform0 : Symp.form (hU.labelMap (Symp.mk 0 z₂)) (hU.labelMap (Symp.mk 0 z₁)) = 0 := by
      rw [hU.labelMap_form, Symp.form_apply]; simp
    rw [Symp.form_apply] at hform0
    have hx2 : Symp.x (hU.labelMap (Symp.mk 0 z₂)) = 0 := hz₂
    rw [hx2, zero_dotProduct, sub_zero] at hform0
    exact hform0
  have hfin_K : finrank F2 B = finrank F2 K := LinearMap.finrank_range_of_inj hg_inj
  have hfin_ker : finrank F2 (LinearMap.ker evalB) + finrank F2 B = finrank F2 (κ → F2) := by
    have hr := LinearMap.finrank_range_add_finrank_ker evalB
    have htop : LinearMap.range evalB = ⊤ := LinearMap.range_eq_top.2 hevalB_surj
    rw [htop, finrank_top, Subspace.dual_finrank_eq, add_comm] at hr
    exact hr
  have hfin_A : finrank F2 A + finrank F2 K = finrank F2 (κ → F2) :=
    LinearMap.finrank_range_add_finrank_ker f
  have hA_eq : A = LinearMap.ker evalB :=
    Submodule.eq_of_le_of_finrank_eq hA_le (by omega)
  have hab_mem : a + b ∈ A := by
    rw [hA_eq, LinearMap.mem_ker]
    refine LinearMap.ext fun ⟨y, hy⟩ => ?_
    obtain ⟨⟨z, hz⟩, rfl⟩ := hy
    have hv_eq : hU.labelMap (Symp.mk 0 z) = Symp.mk 0 (g ⟨z, hz⟩) := Symp.ext_xz hz rfl
    have hact := hstab z
    rw [hv_eq, pauli_of_x_eq_zero] at hact
    have hpow_eq : ((-1 : ℂ) ^ (g ⟨z, hz⟩ ⬝ᵥ a).val) = (-1) ^ (g ⟨z, hz⟩ ⬝ᵥ b).val := by
      rcases hact with h | h
      · have ha' := congrFun h a; have hb' := congrFun h b
        simp only [mulVec_diagonal] at ha' hb'
        have ha1 : ((-1 : ℂ) ^ (g ⟨z, hz⟩ ⬝ᵥ a).val) = 1 :=
          mul_right_cancel₀ ha (by simpa [one_mul] using ha')
        have hb1 : ((-1 : ℂ) ^ (g ⟨z, hz⟩ ⬝ᵥ b).val) = 1 :=
          mul_right_cancel₀ hb (by simpa [one_mul] using hb')
        rw [ha1, hb1]
      · have ha' := congrFun h a; have hb' := congrFun h b
        simp only [mulVec_diagonal, Pi.neg_apply] at ha' hb'
        have ha1 : ((-1 : ℂ) ^ (g ⟨z, hz⟩ ⬝ᵥ a).val) = -1 :=
          mul_right_cancel₀ ha (by simpa [neg_one_mul] using ha')
        have hb1 : ((-1 : ℂ) ^ (g ⟨z, hz⟩ ⬝ᵥ b).val) = -1 :=
          mul_right_cancel₀ hb (by simpa [neg_one_mul] using hb')
        rw [ha1, hb1]
    change g ⟨z, hz⟩ ⬝ᵥ (a + b) = 0
    rw [dotProduct_add]
    rcases F2.eq_zero_or_eq_one (g ⟨z, hz⟩ ⬝ᵥ a) with h1 | h1 <;>
      rcases F2.eq_zero_or_eq_one (g ⟨z, hz⟩ ⬝ᵥ b) with h2 | h2
    · simp [h1, h2]
    · rw [h1, h2] at hpow_eq; norm_num [show (1 : F2).val = 1 from rfl] at hpow_eq
    · rw [h1, h2] at hpow_eq; norm_num [show (1 : F2).val = 1 from rfl] at hpow_eq
    · rw [h1, h2]; exact CharTwo.add_self_eq_zero 1
  obtain ⟨z, hz⟩ := hab_mem
  exact ⟨hU.labelMap (Symp.mk 0 z), hz, hstab z⟩

private theorem pauli_mulVec_apply_of_eq {v : Symp κ F2} {w : (κ → F2) → ℂ} (c : κ → F2) :
    (pauli v *ᵥ w) c = phaseY v * (-1) ^ (Symp.z v ⬝ᵥ (c + Symp.x v)).val * w (c + Symp.x v) := by
  rw [mulVec, dotProduct, sum_eq_single (c + Symp.x v)]
  · rw [pauli_apply]
    split_ifs with h
    · simp [phaseY]
    · exact absurd (F2.vec_add_add_cancel c _).symm h
  · intro s _ hs
    have hne : c ≠ s + Symp.x v := fun h => hs (by rw [h, F2.vec_add_add_cancel])
    simp [pauli_apply, hne]
  · simp

/-- For any nonzero vector `w` whose projector is a scalar multiple of a pure stabilizer state,
any two nonzero entries of `w` have equal norm and a fourth-root-of-unity ratio, and the support
of `w` is closed under triple sums `a + b + c`. -/
theorem pureStab_amp_props {w : (κ → F2) → ℂ} (hmem : ∃ c : ℝ, 0 < c ∧
    ∃ ρ ∈ pureStab κ, proj w = (c : ℂ) • ρ)
    {a b : κ → F2} (ha : w a ≠ 0) (hb : w b ≠ 0) :
    ‖w b‖ = ‖w a‖ ∧ (w b / w a) ^ 4 = 1 ∧ ∀ c : κ → F2, w c ≠ 0 → w (a + b + c) ≠ 0 := by
  obtain ⟨r, hr, _, ⟨U, hU, rfl⟩, hproj⟩ := hmem
  let s : ℝ := Real.sqrt r
  have hs_pos : 0 < s := Real.sqrt_pos.2 hr
  let w' : (κ → F2) → ℂ := ((s : ℂ)⁻¹) • w
  have hw'_proj : proj w' = U * zeroState κ * Uᴴ := by
    have h1 : proj w' = ((r⁻¹ : ℝ) : ℂ) • proj w := by
      ext t u
      simp only [proj, w', vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
        star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply]
      have hsq : ((s : ℂ)⁻¹) * (s : ℂ)⁻¹ = ((r⁻¹ : ℝ) : ℂ) := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]; push_cast; rfl
      calc (s : ℂ)⁻¹ * w t * ((s : ℂ)⁻¹ * (starRingEnd ℂ) (w u))
          = ((s : ℂ)⁻¹ * (s : ℂ)⁻¹) * (w t * (starRingEnd ℂ) (w u)) := by ring
        _ = _ := by rw [hsq]
    rw [h1, hproj, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one,
      one_smul]
  have hw'1 : star w' ⬝ᵥ w' = 1 := by
    rw [← trace_proj, hw'_proj, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      hU.conjTranspose_mul_self, Matrix.one_mul, isState_zeroState.2]
  have hs_ne : (s : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 hs_pos.ne')
  have ha' : w' a ≠ 0 := mul_ne_zero hs_ne ha
  have hb' : w' b ≠ 0 := mul_ne_zero hs_ne hb
  obtain ⟨v, hvx, hvact⟩ := pureStab_stabilizer_shift hU hw'1 hw'_proj ha' hb'
  have hact_w : pauli v *ᵥ w = w ∨ pauli v *ᵥ w = -w := by
    have hsm : w = (s : ℂ) • w' := by
      simp only [w', smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hs_pos.ne'), one_smul]
    rw [hsm]
    rcases hvact with h | h
    · left; rw [mulVec_smul, h]
    · right; rw [mulVec_smul, h, smul_neg]
  have hphase_norm : ‖phaseY v * (-1 : ℂ) ^ (Symp.z v ⬝ᵥ b).val‖ = 1 := by
    simp [phaseY, norm_pow]
  have hphase_pow4 : (phaseY v * (-1 : ℂ) ^ (Symp.z v ⬝ᵥ b).val) ^ 4 = 1 := by
    have h4 : ((-1 : ℂ) ^ (Symp.z v ⬝ᵥ b).val) ^ 4 = 1 := by
      rw [← pow_mul, show (Symp.z v ⬝ᵥ b).val * 4 = 2 * (2 * (Symp.z v ⬝ᵥ b).val) by ring,
        pow_mul]; simp
    have hI4 : (phaseY v) ^ 4 = 1 := by
      dsimp only [phaseY]
      rw [← pow_mul, mul_comm _ 4, pow_mul, Complex.I_pow_four, one_pow]
    rw [mul_pow, hI4, h4, one_mul]
  have hrel : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ ^ 4 = 1 ∧ w b = ζ * w a := by
    have hba : a + Symp.x v = b := by
      rw [hvx, ← add_assoc, self_add_F2, zero_add]
    have hunit : star (phaseY v * (-1 : ℂ) ^ (Symp.z v ⬝ᵥ b).val) *
        (phaseY v * (-1 : ℂ) ^ (Symp.z v ⬝ᵥ b).val) = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        hphase_norm]; norm_num
    rcases hact_w with h | h
    · have he := congrFun h a
      rw [pauli_mulVec_apply_of_eq, hba] at he
      refine ⟨star (phaseY v * (-1) ^ (Symp.z v ⬝ᵥ b).val), by simpa using hphase_norm,
        by rw [← star_pow, hphase_pow4, star_one], ?_⟩
      calc w b = (star (phaseY v * (-1 : ℂ) ^ (Symp.z v ⬝ᵥ b).val) *
            (phaseY v * (-1 : ℂ) ^ (Symp.z v ⬝ᵥ b).val)) * w b := by rw [hunit, one_mul]
        _ = star (phaseY v * (-1 : ℂ) ^ (Symp.z v ⬝ᵥ b).val) * w a := by rw [mul_assoc, he]
    · have he := congrFun h a
      rw [pauli_mulVec_apply_of_eq, hba, Pi.neg_apply] at he
      refine ⟨-star (phaseY v * (-1) ^ (Symp.z v ⬝ᵥ b).val), by simpa using hphase_norm,
        by rw [neg_pow, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_mul, ← star_pow, hphase_pow4,
          star_one], ?_⟩
      calc w b = (star (phaseY v * (-1 : ℂ) ^ (Symp.z v ⬝ᵥ b).val) *
            (phaseY v * (-1 : ℂ) ^ (Symp.z v ⬝ᵥ b).val)) * w b := by rw [hunit, one_mul]
        _ = star (phaseY v * (-1 : ℂ) ^ (Symp.z v ⬝ᵥ b).val) * (-w a) := by rw [mul_assoc, he]
        _ = -star (phaseY v * (-1 : ℂ) ^ (Symp.z v ⬝ᵥ b).val) * w a := by ring
  obtain ⟨ζ, hζn, hζ4, hwb⟩ := hrel
  refine ⟨by rw [hwb, norm_mul, hζn, one_mul],
    by rw [hwb, mul_div_cancel_right₀ _ ha, hζ4], fun c hc => ?_⟩
  have hsum : c + Symp.x v = a + b + c := by rw [hvx, add_comm]
  intro hzero
  rcases hact_w with h | h
  · have he := congrFun h c
    rw [pauli_mulVec_apply_of_eq, hsum, hzero, mul_zero] at he
    exact hc he.symm
  · have he := congrFun h c
    rw [pauli_mulVec_apply_of_eq, hsum, hzero, mul_zero, Pi.neg_apply] at he
    exact hc (neg_eq_zero.1 he.symm)

end PureStabStructure

/-! ### Inductive Reichardt reduction and pure states of `B_m` -/

section Reichardt

private def k0 : Unit → F2 := fun _ => 0
private def k1 : Unit → F2 := fun _ => 1

private theorem unit_F2_eq_k0_or_k1 (b : Unit → F2) : b = k0 ∨ b = k1 := by
  rcases F2.eq_zero_or_eq_one (b ()) with h | h
  · left; funext u; cases u; exact h
  · right; funext u; cases u; exact h

private theorem k0_ne_k1 : k0 ≠ k1 := fun h => by
  have := congrFun h (); exact zero_ne_one this

private theorem pauli_lX_entries :
    pauli lX k0 k0 = 0 ∧ pauli lX k0 k1 = 1 ∧ pauli lX k1 k0 = 1 ∧ pauli lX k1 k1 = 0 := by
  have hY : Pauli.numY lX = 0 := by simp [Pauli.numY, lX, lab]
  have h1 : k0 ≠ k0 + Symp.x lX := fun h => by have := congrFun h (); simp [k0, lX, lab] at this
  have h2 : k0 = k1 + Symp.x lX := by
    funext u; cases u; simp [k0, k1, lX, lab, CharTwo.add_self_eq_zero]
  have h3 : k1 = k0 + Symp.x lX := by funext u; cases u; simp [k0, k1, lX, lab]
  have h4 : k1 ≠ k1 + Symp.x lX := fun h => by
    have := congrFun h (); simp [k1, lX, lab, CharTwo.add_self_eq_zero] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pauli_apply, hY]; simp only [h1, ↓reduceIte]
  · rw [pauli_apply, hY]; simp only [h2, ↓reduceIte, Nat.cast_zero, ZMod.val_zero, pow_zero,
      one_mul]; simp [lX, lab]
  · rw [pauli_apply, hY]; simp only [h3, ↓reduceIte, Nat.cast_zero, ZMod.val_zero, pow_zero,
      one_mul]; simp [lX, lab]
  · rw [pauli_apply, hY]; simp only [h4, ↓reduceIte]

private theorem pauli_lY_entries :
    pauli lY k0 k0 = 0 ∧ pauli lY k0 k1 = -Complex.I ∧
    pauli lY k1 k0 = Complex.I ∧ pauli lY k1 k1 = 0 := by
  have hY : Pauli.numY lY = 1 := by simp [Pauli.numY, lY, lab]
  have h1 : k0 ≠ k0 + Symp.x lY := fun h => by have := congrFun h (); simp [k0, lY, lab] at this
  have h2 : k0 = k1 + Symp.x lY := by
    funext u; cases u; simp [k0, k1, lY, lab, CharTwo.add_self_eq_zero]
  have h3 : k1 = k0 + Symp.x lY := by funext u; cases u; simp [k0, k1, lY, lab]
  have h4 : k1 ≠ k1 + Symp.x lY := fun h => by
    have := congrFun h (); simp [k1, lY, lab, CharTwo.add_self_eq_zero] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pauli_apply, hY]; simp only [h1, ↓reduceIte]
  · rw [pauli_apply, hY]; simp only [h2, ↓reduceIte, Nat.cast_one,
      show (1 : ZMod 4).val = 1 from rfl, pow_one]
    simp [lY, lab, k1, dotProduct, show (1 : F2).val = 1 from rfl]
  · rw [pauli_apply, hY]; simp only [h3, ↓reduceIte, Nat.cast_one,
      show (1 : ZMod 4).val = 1 from rfl, pow_one]
    simp [lY, lab, k0, dotProduct]
  · rw [pauli_apply, hY]; simp only [h4, ↓reduceIte]

private theorem pauli_lZ_entries :
    pauli lZ k0 k0 = 1 ∧ pauli lZ k0 k1 = 0 ∧ pauli lZ k1 k0 = 0 ∧ pauli lZ k1 k1 = -1 := by
  rw [show lZ = Symp.mk 0 (fun _ => 1) from rfl, pauli_of_x_eq_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [k0, k1, k0_ne_k1, k0_ne_k1.symm, dotProduct, show (1 : F2).val = 1 from rfl]

private theorem hadamardXZ_apply :
    let H := hadamardOp lX lZ
    H k0 k0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧ H k0 k1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧
    H k1 k0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧ H k1 k1 = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  have hX := pauli_lX_entries
  have hZ := pauli_lZ_entries
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [hadamardOp, hX.1, hX.2.1, hX.2.2.1, hX.2.2.2, hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2]

/-- A normalized single-qubit state `α|0⟩ + β|1⟩` with `|β| = |α|` and `(β/α)^4 = 1` is a pure
stabilizer state. -/
private theorem proj_twoTerm_mem_pureStab {ψ : (Unit → F2) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (h0 : ψ k0 ≠ 0) (hnorm : ‖ψ k1‖ = ‖ψ k0‖) (hpow4 : (ψ k1 / ψ k0) ^ 4 = 1) :
    proj ψ ∈ pureStab Unit := by
  let ζ : ℂ := ψ k1 / ψ k0
  have hψ1 : ψ k1 = ζ * ψ k0 := (div_mul_cancel₀ _ h0).symm
  have hsq : ψ k0 * star (ψ k0) = (2 : ℂ)⁻¹ := by
    have hsum : star (ψ k0) * ψ k0 + star (ψ k1) * ψ k1 = 1 := by
      have hu : (univ : Finset (Unit → F2)) = {k0, k1} := by
        ext x; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
        exact unit_F2_eq_k0_or_k1 x
      rw [dotProduct, hu, sum_pair k0_ne_k1] at hψ
      exact hψ
    have heq : star (ψ k1) * ψ k1 = star (ψ k0) * ψ k0 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm,
        ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
    rw [heq, mul_comm (star (ψ k0))] at hsum
    linear_combination hsum / 2
  have hζ_cases : ζ = 1 ∨ ζ = -1 ∨ ζ = Complex.I ∨ ζ = -Complex.I := by
    have hfac : (ζ - 1) * (ζ + 1) * (ζ - Complex.I) * (ζ + Complex.I) = 0 := by
      have h1 : (ζ - 1) * (ζ + 1) * (ζ - Complex.I) * (ζ + Complex.I) = ζ ^ 4 - 1 := by
        ring_nf; simp [Complex.I_sq]; ring
      rw [h1, hpow4, sub_self]
    rcases mul_eq_zero.1 hfac with h123 | h4
    · rcases mul_eq_zero.1 h123 with h12 | h3
      · rcases mul_eq_zero.1 h12 with h1 | h2
        · left; linear_combination h1
        · right; left; linear_combination h2
      · right; right; left; linear_combination h3
    · right; right; right; linear_combination h4
  have hX := pauli_lX_entries
  have hY := pauli_lY_entries
  have hsq' : ψ k0 * (starRingEnd ℂ) (ψ k0) = (2 : ℂ)⁻¹ := hsq
  rcases hζ_cases with hζ | hζ | hζ | hζ
  · suffices h : proj ψ = vertex lX 1 from h ▸ vertex_mem_pureStab lab_ne_zero_X (by norm_num)
    ext a b; rcases unit_F2_eq_k0_or_k1 a with rfl | rfl <;>
      rcases unit_F2_eq_k0_or_k1 b with rfl | rfl <;>
      simp only [proj, vecMulVec_apply, Pi.star_apply, vertex, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply, smul_eq_mul, hψ1, hζ, hX.1, hX.2.1, hX.2.2.1, hX.2.2.2,
        ↓reduceIte, k0_ne_k1, k0_ne_k1.symm, Complex.star_def, one_mul, mul_one,
        Complex.ofReal_one, add_zero, zero_add, hsq']
  · suffices h : proj ψ = vertex lX (-1) from h ▸ vertex_mem_pureStab lab_ne_zero_X (by norm_num)
    ext a b; rcases unit_F2_eq_k0_or_k1 a with rfl | rfl <;>
      rcases unit_F2_eq_k0_or_k1 b with rfl | rfl <;>
      simp only [proj, vecMulVec_apply, Pi.star_apply, vertex, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply, smul_eq_mul, hψ1, hζ, hX.1, hX.2.1, hX.2.2.1, hX.2.2.2,
        ↓reduceIte, k0_ne_k1, k0_ne_k1.symm, Complex.star_def, map_neg, one_mul,
        mul_neg, neg_mul, neg_neg, mul_zero, add_zero, zero_add, Complex.ofReal_neg,
        Complex.ofReal_one, mul_one, hsq']
  · suffices h : proj ψ = vertex lY 1 from h ▸ vertex_mem_pureStab lab_ne_zero_Y (by norm_num)
    ext a b; rcases unit_F2_eq_k0_or_k1 a with rfl | rfl <;>
      rcases unit_F2_eq_k0_or_k1 b with rfl | rfl <;>
      simp only [proj, vecMulVec_apply, Pi.star_apply, vertex, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply, smul_eq_mul, hψ1, hζ, hY.1, hY.2.1, hY.2.2.1, hY.2.2.2,
        ↓reduceIte, k0_ne_k1, k0_ne_k1.symm, Complex.star_def, map_mul, Complex.conj_I,
        Complex.ofReal_one, one_mul, mul_zero, add_zero, zero_add]
    · rw [hsq']; ring
    · linear_combination -Complex.I * hsq'
    · linear_combination Complex.I * hsq'
    · calc Complex.I * ψ k0 * (-Complex.I * (starRingEnd ℂ) (ψ k0))
          = -(Complex.I * Complex.I) * (ψ k0 * (starRingEnd ℂ) (ψ k0)) := by ring
        _ = (2 : ℂ)⁻¹ * 1 := by rw [Complex.I_mul_I, hsq']; ring
  · suffices h : proj ψ = vertex lY (-1) from h ▸ vertex_mem_pureStab lab_ne_zero_Y (by norm_num)
    ext a b; rcases unit_F2_eq_k0_or_k1 a with rfl | rfl <;>
      rcases unit_F2_eq_k0_or_k1 b with rfl | rfl <;>
      simp only [proj, vecMulVec_apply, Pi.star_apply, vertex, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply, smul_eq_mul, hψ1, hζ, hY.1, hY.2.1, hY.2.2.1, hY.2.2.2,
        ↓reduceIte, k0_ne_k1, k0_ne_k1.symm, Complex.star_def, map_mul, map_neg, Complex.conj_I,
        neg_neg, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, mul_zero, add_zero, zero_add]
    · rw [hsq']; ring
    · linear_combination Complex.I * hsq'
    · linear_combination -Complex.I * hsq'
    · calc -Complex.I * ψ k0 * (Complex.I * (starRingEnd ℂ) (ψ k0))
          = -(Complex.I * Complex.I) * (ψ k0 * (starRingEnd ℂ) (ψ k0)) := by ring
        _ = (2 : ℂ)⁻¹ * 1 := by rw [Complex.I_mul_I, hsq']; ring

private theorem norm_pos_of_ne_zero {α : Type*} [Fintype α] {v : α → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ v).re ∧ (star v ⬝ᵥ v).im = 0 := by
  refine ⟨?_, ?_⟩
  · have hsum : (star v ⬝ᵥ v).re = ∑ x, Complex.normSq (v x) := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
      exact sum_congr rfl fun x _ => by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [hsum]
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hv
    exact sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨x₀, mem_univ x₀, Complex.normSq_pos.2 hx₀⟩
  · simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def]
    exact sum_eq_zero fun x _ => by rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]

private theorem proj_in_cone_implies_scaled_pureStab {κ' : Type u} [Fintype κ'] [DecidableEq κ']
    (ih : ∀ {w : (κ' → F2) → ℂ}, star w ⬝ᵥ w = 1 → proj w ∈ boundSet κ' → proj w ∈ pureStab κ')
    {w : (κ' → F2) → ℂ} (hw : w ≠ 0) (hcone : IsInCone (boundSet κ') (proj w)) :
    ∃ r : ℝ, 0 < r ∧ ∃ ρ ∈ pureStab κ', proj w = (r : ℂ) • ρ := by
  obtain ⟨c, _, ρ, hρB, heq⟩ := hcone
  have htr : (proj w).trace = (c : ℂ) := by
    rw [heq, trace_smul, trace_of_mem_boundSet hρB, smul_eq_mul, mul_one]
  rw [trace_proj] at htr
  have ⟨hpos, _⟩ := norm_pos_of_ne_zero hw
  have hc_eq : c = (star w ⬝ᵥ w).re := by
    have := congrArg Complex.re htr; simpa using this.symm
  have hc_pos : 0 < c := hc_eq ▸ hpos
  let s : ℝ := Real.sqrt c
  have hs_pos : 0 < s := Real.sqrt_pos.2 hc_pos
  let w' : (κ' → F2) → ℂ := ((s : ℂ)⁻¹) • w
  have hw'_proj : proj w' = ρ := by
    have h1 : proj w' = ((c⁻¹ : ℝ) : ℂ) • proj w := by
      ext t u
      simp only [proj, w', vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
        star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply]
      have hsq : ((s : ℂ)⁻¹) * (s : ℂ)⁻¹ = ((c⁻¹ : ℝ) : ℂ) := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hc_pos.le]; push_cast; rfl
      calc (s : ℂ)⁻¹ * w t * ((s : ℂ)⁻¹ * (starRingEnd ℂ) (w u))
          = ((s : ℂ)⁻¹ * (s : ℂ)⁻¹) * (w t * (starRingEnd ℂ) (w u)) := by ring
        _ = _ := by rw [hsq]
    rw [h1, heq, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc_pos.ne', Complex.ofReal_one,
      one_smul]
  have hw'1 : star w' ⬝ᵥ w' = 1 := by
    rw [← trace_proj, hw'_proj, trace_of_mem_boundSet hρB]
  exact ⟨c, hc_pos, ρ, hw'_proj ▸ ih hw'1 (hw'_proj ▸ hρB), heq⟩

/-- Measuring the `Unit` qubit of `φ` in the `X` basis keeps `proj (u ± v)` in the cone over `B`. -/
private theorem hadamardXZ_meas_cone {κ' : Type u} [Fintype κ'] [DecidableEq κ']
    {φ : (κ' ⊕ Unit → F2) → ℂ} (hφB : proj φ ∈ boundSet (κ' ⊕ Unit)) :
    IsInCone (boundSet κ') (proj (fun a => φ (Sum.elim a k0) + φ (Sum.elim a k1))) ∧
    IsInCone (boundSet κ') (proj (fun a => φ (Sum.elim a k0) - φ (Sum.elim a k1))) := by
  let u : (κ' → F2) → ℂ := fun a => φ (Sum.elim a k0)
  let v : (κ' → F2) → ℂ := fun a => φ (Sum.elim a k1)
  have hH_cliff : IsClifford (hadamardOp lX lZ) :=
    (isClifford_hadamardOp chi_XZ chi_XY chi_ZY (fun x => by
      rcases lab_cases x with h | h | h | h <;> simp [h])).1
  let Hφ : (κ' ⊕ Unit → F2) → ℂ := tensorOp (1 : Op κ') (hadamardOp lX lZ) *ᵥ φ
  have hHφ_B : proj Hφ ∈ boundSet (κ' ⊕ Unit) := by
    rw [proj_mulVec_rect]
    exact conj_mem_boundSet (IsClifford.one.tensor hH_cliff) hφB
  have hH_apply : ∀ a : κ' → F2,
      Hφ (Sum.elim a k0) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (u a + v a) ∧
      Hφ (Sum.elim a k1) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (u a - v a) := fun a => by
    have hH := hadamardXZ_apply
    have hstep : ∀ s : Unit → F2, Hφ (Sum.elim a s) =
        hadamardOp lX lZ s k0 * u a + hadamardOp lX lZ s k1 * v a := fun s => by
      simp only [Hφ, mulVec, dotProduct]
      rw [sum_config]
      rw [sum_eq_single a]
      · have hu : (univ : Finset (Unit → F2)) = {k0, k1} := by
          ext x; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
          exact unit_F2_eq_k0_or_k1 x
        rw [hu, sum_pair k0_ne_k1]
        simp [tensorOp_apply, Matrix.one_apply, u, v]
      · intro a' _ ha'
        refine sum_eq_zero fun b _ => ?_
        simp [tensorOp_apply, Matrix.one_apply, Ne.symm ha']
      · simp
    refine ⟨?_, ?_⟩
    · rw [hstep k0, hH.1, hH.2.1]; ring
    · rw [hstep k1, hH.2.2.1, hH.2.2.2]; ring
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  refine ⟨?_, ?_⟩
  · have h1 := isInCone_measure hHφ_B k0
    have heq : (embed κ' k0)ᴴ * proj Hφ * embed κ' k0 =
        ((1 / 2 : ℝ) : ℂ) • proj (fun a => u a + v a) := by
      ext a b
      rw [conjTranspose_embed_mul_mul_embed]
      simp only [proj, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul,
        (hH_apply a).1, (hH_apply b).1, star_mul', star_inv₀, Complex.star_def,
        Complex.conj_ofReal]
      calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (u a + v a) *
              (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (u b + v b))
          = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              ((u a + v a) * (starRingEnd ℂ) (u b + v b)) := by ring
        _ = _ := by rw [hs]
    rw [heq] at h1
    simpa [smul_smul] using h1.smul (show (0 : ℝ) ≤ 2 by norm_num)
  · have h1 := isInCone_measure hHφ_B k1
    have heq : (embed κ' k1)ᴴ * proj Hφ * embed κ' k1 =
        ((1 / 2 : ℝ) : ℂ) • proj (fun a => u a - v a) := by
      ext a b
      rw [conjTranspose_embed_mul_mul_embed]
      simp only [proj, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul,
        (hH_apply a).2, (hH_apply b).2, star_mul', star_inv₀, Complex.star_def,
        Complex.conj_ofReal]
      calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (u a - v a) *
              (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (u b - v b))
          = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              ((u a - v a) * (starRingEnd ℂ) (u b - v b)) := by ring
        _ = _ := by rw [hs]
    rw [heq] at h1
    simpa [smul_smul] using h1.smul (show (0 : ℝ) ≤ 2 by norm_num)

/-- Zero-slice branch (`v = 0` or `u = 0`) of the inductive Reichardt step. -/
private theorem proj_mem_pureStab_of_slice_zero {κ' : Type u} [Fintype κ'] [DecidableEq κ']
    (ih : ∀ {w : (κ' → F2) → ℂ}, star w ⬝ᵥ w = 1 → proj w ∈ boundSet κ' → proj w ∈ pureStab κ')
    {φ : (κ' ⊕ Unit → F2) → ℂ} (hφ1 : star φ ⬝ᵥ φ = 1) (hφB : proj φ ∈ boundSet (κ' ⊕ Unit))
    (hzero : (fun a => φ (Sum.elim a k1)) = 0 ∨ (fun a => φ (Sum.elim a k0)) = 0) :
    proj φ ∈ pureStab (κ' ⊕ Unit) := by
  let u : (κ' → F2) → ℂ := fun a => φ (Sum.elim a k0)
  let v : (κ' → F2) → ℂ := fun a => φ (Sum.elim a k1)
  have hu_univ : (univ : Finset (Unit → F2)) = {k0, k1} := by
    ext x; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact unit_F2_eq_k0_or_k1 x
  rcases hzero with hv0 | hu0
  · have hu1 : star u ⬝ᵥ u = 1 := by
      rw [← hφ1, dotProduct, dotProduct, sum_config]
      refine sum_congr rfl fun a _ => ?_
      rw [hu_univ, sum_pair k0_ne_k1]
      have hva : φ (Sum.elim a k1) = 0 := congrFun hv0 a
      simp [u, hva]
    have hmeas0 : (embed κ' k0)ᴴ * proj φ * embed κ' k0 = proj u := by
      ext a b; rw [conjTranspose_embed_mul_mul_embed]; rfl
    have huB : proj u ∈ boundSet κ' := by
      obtain ⟨c, _, ρ, hρ, heq⟩ := hmeas0 ▸ isInCone_measure hφB k0
      have hc : (c : ℂ) = 1 := by
        have := congrArg Matrix.trace heq
        rw [trace_proj, hu1, trace_smul, trace_of_mem_boundSet hρ, smul_eq_mul, mul_one] at this
        exact this.symm
      rw [heq, hc, one_smul]; exact hρ
    obtain ⟨V, hV, hVu⟩ := ih hu1 huB
    refine ⟨tensorOp V 1, hV.tensor IsClifford.one, ?_⟩
    rw [← tensorOp_zeroState, conjTranspose_tensorOp, tensorOp_mul, tensorOp_mul, ← hVu]
    ext c c'
    rw [← Sum.elim_comp_inl_inr c, ← Sum.elim_comp_inl_inr c']
    rcases unit_F2_eq_k0_or_k1 (c ∘ Sum.inr) with h1 | h1 <;>
      rcases unit_F2_eq_k0_or_k1 (c' ∘ Sum.inr) with h2 | h2 <;>
      rw [h1, h2] <;>
      simp [proj, vecMulVec_apply, tensorOp_apply, zeroState,
        show (0 : Unit → F2) = k0 from rfl, k0_ne_k1, u,
        show ∀ a, φ (Sum.elim a k1) = 0 from fun a => congrFun hv0 a]
  · have hv1 : star v ⬝ᵥ v = 1 := by
      rw [← hφ1, dotProduct, dotProduct, sum_config]
      refine sum_congr rfl fun a _ => ?_
      rw [hu_univ, sum_pair k0_ne_k1]
      have hua : φ (Sum.elim a k0) = 0 := congrFun hu0 a
      simp [v, hua]
    have hmeas1 : (embed κ' k1)ᴴ * proj φ * embed κ' k1 = proj v := by
      ext a b; rw [conjTranspose_embed_mul_mul_embed]; rfl
    have hvB : proj v ∈ boundSet κ' := by
      obtain ⟨c, _, ρ, hρ, heq⟩ := hmeas1 ▸ isInCone_measure hφB k1
      have hc : (c : ℂ) = 1 := by
        have := congrArg Matrix.trace heq
        rw [trace_proj, hv1, trace_smul, trace_of_mem_boundSet hρ, smul_eq_mul, mul_one] at this
        exact this.symm
      rw [heq, hc, one_smul]; exact hρ
    obtain ⟨V, hV, hVv⟩ := ih hv1 hvB
    have hX := pauli_lX_entries
    have hX_single : pauli lX * zeroState Unit * (pauli lX)ᴴ = Matrix.single k1 k1 1 := by
      rw [conjTranspose_pauli, zeroState]
      ext s t
      simp only [Matrix.mul_apply, Matrix.single_apply, show (0 : Unit → F2) = k0 from rfl]
      rw [sum_eq_single k0 (fun b _ hb => by simp [Ne.symm hb]) (by simp),
        sum_eq_single k0 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      rcases unit_F2_eq_k0_or_k1 s with rfl | rfl <;>
        rcases unit_F2_eq_k0_or_k1 t with rfl | rfl <;>
        simp [hX.1, hX.2.1, hX.2.2.1, k0_ne_k1.symm]
    refine ⟨tensorOp V (pauli lX), hV.tensor (isClifford_pauli lX), ?_⟩
    rw [← tensorOp_zeroState, conjTranspose_tensorOp, tensorOp_mul, tensorOp_mul, ← hVv,
      hX_single]
    ext c c'
    rw [← Sum.elim_comp_inl_inr c, ← Sum.elim_comp_inl_inr c']
    rcases unit_F2_eq_k0_or_k1 (c ∘ Sum.inr) with h1 | h1 <;>
      rcases unit_F2_eq_k0_or_k1 (c' ∘ Sum.inr) with h2 | h2 <;>
      rw [h1, h2] <;>
      simp [proj, vecMulVec_apply, tensorOp_apply,
        k0_ne_k1.symm, v, show ∀ a, φ (Sum.elim a k0) = 0 from fun a => congrFun hu0 a]

/-- Product-state branch (`u'` and `v'` both supported only at `0`) of the Reichardt step. -/
private theorem proj_mem_pureStab_of_zero_support {κ' : Type u} [Fintype κ'] [DecidableEq κ']
    {V : Op κ'} (hV : IsClifford V) {φ : (κ' ⊕ Unit → F2) → ℂ} (hφ1 : star φ ⬝ᵥ φ = 1)
    (hφB : proj φ ∈ boundSet (κ' ⊕ Unit))
    (hsupp : ∀ a : κ' → F2, a ≠ 0 → ∀ b : Unit → F2,
      (tensorOp Vᴴ 1 *ᵥ φ) (Sum.elim a b) = 0) :
    proj φ ∈ pureStab (κ' ⊕ Unit) := by
  let φ' : (κ' ⊕ Unit → F2) → ℂ := tensorOp Vᴴ 1 *ᵥ φ
  have hφ'B : proj φ' ∈ boundSet (κ' ⊕ Unit) := by
    rw [proj_mulVec_rect]
    exact conj_mem_boundSet (hV.conjTranspose.tensor IsClifford.one) hφB
  let ψ1 : (Unit → F2) → ℂ := fun b => φ' (Sum.elim 0 b)
  let eSwap : κ' ⊕ Unit ≃ Unit ⊕ κ' := Equiv.sumComm κ' Unit
  have hψ1_norm : star ψ1 ⬝ᵥ ψ1 = 1 := by
    have hφ'1 : star φ' ⬝ᵥ φ' = 1 :=
      (dotProduct_mulVec_of_isometry
        (hV.conjTranspose.tensor IsClifford.one).conjTranspose_mul_self φ).trans hφ1
    rw [← hφ'1, dotProduct, dotProduct, sum_config, sum_eq_single (0 : κ' → F2)]
    · rfl
    · intro a _ ha
      exact sum_eq_zero fun b _ => by simp [φ', hsupp a ha b]
    · simp
  have hψ1_B : proj ψ1 ∈ boundSet Unit := by
    have hrel : relabelMat eSwap * proj φ' * (relabelMat eSwap)ᴴ ∈ boundSet (Unit ⊕ κ') :=
      relabel_mem_boundSet eSwap hφ'B
    have hcone := isInCone_measure hrel (0 : κ' → F2)
    have hblk : (embed Unit (0 : κ' → F2))ᴴ *
        (relabelMat eSwap * proj φ' * (relabelMat eSwap)ᴴ) *
        embed Unit (0 : κ' → F2) = proj ψ1 := by
      ext s t
      rw [conjTranspose_embed_mul_mul_embed, relabelMat_mul_mul_conjTranspose_apply]
      have hcomp : ∀ x : Unit → F2,
          Sum.elim x (0 : κ' → F2) ∘ eSwap = Sum.elim (0 : κ' → F2) x :=
        fun x => by funext i; cases i <;> rfl
      rw [hcomp, hcomp]; rfl
    rw [hblk] at hcone
    obtain ⟨c, _, ρ, hρ, heq⟩ := hcone
    have hc : (c : ℂ) = 1 := by
      have := congrArg Matrix.trace heq
      rw [trace_proj, hψ1_norm, trace_smul, trace_of_mem_boundSet hρ, smul_eq_mul, mul_one] at this
      exact this.symm
    rw [heq, hc, one_smul]; exact hρ
  obtain ⟨C, hC, hCψ⟩ := (proj_mem_stabSet_iff_pureStab hψ1_norm).1
    (boundSet_unit_eq_stabSet ▸ hψ1_B)
  refine ⟨tensorOp V C, hV.tensor hC, ?_⟩
  have hφ_eq : φ = tensorOp V 1 *ᵥ φ' := by
    simp only [φ', mulVec_mulVec, tensorOp_mul, Matrix.mul_one, hV.mul_conjTranspose_self,
      tensorOp_one, one_mulVec]
  have hφ'_proj : proj φ' = tensorOp (zeroState κ') (proj ψ1) := by
    have hzero_c : ∀ x : κ' ⊕ Unit → F2, x ∘ Sum.inl ≠ 0 → φ' x = 0 := fun x hx => by
      rw [← Sum.elim_comp_inl_inr x]; exact hsupp _ hx _
    ext c c'
    by_cases ha : c ∘ Sum.inl = 0 <;> by_cases hb : c' ∘ Sum.inl = 0
    · rw [← Sum.elim_comp_inl_inr c, ← Sum.elim_comp_inl_inr c', ha, hb]
      simp [proj, vecMulVec_apply, tensorOp_apply, zeroState, ψ1]
    · simp [proj, vecMulVec_apply, tensorOp_apply, zeroState, Ne.symm hb, hzero_c c' hb]
    · simp [proj, vecMulVec_apply, tensorOp_apply, zeroState, Ne.symm ha, hzero_c c ha]
    · simp [proj, vecMulVec_apply, tensorOp_apply, zeroState, Ne.symm ha, hzero_c c ha]
  rw [hφ_eq, proj_mulVec_rect, hφ'_proj, hCψ, ← tensorOp_zeroState, conjTranspose_tensorOp,
    conjTranspose_tensorOp, tensorOp_mul, tensorOp_mul, tensorOp_mul, tensorOp_mul,
    Matrix.one_mul, conjTranspose_one, Matrix.mul_one]

/-- Inductive step for Reichardt's characterization on `κ' ⊕ Unit`. -/
private theorem proj_mem_pureStab_sum_unit {κ' : Type u} [Fintype κ'] [DecidableEq κ']
    (ih : ∀ {w : (κ' → F2) → ℂ}, star w ⬝ᵥ w = 1 → proj w ∈ boundSet κ' → proj w ∈ pureStab κ')
    {φ : (κ' ⊕ Unit → F2) → ℂ} (hφ1 : star φ ⬝ᵥ φ = 1) (hφB : proj φ ∈ boundSet (κ' ⊕ Unit)) :
    proj φ ∈ pureStab (κ' ⊕ Unit) := by
  let u : (κ' → F2) → ℂ := fun a => φ (Sum.elim a k0)
  let v : (κ' → F2) → ℂ := fun a => φ (Sum.elim a k1)
  have hmeas0 : (embed κ' k0)ᴴ * proj φ * embed κ' k0 = proj u := by
    ext a b; rw [conjTranspose_embed_mul_mul_embed]; rfl
  have hmeas1 : (embed κ' k1)ᴴ * proj φ * embed κ' k1 = proj v := by
    ext a b; rw [conjTranspose_embed_mul_mul_embed]; rfl
  obtain ⟨hmeas_plus, hmeas_minus⟩ := hadamardXZ_meas_cone hφB
  by_cases hv0 : v = 0
  · exact proj_mem_pureStab_of_slice_zero ih hφ1 hφB (Or.inl hv0)
  by_cases hu0 : u = 0
  · exact proj_mem_pureStab_of_slice_zero ih hφ1 hφB (Or.inr hu0)
  obtain ⟨r_u, hru, _, ⟨V, hV, rfl⟩, hproj_u⟩ :=
    proj_in_cone_implies_scaled_pureStab ih hu0 (hmeas0 ▸ isInCone_measure hφB k0)
  let u' : (κ' → F2) → ℂ := Vᴴ *ᵥ u
  let v' : (κ' → F2) → ℂ := Vᴴ *ᵥ v
  let φ' : (κ' ⊕ Unit → F2) → ℂ := tensorOp Vᴴ 1 *ᵥ φ
  have hφ'_slices : (∀ a, φ' (Sum.elim a k0) = u' a) ∧ (∀ a, φ' (Sum.elim a k1) = v' a) := by
    have hstep : ∀ (a : κ' → F2) (s : Unit → F2),
        φ' (Sum.elim a s) = (Vᴴ *ᵥ fun a' => φ (Sum.elim a' s)) a := fun a s => by
      simp only [φ', mulVec, dotProduct]
      rw [sum_config]
      refine sum_congr rfl fun a' _ => ?_
      rw [sum_eq_single s]
      · simp [tensorOp_apply, Matrix.one_apply]
      · intro b _ hb; simp [tensorOp_apply, Matrix.one_apply, Ne.symm hb]
      · simp
    exact ⟨fun a => hstep a k0, fun a => hstep a k1⟩
  have hu'_proj : proj u' = (r_u : ℂ) • zeroState κ' := by
    rw [proj_mulVec_rect, hproj_u, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV.conjTranspose_mul_self, Matrix.one_mul, Matrix.mul_one]
  have hu'_zero : ∀ a : κ' → F2, a ≠ 0 → u' a = 0 := fun a ha => by
    have hdiag := congrFun (congrFun hu'_proj a) a
    simp only [proj, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul,
      zeroState, Matrix.single_apply, ha.symm, false_and, ↓reduceIte, mul_zero] at hdiag
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_eq_zero, Complex.normSq_eq_zero] at hdiag
    exact hdiag
  have hu'0_ne : u' 0 ≠ 0 := by
    have hdiag := congrFun (congrFun hu'_proj 0) 0
    simp only [proj, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul,
      zeroState, Matrix.single_apply, and_self, ↓reduceIte, mul_one] at hdiag
    intro h0; rw [h0, zero_mul] at hdiag
    exact (Complex.ofReal_ne_zero.2 hru.ne') hdiag.symm
  have hv'_ne : v' ≠ 0 := fun h0 => hv0 (by
    have := congrArg (V *ᵥ ·) h0
    rwa [mulVec_mulVec, hV.mul_conjTranspose_self, one_mulVec, mulVec_zero] at this)
  have hconj_cone : ∀ {w : (κ' → F2) → ℂ}, IsInCone (boundSet κ') (proj w) →
      IsInCone (boundSet κ') (proj (Vᴴ *ᵥ w)) := fun hcone => by
    obtain ⟨c, hc, ρ, hρ, heq⟩ := hcone
    refine ⟨c, hc, Vᴴ * ρ * Vᴴᴴ, conj_mem_boundSet hV.conjTranspose hρ, ?_⟩
    rw [proj_mulVec_rect, heq, Matrix.mul_smul, Matrix.smul_mul]
  have hv'_stab := proj_in_cone_implies_scaled_pureStab ih hv'_ne
    (hconj_cone (hmeas1 ▸ isInCone_measure hφB k1))
  have hupv_cone : IsInCone (boundSet κ') (proj (u' + v')) := by
    change IsInCone (boundSet κ') (proj (u + v)) at hmeas_plus
    simpa [u', v', mulVec_add] using hconj_cone hmeas_plus
  have humv_cone : IsInCone (boundSet κ') (proj (u' - v')) := by
    change IsInCone (boundSet κ') (proj (u - v)) at hmeas_minus
    simpa [u', v', mulVec_sub] using hconj_cone hmeas_minus
  by_cases hv'_only0 : ∀ x : κ' → F2, x ≠ 0 → v' x = 0
  · refine proj_mem_pureStab_of_zero_support hV hφ1 hφB fun a ha b => ?_
    rcases unit_F2_eq_k0_or_k1 b with rfl | rfl
    · change φ' (Sum.elim a k0) = 0; rw [hφ'_slices.1]; exact hu'_zero a ha
    · change φ' (Sum.elim a k1) = 0; rw [hφ'_slices.2]; exact hv'_only0 a ha
  push Not at hv'_only0
  obtain ⟨x₀, hx₀_ne, hv'x₀⟩ := hv'_only0
  have hupv_x₀ : (u' + v') x₀ = v' x₀ := by simp [Pi.add_apply, hu'_zero x₀ hx₀_ne]
  have humv_x₀ : (u' - v') x₀ = -v' x₀ := by simp [Pi.sub_apply, hu'_zero x₀ hx₀_ne]
  have hupv_ne : u' + v' ≠ 0 := fun h0 => hv'x₀ (by rw [← hupv_x₀, h0]; rfl)
  have humv_ne : u' - v' ≠ 0 := fun h0 => hv'x₀ (neg_eq_zero.1 (by rw [← humv_x₀, h0]; rfl))
  have hupv_stab := proj_in_cone_implies_scaled_pureStab ih hupv_ne hupv_cone
  have humv_stab := proj_in_cone_implies_scaled_pureStab ih humv_ne humv_cone
  by_cases hv'0 : v' 0 ≠ 0
  · exfalso
    have hv0_norm : ‖v' 0‖ = ‖v' x₀‖ := (pureStab_amp_props hv'_stab hv'x₀ hv'0).1
    have hplus_le : ‖u' 0 + v' 0‖ ≤ ‖v' x₀‖ := by
      by_cases h0 : (u' + v') 0 = 0
      · simp only [Pi.add_apply] at h0; rw [h0, norm_zero]; exact norm_nonneg _
      · have heq := (pureStab_amp_props hupv_stab (by rwa [hupv_x₀]) h0).1
        simpa [Pi.add_apply, hupv_x₀] using heq.le
    have hminus_le : ‖u' 0 - v' 0‖ ≤ ‖v' x₀‖ := by
      by_cases h0 : (u' - v') 0 = 0
      · simp only [Pi.sub_apply] at h0; rw [h0, norm_zero]; exact norm_nonneg _
      · have heq := (pureStab_amp_props humv_stab (by rw [humv_x₀]; exact neg_ne_zero.2 hv'x₀) h0).1
        simpa [Pi.sub_apply, humv_x₀, norm_neg] using heq.le
    have hpara : ‖u' 0 + v' 0‖ ^ 2 + ‖u' 0 - v' 0‖ ^ 2 = 2 * ‖u' 0‖ ^ 2 + 2 * ‖v' x₀‖ ^ 2 := by
      rw [← hv0_norm]
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; ring
    have hsq_le : ‖u' 0 + v' 0‖ ^ 2 + ‖u' 0 - v' 0‖ ^ 2 ≤ 2 * ‖v' x₀‖ ^ 2 := by
      nlinarith [norm_nonneg (u' 0 + v' 0), norm_nonneg (u' 0 - v' 0)]
    have hu_pos : 0 < ‖u' 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hu'0_ne)
    linarith
  push Not at hv'0
  have hv'_uniq : ∀ x : κ' → F2, x ≠ x₀ → v' x = 0 := fun x hx => by
    by_contra hne
    have hx0 : x ≠ 0 := fun h => hne (h ▸ hv'0)
    have hupv0 : (u' + v') 0 ≠ 0 := by simp [Pi.add_apply, hv'0, hu'0_ne]
    have hupvx : (u' + v') x ≠ 0 := by simp [Pi.add_apply, hu'_zero x hx0, hne]
    have hsum_ne : (u' + v') (0 + x + x₀) ≠ 0 :=
      (pureStab_amp_props hupv_stab hupv0 hupvx).2.2 x₀ (by rwa [hupv_x₀])
    rw [zero_add] at hsum_ne
    have hxx0_ne0 : x + x₀ ≠ 0 := fun h => hx (by
      funext i; have hi := congrFun h i; simp only [Pi.add_apply, Pi.zero_apply] at hi
      have := congrArg (· + x₀ i) hi
      simpa [add_assoc, CharTwo.add_self_eq_zero] using this)
    have hv'_sum : v' (x + x₀) ≠ 0 := by
      simpa [Pi.add_apply, hu'_zero _ hxx0_ne0] using hsum_ne
    have hv'_zero_ne : v' (x + x₀ + (x + x₀)) ≠ 0 :=
      (pureStab_amp_props hv'_stab hne hv'x₀).2.2 (x + x₀) hv'_sum
    rw [self_add_F2] at hv'_zero_ne
    exact hv'_zero_ne hv'0
  have hupv0 : (u' + v') 0 = u' 0 := by simp [Pi.add_apply, hv'0]
  have hprops := pureStab_amp_props hupv_stab (by rwa [hupv0]) (by rwa [hupv_x₀])
  rw [hupv0, hupv_x₀] at hprops
  let φ'' : (κ' ⊕ Unit → F2) → ℂ := cnotOp x₀ *ᵥ φ'
  let ψ1 : (Unit → F2) → ℂ := fun b => if b = k0 then u' 0 else v' x₀
  have hφ''_eq : ∀ c : κ' ⊕ Unit → F2,
      φ'' c = if c ∘ Sum.inl = 0 then ψ1 (c ∘ Sum.inr) else 0 := fun c => by
    dsimp only [φ'']
    rw [cnotOp_mulVec_apply, ← Sum.elim_comp_inl_inr c]
    rcases unit_F2_eq_k0_or_k1 (c ∘ Sum.inr) with h | h <;> rw [h]
    · have hcm : cnotMap x₀ (Sum.elim (c ∘ Sum.inl) k0) = Sum.elim (c ∘ Sum.inl) k0 := by
        funext s; cases s with | inl i => simp [cnotMap, k0] | inr u => cases u; rfl
      rw [hcm, hφ'_slices.1]
      by_cases ha : c ∘ Sum.inl = 0 <;> simp [ha, ψ1, hu'_zero]
    · have hcm : cnotMap x₀ (Sum.elim (c ∘ Sum.inl) k1) = Sum.elim (c ∘ Sum.inl + x₀) k1 := by
        funext s; cases s with | inl i => simp [cnotMap, k1] | inr u => cases u; rfl
      rw [hcm, hφ'_slices.2]
      by_cases ha : c ∘ Sum.inl = 0
      · simp [ha, ψ1, k0_ne_k1.symm]
      · have hne : c ∘ Sum.inl + x₀ ≠ x₀ := fun hEq => ha (by
          funext i; have hi := congrFun hEq i
          have := congrArg (· + x₀ i) hi
          simpa [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero] using this)
        simp [ha, hv'_uniq _ hne]
  have hψ1_norm : star ψ1 ⬝ᵥ ψ1 = 1 := by
    have hφ''1 : star φ'' ⬝ᵥ φ'' = 1 := by
      have h1 := dotProduct_mulVec_of_isometry
        (hV.conjTranspose.tensor IsClifford.one).conjTranspose_mul_self φ
      have h2 := dotProduct_mulVec_of_isometry (isClifford_cnotOp x₀).conjTranspose_mul_self φ'
      exact h2.trans (h1.trans hφ1)
    rw [← hφ''1, dotProduct, dotProduct, sum_config, sum_eq_single (0 : κ' → F2)]
    · refine sum_congr rfl fun b _ => by simp [hφ''_eq]
    · intro a _ ha; exact sum_eq_zero fun b _ => by simp [hφ''_eq, ha]
    · simp
  obtain ⟨C, hC, hCψ⟩ := proj_twoTerm_mem_pureStab hψ1_norm (by simpa [ψ1] using hu'0_ne)
    (by simpa [ψ1, k0_ne_k1.symm] using hprops.1)
    (by simpa [ψ1, k0_ne_k1.symm] using hprops.2.1)
  let W : Op (κ' ⊕ Unit) := tensorOp V 1 * cnotOp x₀ * tensorOp 1 C
  have hW : IsClifford W :=
    ((hV.tensor IsClifford.one).mul (isClifford_cnotOp x₀)).mul (IsClifford.one.tensor hC)
  refine ⟨W, hW, ?_⟩
  have hφ_eq : φ = (tensorOp V 1 * cnotOp x₀) *ᵥ φ'' := by
    simp only [φ'', φ', mulVec_mulVec, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (tensorOp V 1), cnotOp_mul_self, Matrix.mul_one, tensorOp_mul,
      Matrix.mul_one, hV.mul_conjTranspose_self, tensorOp_one, one_mulVec]
  have hφ''_proj : proj φ'' = tensorOp (zeroState κ') (proj ψ1) := by
    ext c c'
    simp only [proj, vecMulVec_apply, Pi.star_apply, hφ''_eq, tensorOp_apply, zeroState,
      Matrix.single_apply]
    by_cases ha : c ∘ Sum.inl = 0 <;> by_cases hb : c' ∘ Sum.inl = 0 <;> simp [ha, hb, eq_comm]
  have hC_step : tensorOp (1 : Op κ') C * tensorOp (zeroState κ') (zeroState Unit) *
      (tensorOp (1 : Op κ') C)ᴴ = tensorOp (zeroState κ') (C * zeroState Unit * Cᴴ) := by
    rw [conjTranspose_tensorOp, conjTranspose_one, tensorOp_mul, tensorOp_mul,
      Matrix.one_mul, Matrix.mul_one]
  rw [hφ_eq, proj_mulVec_rect, hφ''_proj, hCψ, ← hC_step, ← tensorOp_zeroState]
  simp only [W, conjTranspose_mul, Matrix.mul_assoc]

/-- Strong-induction worker for `proj_mem_boundSet_iff_pureStab`. -/
private theorem proj_mem_pureStab_of_mem_boundSet_aux :
    ∀ (n : ℕ) {κ : Type u} [Fintype κ] [DecidableEq κ], Fintype.card κ = n →
      ∀ {ψ : (κ → F2) → ℂ}, star ψ ⬝ᵥ ψ = 1 → proj ψ ∈ boundSet κ → proj ψ ∈ pureStab κ := by
  intro n
  induction n with
  | zero =>
    intro κ _ _ hcard ψ hψ _
    have : IsEmpty κ := Fintype.card_eq_zero_iff.1 hcard
    exact proj_mem_pureStab_of_isEmpty hψ
  | succ m ih =>
    intro κ _ _ hcard ψ hψ hB
    have hne : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨i⟩ := hne
    let κ' := {j : κ // j ≠ i}
    let e : κ ≃ κ' ⊕ Unit :=
      { toFun := fun j => if h : j = i then Sum.inr () else Sum.inl ⟨j, h⟩
        invFun := fun s => match s with | Sum.inl j => j.val | Sum.inr _ => i
        left_inv := fun j => by by_cases h : j = i <;> simp [h]
        right_inv := fun s => by cases s with
          | inl j => simp [j.property]
          | inr u => cases u; simp }
    have hcard' : Fintype.card κ' = m := by
      have hsum := Fintype.card_congr e
      rw [Fintype.card_sum, Fintype.card_unit, hcard] at hsum
      omega
    let φ : (κ' ⊕ Unit → F2) → ℂ := relabelMat e *ᵥ ψ
    have hφ1 : star φ ⬝ᵥ φ = 1 :=
      (dotProduct_mulVec_of_isometry (conjTranspose_relabelMat_mul e) ψ).trans hψ
    have hφB : proj φ ∈ boundSet (κ' ⊕ Unit) := by
      rw [proj_mulVec_rect]
      exact relabel_mem_boundSet e hB
    have hφ_stab : proj φ ∈ pureStab (κ' ⊕ Unit) :=
      proj_mem_pureStab_sum_unit (fun hw1 hwB => ih hcard' hw1 hwB) hφ1 hφB
    obtain ⟨U, hU, hUproj⟩ := hφ_stab
    refine ⟨relabelMat e.symm * U * (relabelMat e.symm)ᴴ, hU.relabel e.symm, ?_⟩
    have hψ_eq : ψ = relabelMat e.symm *ᵥ φ := by
      simp only [φ, mulVec_mulVec, ← conjTranspose_relabelMat, conjTranspose_relabelMat_mul,
        one_mulVec]
    rw [hψ_eq, proj_mulVec_rect, hUproj, ← zeroState_eq_relabel e.symm]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (relabelMat e.symm)ᴴ (relabelMat e.symm),
      conjTranspose_relabelMat_mul, Matrix.one_mul,
      ← Matrix.mul_assoc (relabelMat e.symm)ᴴ (relabelMat e.symm),
      conjTranspose_relabelMat_mul, Matrix.one_mul]

/-- **Pure states of `B_m` are exactly the pure stabilizer states** (Reichardt's multi-qubit
reduction, quant-ph/0411036 & quant-ph/0608085, applied to `B_m` of Kitzinger–Eisert–Kunjwal,
arXiv:2611.34872): for every finite qubit register `κ` and unit vector `ψ`,
`|ψ⟩⟨ψ| ∈ B_κ ↔ |ψ⟩⟨ψ| ∈ pureStab κ`. -/
theorem proj_mem_boundSet_iff_pureStab {κ : Type u} [Fintype κ] [DecidableEq κ]
    {ψ : (κ → F2) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    proj ψ ∈ boundSet κ ↔ proj ψ ∈ pureStab κ :=
  ⟨proj_mem_pureStab_of_mem_boundSet_aux (Fintype.card κ) rfl hψ,
    fun h => stabSet_subset_boundSet (subset_convexHull ℝ (pureStab κ) h)⟩

/-- **Multi-qubit fidelity gap on `B_m`**: for every finite qubit register `κ` and every pure
non-stabilizer state `ψ` (`|ψ⟩⟨ψ| ∉ pureStab κ`), there is `ε > 0` such that
`Re ⟨ψ|ρ|ψ⟩ ≤ 1 - ε` for every `ρ ∈ B_κ`. -/
theorem exists_fidelity_gap_mem_boundSet {κ : Type u} [Fintype κ] [DecidableEq κ]
    {ψ : (κ → F2) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (hns : proj ψ ∉ pureStab κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ boundSet κ, (star ψ ⬝ᵥ ρ *ᵥ ψ).re ≤ 1 - ε :=
  exists_fidelity_gap_of_proj_not_mem_boundSet hψ
    (mt (proj_mem_boundSet_iff_pureStab hψ).1 hns)

/-- **Multi-qubit fidelity gap for stabilizer protocols from any input in `B`**: for every input
`ρ₀ ∈ B_{ι₀}`, every finite register `κ`, and every pure non-stabilizer target `ψ` on `κ`, there
is `ε > 0` such that every operator `X` produced by stabilizer operations from copies of `ρ₀`
(with arbitrary postselection) satisfies `Re ⟨ψ|X|ψ⟩ ≤ (1 - ε) Tr X`. -/
theorem Reach.exists_fidelity_gap_of_not_pureStab {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀]
    {ρ₀ : Op ι₀} (h₀ : ρ₀ ∈ boundSet ι₀) {κ : Type} [Fintype κ] [DecidableEq κ]
    {ψ : (κ → F2) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (hns : proj ψ ∉ pureStab κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X : Op κ, Reach ρ₀ κ X →
      (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - ε) * X.trace.re := by
  obtain ⟨ε, hε, hgap⟩ := exists_fidelity_gap_mem_boundSet hψ hns
  refine ⟨ε, hε, fun X hX => ?_⟩
  obtain ⟨c, hc, ρ, hρ, rfl⟩ := hX.isInCone h₀
  rw [trace_smul, trace_of_mem_boundSet hρ, smul_mulVec, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, mul_one, Complex.re_ofReal_mul, Complex.ofReal_re, mul_comm _ c]
  exact mul_le_mul_of_nonneg_left (hgap ρ hρ) hc

/-- **Bound magic exists for ALL multi-qubit pure magic targets** (Kitzinger–Eisert–Kunjwal,
arXiv:2611.34872, Corollary *Bound magic for every `n ≥ 3`*, for odd `n`, combined with
Reichardt's multi-qubit reduction, quant-ph/0411036 & quant-ph/0608085): on `n ≥ 3` qubits with
`n` odd, `ρ_B ∉ STAB_n`, while for **every** finite register `κ` and **every** pure
non-stabilizer target `ψ` on `κ`, there is `ε > 0` such that every operator `X` produced by
stabilizer operations from copies of `ρ_B` satisfies `Re ⟨ψ|X|ψ⟩ ≤ (1 - ε) Tr X`. -/
theorem bound_magic_all {ι : Type} [Fintype ι] [DecidableEq ι] (hn : 3 ≤ Fintype.card ι)
    (hodd : Odd (Fintype.card ι)) :
    rhoB ι ∉ stabSet ι ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ψ : (κ → F2) → ℂ),
        star ψ ⬝ᵥ ψ = 1 → proj ψ ∉ pureStab κ →
        ∃ ε : ℝ, 0 < ε ∧ ∀ X : Op κ, Reach (rhoB ι) κ X →
          (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - ε) * X.trace.re :=
  ⟨rhoB_not_mem_stabSet hn hodd, fun _ _ _ _ hψ hns =>
    Reach.exists_fidelity_gap_of_not_pureStab (rhoB_mem_boundSet (by omega)) hψ hns⟩

/-- **Exact multi-qubit bound magic** for every odd `n ≥ 3`: `ρ_B ∉ STAB_n`, and no stabilizer
protocol from copies of `ρ_B` produces a positive multiple of any multi-qubit pure non-stabilizer
state `|ψ⟩⟨ψ|`. -/
theorem bound_magic_exact_all {ι : Type} [Fintype ι] [DecidableEq ι] (hn : 3 ≤ Fintype.card ι)
    (hodd : Odd (Fintype.card ι)) :
    rhoB ι ∉ stabSet ι ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (X : Op κ), Reach (rhoB ι) κ X →
        ∀ ψ : (κ → F2) → ℂ, star ψ ⬝ᵥ ψ = 1 → proj ψ ∉ pureStab κ →
          ∀ c : ℝ, 0 < c → X ≠ (c : ℂ) • proj ψ := by
  obtain ⟨hns, hall⟩ := bound_magic_all hn hodd
  refine ⟨hns, fun κ _ _ X hX ψ hψ hψns c hc hEq => ?_⟩
  obtain ⟨ε, hε, hgap⟩ := hall κ ψ hψ hψns
  have hle := hgap X hX
  rw [hEq, smul_mulVec, dotProduct_smul, proj_mulVec, hψ, one_smul, smul_eq_mul, hψ, mul_one,
    Complex.ofReal_re, trace_smul, trace_proj, hψ, smul_eq_mul, mul_one, Complex.ofReal_re] at hle
  nlinarith

end Reichardt

end BoundMagic
