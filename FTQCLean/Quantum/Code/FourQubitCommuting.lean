/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.SmallPureCodes
import FTQCLean.Codes.Quantum.Distillation

/-!
# The projector of a `((4, 4, 2))` code along a cut into two pairs of qubits

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 8.2.2, p. 134, states that the five-qubit code is unique up to single-qubit unitaries.
The proof for general codes goes through the classification of the `((4, 4, 2))` codes
(E. M. Rains, *Quantum codes of minimum distance two*, IEEE Trans. Inform. Theory 45 (1999)).
This file contains its algebraic core.

Let `Π` be the projector of a `((4, 4, 2))` code `C`. By the linear program
(`QCode.weightCoeff_eq_of_hasParams_four_four_two`) the Pauli expansion of `Π` has the identity
and terms of weight four only, and `C` is pure. For a Pauli operator `σ` on one qubit `q`, the
operator `G = 2 (Π + σ Π σ) - 1` keeps the terms of `4 Π - 1` that commute with `σ`; it fixes
`C` because `Π σ Π = 0`, and `N = σ G` acts trivially on `q`. So `σ ψ = N ψ` on the code: a
Pauli operator on one qubit is pushed to the other three. An operator that acts trivially on
`q` and vanishes on `C` is zero, because `∑ σ' Π σ' = 1` over the four Pauli operators on `q`;
hence the relations of the Pauli matrices hold for the operators `N`. Writing `Π = ¼ ∑_u σ_u ⊗
T_u` along the cut `{0, 1} | {2, 3}`, these relations for the qubits `0` and `1` say that the
`T_u` commute pairwise.

## Main definitions

* `Code442.pushOp C v`: the operator `2 (Π + σ_v Π σ_v) - 1`.

## Main statements

* `Code442.pushOp_mulVec`, `Code442.commute_sigma_mul_pushOp`: pushing a one-qubit Pauli
  operator to the other three qubits.
* `Code442.eq_zero_of_mulVec_eq_zero`: an operator acting trivially on one qubit that vanishes
  on the code is zero.
* `Code442.exists_commuting_decomposition`: `Π = ¼ ∑_u σ_u ⊗ T_u` with `T_0 = 1` and `T_u`
  Hermitian and pairwise commuting.
-/

open Matrix Module
open scoped Kronecker

namespace Code442

open Pauli

/-- The Pauli coefficient `2⁻⁴ tr (σ_u Π)` of the projector `Π` of a code on four qubits. -/
private noncomputable def coeff (C : QCode (Fin 4 → F2)) (u : Symp (Fin 4) F2) : ℂ :=
  (16 : ℂ)⁻¹ * (Pauli.sigma u * C.projMatrix).trace

/-- The Pauli expansion of the projector of a code on four qubits. -/
private theorem projMatrix_eq_sum (C : QCode (Fin 4 → F2)) :
    C.projMatrix = ∑ u, coeff C u • Pauli.sigma u := by
  conv_lhs => rw [eq_sum_trace_smul_sigma C.projMatrix]
  rw [Fintype.card_fin, show ((2 : ℂ) ^ 4)⁻¹ = 16⁻¹ by norm_num]
  rfl

/-- Conjugating the projector by `σ_v` multiplies its Pauli coefficients by commutation signs. -/
private theorem sigma_mul_projMatrix_mul_sigma (C : QCode (Fin 4 → F2)) (v : Symp (Fin 4) F2) :
    Pauli.sigma v * C.projMatrix * Pauli.sigma v =
      ∑ u, (coeff C u * (f2Sign (Symp.form v u) : ℂ)) • Pauli.sigma u := by
  rw [sigma_mul_mul_sigma, Fintype.card_fin, show ((2 : ℂ) ^ 4)⁻¹ = 16⁻¹ by norm_num]
  rfl

/-- The identity coefficient of the projector of a `((4, 4, 2))` code is `1 / 4`. -/
private theorem coeff_zero (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) : coeff C 0 = 4⁻¹ := by
  rw [coeff, sigma_zero, Matrix.one_mul, QCode.trace_projMatrix_eq, h.finrank_eq]
  norm_num

/-- The Pauli coefficients of the projector of a `((4, 4, 2))` code vanish at the nonzero labels
that miss a qubit (the linear program). -/
private theorem coeff_eq_zero (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) {u : Symp (Fin 4) F2} (hu : u ≠ 0)
    {i : Fin 4} (hi : i ∉ Symp.support u) : coeff C u = 0 := by
  have hlt : Symp.weight u < 4 := by
    simpa [Symp.weight] using Finset.card_lt_univ_of_notMem hi
  have h0 : Symp.weight u ≠ 0 := by rwa [Ne, Symp.weight_eq_zero]
  obtain ⟨h1, h2, h3, -⟩ :=
    QCode.weightCoeff_eq_of_hasParams_four_four_two (ι := Fin 4) C (Fintype.card_fin 4) h
  have hA : C.weightCoeff (Symp.weight u) = 0 := by
    obtain hw | hw | hw : Symp.weight u = 1 ∨ Symp.weight u = 2 ∨ Symp.weight u = 3 := by omega
    · rw [hw]; exact h1
    · rw [hw]; exact h2
    · rw [hw]; exact h3
  rw [coeff, C.trace_sigma_mul_projMatrix_eq_zero_of_weightCoeff hA, mul_zero]

/-- A sum over `F2` has two terms. -/
private theorem sum_F2 {M : Type*} [AddCommMonoid M] (f : F2 → M) : ∑ a, f a = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- The symplectic form against a label supported on one qubit only involves that qubit. -/
private theorem form_eq_of_support_subset {q : Fin 4} {w : Symp (Fin 4) F2}
    (hw : Symp.support w ⊆ {q}) (u : Symp (Fin 4) F2) :
    Symp.form w u = w (Sum.inr q) * u (Sum.inl q) - w (Sum.inl q) * u (Sum.inr q) := by
  rw [Symp.form_apply, dotProduct, dotProduct, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single q]
  · rfl
  · intro b _ hb
    have hb' : b ∉ Symp.support w := fun hm => hb (Finset.mem_singleton.1 (hw hm))
    rw [Symp.notMem_support] at hb'
    simp [hb'.1, hb'.2]
  · simp

/-- **The push operator** of a code at a Pauli label `v`: `2 (Π + σ_v Π σ_v) - 1`, where `Π`
is the projector of the code. For a `((4, 4, 2))` code it is the sum of the terms of the Pauli
expansion of `4 Π - 1` that commute with `σ_v`. -/
noncomputable def pushOp (C : QCode (Fin 4 → F2)) (v : Symp (Fin 4) F2) :
    Matrix (Fin 4 → F2) (Fin 4 → F2) ℂ :=
  (2 : ℂ) • (C.projMatrix + Pauli.sigma v * C.projMatrix * Pauli.sigma v) - 1

/-- The push operator of a `((4, 4, 2))` code at a Pauli label of weight one fixes the code:
the code is pure, so `Π σ_v ψ = 0` for every code word `ψ`. -/
theorem pushOp_mulVec (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) {v : Symp (Fin 4) F2}
    (hv : Symp.weight v = 1) {ψ : (Fin 4 → F2) → ℂ} (hψ : ψ ∈ C) : pushOp C v *ᵥ ψ = ψ := by
  have hp := C.isPure_of_hasParams_four_four_two (by simp) h
  have h0 := hp.projMatrix_mulVec_sigma_mulVec (v := v) (by omega) (by omega) hψ
  rw [pushOp, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
    C.projMatrix_mulVec_of_mem hψ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h0,
    Matrix.mulVec_zero, add_zero, Matrix.one_mulVec, two_smul, add_sub_cancel_right]

/-- **Pushing a one-qubit Pauli operator to the other qubits.** For a `((4, 4, 2))` code and a
Pauli label `v` of weight one, the operator `σ_v G`, with `G` the push operator at `v`, acts
trivially on the qubit of `v`: it commutes with every Pauli operator on that qubit. Since `G`
fixes the code, `σ_v ψ = (σ_v G) ψ` for every code word `ψ`. -/
theorem commute_sigma_mul_pushOp (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) {v w : Symp (Fin 4) F2}
    (hv : Symp.weight v = 1) (hw : Symp.support w ⊆ Symp.support v) :
    Commute (Pauli.sigma v * pushOp C v) (Pauli.sigma w) := by
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hv
  have hvq : Symp.support v ⊆ {q} := hq.le
  rw [hq] at hw
  have hG : pushOp C v = ∑ u, (2 * (coeff C u + coeff C u * (f2Sign (Symp.form v u) : ℂ)) -
      if u = 0 then 1 else 0) • Pauli.sigma u := by
    have h1 : (1 : Matrix (Fin 4 → F2) (Fin 4 → F2) ℂ) =
        ∑ u, (if u = 0 then (1 : ℂ) else 0) • Pauli.sigma u := by
      simp [ite_smul]
    rw [pushOp, sigma_mul_projMatrix_mul_sigma, projMatrix_eq_sum, h1, ← Finset.sum_add_distrib,
      Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← add_smul, smul_smul, ← sub_smul]
  have hg : ∀ u, (2 * (coeff C u + coeff C u * (f2Sign (Symp.form v u) : ℂ)) -
      if u = 0 then 1 else 0) * (f2Sign (Symp.form w u) : ℂ) =
      (f2Sign (Symp.form w v) : ℂ) * (2 * (coeff C u + coeff C u *
        (f2Sign (Symp.form v u) : ℂ)) - if u = 0 then 1 else 0) := by
    intro u
    by_cases hgu : (2 * (coeff C u + coeff C u * (f2Sign (Symp.form v u) : ℂ)) -
        if u = 0 then (1 : ℂ) else 0) = 0
    · rw [hgu, zero_mul, mul_zero]
    have hu0 : u ≠ 0 := by
      rintro rfl
      apply hgu
      rw [coeff_zero C h, map_zero, f2Sign_zero]
      norm_num
    have hcu : coeff C u ≠ 0 := by
      intro hc
      apply hgu
      simp [hc, hu0]
    have hqu : q ∈ Symp.support u := by
      by_contra hi
      exact hcu (coeff_eq_zero C h hu0 hi)
    have hs : Symp.form v u = 0 := by
      by_contra hs
      apply hgu
      rw [F2.eq_one_of_ne_zero hs]
      simp [hu0]
    have hqv : q ∈ Symp.support v := by simp [hq]
    have key : Symp.form w u = Symp.form w v := by
      rw [form_eq_of_support_subset hw, form_eq_of_support_subset hw]
      rw [form_eq_of_support_subset hvq] at hs
      rw [Symp.mem_support] at hqu hqv
      generalize v (Sum.inl q) = a at *
      generalize v (Sum.inr q) = b at *
      generalize u (Sum.inl q) = c at *
      generalize u (Sum.inr q) = d at *
      generalize w (Sum.inl q) = e
      generalize w (Sum.inr q) = f
      revert a b c d e f
      decide
    rw [key, mul_comm]
  have hconj : Pauli.sigma w * pushOp C v * Pauli.sigma w =
      (f2Sign (Symp.form w v) : ℂ) • pushOp C v := by
    rw [hG, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, sigma_mul_sigma_mul_sigma, smul_smul, smul_smul, hg]
  have hwG : Pauli.sigma w * pushOp C v =
      (f2Sign (Symp.form w v) : ℂ) • (pushOp C v * Pauli.sigma w) := by
    calc Pauli.sigma w * pushOp C v =
        Pauli.sigma w * pushOp C v * Pauli.sigma w * Pauli.sigma w := by
          rw [Matrix.mul_assoc _ (Pauli.sigma w), sigma_mul_self, Matrix.mul_one]
      _ = _ := by rw [hconj, Matrix.smul_mul]
  change Pauli.sigma v * pushOp C v * Pauli.sigma w =
    Pauli.sigma w * (Pauli.sigma v * pushOp C v)
  rw [← Matrix.mul_assoc (Pauli.sigma w), sigma_mul_comm w v, Matrix.smul_mul,
    Matrix.mul_assoc (Pauli.sigma v) (Pauli.sigma w), hwG, Matrix.mul_smul, smul_smul,
    ← Int.cast_mul, f2Sign_mul_self, Int.cast_one, one_smul, Matrix.mul_assoc]

/-- **An operator that acts trivially on one qubit and vanishes on a `((4, 4, 2))` code is
zero.** The code and its images under the three Pauli operators on that qubit span the space
of four qubits. The qubit is given as the support of a Pauli label `v` of weight one. -/
theorem eq_zero_of_mulVec_eq_zero (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) {v : Symp (Fin 4) F2}
    (hv : Symp.weight v = 1) (A : Matrix (Fin 4 → F2) (Fin 4 → F2) ℂ)
    (hA : ∀ w : Symp (Fin 4) F2, Symp.support w ⊆ Symp.support v → Commute A (Pauli.sigma w))
    (h0 : ∀ ψ ∈ C, A *ᵥ ψ = 0) : A = 0 := by
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hv
  set W : F2 × F2 → Symp (Fin 4) F2 := fun p => Symp.mk (Pi.single q p.1) (Pi.single q p.2)
  have hWq : ∀ p, Symp.support (W p) ⊆ {q} := by
    intro p i hi
    by_contra hiq
    rw [Finset.mem_singleton] at hiq
    simp [W, Symp.mem_support, hiq] at hi
  have hAP : A * C.projMatrix = 0 := by
    ext x y
    have hy := congrFun (h0 _ (C.projMatrix_mulVec_mem (Pi.single y 1))) x
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at hy
  have hsum : ∀ a b : F2, (a ≠ 0 ∨ b ≠ 0) →
      ∑ p : F2 × F2, (f2Sign (p.2 * a - p.1 * b) : ℂ) = 0 := by
    intro a b hab
    rw [Fintype.sum_prod_type]
    simp only [sum_F2]
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · simp at hab
    all_goals simp [f2Sign_apply]
  have htw : ∑ p, Pauli.sigma (W p) * C.projMatrix * Pauli.sigma (W p) = 1 := by
    rw [Finset.sum_congr rfl fun p _ => sigma_mul_projMatrix_mul_sigma C (W p), Finset.sum_comm]
    calc ∑ u, ∑ p : F2 × F2, (coeff C u * (f2Sign (Symp.form (W p) u) : ℂ)) • Pauli.sigma u
        = ∑ u, (if u = 0 then (1 : ℂ) else 0) • Pauli.sigma u := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_smul, ← Finset.mul_sum]
          refine congrArg (· • Pauli.sigma u) ?_
          by_cases hu : u = 0
          · subst hu
            simp [coeff_zero C h]
          simp only [hu, ite_false]
          by_cases hqu : q ∈ Symp.support u
          · rw [Symp.mem_support] at hqu
            simp_rw [form_eq_of_support_subset (hWq _)]
            simp only [W, Symp.mk_inl, Symp.mk_inr, Pi.single_eq_same]
            rw [hsum _ _ hqu, mul_zero]
          · rw [coeff_eq_zero C h hu hqu, zero_mul]
      _ = 1 := by simp [ite_smul]
  calc A = A * ∑ p, Pauli.sigma (W p) * C.projMatrix * Pauli.sigma (W p) := by
        rw [htw, Matrix.mul_one]
    _ = ∑ p, Pauli.sigma (W p) * (A * C.projMatrix) * Pauli.sigma (W p) := by
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (hA _ ((hWq p).trans hq.ge)).eq,
          Matrix.mul_assoc (Pauli.sigma (W p)) A]
    _ = 0 := by simp [hAP]


/-! ### Single-qubit Pauli matrices and the cut `{0, 1} | {2, 3}` -/

/-- The single-qubit Pauli matrix with bits `ℓ = (a, b)`: `X^a Z^b`, times `i` when both bits
are one, so that the four bit pairs give `1`, `X`, `Z`, `Y`. -/
private noncomputable def pm (ℓ : F2 × F2) : Matrix F2 F2 ℂ :=
  (if ℓ.1 = 1 ∧ ℓ.2 = 1 then Complex.I else 1) • MagicTwirl.xzMat ℓ.1 ℓ.2

/-- The entries of a single-qubit Pauli matrix. -/
private theorem pm_apply (ℓ : F2 × F2) (t s : F2) :
    pm ℓ t s = if t = s + ℓ.1 then
      (if ℓ.1 = 1 ∧ ℓ.2 = 1 then Complex.I else 1) * (-1) ^ (ℓ.2 * s).val else 0 := by
  rw [pm, Matrix.smul_apply, MagicTwirl.xzMat_apply, smul_eq_mul, mul_ite, mul_zero]

/-- A Hermitian Pauli matrix is the product operator of its single-qubit Pauli matrices. -/
private theorem sigma_eq_piKron {ι : Type} [Fintype ι] [DecidableEq ι] (w : Symp ι F2) :
    Pauli.sigma w = piKron fun j => pm (w (Sum.inl j), w (Sum.inr j)) := by
  rw [Pauli.sigma, FaceDistillation.toMatrix_eq_smul_piKron]
  ext t s
  simp only [Matrix.smul_apply, piKron_apply, pm, smul_eq_mul, Finset.prod_mul_distrib, herm_x,
    herm_z, herm_phase, Symp.x_apply, Symp.z_apply]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← nsmul_one,
    AddChar.map_nsmul_eq_pow, phaseChar_one]
  rfl

/-- Arithmetic of `F2` for the evaluation of single-qubit matrices. -/
private theorem F2_simps : (1 : F2) + 1 = 0 ∧ (1 : F2).val = 1 ∧ (0 : F2) ≠ 1 ∧ (1 : F2) ≠ 0 ∧
    (0 : F2).val = 0 :=
  ⟨rfl, rfl, by decide, by decide, rfl⟩

/-- The bits of the three Pauli letters `X = (1, 0)`, `Y = (1, 1)`, `Z = (0, 1)`, in cyclic
order. -/
private def lt : Fin 3 → F2 × F2 := ![(1, 0), (1, 1), (0, 1)]

/-- The multiplication table of the single-qubit Pauli matrices `X, Y, Z` in cyclic order:
`P_a² = 1`, `P_a P_(a+1) = i P_(a+2)` and `P_(a+1) P_a = -i P_(a+2)`. -/
private theorem pm_lt_mul_pm_lt (a b : Fin 3) :
    pm (lt a) * pm (lt b) = if a = b then 1 else if b = a + 1 then Complex.I • pm (lt (a + 2))
      else -Complex.I • pm (lt (a + 1)) := by
  fin_cases a <;> fin_cases b <;> ext t s <;>
    rcases F2.eq_zero_or_eq_one t with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one s with rfl | rfl <;>
    simp [lt, pm_apply, Matrix.mul_apply, F2_simps]

/-- The operator `A ⊗ 1 ⊗ M` on a qubit, a second qubit and the qubits `2, 3`. -/
private noncomputable def kv (A : Matrix F2 F2 ℂ) (M : Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ) :
    Matrix (F2 × F2 × (Fin 2 → F2)) (F2 × F2 × (Fin 2 → F2)) ℂ :=
  A ⊗ₖ ((1 : Matrix F2 F2 ℂ) ⊗ₖ M)

/-- The operators `A ⊗ 1 ⊗ M` multiply factorwise. -/
private theorem kv_mul (A A' : Matrix F2 F2 ℂ) (M M' : Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ) :
    kv A M * kv A' M' = kv (A * A') (M * M') := by
  rw [kv, kv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, kv]

/-- `A ⊗ 1 ⊗ M` is linear in `A`: scalars. -/
private theorem kv_smul_left (c : ℂ) (A : Matrix F2 F2 ℂ)
    (M : Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ) : kv (c • A) M = c • kv A M :=
  Matrix.smul_kronecker c A ((1 : Matrix F2 F2 ℂ) ⊗ₖ M)

/-- `A ⊗ 1 ⊗ M` is linear in `M`: scalars. -/
private theorem kv_smul_right (c : ℂ) (A : Matrix F2 F2 ℂ)
    (M : Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ) : kv A (c • M) = c • kv A M := by
  rw [kv, kv, Matrix.kronecker_smul, Matrix.kronecker_smul]

/-- `A ⊗ 1 ⊗ M` is additive in `M`. -/
private theorem kv_add_right (A : Matrix F2 F2 ℂ) (M M' : Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ) :
    kv A (M + M') = kv A M + kv A M' := by
  rw [kv, kv, kv, Matrix.kronecker_add, Matrix.kronecker_add]

/-- `A ⊗ 1 ⊗ M` respects differences in `M`. -/
private theorem kv_sub_right (A : Matrix F2 F2 ℂ) (M M' : Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ) :
    kv A (M - M') = kv A M - kv A M' := by
  ext ⟨a, b, x⟩ ⟨a', b', y⟩
  simp [kv, Matrix.kroneckerMap_apply, mul_sub]

/-- The operator `∑_k P_k ⊗ 1 ⊗ B_k` over the three Pauli letters `P_k`. -/
private noncomputable def vec (B : Fin 3 → Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ) :
    Matrix (F2 × F2 × (Fin 2 → F2)) (F2 × F2 × (Fin 2 → F2)) ℂ :=
  ∑ k, kv (pm (lt k)) (B k)

/-- **The product of two Pauli vectors** with operator coefficients:
`(∑ P_k ⊗ B_k) (∑ P_k ⊗ B'_k) = 1 ⊗ ∑ B_k B'_k + ∑_k P_k ⊗ i (B_(k+1) B'_(k+2) - B_(k+2) B'_(k+1))`.
-/
private theorem vec_mul_vec (B B' : Fin 3 → Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ) :
    vec B * vec B' = kv 1 (∑ k, B k * B' k) +
      ∑ k, kv (pm (lt k)) (Complex.I • (B (k + 1) * B' (k + 2) - B (k + 2) * B' (k + 1))) := by
  rw [vec, vec, Finset.sum_mul_sum]
  simp only [kv_mul, pm_lt_mul_pm_lt, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.reduceAdd, Fin.reduceEq, ↓reduceIte, kv_smul_left, kv_smul_right,
    kv_add_right, kv_sub_right]
  module

/-- **Independence of the Pauli letters**: if `1 ⊗ 1 ⊗ M₀ + ∑_k P_k ⊗ 1 ⊗ M_k = 0`, all the
coefficients vanish. -/
private theorem eq_zero_of_kv_add_vec_eq_zero {M₀ : Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ}
    {M : Fin 3 → Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ} (h : kv 1 M₀ + vec M = 0) :
    M₀ = 0 ∧ ∀ k, M k = 0 := by
  have e : ∀ s t x y, (1 : Matrix F2 F2 ℂ) s t * M₀ x y + ∑ k, pm (lt k) s t * M k x y = 0 := by
    intro s t x y
    have := congrFun (congrFun h (s, 0, x)) (t, 0, y)
    simpa [vec, kv, Matrix.kroneckerMap_apply, Matrix.sum_apply] using this
  have e00 : ∀ x y, M₀ x y + M 2 x y = 0 := fun x y => by
    simpa [Fin.sum_univ_three, lt, pm_apply, F2_simps] using e 0 0 x y
  have e11 : ∀ x y, M₀ x y + -M 2 x y = 0 := fun x y => by
    simpa [Fin.sum_univ_three, lt, pm_apply, F2_simps] using e 1 1 x y
  have e01 : ∀ x y, M 0 x y + -(Complex.I * M 1 x y) = 0 := fun x y => by
    simpa [Fin.sum_univ_three, lt, pm_apply, F2_simps] using e 0 1 x y
  have e10 : ∀ x y, M 0 x y + Complex.I * M 1 x y = 0 := fun x y => by
    simpa [Fin.sum_univ_three, lt, pm_apply, F2_simps] using e 1 0 x y
  have h0 : M 0 = 0 := by
    ext x y
    rw [Matrix.zero_apply]
    linear_combination (e01 x y + e10 x y) / 2
  have h1 : M 1 = 0 := by
    ext x y
    rw [Matrix.zero_apply]
    linear_combination (-Complex.I / 2) * (e10 x y - e01 x y) + M 1 x y * Complex.I_sq
  have h2 : M 2 = 0 := by
    ext x y
    rw [Matrix.zero_apply]
    linear_combination (e00 x y - e11 x y) / 2
  refine ⟨?_, fun k => ?_⟩
  · ext x y
    rw [Matrix.zero_apply]
    linear_combination (e00 x y + e11 x y) / 2
  · fin_cases k
    exacts [h0, h1, h2]

/-- `1 ⊗ 1 ⊗ 1 = 1`. -/
private theorem kv_one_one : kv 1 1 = 1 := by
  rw [kv, Matrix.one_kronecker_one, Matrix.one_kronecker_one]

/-- If a Pauli vector squares to one, its coefficients `B_(k+1)` and `B_(k+2)` commute. -/
private theorem commute_of_vec_mul_self {B : Fin 3 → Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ}
    (h : vec B * vec B = 1) (k : Fin 3) : Commute (B (k + 1)) (B (k + 2)) := by
  rw [vec_mul_vec] at h
  have h' := (eq_zero_of_kv_add_vec_eq_zero (M₀ := ∑ k, B k * B k - 1)
    (M := fun k => Complex.I • (B (k + 1) * B (k + 2) - B (k + 2) * B (k + 1)))
    (by rw [kv_sub_right, kv_one_one, sub_add_eq_add_sub, vec, h, sub_self])).2 k
  rw [smul_eq_zero, sub_eq_zero] at h'
  exact h'.resolve_left Complex.I_ne_zero

/-- If `(∑ P_k ⊗ B_k) (∑ P_k ⊗ B'_k) = i ∑ P_k ⊗ B''_k`, then
`B_(k+1) B'_(k+2) - B_(k+2) B'_(k+1) = B''_k`. -/
private theorem eq_of_vec_mul_vec {B B' B'' : Fin 3 → Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ}
    (h : vec B * vec B' = Complex.I • vec B'') (k : Fin 3) :
    B (k + 1) * B' (k + 2) - B (k + 2) * B' (k + 1) = B'' k := by
  rw [vec_mul_vec] at h
  have h' := (eq_zero_of_kv_add_vec_eq_zero (M₀ := ∑ k, B k * B' k)
    (M := fun k => Complex.I • (B (k + 1) * B' (k + 2) - B (k + 2) * B' (k + 1) - B'' k))
    (by
      simp only [vec, smul_sub, kv_sub_right, Finset.sum_sub_distrib, kv_smul_right,
        ← Finset.smul_sum] at h ⊢
      rw [← add_sub_assoc, h, sub_self])).2 k
  rw [smul_eq_zero, sub_eq_zero] at h'
  exact h'.resolve_left Complex.I_ne_zero

/-- The single-qubit Pauli matrix with bits `(0, 0)` is the identity. -/
private theorem pm_zero : pm 0 = 1 := by
  ext t s
  rcases F2.eq_zero_or_eq_one t with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one s with rfl | rfl <;> simp [pm_apply]

/-- The Pauli label with bits `ℓ` at the qubit `q` and the identity elsewhere. -/
private def sl (q : Fin 4) (ℓ : F2 × F2) : Symp (Fin 4) F2 :=
  Symp.mk (Pi.single q ℓ.1) (Pi.single q ℓ.2)

/-- A Pauli letter at the qubit `q` is supported exactly at `q`. -/
private theorem support_sl (q : Fin 4) (a : Fin 3) : Symp.support (sl q (lt a)) = {q} := by
  ext j
  by_cases hj : j = q
  · subst hj
    fin_cases a <;> simp [sl, lt]
  · simp [sl, hj]

/-- A Pauli letter at one qubit has weight one. -/
private theorem weight_sl (q : Fin 4) (a : Fin 3) : Symp.weight (sl q (lt a)) = 1 := by
  rw [Symp.weight, support_sl, Finset.card_singleton]

/-- The Pauli matrix of a letter at the qubit `q` is the identity at the other qubits. -/
private theorem sigma_sl (q : Fin 4) (ℓ : F2 × F2) :
    Pauli.sigma (sl q ℓ) = piKron (Function.update (fun _ => (1 : Matrix F2 F2 ℂ)) q (pm ℓ)) := by
  rw [sigma_eq_piKron]
  refine congrArg piKron (funext fun j => ?_)
  by_cases hj : j = q
  · subst hj
    simp [sl]
  · simp [sl, hj, ← pm_zero]
    rfl

/-- The product of two Pauli letters at the same qubit: `σ_(P_a) σ_(P_(a+1)) = i σ_(P_(a+2))`. -/
private theorem sigma_sl_mul_sigma_sl (q : Fin 4) (a : Fin 3) :
    Pauli.sigma (sl q (lt a)) * Pauli.sigma (sl q (lt (a + 1))) =
      Complex.I • Pauli.sigma (sl q (lt (a + 2))) := by
  have ha : a ≠ a + 1 := by fin_cases a <;> decide
  rw [sigma_sl, sigma_sl, sigma_sl, piKron_mul, ← Pi.mul_def, ← Function.update_mul,
    pm_lt_mul_pm_lt]
  simp only [ha, ↓reduceIte]
  rw [← piKron_update_smul]
  congr 2
  funext j
  simp

/-- The operator `N_(q, a) = σ_(P_a) G` that pushes the letter `P_a` at the qubit `q`. -/
private noncomputable def pushed (C : QCode (Fin 4 → F2)) (q : Fin 4) (a : Fin 3) :
    Matrix (Fin 4 → F2) (Fin 4 → F2) ℂ :=
  Pauli.sigma (sl q (lt a)) * pushOp C (sl q (lt a))

/-- The pushed operator at `q` commutes with every Pauli operator at the qubit `q`. -/
private theorem commute_pushed (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) (q : Fin 4) (a : Fin 3)
    {w : Symp (Fin 4) F2} (hw : Symp.support w ⊆ {q}) :
    Commute (pushed C q a) (Pauli.sigma w) :=
  commute_sigma_mul_pushOp C h (weight_sl q a) (by rwa [support_sl])

/-- On the code, the pushed operator acts as the Pauli letter it pushes. -/
private theorem pushed_mulVec (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) (q : Fin 4) (a : Fin 3)
    {ψ : (Fin 4 → F2) → ℂ} (hψ : ψ ∈ C) :
    pushed C q a *ᵥ ψ = Pauli.sigma (sl q (lt a)) *ᵥ ψ := by
  rw [pushed, ← Matrix.mulVec_mulVec, pushOp_mulVec C h (weight_sl q a) hψ]

/-- The pushed operators square to one. -/
private theorem pushed_mul_self (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) (q : Fin 4) (a : Fin 3) :
    pushed C q a * pushed C q a = 1 := by
  have hc : ∀ w : Symp (Fin 4) F2, Symp.support w ⊆ {q} →
      Commute (pushed C q a * pushed C q a - 1) (Pauli.sigma w) := fun w hw =>
    ((commute_pushed C h q a hw).mul_left (commute_pushed C h q a hw)).sub_left
      (Commute.one_left _)
  refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero C h (weight_sl q a) _
    (fun w hw => hc w (by rwa [support_sl] at hw)) fun ψ hψ => ?_)
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, pushed_mulVec C h q a hψ, Matrix.mulVec_mulVec,
    (commute_pushed C h q a (support_sl q a).le).eq, ← Matrix.mulVec_mulVec,
    pushed_mulVec C h q a hψ, Matrix.mulVec_mulVec, sigma_mul_self, Matrix.one_mulVec, sub_self]

/-- The pushed operators multiply like the Pauli letters, in the reversed order:
`N_(a+1) N_a = i N_(a+2)`. -/
private theorem pushed_succ_mul (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) (q : Fin 4) (a : Fin 3) :
    pushed C q (a + 1) * pushed C q a = Complex.I • pushed C q (a + 2) := by
  have hc : ∀ w : Symp (Fin 4) F2, Symp.support w ⊆ {q} →
      Commute (pushed C q (a + 1) * pushed C q a - Complex.I • pushed C q (a + 2))
        (Pauli.sigma w) := fun w hw =>
    ((commute_pushed C h q (a + 1) hw).mul_left (commute_pushed C h q a hw)).sub_left
      ((commute_pushed C h q (a + 2) hw).smul_left _)
  refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero C h (weight_sl q a) _
    (fun w hw => hc w (by rwa [support_sl] at hw)) fun ψ hψ => ?_)
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, pushed_mulVec C h q a hψ, Matrix.mulVec_mulVec,
    (commute_pushed C h q (a + 1) (support_sl q a).le).eq, ← Matrix.mulVec_mulVec,
    pushed_mulVec C h q (a + 1) hψ, Matrix.mulVec_mulVec, sigma_sl_mul_sigma_sl,
    Matrix.smul_mulVec, Matrix.smul_mulVec, pushed_mulVec C h q (a + 2) hψ, sub_self]

/-- The anticommutators of the Pauli letters: `P_a P_b + P_b P_a = 2 δ_ab`. -/
private theorem pm_lt_anticomm (a b : Fin 3) :
    pm (lt a) * pm (lt b) + pm (lt b) * pm (lt a) = if a = b then (2 : ℂ) • 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pm_lt_mul_pm_lt, two_smul]

/-- A sum over the bit pairs of a qubit: the identity and the three Pauli letters. -/
private theorem sum_letters {M : Type*} [AddCommMonoid M] (F : F2 × F2 → M) :
    ∑ ℓ, F ℓ = F 0 + ∑ a : Fin 3, F (lt a) := by
  simp only [Fintype.sum_prod_type, sum_F2, Fin.sum_univ_three, Prod.mk_zero_zero]
  change _ = F 0 + (F (1, 0) + F (1, 1) + F (0, 1))
  abel

/-- `A ⊗ 1 ⊗ M` is additive in `M`: finite sums. -/
private theorem kv_sum_right {ι : Type*} (s : Finset ι) (A : Matrix F2 F2 ℂ)
    (M : ι → Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ) : kv A (∑ i ∈ s, M i) = ∑ i ∈ s, kv A (M i) :=
  map_sum (AddMonoidHom.mk' (kv A) (kv_add_right A)) M s

/-- **The pushed operator along a cut.** Cut the four qubits into the qubit `q`, a second qubit
and a register of two qubits, through an equivalence `f` of configurations, and write the Pauli
labels as `lab (m, ℓ, w')` with `m` on the second qubit, `ℓ` on `q` and `w'` on the register.
Then the pushed operator at `q` for the letter `P_a` is `∑_m P_m ⊗ 1 ⊗ 4 ∑_w' c_(m, P_a, w') σ_w'`:
only the terms of the projector carrying `P_a` at `q` survive. -/
private theorem reindex_pushed (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2)
    (f : (Fin 4 → F2) ≃ F2 × F2 × (Fin 2 → F2)) (q : Fin 4)
    (lab : (F2 × F2) × (F2 × F2) × Symp (Fin 2) F2 ≃ Symp (Fin 4) F2)
    (hA : ∀ t, reindexAlgEquiv ℂ ℂ f (Pauli.sigma (lab t)) =
      pm t.1 ⊗ₖ (pm t.2.1 ⊗ₖ Pauli.sigma t.2.2))
    (hq : ∀ t, lab t (Sum.inl q) = t.2.1.1 ∧ lab t (Sum.inr q) = t.2.1.2)
    (hl : ∀ ℓ, lab (0, ℓ, 0) = sl q ℓ) (a : Fin 3) :
    reindexAlgEquiv ℂ ℂ f (pushed C q a) =
      ∑ m, kv (pm m) ((4 : ℂ) • ∑ w', coeff C (lab (m, lt a, w')) • Pauli.sigma w') := by
  set R := reindexAlgEquiv ℂ ℂ f
  have hσ : R (Pauli.sigma (sl q (lt a))) = 1 ⊗ₖ (pm (lt a) ⊗ₖ 1) := by
    rw [← hl, hA, pm_zero, sigma_zero]
  have hN : pushed C q a = (2 : ℂ) • (Pauli.sigma (sl q (lt a)) * C.projMatrix +
      C.projMatrix * Pauli.sigma (sl q (lt a))) - Pauli.sigma (sl q (lt a)) := by
    rw [pushed, pushOp, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_add,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, sigma_mul_self, Matrix.one_mul]
  have hP : R C.projMatrix =
      ∑ t, coeff C (lab t) • (pm t.1 ⊗ₖ (pm t.2.1 ⊗ₖ Pauli.sigma t.2.2)) := by
    rw [projMatrix_eq_sum, ← Equiv.sum_comp lab, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, hA]
  have hanti : R (Pauli.sigma (sl q (lt a)) * C.projMatrix +
      C.projMatrix * Pauli.sigma (sl q (lt a))) = ∑ t, coeff C (lab t) •
        (pm t.1 ⊗ₖ ((pm (lt a) * pm t.2.1 + pm t.2.1 * pm (lt a)) ⊗ₖ Pauli.sigma t.2.2)) := by
    rw [map_add, map_mul, map_mul, hσ, hP, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, ← Matrix.kronecker_add,
      ← Matrix.add_kronecker]
  have hl0 : lab (0, 0, 0) = 0 := by
    rw [hl]
    simp [sl]
  have hvan : ∀ p : (F2 × F2) × Symp (Fin 2) F2, p ≠ (0, 0) → coeff C (lab (p.1, 0, p.2)) = 0 := by
    intro p hp
    refine coeff_eq_zero C h (i := q) (fun h0 => hp ?_) ?_
    · have h1 := lab.injective (h0.trans hl0.symm)
      simp only [Prod.mk.injEq] at h1
      exact Prod.ext h1.1 h1.2.2
    · rw [Symp.notMem_support]
      exact hq _
  have hm : ∀ m, ∑ p : (F2 × F2) × Symp (Fin 2) F2, coeff C (lab (m, p)) •
      (pm m ⊗ₖ ((pm (lt a) * pm p.1 + pm p.1 * pm (lt a)) ⊗ₖ Pauli.sigma p.2)) =
      (∑ w', coeff C (lab (m, 0, w')) • (pm m ⊗ₖ (((2 : ℂ) • pm (lt a)) ⊗ₖ Pauli.sigma w'))) +
        ∑ w', coeff C (lab (m, lt a, w')) •
          (pm m ⊗ₖ (((2 : ℂ) • (1 : Matrix F2 F2 ℂ)) ⊗ₖ Pauli.sigma w')) := by
    intro m
    rw [Fintype.sum_prod_type, sum_letters]
    dsimp only
    rw [pm_zero, Matrix.mul_one, Matrix.one_mul, ← two_smul ℂ, Finset.sum_eq_single a]
    · simp only [pm_lt_anticomm, ↓reduceIte]
    · intro b _ hb
      simp [pm_lt_anticomm, Ne.symm hb]
    · simp
  have hzero : ∑ m, ∑ w', coeff C (lab (m, 0, w')) •
      (pm m ⊗ₖ (((2 : ℂ) • pm (lt a)) ⊗ₖ Pauli.sigma w')) =
      (4 : ℂ)⁻¹ • ((1 : Matrix F2 F2 ℂ) ⊗ₖ (((2 : ℂ) • pm (lt a)) ⊗ₖ 1)) := by
    rw [← Fintype.sum_prod_type', Fintype.sum_eq_single (0, 0) fun p hp => by
      rw [hvan p hp, zero_smul]]
    simp only [hl0, coeff_zero C h, pm_zero, sigma_zero]
  rw [hN, map_sub, map_smul, hanti, hσ, Fintype.sum_prod_type]
  simp only [hm, Finset.sum_add_distrib, hzero, smul_add]
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Finset.smul_sum]
  rw [show (2 : ℂ) * (4⁻¹ * 2) = 1 by norm_num, one_smul, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [kv_sum_right]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [kv_smul_right, kv]
  exact congrArg (· • _) (by ring)

/-- The Pauli label with bits `a` at the qubit `0`, `b` at the qubit `1` and `w` on the qubits
`2, 3`. -/
private def join (a b : F2 × F2) (w : Symp (Fin 2) F2) : Symp (Fin 4) F2 :=
  Symp.mk ![a.1, b.1, w (Sum.inl 0), w (Sum.inl 1)] ![a.2, b.2, w (Sum.inr 0), w (Sum.inr 1)]

/-- The Pauli labels on four qubits are the triples of labels on the qubit `0`, the qubit `1`
and the qubits `2, 3`. -/
private def joinEquiv : (F2 × F2) × (F2 × F2) × Symp (Fin 2) F2 ≃ Symp (Fin 4) F2 where
  toFun t := join t.1 t.2.1 t.2.2
  invFun v := ((v (Sum.inl 0), v (Sum.inr 0)), (v (Sum.inl 1), v (Sum.inr 1)),
    Symp.mk ![v (Sum.inl 2), v (Sum.inl 3)] ![v (Sum.inr 2), v (Sum.inr 3)])
  left_inv t := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext j
    rcases j with j | j <;> fin_cases j <;> rfl
  right_inv v := by
    funext j
    rcases j with j | j <;> fin_cases j <;> rfl

/-- Exchanging the first two components of a triple. -/
private def swap12 {α β : Type} : α × α × β ≃ α × α × β where
  toFun t := (t.2.1, t.1, t.2.2)
  invFun t := (t.2.1, t.1, t.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The configurations of four qubits read as the bit of qubit `0`, the bit of qubit `1` and
the bits of the qubits `2, 3`. -/
private def cut1 : (Fin 4 → F2) ≃ F2 × F2 × (Fin 2 → F2) where
  toFun x := (x 0, x 1, ![x 2, x 3])
  invFun p := ![p.1, p.2.1, p.2.2 0, p.2.2 1]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    fin_cases i <;> rfl

/-- The configurations of four qubits read as the bit of qubit `1`, the bit of qubit `0` and
the bits of the qubits `2, 3`. -/
private def cut0 : (Fin 4 → F2) ≃ F2 × F2 × (Fin 2 → F2) where
  toFun x := (x 1, x 0, ![x 2, x 3])
  invFun p := ![p.2.1, p.1, p.2.2 0, p.2.2 1]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    fin_cases i <;> rfl

/-- A configuration of two qubits is the vector of its two bits. -/
private theorem vec2_eta (x : Fin 2 → F2) : ![x 0, x 1] = x := by
  funext i
  fin_cases i <;> rfl

/-- The entries of a Pauli matrix on four qubits along the cut `{0}, {1}, {2, 3}`. -/
private theorem sigma_join_apply (a b : F2 × F2) (w : Symp (Fin 2) F2) (x y : Fin 4 → F2) :
    Pauli.sigma (join a b w) x y =
      pm a (x 0) (y 0) * (pm b (x 1) (y 1) * Pauli.sigma w ![x 2, x 3] ![y 2, y 3]) := by
  rw [sigma_eq_piKron, sigma_eq_piKron, piKron_apply, piKron_apply, Fin.prod_univ_four,
    Fin.prod_univ_two]
  simp [join]
  ring

/-- The Pauli matrices on four qubits along the cut `{0}, {1}, {2, 3}`. -/
private theorem reindex_sigma_cut1 (t : (F2 × F2) × (F2 × F2) × Symp (Fin 2) F2) :
    reindexAlgEquiv ℂ ℂ cut1 (Pauli.sigma (joinEquiv t)) =
      pm t.1 ⊗ₖ (pm t.2.1 ⊗ₖ Pauli.sigma t.2.2) := by
  ext ⟨s, b, x⟩ ⟨s', b', y⟩
  simp only [coe_reindexAlgEquiv, reindex_apply, submatrix_apply, kroneckerMap_apply]
  rw [show joinEquiv t = join t.1 t.2.1 t.2.2 from rfl, sigma_join_apply]
  simp [cut1, vec2_eta]

/-- The Pauli matrices on four qubits along the cut `{1}, {0}, {2, 3}`. -/
private theorem reindex_sigma_cut0 (t : (F2 × F2) × (F2 × F2) × Symp (Fin 2) F2) :
    reindexAlgEquiv ℂ ℂ cut0 (Pauli.sigma ((swap12.trans joinEquiv) t)) =
      pm t.1 ⊗ₖ (pm t.2.1 ⊗ₖ Pauli.sigma t.2.2) := by
  ext ⟨s, b, x⟩ ⟨s', b', y⟩
  simp only [coe_reindexAlgEquiv, reindex_apply, submatrix_apply, kroneckerMap_apply]
  rw [show (swap12.trans joinEquiv) t = join t.2.1 t.1 t.2.2 from rfl, sigma_join_apply]
  simp [cut0, vec2_eta]
  ring

/-- The operator `T_(a, b) = 4 ∑_w c_(a, b, w) σ_w` on the qubits `2, 3` attached to the labels
`a` at qubit `0` and `b` at qubit `1`. -/
private noncomputable def tp (C : QCode (Fin 4 → F2)) (a b : F2 × F2) :
    Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ :=
  (4 : ℂ) • ∑ w, coeff C (join a b w) • Pauli.sigma w

/-- `A ⊗ 1 ⊗ 0 = 0`. -/
private theorem kv_zero (A : Matrix F2 F2 ℂ) : kv A 0 = 0 := by
  rw [kv, Matrix.kronecker_zero, Matrix.kronecker_zero]

/-- The operators `T` vanish when the qubit `0` carries the identity and the qubit `1` a Pauli
letter. -/
private theorem tp_zero_left (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) (a : Fin 3) : tp C 0 (lt a) = 0 := by
  rw [tp, Finset.sum_eq_zero, smul_zero]
  intro w _
  rw [coeff_eq_zero C h (i := 0), zero_smul]
  · intro h0
    have h1 := congrFun h0 (Sum.inl 1)
    have h2 := congrFun h0 (Sum.inr 1)
    fin_cases a <;> simp_all [join, lt]
  · simp [join]

/-- The operators `T` vanish when the qubit `1` carries the identity and the qubit `0` a
Pauli letter. -/
private theorem tp_zero_right (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) (a : Fin 3) : tp C (lt a) 0 = 0 := by
  rw [tp, Finset.sum_eq_zero, smul_zero]
  intro w _
  rw [coeff_eq_zero C h (i := 1), zero_smul]
  · intro h0
    have h1 := congrFun h0 (Sum.inl 0)
    have h2 := congrFun h0 (Sum.inr 0)
    fin_cases a <;> simp_all [join, lt]
  · simp [join]

/-- The pushed operators at the qubit `0` along the cut `{1}, {0}, {2, 3}`:
`N_(0, a) = ∑_k P_k ⊗ 1 ⊗ T_(a, k)`. -/
private theorem reindex_pushed_zero (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) (a : Fin 3) :
    reindexAlgEquiv ℂ ℂ cut0 (pushed C 0 a) = vec fun k => tp C (lt a) (lt k) := by
  rw [reindex_pushed C h cut0 0 (swap12.trans joinEquiv) reindex_sigma_cut0
    (fun t => ⟨rfl, rfl⟩) (fun ℓ => ?_) a, sum_letters]
  · change kv (pm 0) (tp C (lt a) 0) + _ = _
    rw [tp_zero_right C h, kv_zero, zero_add]
    rfl
  · funext j
    rcases j with j | j <;> fin_cases j <;> simp [swap12, joinEquiv, join, sl]

/-- The pushed operators at the qubit `1` along the cut `{0}, {1}, {2, 3}`:
`N_(1, b) = ∑_k P_k ⊗ 1 ⊗ T_(k, b)`. -/
private theorem reindex_pushed_one (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) (b : Fin 3) :
    reindexAlgEquiv ℂ ℂ cut1 (pushed C 1 b) = vec fun k => tp C (lt k) (lt b) := by
  rw [reindex_pushed C h cut1 1 joinEquiv reindex_sigma_cut1
    (fun t => ⟨rfl, rfl⟩) (fun ℓ => ?_) b, sum_letters]
  · change kv (pm 0) (tp C 0 (lt b)) + _ = _
    rw [tp_zero_left C h, kv_zero, zero_add]
    rfl
  · funext j
    rcases j with j | j <;> fin_cases j <;> simp [joinEquiv, join, sl]

/-- The operators `T` are Hermitian: the Pauli coefficients of a projector are real. -/
private theorem tp_isHermitian (C : QCode (Fin 4 → F2)) (a b : F2 × F2) :
    (tp C a b).IsHermitian := by
  rw [IsHermitian, tp, conjTranspose_smul, conjTranspose_sum]
  refine congrArg₂ (· • ·) (by simp) (Finset.sum_congr rfl fun w _ => ?_)
  rw [conjTranspose_smul, conjTranspose_sigma, coeff, star_mul',
    QCode.star_trace_sigma_mul_projMatrix]
  simp

/-- The operator `T` of the identity label is the identity: `T_0 = 4 c_0 = 1`. -/
private theorem tp_zero_zero (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) : tp C 0 0 = 1 := by
  have hj : join 0 0 0 = 0 := by
    funext j
    rcases j with j | j <;> fin_cases j <;> rfl
  rw [tp, Finset.sum_eq_single 0, hj, coeff_zero C h, sigma_zero, smul_smul]
  · norm_num
  · intro w _ hw
    rw [coeff_eq_zero C h (i := 0), zero_smul]
    · intro h0
      apply hw
      have h1 := joinEquiv.injective
        (show joinEquiv (0, 0, w) = joinEquiv (0, 0, 0) from h0.trans hj.symm)
      simpa using h1
    · simp [join]
  · simp

/-- **Nine operators with the Pauli relations commute.** Let `T_(i, j)`, `i, j` Pauli letters
in cyclic order, be Hermitian, and let the rows `R_i = (T_(i, k))_k` and the columns
`C_j = (T_(k, j))_k` satisfy the relations of the pushed operators:
`(∑ P_k ⊗ R_i)² = 1`, `(∑ P_k ⊗ R_(i+1)) (∑ P_k ⊗ R_i) = i ∑ P_k ⊗ R_(i+2)`, and the same for the
columns. Then the nine operators commute pairwise. -/
private theorem commute_of_relations (T : Fin 3 → Fin 3 → Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ)
    (hH : ∀ i j, (T i j)ᴴ = T i j) (hrow : ∀ i, vec (T i) * vec (T i) = 1)
    (hcol : ∀ j, vec (fun k => T k j) * vec (fun k => T k j) = 1)
    (hrow' : ∀ i, vec (T (i + 1)) * vec (T i) = Complex.I • vec (T (i + 2)))
    (hcol' : ∀ j, vec (fun k => T k (j + 1)) * vec (fun k => T k j) =
      Complex.I • vec (fun k => T k (j + 2))) (a b a' b' : Fin 3) :
    Commute (T a b) (T a' b') := by
  have h3 : ∀ c : Fin 3, c + 2 + 1 = c ∧ c + 2 + 2 = c + 1 := by decide
  have hr : ∀ i k, Commute (T i k) (T i (k + 1)) := fun i k => by
    have := commute_of_vec_mul_self (hrow i) (k + 2)
    rwa [(h3 k).1, (h3 k).2] at this
  have hc : ∀ j k, Commute (T k j) (T (k + 1) j) := fun j k => by
    have := commute_of_vec_mul_self (hcol j) (k + 2)
    rwa [(h3 k).1, (h3 k).2] at this
  have s0 : ∀ r c, T (r + 1) c * T r (c + 1) - T (r + 1) (c + 1) * T r c = T (r + 2) (c + 2) :=
    fun r c => by
      have := eq_of_vec_mul_vec (hrow' r) (c + 2)
      rwa [(h3 c).1, (h3 c).2] at this
  have s1 : ∀ r c, T r (c + 1) * T (r + 1) c - T (r + 1) (c + 1) * T r c = T (r + 2) (c + 2) :=
    fun r c => by
      have := eq_of_vec_mul_vec (hcol' c) (r + 2)
      rwa [(h3 r).1, (h3 r).2] at this
  have hd1 : ∀ r c, Commute (T (r + 1) c) (T r (c + 1)) := fun r c =>
    sub_left_inj.1 ((s0 r c).trans (s1 r c).symm)
  have hd2 : ∀ r c, Commute (T r c) (T (r + 1) (c + 1)) := fun r c => by
    have hs := congrArg conjTranspose (s0 r c)
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hH (r + 1) c, hH r (c + 1),
      hH (r + 1) (c + 1), hH r c, hH (r + 2) (c + 2), ← (hd1 r c).eq] at hs
    exact (sub_right_inj.1 (hs.trans (s0 r c).symm) :
      T r c * T (r + 1) (c + 1) = T (r + 1) (c + 1) * T r c)
  have hsucc : ∀ x y : Fin 3, x = y ∨ y = x + 1 ∨ x = y + 1 := by decide
  have main : ∀ i j j', Commute (T i j) (T i j') ∧ Commute (T i j) (T (i + 1) j') := by
    intro i j j'
    rcases hsucc j j' with rfl | rfl | rfl
    · exact ⟨Commute.refl _, hc j i⟩
    · exact ⟨hr i j, hd2 i j⟩
    · exact ⟨(hr i j').symm, (hd1 i j').symm⟩
  rcases hsucc a a' with rfl | rfl | rfl
  · exact (main a b b').1
  · exact (main a b b').2
  · exact (main a' b' b).2.symm

/-- The operators `T_(a, b)`, `a, b` Pauli letters, commute pairwise. -/
private theorem commute_tp (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) (a b a' b' : Fin 3) :
    Commute (tp C (lt a) (lt b)) (tp C (lt a') (lt b')) := by
  refine commute_of_relations (fun i j => tp C (lt i) (lt j))
    (fun i j => (tp_isHermitian C _ _).eq) (fun i => ?_) (fun j => ?_) (fun i => ?_)
    (fun j => ?_) a b a' b'
  · rw [← reindex_pushed_zero C h, ← map_mul, pushed_mul_self C h, map_one]
  · rw [← reindex_pushed_one C h, ← map_mul, pushed_mul_self C h, map_one]
  · rw [← reindex_pushed_zero C h, ← reindex_pushed_zero C h, ← reindex_pushed_zero C h,
      ← map_mul, pushed_succ_mul C h, map_smul]
  · rw [← reindex_pushed_one C h, ← reindex_pushed_one C h, ← reindex_pushed_one C h,
      ← map_mul, pushed_succ_mul C h, map_smul]

/-- The Pauli labels on two qubits are the pairs of labels on one qubit. -/
private def pairEquiv : (F2 × F2) × (F2 × F2) ≃ Symp (Fin 2) F2 where
  toFun p := Symp.mk ![p.1.1, p.2.1] ![p.1.2, p.2.2]
  invFun u := ((u (Sum.inl 0), u (Sum.inr 0)), (u (Sum.inl 1), u (Sum.inr 1)))
  left_inv _ := rfl
  right_inv u := by
    funext j
    rcases j with j | j <;> fin_cases j <;> rfl

/-- The entries of a Pauli matrix on two qubits. -/
private theorem sigma_pairEquiv_apply (p : (F2 × F2) × (F2 × F2)) (x y : Fin 2 → F2) :
    Pauli.sigma (pairEquiv p) x y = pm p.1 (x 0) (y 0) * pm p.2 (x 1) (y 1) := by
  rw [sigma_eq_piKron, piKron_apply, Fin.prod_univ_two]
  rfl

/-- **The projector of a `((4, 4, 2))` code along the cut `{0, 1} | {2, 3}`** (Rains 1999, in
the form used for Gottesman, Section 8.2.2): `Π = ¼ ∑_u σ_u ⊗ T_u`, the sum over the two-qubit
Pauli labels `u`, where `T_0 = 1` and the `T_u` are Hermitian and commute pairwise. -/
theorem exists_commuting_decomposition (C : QCode (Fin 4 → F2))
    (h : QCode.HasParams (X := fun _ : Fin 4 => F2) C 4 2) :
    ∃ T : Symp (Fin 2) F2 → Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ,
      T 0 = 1 ∧ (∀ u, (T u).IsHermitian) ∧ (∀ u u', Commute (T u) (T u')) ∧
      ∀ x y : Fin 4 → F2, C.projMatrix x y =
        (4⁻¹ : ℂ) * ∑ u : Symp (Fin 2) F2,
          Pauli.sigma u ![x 0, x 1] ![y 0, y 1] * T u ![x 2, x 3] ![y 2, y 3] := by
  have hlet : ∀ ℓ : F2 × F2, ℓ = 0 ∨ ∃ i, ℓ = lt i := by decide
  have htp : ∀ a b, tp C a b = 1 ∨ tp C a b = 0 ∨ ∃ i j, tp C a b = tp C (lt i) (lt j) := by
    intro a b
    rcases hlet a with rfl | ⟨i, rfl⟩ <;> rcases hlet b with rfl | ⟨j, rfl⟩
    · exact Or.inl (tp_zero_zero C h)
    · exact Or.inr (Or.inl (tp_zero_left C h j))
    · exact Or.inr (Or.inl (tp_zero_right C h i))
    · exact Or.inr (Or.inr ⟨i, j, rfl⟩)
  refine ⟨fun u => tp C (u (Sum.inl 0), u (Sum.inr 0)) (u (Sum.inl 1), u (Sum.inr 1)),
    tp_zero_zero C h, fun u => tp_isHermitian C _ _, fun u u' => ?_, fun x y => ?_⟩
  · rcases htp (u (Sum.inl 0), u (Sum.inr 0)) (u (Sum.inl 1), u (Sum.inr 1)) with
      h1 | h1 | ⟨i, j, h1⟩ <;>
    rcases htp (u' (Sum.inl 0), u' (Sum.inr 0)) (u' (Sum.inl 1), u' (Sum.inr 1)) with
      h2 | h2 | ⟨i', j', h2⟩ <;>
    simp only [h1, h2, Commute.one_left, Commute.one_right, Commute.zero_left,
      Commute.zero_right, commute_tp C h]
  · rw [projMatrix_eq_sum C, Matrix.sum_apply, ← Equiv.sum_comp joinEquiv,
      ← Equiv.sum_comp pairEquiv]
    conv_lhs => rw [Fintype.sum_prod_type]; enter [2, a]; rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, tp, Matrix.sum_apply,
      sigma_pairEquiv_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [show joinEquiv (a, b, w) = join a b w from rfl, sigma_join_apply]
    change _ = 4⁻¹ * (pm a (x 0) (y 0) * pm b (x 1) (y 1) * (4 * (coeff C (join a b w) *
      Pauli.sigma w ![x 2, x 3] ![y 2, y 3])))
    ring

end Code442
