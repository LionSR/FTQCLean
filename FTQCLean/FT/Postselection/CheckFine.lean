/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.CheckCircuit
import FTQCLean.FT.Postselection.FlaggedCertificate

/-!
# The finer test for a data frame between the `T` layers

A data Pauli `F = i^k X^a Z^b` between the `T` layers acts after them as
`T^{⊗7} F T^{†⊗7} = ∑_c (∏_i w (a i) (c i)) • i^k X^a Z^{b + c}` (`conj_eq`), the sum over the
`c ⊆ a`, since `T X T† = (X + Y)/√2` on each qubit of `a`.

`FineOK F`: every such component is detectable by `tri7`, i.e. commutes with the stabilizers only
if it is one. Then `F` leaves no wrong magic component (`wrong_eq_zero_fine`), and the same holds
when only `F X^{⊗7}` passes, since `X^{⊗7}` fixes `T^{†⊗7} |m̄⟩`. `fineOK_of_fineM`: the mask test
`FlaggedCertificate.fineM` implies `FineOK`.

This test is weaker than the support test of `CheckCircuit.wrong_eq_zero`. For the
`Z`-flagged `d = 3` check of Chan, Strikis, Sun, Cai (arXiv:2609.17706, Fig. 8), 90 pairs of
faults fail the support test and pass this one.
-/

open Matrix hiding vec
open Finset Pauli Cultivation ColorCode2D CheckCircuit FlaggedCertificate

namespace CheckFine

/-- The weight of a component on one qubit. -/
noncomputable def w (a c : F2) : ℂ :=
  if a = 0 then (if c = 0 then 1 else 0) else
    if c = 0 then (omega + star omega) / 2 else (omega - star omega) / 2

/-- The component `i^k X^a Z^{b + c}` of `F = i^k X^a Z^b`. -/
def comp (F : Pauli (Fin 7)) (c : Fin 7 → F2) : Pauli (Fin 7) := ⟨F.x, F.z + c, F.phase⟩

theorem w_sum (a t : F2) : ∑ c, w a c * (-1) ^ (c * t).val = tb (t + a) * star (tb t) := by
  rw [show (∑ c : F2, w a c * (-1) ^ (c * t).val) = w a 0 * 1 + w a 1 * (-1) ^ t.val by
    rw [show ∀ f : F2 → ℂ, ∑ c, f c = f 0 + f 1 from fun f => Fin.sum_univ_two f]; simp]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one t with rfl | rfl
  · simp [w, tb]
  · simp [w, tb, star_omega, mul_inv_cancel₀ omega_ne_zero]
  · simp [w, tb, star_omega]; ring
  · simp [w, tb, star_omega, show (1 : F2) + 1 = 0 from rfl, show (1 : F2).val = 1 from rfl]; ring

theorem neg_one_pow_val_add (a b : F2) :
    ((-1 : ℂ) ^ (a + b).val) = (-1) ^ a.val * (-1) ^ b.val := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [show (1 : F2) + 1 = 0 from rfl, show (1 : F2).val = 1 from rfl]

theorem neg_one_pow_dot (c t : Fin 7 → F2) :
    ((-1 : ℂ) ^ (c ⬝ᵥ t).val) = ∏ i, (-1) ^ (c i * t i).val := by
  simp only [dotProduct, Fin.sum_univ_seven, Fin.prod_univ_seven, neg_one_pow_val_add]

/-- **`T^{⊗7} F T^{†⊗7}` as a sum of components.** -/
theorem conj_eq (F : Pauli (Fin 7)) :
    tN * toMatrix F * tNᴴ = ∑ c, (∏ i, w (F.x i) (c i)) • toMatrix (comp F c) := by
  ext σ τ
  rw [tN, diagonal_conjTranspose, mul_diagonal, diagonal_mul, Matrix.sum_apply]
  simp only [Matrix.smul_apply, toMatrix_apply, comp, smul_eq_mul, Pi.star_apply]
  split_ifs with h
  · subst h
    simp only [add_dotProduct, neg_one_pow_val_add, neg_one_pow_dot]
    set Z := ∏ i, (-1 : ℂ) ^ (F.z i * τ i).val
    have e : ∀ c : Fin 7 → F2, (∏ i, w (F.x i) (c i)) * (Complex.I ^ F.phase.val *
        (Z * ∏ i, (-1) ^ (c i * τ i).val)) = Complex.I ^ F.phase.val * Z *
        ∏ i, (w (F.x i) (c i) * (-1) ^ (c i * τ i).val) := fun c => by
      rw [prod_mul_distrib]; ring
    simp only [e, ← mul_sum]
    rw [← Fintype.prod_sum (fun i c => w (F.x i) c * (-1) ^ (c * τ i).val)]
    simp only [w_sum, star_prod, Pi.add_apply, prod_mul_distrib]
    ring
  · simp

/-- Every component of `F` in the normalizer of `tri7` is a stabilizer. -/
def FineOK (F : Pauli (Fin 7)) : Prop :=
  ∀ c : Fin 7 → F2, (∀ i, F.x i = 0 → c i = 0) →
    toMatrix (comp F c) ∈ QCode.detectable tri7.toStabCode.codeSpace

theorem wrong_eq_zero_of_fineOK {F : Pauli (Fin 7)} (h : FineOK F)
    {φ : (Fin 7 → F2) → ℂ} (hφ : φ ∈ tri7.toStabCode.codeSpace) (hφm : star φ ⬝ᵥ mag = 0) :
    star φ ⬝ᵥ (tN *ᵥ (toMatrix F *ᵥ (tNᴴ *ᵥ mag))) = 0 := by
  rw [mulVec_mulVec, mulVec_mulVec, conj_eq, sum_mulVec, dotProduct_sum]
  refine sum_eq_zero fun c _ => ?_
  by_cases hc : ∀ i, F.x i = 0 → c i = 0
  · obtain ⟨l, hl⟩ := h c hc
    rw [smul_mulVec, dotProduct_smul, hl φ hφ mag mag_mem, hφm, mul_zero, smul_zero]
  · push Not at hc
    obtain ⟨i, h1, h2⟩ := hc
    rw [prod_eq_zero (mem_univ i) (by simp [w, h1, h2]), zero_smul, zero_mulVec, dotProduct_zero]

/-- **A data frame that passes the finer test leaves no wrong magic component.** -/
theorem wrong_eq_zero_fine {F : Pauli (Fin 7)} (h : FineOK F ∨ FineOK (F * CheckCircuit.xAll))
    {φ : (Fin 7 → F2) → ℂ} (hφ : φ ∈ tri7.toStabCode.codeSpace) (hφm : star φ ⬝ᵥ mag = 0) :
    star φ ⬝ᵥ (tN *ᵥ (toMatrix F *ᵥ (tNᴴ *ᵥ mag))) = 0 := by
  rcases h with h | h
  · exact wrong_eq_zero_of_fineOK h hφ hφm
  · rw [← xAll_mulVec_v, mulVec_mulVec _ (toMatrix F), ← map_mul]
    exact wrong_eq_zero_of_fineOK h hφ hφm

/-! ### The mask test -/

theorem K_of_mulVec : ∀ m < 128, tri7.checkMatrix *ᵥ (maskVec m : Fin 7 → F2) = 0 → K m = true := by
  decide +kernel

theorem mem_of_stab : ∀ m < 128, stab.contains m = true →
    ∃ u : Fin 3 → F2, u ᵥ* tri7.checkMatrix = (maskVec m : Fin 7 → F2) := by decide +kernel

theorem exists_vec : ∀ c : Fin 7 → F2, ∃ C < 128, (maskVec C : Fin 7 → F2) = c := by decide +kernel

theorem and_eq {a C : ℕ} (hC : C < 128)
    (h : ∀ i : Fin 7, (maskVec a : Fin 7 → F2) i = 0 → (maskVec C : Fin 7 → F2) i = 0) : C &&& a =
        C := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_and]
  by_cases hj : j < 7
  · have := h ⟨j, hj⟩
    simp only [maskVec] at this
    cases hC' : C.testBit j <;> cases ha : a.testBit j <;> simp_all
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hC (Nat.pow_le_pow_right (n := 2) (by norm_num)
      (show 7 ≤ j by omega))), Bool.false_and]

/-- **The mask test implies `FineOK`.** -/
theorem fineOK_of_fineM {a b : ℕ} (ha : a < 128) (hb : b < 128) (h : fineM a b = true)
    (k : ZMod 4) : FineOK ⟨maskVec a, maskVec b, k⟩ := by
  intro c hc
  obtain ⟨C, hC, rfl⟩ := exists_vec c
  refine StabCode.toMatrix_mem_detectable_iff.2 fun hN => ?_
  obtain ⟨hx, hz⟩ := (CSSCode.mem_normalizer_ofCheck _ _ _).1 hN
  have hbC : b ^^^ C < 128 := Nat.xor_lt_two_pow (n := 7) hb hC
  simp only [comp, ← vec_xor] at hx hz ⊢
  have hK := K_of_mulVec a ha hx
  simp only [fineM, hK, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
    List.mem_range] at h
  have h2 := h.2 C hC
  simp only [and_eq hC hc, bne_self_eq_false, K_of_mulVec _ hbC hz, Bool.not_true,
    Bool.false_or] at h2
  obtain ⟨u, hu⟩ := mem_of_stab a ha h.1
  obtain ⟨u', hu'⟩ := mem_of_stab _ hbC h2
  exact CSSCode.mem_hat_toStabCode.2 ⟨LinearCode.mem_ofGenerator.2 ⟨u, hu⟩,
    LinearCode.mem_ofGenerator.2 ⟨u', hu'⟩⟩

end CheckFine
