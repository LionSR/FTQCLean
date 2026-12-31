/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadExtractionRegister

/-!
# The total probability of the branches of a computation by teleportations

The theorems on constant overhead describe one branch, that is one record of all measurement
outcomes, by an unnormalized state. Here the squared norms of the branches are added up.

## Main statements

* `ConstantOverheadProtocol.sqNorm`: the squared norm of a state.
* `ConstantOverheadProtocol.sum_sqNorm_extractionRound`: the outcomes of a noisy extraction round
  have the total probability of the state before it.
* `ConstantOverheadProtocol.sum_sqNorm_teleBranch`: so have the outcomes of a noisy teleportation
  through a normalized ancilla. The fault layers must have the right supports (`FaultSupports`).
* `ConstantOverheadProtocol.sum_sqNorm_onPart`: the same for an operation on a part of a register.
* `ConstantOverheadProtocol.sum_records`: a quantity that every round preserves in the sum over its
  outcomes, on every record of the earlier rounds, is preserved in the sum over all records.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 5–7.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverheadTeleport ConstantOverheadCSS
  ConstantOverheadMemory ExtractionSchedule

namespace ConstantOverheadProtocol

/-! ### The squared norm of a state -/

section SqNorm

/-- The squared norm of a vector: the probability of a branch, if the vector is its unnormalized
state. -/
noncomputable def sqNorm {α : Type*} [Fintype α] (ψ : α → ℂ) : ℝ := ∑ y, ‖ψ y‖ ^ 2

theorem sqNorm_smul {α : Type*} [Fintype α] (c : ℂ) (ψ : α → ℂ) :
    sqNorm (c • ψ) = ‖c‖ ^ 2 * sqNorm ψ := by
  simp only [sqNorm, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_sum]

theorem sqNorm_comp {α β : Type*} [Fintype α] [Fintype β] (σ : α ≃ β) (ψ : β → ℂ) :
    sqNorm (ψ ∘ σ) = sqNorm ψ := Equiv.sum_comp σ fun y => ‖ψ y‖ ^ 2

theorem sqNorm_pos {α : Type*} [Fintype α] {ψ : α → ℂ} (h : ψ ≠ 0) : 0 < sqNorm ψ := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h
  exact sum_pos' (fun _ _ => by positivity) ⟨y, mem_univ _, by
    have := norm_pos_iff.2 hy
    positivity⟩

variable {ι : Type*} [Fintype ι]

theorem norm_inv_sqrt_two (n : ℕ) : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n‖ ^ 2 = (2 ^ n)⁻¹ := by
  rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← pow_mul,
    mul_comm, pow_mul, inv_pow, Real.sq_sqrt (by norm_num), inv_pow]

variable [DecidableEq ι]

/-- A Pauli operator preserves the norm. -/
theorem sqNorm_toMatrix (P : Pauli ι) (ψ : (ι → F2) → ℂ) :
    sqNorm (Pauli.toMatrix P *ᵥ ψ) = sqNorm ψ := by
  refine (sum_congr rfl fun t _ => ?_).trans
    (Equiv.sum_comp (Equiv.addRight P.x) fun y => ‖ψ y‖ ^ 2)
  rw [Pauli.toMatrix_mulVec_apply, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_I,
    norm_neg, norm_one, one_pow, one_pow, one_mul, one_mul]
  rfl

/-- **The outcomes of the transversal `X` measurement** have the total probability of the state. -/
theorem sum_sqNorm_hadRow (f : (ι → F2) → ℂ) :
    ∑ m, ‖∑ a, hadRow m a * f a‖ ^ 2 = ∑ a, ‖f a‖ ^ 2 := by
  have h0 : ∀ v : ι → F2, ∑ m : ι → F2, sgn (m ⬝ᵥ v) = if v = 0 then (2 : ℂ) ^ Fintype.card ι
      else 0 := fun v => by
    split_ifs with hv
    · simp [hv, ZMod.card]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
      have h1 : ∑ m : ι → F2, sgn (m ⬝ᵥ v) = -∑ m : ι → F2, sgn (m ⬝ᵥ v) := by
        conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : ι → F2))]
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun m _ => ?_
        have h2 : ∀ a : F2, a ≠ 0 → a = 1 := by decide
        rw [Equiv.coe_addRight, add_dotProduct, sgn_add, single_one_dotProduct, h2 _ hi, sgn_one,
          mul_neg_one]
      exact self_eq_neg.1 h1
  have h1 : ∀ m a : ι → F2, (starRingEnd ℂ) (hadRow m a) = hadRow m a := fun m a => by
    have h2 : ∀ a : F2, a = 0 ∨ a = 1 := by decide
    unfold hadRow
    rw [map_mul, map_pow, map_inv₀, Complex.conj_ofReal]
    rcases h2 (m ⬝ᵥ a) with h | h <;> simp [h, sgn_one]
  have h2 : ∀ a b : ι → F2, ∑ m, hadRow m a * hadRow m b = if a = b then 1 else 0 := fun a b => by
    have h3 : ∀ m, hadRow m a * hadRow m b = (2 ^ Fintype.card ι)⁻¹ * sgn (m ⬝ᵥ (a + b)) :=
      fun m => by
        have h4 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι) *
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι = (2 ^ Fintype.card ι)⁻¹ := by
          rw [← mul_pow, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num),
            inv_pow]
          norm_num
        unfold hadRow
        rw [dotProduct_add, sgn_add, ← h4]
        ring
    have h5 : a + b = 0 ↔ a = b :=
      ⟨fun h => by rw [← F2.vec_add_add_cancel a b, h, zero_add],
        fun h => by rw [h, F2.vec_add_self]⟩
    simp only [h3, ← mul_sum, h0, h5]
    split_ifs <;> simp
  have h3 : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  simp only [h3, map_sum, map_mul, h1, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  calc _ = ∑ b, (∑ m, hadRow m a * hadRow m b) * (f a * (starRingEnd ℂ) (f b)) := by
        refine sum_congr rfl fun b _ => ?_
        rw [sum_mul]
        exact sum_congr rfl fun m _ => by ring
    _ = _ := by simp [h2]

end SqNorm

/-! ### One extraction round -/

section Round

variable {Q Cp Cb : Type*} [Fintype Q] [Fintype Cp] [Fintype Cb] {S : ℕ}
  [DecidableEq Q] [DecidableEq Cp] [DecidableEq Cb]
  {HX : Matrix Cp Q F2} {τX : Cp → Q → Fin S} {HZ : Matrix Cb Q F2} {τZ : Cb → Q → Fin S}

theorem sqNorm_wire (Ψ : (Wire Q Cp Cb → F2) → ℂ) :
    sqNorm Ψ = ∑ d, ∑ a, ∑ b, ‖Ψ (Sum.elim d (Sum.elim a b))‖ ^ 2 := by
  rw [sqNorm, ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow _ _ _).symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => ?_
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow _ _ _).symm, Fintype.sum_prod_type]
  rfl

theorem sqNorm_prepare (χ : (Q → F2) → ℂ) :
    sqNorm (prepare (Cp := Cp) (Cb := Cb) χ) = sqNorm χ := by
  have h1 : ∑ a : Cp → F2, ‖hadRow (0 : Cp → F2) a‖ ^ 2 = 1 := by
    simp only [hadRow, zero_dotProduct, sgn_zero, mul_one, norm_inv_sqrt_two, sum_const, card_univ,
      Fintype.card_fun, ZMod.card, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  rw [sqNorm_wire]
  refine sum_congr rfl fun d _ => ?_
  calc _ = ∑ a : Cp → F2, ‖hadRow (0 : Cp → F2) a‖ ^ 2 * ‖χ d‖ ^ 2 := by
        refine sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_eq_single (0 : Cb → F2) fun b hb => ?_]
        · change ‖hadRow (0 : Cp → F2) a * (if (0 : Cb → F2) = 0 then χ d else 0)‖ ^ 2 = _
          rw [ite_eq_left rfl, norm_mul, mul_pow]
        · change ‖hadRow (0 : Cp → F2) a * (if b = 0 then χ d else 0)‖ ^ 2 = _
          rw [ite_eq_right hb, mul_zero, norm_zero]
          norm_num
    _ = _ := by rw [← sum_mul, h1, one_mul]

theorem sqNorm_roundState (h : IsProperCSS HX HZ τX τZ) (F G : ℕ → Pauli (Wire Q Cp Cb))
    (Ψ : (Wire Q Cp Cb → F2) → ℂ) (n : ℕ) :
    sqNorm (roundState HX τX HZ τZ F G Ψ n) = sqNorm Ψ := by
  induction n with
  | zero => exact sqNorm_toMatrix _ _
  | succ n ih =>
    rw [roundState, sqNorm_toMatrix, sqNorm_toMatrix]
    exact (sqNorm_comp (Function.Involutive.toPerm _ (layerMap_layerMap h n)) _).trans ih

/-- **The outcomes of an extraction round** have the total probability of the state before it,
whatever the Pauli faults. -/
theorem sum_sqNorm_extractionRound (h : IsProperCSS HX HZ τX τZ) (F G : ℕ → Pauli (Wire Q Cp Cb))
    (χ : (Q → F2) → ℂ) :
    ∑ mX, ∑ mZ, sqNorm (extractionRound HX τX HZ τZ F G mX mZ χ) = sqNorm χ := by
  rw [← sqNorm_prepare (Cp := Cp) (Cb := Cb) χ, ← sqNorm_roundState h F G _ S, sqNorm_wire]
  unfold extractionRound sqNorm ConstantOverheadCSS.measure
  rw [sum_comm]
  calc _ = ∑ mZ, ∑ d, ∑ mX, _ := sum_congr rfl fun mZ _ => sum_comm
    _ = ∑ mZ, ∑ d, ∑ a, _ := sum_congr rfl fun mZ _ => sum_congr rfl fun d _ =>
        sum_sqNorm_hadRow fun a => _
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun d _ => sum_comm

end Round

/-! ### One teleportation -/

section Teleport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sqNorm_vecState (A : Matrix (ι → F2) (ι → F2) ℂ) :
    sqNorm (vecState A) = ∑ c, ∑ d, ‖A c d‖ ^ 2 := by
  rw [sqNorm, sum_comm, ← Equiv.sum_comp ((Equiv.curry _ _ _).trans
    (finTwoArrowEquiv _)).symm, Fintype.sum_prod_type]
  rfl

theorem sum_sqNorm_mulVec_pauli (A : Matrix (ι → F2) (ι → F2) ℂ) (ψ : (ι → F2) → ℂ) :
    ∑ mx, ∑ mz, sqNorm (A *ᵥ (Pauli.toMatrix (GenPauli.ofSymp (Symp.mk mx mz)) *ᵥ ψ)) =
      2 ^ Fintype.card ι * (sqNorm (vecState A) * sqNorm ψ) := by
  have h1 : ∀ mx mz c, (A *ᵥ (Pauli.toMatrix (GenPauli.ofSymp (Symp.mk mx mz)) *ᵥ ψ)) c =
      ∑ d, sgn (mz ⬝ᵥ d) * (A c (d + mx) * ψ d) := fun mx mz c => by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (Equiv.addRight mx)]
    refine sum_congr rfl fun d _ => ?_
    rw [PauliFrame.ECCircuit.toMatrix_mulVec_apply]
    simp only [Equiv.coe_addRight, GenPauli.ofSymp_phase,
      GenPauli.ofSymp_x, GenPauli.ofSymp_z, Symp.x_mk, Symp.z_mk, AddChar.map_zero_eq_one, one_mul,
      add_assoc, ZModModule.add_self, add_zero]
    ring
  have h2 : ∀ mx c, ∑ mz, ‖∑ d, sgn (mz ⬝ᵥ d) * (A c (d + mx) * ψ d)‖ ^ 2 =
      2 ^ Fintype.card ι * ∑ d, ‖A c (d + mx)‖ ^ 2 * ‖ψ d‖ ^ 2 := fun mx c => by
    have h := sum_sqNorm_hadRow fun d => A c (d + mx) * ψ d
    simp only [hadRow, mul_assoc, ← mul_sum, norm_mul, mul_pow, norm_inv_sqrt_two] at h
    rw [inv_mul_eq_iff_eq_mul₀ (by positivity)] at h
    simpa only [norm_mul, mul_pow] using h
  simp only [sqNorm, h1]
  calc _ = ∑ mx, ∑ c, 2 ^ Fintype.card ι * ∑ d, ‖A c (d + mx)‖ ^ 2 * ‖ψ d‖ ^ 2 :=
        sum_congr rfl fun mx _ => by rw [sum_comm]; exact sum_congr rfl fun c _ => h2 mx c
    _ = 2 ^ Fintype.card ι * ∑ c, ∑ d, (∑ mx, ‖A c (d + mx)‖ ^ 2) * ‖ψ d‖ ^ 2 := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun c _ => ?_
        rw [← mul_sum, sum_comm]
        simp only [sum_mul]
    _ = _ := by
        congr 1
        change _ = sqNorm (vecState A) * _
        rw [sqNorm_vecState, sum_mul]
        refine sum_congr rfl fun c _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun d _ => congrArg (· * _)
          (Equiv.sum_comp (Equiv.addLeft d) fun y => ‖A c y‖ ^ 2)

/-- **The outcomes of a teleportation** have the total probability of the state before it, if the
ancilla is normalized. The faults do not depend on the outcomes of this teleportation; the
correction `c` may. -/
theorem sum_sqNorm_teleBranch (A : Matrix (ι → F2) (ι → F2) ℂ)
    (c : (ι → F2) → (ι → F2) → Symp ι F2) {G Mx Mz Cf : Pauli (Fin 3 × ι)}
    (hF : FaultSupports G Mx Mz Cf) (a₁ a₂ : Symp ι F2) (ψ : (ι → F2) → ℂ) :
    ∑ mx, ∑ mz, sqNorm (teleBranch A (c mx mz) G Mx Mz Cf a₁ a₂ mx mz ψ) =
      sqNorm (vecState A) * sqNorm ψ := by
  set r := recErr (GenPauli.toSymp (1 : Pauli ι)) a₁ G Mx Mz with hr
  have h1 : ∀ mx mz, sqNorm (teleBranch A (c mx mz) G Mx Mz Cf a₁ a₂ mx mz ψ) =
      (2 ^ Fintype.card ι)⁻¹ * sqNorm (A *ᵥ (Pauli.toMatrix (GenPauli.ofSymp
        (Symp.mk (mx + Symp.x r) (mz + Symp.z r))) *ᵥ ψ)) := fun mx mz => by
    have h := teleBranch_toMatrix A (c mx mz) G Mx Mz Cf 1 a₁ a₂ mx mz ψ
    rw [map_one, Matrix.one_mulVec, knillRecord_total (c mx mz) G Mx Mz Cf 1 a₁ a₂ mx mz hF.hMx
      hF.hMz hF.hCf] at h
    rw [h, sqNorm_smul, sqNorm_toMatrix]
    congr 1
    rw [knillAmp, norm_mul, norm_mul, norm_mul, norm_sgn, norm_sgn, mul_one, mul_one, mul_pow,
      norm_inv_sqrt_two, Pauli.phaseChar_apply, norm_pow, Complex.norm_I, one_pow, one_pow, one_mul]
  have h2 := sum_sqNorm_mulVec_pauli A ψ
  set g : (ι → F2) → (ι → F2) → ℝ := fun mx mz =>
    sqNorm (A *ᵥ (Pauli.toMatrix (GenPauli.ofSymp (Symp.mk mx mz)) *ᵥ ψ)) with hg
  have h3 : ∀ x z : ι → F2, ∑ mx, ∑ mz, g (mx + x) (mz + z) = ∑ mx, ∑ mz, g mx mz := fun x z =>
    Fintype.sum_equiv (Equiv.addRight x) _ _ fun mx =>
      Fintype.sum_equiv (Equiv.addRight z) _ _ fun mz => rfl
  calc _ = ∑ mx, ∑ mz, (2 ^ Fintype.card ι)⁻¹ * g (mx + Symp.x r) (mz + Symp.z r) :=
        sum_congr rfl fun mx _ => sum_congr rfl fun mz _ => h1 mx mz
    _ = (2 ^ Fintype.card ι)⁻¹ * ∑ mx, ∑ mz, g mx mz := by simp only [← mul_sum, h3]
    _ = _ := by rw [h2, inv_mul_cancel_left₀ (by positivity)]

end Teleport

/-! ### A part of a register -/

section Part

variable {A R Q M : Type*} [Fintype A] [Fintype R] [Fintype Q] [DecidableEq A]
  [DecidableEq R] [DecidableEq Q]

theorem sqNorm_eq_sum_fiber (σ : A ⊕ R ≃ Q) (Ψ : (Q → F2) → ℂ) :
    sqNorm Ψ = ∑ y, sqNorm (fiber σ Ψ y) := by
  rw [sqNorm, ← Equiv.sum_comp ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    (σ.arrowCongr (Equiv.refl _))), Fintype.sum_prod_type, sum_comm]
  rfl

omit [Fintype R] [DecidableEq R] in
/-- If the branches of an operation on a part have the total probability `c ‖χ‖ ^ 2`, then so have
those on the register. -/
theorem sum_sqNorm_onPart [Finite R] [Fintype M] (σ : A ⊕ R ≃ Q)
    (K : M → ((A → F2) → ℂ) → (A → F2) → ℂ)
    {c : ℝ} (hK : ∀ χ, ∑ m, sqNorm (K m χ) = c * sqNorm χ) (Ψ : (Q → F2) → ℂ) :
    ∑ m, sqNorm (onPart σ (K m) Ψ) = c * sqNorm Ψ := by
  classical
  have := Fintype.ofFinite R
  simp only [sqNorm_eq_sum_fiber σ, fiber_onPart]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun y _ => hK _

end Part

/-! ### Sums over records -/

/-- **Sums over records, one round after the other.** Let `f n r` be a quantity after `n` rounds on
the record `r`, and let the outcomes `x` of every round preserve its sum. If `f 0` does not depend
on the record, then the sum of `f D` over all records is `f 0`. -/
theorem sum_records {D : ℕ} {M : Fin D → Type*} [∀ t, Fintype (M t)]
    [∀ t, Nonempty (M t)] (f : ℕ → (∀ t, M t) → ℝ) {a : ℝ} (h0 : ∀ r, f 0 r = a)
    (hf : ∀ (n : Fin D) r, ∑ x, f (n + 1) (Function.update r n x) = f n r) :
    ∑ r, f D r = a := by
  have key : ∀ (n : Fin D) (g : (∀ t, M t) → ℝ),
      ∑ r, ∑ x, g (Function.update r n x) = Fintype.card (M n) * ∑ r, g r := fun n g => by
    have e : Function.Involutive fun p : (∀ t, M t) × M n =>
        ((Function.update p.1 n p.2, p.1 n) : (∀ t, M t) × M n) := fun p => by simp
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e.toPerm, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    simp [Function.Involutive.toPerm]
  have h : ∀ n : ℕ, ∀ hn : n ≤ D, (∏ t : Fin D with t.val < n, (Fintype.card (M t) : ℝ)) *
      ∑ r, f n r = (∏ t, (Fintype.card (M t) : ℝ)) * a := fun n => by
    induction n with
    | zero =>
      intro _
      simp only [not_lt_zero, filter_false, prod_empty, one_mul, h0, sum_const, card_univ,
        nsmul_eq_mul, Fintype.card_pi, Nat.cast_prod]
    | succ n ih =>
      intro hn
      have h2 : (univ.filter fun t : Fin D => t.val < n + 1) =
          insert ⟨n, hn⟩ (univ.filter fun t : Fin D => t.val < n) := by
        ext t
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        omega
      rw [h2, prod_insert (by simp), mul_right_comm, ← key ⟨n, hn⟩, mul_comm, ← ih (by omega)]
      exact congrArg _ (sum_congr rfl fun r _ => hf ⟨n, hn⟩ r)
  have h1 := h D le_rfl
  rw [filter_true_of_mem fun t _ => t.isLt] at h1
  exact mul_left_cancel₀ (prod_ne_zero_iff.2 fun t _ => Nat.cast_ne_zero.2 Fintype.card_ne_zero) h1

end ConstantOverheadProtocol
