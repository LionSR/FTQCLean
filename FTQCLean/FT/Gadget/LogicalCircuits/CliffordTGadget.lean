/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.LogicalCircuits.CliffordTSpare
import FTQCLean.FT.Gadget.LogicalCircuits.AdaptiveReadLaw

/-!
# The `T` gadget on two ancilla blocks

Gottesman (arXiv:1310.2984, Section 6, l.447–449 and l.573–583) performs the `π/8` gate
`T = R_{π/8}` on a logical qubit with the magic state `T|+⟩`, Clifford gates, measurements, and a
Pauli correction chosen from the measured bits. This file writes that gadget as a logical Clifford
circuit on a register with two ancilla blocks and computes its effect on the data.

* `CliffordWord.tGadget p q₀`: a CNOT from the data qubit `p` to qubit `q₀` of the first ancilla
  block, a phase gate on qubit `q₀` of the second, and a CNOT from `p` to it. On the register it
  is the gate `CliffordWord.gadV q₀ c` of the ancilla blocks controlled by the bit `c` of `p`
  (`CliffordWord.cliffWord_tGadget_apply`).
* `CliffordWord.magicVec q₀`: the input of the ancilla blocks, qubit `q₀` of the first block in
  `T|+⟩`, qubit `q₀` of the second in `|+⟩`, the others in `|0⟩`; it is `T` applied to a CSS
  state (`CliffordWord.vecMulVec_magicVec`).
* `CliffordWord.gadRule q₀ c`: the ancilla blocks are read one after the other, the second in the
  `X` basis exactly when the bit read on the first equals `c` (a causal rule,
  `CliffordWord.causalBlocks_gadRule`).
* The branch amplitudes `CliffordWord.gadAmp` of the outcomes have total weight one
  (`CliffordWord.sum_norm_gadAmp`) and obey the phase law
  `CliffordWord.gadAmp_gadRule_succ`; with `CliffordWord.diagonal_mul_pmat`, conditioning on an
  outcome applies `T` to the data qubit after the Pauli correction `CliffordWord.gadCorr`.
-/

open Finset Matrix CSSTower CSSInput PhaseTeleport
open MagicRealize (rf rf_zero rf_one)

namespace CliffordWord

section Gadget

variable {M : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- **Conditioning a controlled gate on a product state.** Let `G` act on the register of
`M + 2` blocks as the gate `V c` on the last two blocks controlled by the bit `c` of the qubit
`p` of the first `M` blocks. Then conditioning `G (X ⊗ |m⟩⟨m|) G†` on the vector `v` of the last
two blocks gives `D X D†`, `D` the diagonal matrix with entry `⟨v|V (a p)|m⟩` at `a`. -/
theorem spareCond_ctrl {G : Matrix (Fin (M + 2) × K → F2) (Fin (M + 2) × K → F2) ℂ}
    {V : F2 → Matrix (Fin 2 × K → F2) (Fin 2 × K → F2) ℂ} (p : Fin M × K)
    (hG : ∀ a s b t, G (spareJoin a s) (spareJoin b t) = if a = b then V (a p) s t else 0)
    (v m : (Fin 2 × K → F2) → ℂ) (X : Matrix (Fin M × K → F2) (Fin M × K → F2) ℂ) :
    spareCond v (G * regTensor X (vecMulVec m (star m)) * Gᴴ) =
      diagonal (fun a => star v ⬝ᵥ (V (a p) *ᵥ m)) * X *
        (diagonal fun a => star v ⬝ᵥ (V (a p) *ᵥ m))ᴴ := by
  have hs : ∀ (P : Prop) [Decidable P] (c : ℂ), star (if P then c else 0) =
      if P then star c else 0 := fun P _ c => by split_ifs <;> simp
  have key : (spareIns v)ᴴ * G * spareIns m = diagonal fun a => star v ⬝ᵥ (V (a p) *ᵥ m) := by
    ext a b
    have hin : ∀ w, ((spareIns v)ᴴ * G : Matrix (Fin M × K → F2) _ ℂ) a w = ∑ a', ∑ s,
        star (if a' = a then v s else 0) * G (spareJoin a' s) w := fun w => by
      rw [Matrix.mul_apply, sum_spareJoin]
      simp only [conjTranspose_apply, spareIns_spareJoin]
    rw [Matrix.mul_apply, sum_spareJoin]
    simp only [hin, spareIns_spareJoin, hs, ite_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hG,
      Finset.sum_ite_irrel, Finset.sum_const_zero, diagonal_apply, dotProduct, mulVec,
      Pi.star_apply]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · simp [hab, Ne.symm hab]
  rw [regTensor_vecMulVec, spareCond, ← key]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **The `T` gadget** (Gottesman arXiv:1310.2984, Section 6, l.447–449 and l.573–583: the
`π/8` gate by a magic state) on the qubit `p` of the first `M` of `M + 2` blocks, with the
designated qubit `q₀` of the last two blocks: a CNOT from `p` to qubit `q₀` of block `M` (the
`A` ancilla, holding the magic state), a phase gate on qubit `q₀` of block `M + 1` (the `Y`
ancilla, prepared in `|+⟩`), and a CNOT from `p` to qubit `q₀` of block `M + 1`. -/
def tGadget (p : Fin M × K) (q₀ : K) : List (CliffStep (M + 2) K) :=
  [.cnot (Fin.castAdd 2 p.1, p.2) (Fin.natAdd M 0, q₀) (castAdd_ne_natAdd_qubit p 0 q₀),
    .phase (Fin.natAdd M 1, q₀),
    .cnot (Fin.castAdd 2 p.1, p.2) (Fin.natAdd M 1, q₀) (castAdd_ne_natAdd_qubit p 1 q₀)]

/-- The bits of the two ancilla blocks after the CNOTs of the gadget, the control bit being
`c`: `c` is added to qubit `q₀` of both blocks. -/
def gadShift (q₀ : K) (c : F2) (t : Fin 2 × K → F2) : Fin 2 × K → F2 :=
  Function.update (Function.update t (0, q₀) (t (0, q₀) + c)) (1, q₀) (t (1, q₀) + c)

/-- **The gate of the gadget on the ancilla blocks**, controlled by the bit `c` of the data
qubit: the phase gate on qubit `q₀` of the second block, then `X^c` on qubit `q₀` of both. -/
noncomputable def gadV (q₀ : K) (c : F2) : Matrix (Fin 2 × K → F2) (Fin 2 × K → F2) ℂ :=
  Matrix.of fun s t => if s = gadShift q₀ c t then rf (Real.pi / 4) (t (1, q₀)) else 0

/-- **The gadget is a gate on the ancilla blocks controlled by the data qubit.** -/
theorem cliffWord_tGadget_apply (p : Fin M × K) (q₀ : K) (a b : Fin M × K → F2)
    (s t : Fin 2 × K → F2) :
    cliffWord (tGadget p q₀) (spareJoin a s) (spareJoin b t) =
      if a = b then gadV q₀ (a p) s t else 0 := by
  have hne : ((1 : Fin 2), q₀) ≠ (0, q₀) := by simp
  simp only [tGadget, cliffWord, List.map, CliffStep.gate, CliffordCircuit.toMatrix,
    CliffordGate.toMatrix, Matrix.one_mul, Clifford.phaseGate, Clifford.rot_eq_diagonal]
  simp only [Matrix.mul_apply, Clifford.cnot, of_apply, diagonal_apply, mul_ite, ite_mul, one_mul,
    mul_one, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, spareJoin_castAdd, spareJoin_natAdd, update_spareJoin_natAdd, spareJoin_inj,
    Function.update_of_ne hne]
  by_cases hab : a = b
  · subst hab
    simp only [true_and, ite_true, gadV, gadShift, of_apply]
    rfl
  · simp [hab]

/-! ### The magic state and the branch amplitudes -/

/-- **The input of the two ancilla blocks of a `T` gadget**: qubit `q₀` of both blocks in `|+⟩`,
the other qubits in `|0⟩`. -/
def magicInp (q₀ : K) : Fin 2 → K → Bool :=
  fun _ k => decide (k = q₀)

/-- **The magic input of the two ancilla blocks** (Gottesman arXiv:1310.2984, Section 6,
l.447–449: the `π/8` gate needs the encoded state `T|+⟩`): qubit `q₀` of the first block in the
magic state `|A⟩ = T|+⟩`, qubit `q₀` of the second block in `|+⟩`, the other qubits in `|0⟩`. -/
noncomputable def magicVec (q₀ : K) : (Fin 2 × K → F2) → ℂ :=
  Clifford.tGate ((0 : Fin 2), q₀) *ᵥ inputVec (magicInp q₀)

/-- The vectors of the two ancilla blocks vanishing off the qubits `q₀`. -/
def GadSupp (q₀ : K) (t : Fin 2 × K → F2) : Prop :=
  ∀ p : Fin 2 × K, p.2 ≠ q₀ → t p = 0

instance instDecidableGadSupp (q₀ : K) (t : Fin 2 × K → F2) : Decidable (GadSupp q₀ t) := by
  unfold GadSupp
  infer_instance

/-- The vector of the two ancilla blocks with the bits `α`, `γ` at the qubits `q₀`. -/
def gadE (q₀ : K) (α γ : F2) : Fin 2 × K → F2 :=
  fun p => if p.2 = q₀ then ![α, γ] p.1 else 0

omit [Fintype K] in
theorem gadSupp_gadE (q₀ : K) (α γ : F2) : GadSupp q₀ (gadE q₀ α γ) := fun p hp => by
  simp [gadE, hp]

/-- **A sum over the vectors supported on the qubits `q₀`** is a sum over their two bits. -/
theorem sum_gadSupp {R : Type} [AddCommMonoid R] (q₀ : K) (F : (Fin 2 × K → F2) → R) :
    ∑ t, (if GadSupp q₀ t then F t else 0) = ∑ α, ∑ γ, F (gadE q₀ α γ) := by
  have he : ∀ t, GadSupp q₀ t → t = gadE q₀ (t (0, q₀)) (t (1, q₀)) := by
    intro t ht
    funext ⟨j, k⟩
    by_cases hk : k = q₀
    · subst hk
      fin_cases j <;> simp [gadE]
    · simp [gadE, hk, ht (j, k) hk]
  rw [← Finset.sum_filter, ← Fintype.sum_prod_type']
  symm
  refine Finset.sum_nbij' (fun p => gadE q₀ p.1 p.2) (fun t => (t (0, q₀), t (1, q₀)))
    (fun p _ => by simp [gadSupp_gadE]) (fun _ _ => Finset.mem_univ _) (fun p _ => by
      simp [gadE]) (fun t ht => (he t (Finset.mem_filter.1 ht).2).symm) (fun _ _ => rfl)

/-- **The amplitudes of the input of the ancilla blocks**: `1/2` on the vectors supported on the
qubits `q₀`, `0` elsewhere. -/
theorem inputVec_magicInp (q₀ : K) (t : Fin 2 × K → F2) :
    inputVec (magicInp q₀) t = if GadSupp q₀ t then 1 / 2 else 0 := by
  have hcard : #(univ.filter fun p : Fin 2 × K => magicInp q₀ p.1 p.2 = true) = 2 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp [magicInp, Finset.sum_ite_eq']
  have hsq : (((Real.sqrt ((2 : ℝ) ^ 2))⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [Real.sqrt_sq (by norm_num)]
    push_cast
    ring
  unfold inputVec
  rw [hcard, hsq]
  refine if_congr ⟨fun h p hp => h p (by simpa [magicInp] using hp), fun h p hp =>
    h p (by simpa [magicInp] using hp)⟩ rfl rfl

theorem magicVec_apply (q₀ : K) (t : Fin 2 × K → F2) :
    magicVec q₀ t = rf (Real.pi / 8) (t (0, q₀)) * inputVec (magicInp q₀) t := by
  rw [magicVec, Clifford.tGate, Clifford.rot_eq_diagonal, mulVec_diagonal]
  rfl

omit [Fintype K] in
theorem gadShift_gadShift (q₀ : K) (c : F2) (t : Fin 2 × K → F2) :
    gadShift q₀ c (gadShift q₀ c t) = t := by
  funext p
  by_cases h1 : p = (1, q₀)
  · subst h1
    simp [gadShift, add_assoc, CharTwo.add_self_eq_zero]
  · by_cases h0 : p = (0, q₀)
    · subst h0
      simp [gadShift, add_assoc, CharTwo.add_self_eq_zero]
    · simp [gadShift, Function.update_of_ne h1, Function.update_of_ne h0]

omit [Fintype K] in
theorem gadSupp_gadShift (q₀ : K) (c : F2) (t : Fin 2 × K → F2) :
    GadSupp q₀ (gadShift q₀ c t) ↔ GadSupp q₀ t := by
  have key : ∀ t' : Fin 2 × K → F2, ∀ p : Fin 2 × K, p.2 ≠ q₀ → gadShift q₀ c t' p = t' p := by
    intro t' p hp
    have h1 : p ≠ (1, q₀) := fun e => hp (by rw [e])
    have h0 : p ≠ (0, q₀) := fun e => hp (by rw [e])
    simp [gadShift, Function.update_of_ne h1, Function.update_of_ne h0]
  exact ⟨fun h p hp => (key t p hp).symm.trans (h p hp), fun h p hp => (key t p hp).trans (h p hp)⟩

/-- **The branch amplitude of a `T` gadget**: the amplitude `⟨v|V c|m⟩` of the vector `v` of
the ancilla blocks after the gadget, for the bit `c` of the data qubit and the magic input
`m`. -/
noncomputable def gadAmp (q₀ : K) (v : (Fin 2 × K → F2) → ℂ) (c : F2) : ℂ :=
  star v ⬝ᵥ (gadV q₀ c *ᵥ magicVec q₀)

theorem gadV_mulVec_apply (q₀ : K) (c : F2) (w : (Fin 2 × K → F2) → ℂ) (s : Fin 2 × K → F2) :
    (gadV q₀ c *ᵥ w) s =
      rf (Real.pi / 4) (gadShift q₀ c s (1, q₀)) * w (gadShift q₀ c s) := by
  have e : ∀ t, (s = gadShift q₀ c t) ↔ (t = gadShift q₀ c s) := fun t =>
    ⟨fun h => by rw [h, gadShift_gadShift], fun h => by rw [h, gadShift_gadShift]⟩
  simp only [mulVec, dotProduct, gadV, of_apply, e, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- **The branch amplitude as a sum over the two bits of the ancilla qubits `q₀`.** -/
theorem gadAmp_eq (q₀ : K) (v : (Fin 2 × K → F2) → ℂ) (c : F2) :
    gadAmp q₀ v c = ∑ α, ∑ γ, star (v (gadE q₀ α γ)) *
      (rf (Real.pi / 4) (γ + c) * rf (Real.pi / 8) (α + c)) / 2 := by
  have h1 : ∀ t, gadShift q₀ c t (1, q₀) = t (1, q₀) + c := fun t => by simp [gadShift]
  have h0 : ∀ t, gadShift q₀ c t (0, q₀) = t (0, q₀) + c := fun t => by simp [gadShift]
  rw [gadAmp, dotProduct]
  trans ∑ t, if GadSupp q₀ t then star (v t) *
      (rf (Real.pi / 4) (t (1, q₀) + c) * rf (Real.pi / 8) (t (0, q₀) + c)) / 2 else 0
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [Pi.star_apply, gadV_mulVec_apply, magicVec_apply, inputVec_magicInp, h1, h0]
    simp only [gadSupp_gadShift]
    by_cases ht : GadSupp q₀ t
    · rw [ite_eq_left ht, ite_eq_left ht]
      ring
    · rw [ite_eq_right ht, ite_eq_right ht]
      ring
  · rw [sum_gadSupp q₀ (fun t => star (v t) *
      (rf (Real.pi / 4) (t (1, q₀) + c) * rf (Real.pi / 8) (t (0, q₀) + c)) / 2)]
    simp [gadE]

/-! ### The phases of the gadget -/

theorem norm_rf (θ : ℝ) (a : F2) : ‖rf θ a‖ = 1 := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · rw [rf_zero, Complex.norm_exp_ofReal_mul_I]
  · rw [rf_one, Complex.norm_exp_ofReal_mul_I]

private theorem exp_eq_exp_of_eq_add {a b : ℂ} (n : ℤ) (h : a = b + n * (2 * Real.pi * Complex.I)) :
    Complex.exp a = Complex.exp b := by
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The phase `ω = e^{iπ/4}` of the gadget. -/
theorem rf_eighth_one : rf (Real.pi / 8) 1 =
    Complex.exp (Real.pi / 4 * Complex.I) * rf (Real.pi / 8) 0 := by
  rw [rf_one, rf_zero, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The phase identity of the `Z` branch of the gadget.** -/
theorem rf_quarter_succ (x : F2) :
    rf (Real.pi / 4) (x + 1) * rf (Real.pi / 8) 0 =
      F2.sign ℂ x * Complex.exp (Real.pi / 4 * Complex.I) * rf (Real.pi / 4) x *
        rf (Real.pi / 8) 1 := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl
  · simp only [zero_add, F2.sign_zero, one_mul]
    rw [rf_one, rf_zero, rf_zero, rf_one, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · simp only [CharTwo.add_self_eq_zero, F2.sign_one]
    rw [rf_one, rf_zero, rf_zero, rf_one, ← Complex.exp_pi_mul_I,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    refine exp_eq_exp_of_eq_add (-1) ?_
    push_cast
    ring

/-! ### The branch amplitudes on the read-out vectors -/

/-- **The branch amplitude of a vector read in the `Z` basis on both ancilla blocks.** -/
theorem gadAmp_of_Z {q₀ : K} {v : (Fin 2 × K → F2) → ℂ} {r w : F2} {κ : ℂ}
    (hv : ∀ α γ, v (gadE q₀ α γ) = if α = r ∧ γ = w then κ else 0) (c : F2) :
    gadAmp q₀ v c = star κ * (rf (Real.pi / 4) (w + c) * rf (Real.pi / 8) (r + c)) / 2 := by
  rw [gadAmp_eq]
  simp only [hv]
  rw [Finset.sum_eq_single r, Finset.sum_eq_single w]
  · simp
  · intro γ _ hγ
    simp [hγ]
  · simp
  · intro α _ hα
    simp [hα]
  · simp

/-- **The branch amplitude of a vector read in the `Z` basis on the first ancilla block and in
the `X` basis on the second.** -/
theorem gadAmp_of_X {q₀ : K} {v : (Fin 2 × K → F2) → ℂ} {r z : F2} {κ : ℂ}
    (hv : ∀ α γ, v (gadE q₀ α γ) = if α = r then κ * F2.sign ℂ (z * γ) else 0) (c : F2) :
    gadAmp q₀ v c = star κ * (∑ γ, F2.sign ℂ (z * γ) * rf (Real.pi / 4) (γ + c)) *
      rf (Real.pi / 8) (r + c) / 2 := by
  rw [gadAmp_eq]
  simp only [hv]
  rw [Finset.sum_eq_single r]
  · simp only [ite_true, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rcases F2.eq_zero_or_eq_one (z * γ) with h | h <;> simp [h] <;> ring
  · intro α _ hα
    simp [hα]
  · simp

/-- **The phase law of the `Z` branch**: when the bits `r` read on the first ancilla block and
`c` of the data qubit differ, flipping `c` multiplies the amplitude by `(-1)^(w + c) ω`. -/
theorem gadAmp_succ_of_Z {q₀ : K} {v : (Fin 2 × K → F2) → ℂ} {r w : F2} {κ : ℂ}
    (hv : ∀ α γ, v (gadE q₀ α γ) = if α = r ∧ γ = w then κ else 0) {c : F2} (hb : r + c = 1) :
    gadAmp q₀ v (c + 1) =
      F2.sign ℂ (w + c) * Complex.exp (Real.pi / 4 * Complex.I) * gadAmp q₀ v c := by
  rw [gadAmp_of_Z hv, gadAmp_of_Z hv, hb, ← add_assoc, ← add_assoc, hb,
    CharTwo.add_self_eq_zero]
  have := rf_quarter_succ (w + c)
  linear_combination star κ / 2 * this

/-- **The phase law of the `X` branch**: when the bits `r` read on the first ancilla block and
`c` of the data qubit agree, flipping `c` multiplies the amplitude by `(-1)^z ω`. -/
theorem gadAmp_succ_of_X {q₀ : K} {v : (Fin 2 × K → F2) → ℂ} {r z : F2} {κ : ℂ}
    (hv : ∀ α γ, v (gadE q₀ α γ) = if α = r then κ * F2.sign ℂ (z * γ) else 0) {c : F2} (hb : r =
      c) :
    gadAmp q₀ v (c + 1) = F2.sign ℂ z * Complex.exp (Real.pi / 4 * Complex.I) * gadAmp q₀ v c := by
  subst hb
  rw [gadAmp_of_X hv, gadAmp_of_X hv, ← add_assoc, CharTwo.add_self_eq_zero, zero_add,
    rf_eighth_one, F2.sum_eq, F2.sum_eq]
  have h1 : (1 : F2) + (r + 1) = r := by
    rw [add_comm r, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hz := F2.sign_mul_self (R := ℂ) z
  simp only [mul_zero, mul_one, F2.sign_zero, zero_add, one_mul, h1]
  rw [add_comm (1 : F2) r]
  linear_combination -(star κ * Complex.exp (Real.pi / 4 * Complex.I) *
    rf (Real.pi / 8) 0 / 2 * rf (Real.pi / 4) (r + 1)) * hz

omit [Fintype K] in
theorem gadE_apply_zero (q₀ : K) (α γ : F2) (k : K) :
    gadE q₀ α γ (0, k) = if k = q₀ then α else 0 := rfl

omit [Fintype K] in
theorem gadE_apply_one (q₀ : K) (α γ : F2) (k : K) :
    gadE q₀ α γ (1, k) = if k = q₀ then γ else 0 := rfl

theorem readZ_dotProduct_gadE (q₀ : K) (bas : Fin 2 → Bool) (y : Fin 2 → (K → F2) × (K → F2))
    (α γ : F2) :
    readZ bas y ⬝ᵥ gadE q₀ α γ = (if bas 0 then (y 0).2 q₀ else 0) * α +
      (if bas 1 then (y 1).2 q₀ else 0) * γ := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, gadE_apply_zero,
    gadE_apply_one, readZ, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The read-out vector of the two ancilla blocks read in the `Z` basis**, on the vectors
supported on the qubits `q₀`: it vanishes unless the two bits are the outcomes read there. -/
theorem mixedVec_gadE_of_Z (q₀ : K) {bas : Fin 2 → Bool} (h0 : bas 0 = false)
    (h1 : bas 1 = false) (y : Fin 2 → (K → F2) × (K → F2)) (α γ : F2) :
    mixedVec bas y (gadE q₀ α γ) = if α = (y 0).1 q₀ ∧ γ = (y 1).1 q₀ then
      mixedVec bas y (gadE q₀ ((y 0).1 q₀) ((y 1).1 q₀)) else 0 := by
  by_cases h : α = (y 0).1 q₀ ∧ γ = (y 1).1 q₀
  · rw [ite_eq_left h, h.1, h.2]
  · rw [ite_eq_right h]
    unfold mixedVec
    refine ite_eq_right_iff.2 fun hc => absurd ⟨?_, ?_⟩ h
    · simpa [gadE_apply_zero] using hc (0, q₀) h0
    · simpa [gadE_apply_one] using hc (1, q₀) h1

/-- **The read-out vector of the ancilla blocks read in the `Z` and the `X` basis**, on the
vectors supported on the qubits `q₀`: it vanishes unless the first bit is the outcome read on the
first block, and the second bit enters through the sign of the outcome read on the second. -/
theorem mixedVec_gadE_of_X (q₀ : K) {bas : Fin 2 → Bool} (h0 : bas 0 = false)
    (h1 : bas 1 = true) (y : Fin 2 → (K → F2) × (K → F2)) (α γ : F2) :
    mixedVec bas y (gadE q₀ α γ) = if α = (y 0).1 q₀ then
      mixedVec bas y (gadE q₀ ((y 0).1 q₀) 0) * F2.sign ℂ ((y 1).2 q₀ * γ) else 0 := by
  by_cases h : α = (y 0).1 q₀
  · rw [ite_eq_left h, h]
    have hp : ∀ p : Fin 2 × K, bas p.1 = false →
        gadE q₀ ((y 0).1 q₀) γ p = gadE q₀ ((y 0).1 q₀) 0 p := by
      rintro ⟨j, k⟩ hj
      fin_cases j
      · rfl
      · simp [h1] at hj
    unfold mixedVec
    rw [readZ_dotProduct_gadE, readZ_dotProduct_gadE, h0, h1]
    simp only [Bool.false_eq_true, ite_false, ite_true, zero_mul, zero_add, mul_zero, F2.sign_zero,
      mul_one]
    by_cases hc : ∀ p : Fin 2 × K, bas p.1 = false → gadE q₀ ((y 0).1 q₀) 0 p = (y p.1).1 p.2
    · rw [ite_eq_left fun p hp' => (hp p hp').trans (hc p hp'), ite_eq_left hc]
    · rw [ite_eq_right fun hc' => hc fun p hp' => (hp p hp').symm.trans (hc' p hp'),
        ite_eq_right hc, zero_mul]
  · rw [ite_eq_right h]
    unfold mixedVec
    refine ite_eq_right_iff.2 fun hc => absurd ?_ h
    simpa [gadE_apply_zero] using hc (0, q₀) h0

/-! ### The read-out of the ancilla blocks -/

/-- **The read-out rule of the ancilla blocks of a `T` gadget** (Gottesman arXiv:1310.2984,
Section 6, l.573–583: the correction depends on the measured bit), the bit of the data qubit
being `c`: the first block is read in the `Z` basis; the second block is read in the `X` basis
when the bit `r` read at qubit `q₀` of the first block equals `c`, and in the `Z` basis
otherwise. -/
def gadRule (q₀ : K) (c : F2) (y : Fin 2 → (K → F2) × (K → F2)) : Fin 2 → Bool :=
  ![false, decide ((y 0).1 q₀ + c = 0)]

omit [Fintype K] [DecidableEq K] in
theorem causalBlocks_gadRule (q₀ : K) (c : F2) :
    CausalBlocks (gadRule q₀ c) fun j => j.val := by
  refine ⟨fun y y' i h => ?_⟩
  fin_cases i
  · rfl
  · simp [gadRule, h 0 (by decide)]

/-- The output vector of the gadget on the ancilla blocks has norm one. -/
theorem sum_norm_gadV_mulVec (q₀ : K) (c : F2) :
    ∑ s, ‖(gadV q₀ c *ᵥ magicVec q₀) s‖ ^ 2 = 1 := by
  have h : ∀ s, ‖(gadV q₀ c *ᵥ magicVec q₀) s‖ ^ 2 =
      if GadSupp q₀ (gadShift q₀ c s) then 1 / 4 else 0 := fun s => by
    rw [gadV_mulVec_apply, magicVec_apply, inputVec_magicInp, norm_mul, norm_mul, norm_rf,
      norm_rf]
    split_ifs <;> norm_num
  simp only [h, gadSupp_gadShift]
  rw [sum_gadSupp]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card]
  norm_num

/-- **The branch weights of a `T` gadget sum to one**: summed over the outcomes of the two
ancilla blocks read by the rule `gadRule q₀ c`, the squared amplitudes are a probability
distribution. -/
theorem sum_norm_gadAmp (q₀ : K) (c : F2) :
    ∑ y : Fin 2 → (K → F2) × (K → F2),
      (if ∀ j, LogicalCSS.selPair (gadRule q₀ c y j) (y j) = y j then
        ‖gadAmp q₀ (mixedVec (gadRule q₀ c y) y) c‖ ^ 2 else 0) = 1 := by
  have h := sum_adaptBorn (causalBlocks_gadRule q₀ c)
    (vecMulVec (gadV q₀ c *ᵥ magicVec q₀) (star (gadV q₀ c *ᵥ magicVec q₀)))
  simp only [adaptBorn, mixedBorn_vecMulVec] at h
  unfold gadAmp
  rw [h, trace_vecMulVec, dotProduct, Complex.re_sum, ← sum_norm_gadV_mulVec q₀ c]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- **The Pauli correction of a `T` gadget** (Gottesman arXiv:1310.2984, Section 6, l.573–583),
the bit of the data qubit being `c` and the outcomes of the ancilla blocks `y`: the `Z` frame of
the data qubit changes by this bit. With `r` the bit read at qubit `q₀` of the first block, it is
the `X` outcome of the second block when `r = c`, and the `Z` outcome of the second block plus `c`
otherwise. -/
def gadCorr (q₀ : K) (c : F2) (y : Fin 2 → (K → F2) × (K → F2)) : F2 :=
  (if (y 0).1 q₀ + c = 0 then (y 1).2 q₀ else (y 1).1 q₀) + c * ((y 0).1 q₀ + c)

/-- **The phase law of a `T` gadget**: for every outcome of the ancilla blocks read by the rule
`gadRule q₀ c`, flipping the bit of the data qubit multiplies the branch amplitude by
`(-1)^δ ω`, `δ` the Pauli correction `gadCorr q₀ c y` and `ω = e^{iπ/4}`. -/
theorem gadAmp_gadRule_succ (q₀ : K) (c : F2) (y : Fin 2 → (K → F2) × (K → F2)) :
    gadAmp q₀ (mixedVec (gadRule q₀ c y) y) (c + 1) = F2.sign ℂ (gadCorr q₀ c y) *
      Complex.exp (Real.pi / 4 * Complex.I) * gadAmp q₀ (mixedVec (gadRule q₀ c y) y) c := by
  have h0 : gadRule q₀ c y 0 = false := rfl
  by_cases hb : (y 0).1 q₀ + c = 0
  · have h1 : gadRule q₀ c y 1 = true := by simp [gadRule, hb]
    have hr : (y 0).1 q₀ = c := by
      have := congrArg (· + c) hb
      simpa [add_assoc, CharTwo.add_self_eq_zero] using this
    rw [gadAmp_succ_of_X (mixedVec_gadE_of_X q₀ h0 h1 y) hr]
    simp [gadCorr, hb]
  · have h1 : gadRule q₀ c y 1 = false := by simp [gadRule, hb]
    have hb' : (y 0).1 q₀ + c = 1 := (F2.eq_zero_or_eq_one _).resolve_left hb
    rw [gadAmp_succ_of_Z (mixedVec_gadE_of_Z q₀ h0 h1 y) hb']
    simp [gadCorr, hb']

/-- **The conditional state of the data after a `T` gadget**: conditioning the state of the
gadget, followed by a lifted circuit `L`, on the vector `v` of the ancilla blocks gives the
circuit `L` after the diagonal gate `diag(⟨v|V(a_p)|m⟩)` on the rest of the register. -/
theorem spareCond_tGadget (p : Fin M × K) (q₀ : K) (L : List (CliffStep M K))
    (v : (Fin 2 × K → F2) → ℂ) (Y : Matrix (Fin M × K → F2) (Fin M × K → F2) ℂ) :
    spareCond v (cliffWord (tGadget p q₀ ++ L.map CliffStep.liftSpare) *
      regTensor Y (vecMulVec (magicVec q₀) (star (magicVec q₀))) *
        (cliffWord (tGadget p q₀ ++ L.map CliffStep.liftSpare))ᴴ) =
      cliffWord L * (diagonal (fun a => gadAmp q₀ v (a p)) * Y *
        (diagonal fun a => gadAmp q₀ v (a p))ᴴ) * (cliffWord L)ᴴ := by
  rw [cliffWord_append, cliffWord_map_liftSpare, CSSTower.conj_mul, spareCond_regTensor_conj,
    spareCond_ctrl p fun a s b t => cliffWord_tGadget_apply p q₀ a b s t]
  rfl

/-- **The magic input as a conjugated CSS state**: the magic input of the two ancilla blocks is
`T |in⟩⟨in| T†`, `T` the `π/8` gate on qubit `q₀` of the first block and `|in⟩⟨in|` the CSS
state `cssRho (inCode (magicInp q₀))` of qubit `q₀` of both blocks in `|+⟩` and the others in
`|0⟩` (Gottesman arXiv:1310.2984, Section 6, l.447–449). -/
theorem vecMulVec_magicVec (q₀ : K) :
    vecMulVec (magicVec q₀) (star (magicVec q₀)) = Clifford.tGate ((0 : Fin 2), q₀) *
      cssRho (inCode (magicInp q₀)) *
        (Clifford.tGate ((0 : Fin 2), q₀))ᴴ := by
  rw [magicVec, star_mulVec, ← vecMulVec_inputVec, mul_vecMulVec, vecMulVec_mul]

theorem star_rf_mul_self (θ : ℝ) (a : F2) : star (rf θ a) * rf θ a = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_rf]
  simp

omit [Fintype K] in
theorem update_add_dotProduct {Q : Type} [Fintype Q] [DecidableEq Q] (b s : Q → F2) (q : Q)
    (δ : F2) : Function.update b q (b q + δ) ⬝ᵥ s = b ⬝ᵥ s + δ * s q := by
  have h : Function.update b q (b q + δ) = b + Pi.single q δ := by
    funext p
    by_cases hp : p = q
    · subst hp
      simp
    · simp [hp]
  rw [h, add_dotProduct, single_dotProduct]

omit [Fintype K] in
/-- **The frame law of a `T` gadget on the data**: a diagonal gate `D = diag(g(u_q))` whose
entries satisfy `g(a_q + 1) = (-1)^δ ω g(a_q)`, `ω = e^{iπ/4}`, turns the Pauli frame
`X^a Z^b` into the `T` gate on qubit `q` after the frame `X^a Z^{b + δ e_q}`, up to the scalar
`g(a_q) e^{iπ/8}` (Gottesman arXiv:1310.2984, Section 6, l.573–583: the `π/8` gate up to a
Pauli and phase correction). -/
theorem diagonal_mul_pmat {Q : Type} [Fintype Q] [DecidableEq Q] (g : F2 → ℂ) (q : Q)
    (a b : Q → F2) (δ : F2)
    (hg : g (a q + 1) = F2.sign ℂ δ * Complex.exp (Real.pi / 4 * Complex.I) * g (a q)) :
    diagonal (fun u : Q → F2 => g (u q)) * pmat a b =
      (g (a q) * star (rf (Real.pi / 8) 0)) •
        (pmat a (Function.update b q (b q + δ)) * Clifford.tGate q) := by
  ext t s
  have hT : Complex.exp ((-1 : ℂ) ^ ((s q).val + 1) * (Real.pi / 8 : ℝ) * Complex.I) =
      rf (Real.pi / 8) (s q) := rfl
  rw [diagonal_mul, Matrix.smul_apply, Clifford.tGate, Clifford.rot_eq_diagonal, mul_diagonal,
    pmat_apply, pmat_apply, hT]
  by_cases h : t = s + a
  · rw [ite_eq_left h, ite_eq_left h, h, update_add_dotProduct, F2.sign_add, Pi.add_apply]
    have h0 := star_rf_mul_self (Real.pi / 8) 0
    rcases F2.eq_zero_or_eq_one (s q) with e | e
    · rw [e, zero_add, mul_zero, F2.sign_zero, smul_eq_mul]
      linear_combination (-(g (a q) * F2.sign ℂ (b ⬝ᵥ s))) * h0
    · rw [e, add_comm 1, hg, mul_one, rf_eighth_one, smul_eq_mul]
      linear_combination (-(g (a q) * F2.sign ℂ (b ⬝ᵥ s) * F2.sign ℂ δ *
        Complex.exp (Real.pi / 4 * Complex.I))) * h0
  · rw [ite_eq_right h, ite_eq_right h]
    simp

end Gadget

end CliffordWord
