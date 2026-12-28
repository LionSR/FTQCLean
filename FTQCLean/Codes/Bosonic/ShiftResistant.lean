/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Matrix.Qudit
import FTQCLean.Quantum.Code.Basic
import Mathlib.GroupTheory.Index

/-!
# Shift-resistant codes in a qudit

A qudit of dimension `d = r₁ r₂ n` has a code with `n` levels, the common eigenspace of
`X^(r₁ n)` and `Z^(r₂ n)` with eigenvalue one. It corrects the shifts `X^a Z^b` with `|a| < r₁/2`
and `|b| < r₂/2` (Gottesman, Kitaev and Preskill, arXiv:quant-ph/0008040v3, §II). It is the finite
form of the GKP code of an oscillator.

## Main statements

* `ShiftResistant.corrects_shifts`: the code corrects these shifts.
* `ShiftResistant.span_word`, `ShiftResistant.finrank_code`: the `n` codewords span the code.
* `ShiftResistant.logicalX_word`, `ShiftResistant.logicalZ_word`: the logical operators.
* `ShiftResistant.not_exists_clifford_fourier`: for `r₁ ≠ r₂` an encoded Clifford gate need not be a
  Clifford gate of the qudit.
-/

open Matrix

namespace ShiftResistant

variable {d : ℕ} [NeZero d]

/-- The operator `X^a Z^b` of one qudit (arXiv:quant-ph/0008040v3, eq. (1)). -/
noncomputable def pauli (d : ℕ) [NeZero d] (a b : ℤ) :
    Matrix (Unit → ZMod d) (Unit → ZMod d) ℂ :=
  QuditPauli.toMatrix (⟨fun _ => (a : ZMod d), fun _ => (b : ZMod d), 0⟩ : QuditPauli d Unit)

/-- `X^a Z^b |j⟩ = ω^(b j) |j + a⟩`, on wave functions (arXiv:quant-ph/0008040v3, eq. (2)). -/
theorem pauli_mulVec_apply (a b : ℤ) (ψ : (Unit → ZMod d) → ℂ) (t : ZMod d) :
    (pauli d a b *ᵥ ψ) (fun _ => t) =
      QuditPauli.phaseChar d (b * (t - a)) * ψ fun _ => t - a := by
  rw [mulVec, dotProduct, Finset.sum_eq_single fun _ => t - (a : ZMod d)]
  · rw [pauli, QuditPauli.toMatrix_apply, ite_eq_left]
    · simp [dotProduct]
    · funext; simp
  · intro s _ hs
    rw [pauli, QuditPauli.toMatrix_apply, ite_eq_right, zero_mul]
    intro h
    refine hs (funext fun u => ?_)
    have := congrFun h u
    simp only [Pi.add_apply] at this
    rw [this, add_sub_cancel_right]
  · simp

omit [NeZero d] in
theorem ext_unit {ψ φ : (Unit → ZMod d) → ℂ} (h : ∀ t : ZMod d, ψ (fun _ => t) = φ fun _ => t) :
    ψ = φ := funext fun s => h (s ())

/-- `(X^a Z^b)(X^a' Z^b') = ω^(b a') X^(a+a') Z^(b+b')`. -/
theorem pauli_mul (a b a' b' : ℤ) :
    pauli d a b * pauli d a' b' =
      QuditPauli.phaseChar d (b * a') • pauli d (a + a') (b + b') := by
  refine ext_of_mulVec_single fun s => ext_unit fun t => ?_
  rw [← mulVec_mulVec, smul_mulVec, Pi.smul_apply, pauli_mulVec_apply, pauli_mulVec_apply,
    pauli_mulVec_apply, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul]
  push_cast
  congr 2
  · ring
  · funext; ring

/-- The commutation relation of the shifts (arXiv:quant-ph/0008040v3, eqs. (3) and (15)). -/
theorem pauli_mul_comm (a b a' b' : ℤ) :
    pauli d a b * pauli d a' b' =
      QuditPauli.phaseChar d (b * a' - b' * a) • (pauli d a' b' * pauli d a b) := by
  rw [pauli_mul, pauli_mul, smul_smul, ← AddChar.map_add_eq_mul, add_comm a, add_comm b]
  congr 2
  ring

theorem conjTranspose_pauli_mul_self (a b : ℤ) : (pauli d a b)ᴴ * pauli d a b = 1 :=
  (Matrix.mem_unitaryGroup_iff'.1 (QuditPauli.toMatrix_mem_unitaryGroup _))

section Code

variable (r₁ r₂ n : ℕ) [NeZero r₁] [NeZero r₂] [NeZero n]

/-- The shift-resistant code: the common eigenspace of the stabilizer generators `X^(r₁ n)` and
`Z^(r₂ n)` of a qudit of dimension `r₁ r₂ n`, with eigenvalue one
(arXiv:quant-ph/0008040v3, eq. (12)). -/
noncomputable def code : QCode (Unit → ZMod (r₁ * r₂ * n)) :=
  LinearMap.eqLocus (pauli (r₁ * r₂ * n) (r₁ * n) 0).mulVecLin LinearMap.id ⊓
    LinearMap.eqLocus (pauli (r₁ * r₂ * n) 0 (r₂ * n)).mulVecLin LinearMap.id

variable {r₁ r₂ n}

theorem mem_code {ψ : (Unit → ZMod (r₁ * r₂ * n)) → ℂ} :
    ψ ∈ code r₁ r₂ n ↔ pauli (r₁ * r₂ * n) (r₁ * n) 0 *ᵥ ψ = ψ ∧
      pauli (r₁ * r₂ * n) 0 (r₂ * n) *ᵥ ψ = ψ := Iff.rfl

/-- If a unitary `S` fixes the code and commutes with `E`, `F` up to different phases, then `E`
and `F` take the code to orthogonal spaces. -/
theorem star_mulVec_dotProduct_eq_zero {m : Type*} [Fintype m] [DecidableEq m]
    {S E F : Matrix m m ℂ} {c c' : ℂ} {ψ φ : m → ℂ} (hS : Sᴴ * S = 1)
    (hE : E * S = c • (S * E)) (hF : F * S = c' • (S * F)) (hψ : S *ᵥ ψ = ψ) (hφ : S *ᵥ φ = φ)
    (hc : star c * c' ≠ 1) : star (E *ᵥ ψ) ⬝ᵥ (F *ᵥ φ) = 0 := by
  have h1 : E *ᵥ ψ = c • (S *ᵥ (E *ᵥ ψ)) := by
    conv_lhs => rw [← hψ, mulVec_mulVec, hE, smul_mulVec, ← mulVec_mulVec]
  have h2 : F *ᵥ φ = c' • (S *ᵥ (F *ᵥ φ)) := by
    conv_lhs => rw [← hφ, mulVec_mulVec, hF, smul_mulVec, ← mulVec_mulVec]
  have h3 : star (E *ᵥ ψ) ⬝ᵥ (F *ᵥ φ) = star c * c' * (star (E *ᵥ ψ) ⬝ᵥ (F *ᵥ φ)) := by
    conv_lhs => rw [h1, h2]
    rw [star_smul, smul_dotProduct, dotProduct_smul, star_mulVec, ← dotProduct_mulVec,
      mulVec_mulVec, hS, one_mulVec, smul_eq_mul, smul_eq_mul, mul_assoc]
  have h4 : (1 - star c * c') * (star (E *ᵥ ψ) ⬝ᵥ (F *ᵥ φ)) = 0 := by
    rw [sub_mul, one_mul, ← h3, sub_self]
  exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hc.symm)

theorem star_phaseChar_mul (k l : ZMod d) :
    star (QuditPauli.phaseChar d k) * QuditPauli.phaseChar d l =
      QuditPauli.phaseChar d (l - k) := by
  rw [sub_eq_neg_add, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  rfl

/-- `ω^(q x) = 1` for `d = r q` only if `r` divides `x`. -/
theorem phaseChar_mul_eq_one {r q : ℕ} (hd : d = r * q) {x : ℤ}
    (h : QuditPauli.phaseChar d ((q * x : ℤ) : ZMod d) = 1) : (r : ℤ) ∣ x := by
  rw [← AddChar.map_zero_eq_one (QuditPauli.phaseChar d)] at h
  have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).1 (QuditPauli.phaseChar_injective d h)
  have hq : (q : ℤ) ≠ 0 := by
    rintro h0
    exact NeZero.ne d (by rw [hd, Int.natCast_eq_zero.1 h0, mul_zero])
  rw [hd, Nat.cast_mul, mul_comm] at h1
  exact Int.dvd_of_mul_dvd_mul_left hq h1

/-- **Shift-resistant codes** (arXiv:quant-ph/0008040v3, eq. (16)): the code with stabilizer
`X^(r₁ n)`, `Z^(r₂ n)` in dimension `r₁ r₂ n` corrects all shifts `X^a Z^b` with `|a| < r₁/2` and
`|b| < r₂/2`. -/
theorem corrects_shifts :
    QCode.Corrects (code r₁ r₂ n)
      {E | ∃ a b : ℤ, 2 * |a| < r₁ ∧ 2 * |b| < r₂ ∧ E = pauli (r₁ * r₂ * n) a b} := by
  rw [QCode.corrects_iff_forall_exists]
  rintro _ ⟨a, b, ha, hb, rfl⟩ _ ⟨a', b', ha', hb', rfl⟩
  have key : ∀ {r : ℕ} {x y : ℤ}, 2 * |x| < r → 2 * |y| < r → (r : ℤ) ∣ y - x → x = y := by
    intro r x y hx hy h
    have h1 : |y - x| < r := by
      have := abs_sub y x
      linarith
    exact (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h h1)).symm
  by_cases h1 : a = a'
  · by_cases h2 : b = b'
    · subst h1 h2
      refine ⟨1, fun ψ _ φ _ => ?_⟩
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_pauli_mul_self,
        one_mulVec, one_mul]
    · refine ⟨0, fun ψ hψ φ hφ => ?_⟩
      rw [zero_mul]
      refine star_mulVec_dotProduct_eq_zero (conjTranspose_pauli_mul_self (r₁ * n) 0)
        (pauli_mul_comm _ _ _ _) (pauli_mul_comm _ _ _ _) (mem_code.1 hψ).1 (mem_code.1 hφ).1 ?_
      rw [star_phaseChar_mul]
      refine fun h => h2 (key hb hb' (phaseChar_mul_eq_one (q := r₁ * n)
        (d := r₁ * r₂ * n) (by ring) (Eq.trans (congrArg _ ?_) h)))
      push_cast
      ring
  · refine ⟨0, fun ψ hψ φ hφ => ?_⟩
    rw [zero_mul]
    refine star_mulVec_dotProduct_eq_zero (conjTranspose_pauli_mul_self 0 (r₂ * n))
      (pauli_mul_comm _ _ _ _) (pauli_mul_comm _ _ _ _) (mem_code.1 hψ).2 (mem_code.1 hφ).2 ?_
    rw [star_phaseChar_mul]
    refine fun h => h1 (key ha' ha (phaseChar_mul_eq_one (q := r₂ * n)
      (d := r₁ * r₂ * n) (by ring) (Eq.trans (congrArg _ ?_) h))).symm
    push_cast
    ring

/-- The example of the source, `d = 18`: the code with stabilizer `X^6`, `Z^6` corrects the shifts
`X^a Z^b` with `|a|, |b| ≤ 1` (arXiv:quant-ph/0008040v3, eq. (8)). -/
theorem corrects_shifts_eighteen :
    QCode.Corrects (code 3 3 2) {E | ∃ a b : ℤ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ E = pauli (3 * 3 * 2) a b} := by
  refine corrects_shifts.mono ?_
  rintro _ ⟨a, b, ha, hb, rfl⟩
  exact ⟨a, b, by push_cast; linarith, by push_cast; linarith, rfl⟩

/-! ### Codewords -/

/-- Reduction modulo `r₁ n` of the label `j` of a basis state. -/
def red (r₁ r₂ n : ℕ) : ZMod (r₁ * r₂ * n) →+* ZMod (r₁ * n) :=
  ZMod.castHom ⟨r₂, by ring⟩ (ZMod (r₁ * n))

omit [NeZero r₁] [NeZero r₂] [NeZero n] in
theorem red_surjective : Function.Surjective (red r₁ r₂ n) := ZMod.castHom_surjective _

theorem red_eq_zero_iff {t : ZMod (r₁ * r₂ * n)} :
    red r₁ r₂ n t = 0 ↔ ∃ j : ℕ, t = j * ((r₁ * n : ℤ) : ZMod (r₁ * r₂ * n)) := by
  constructor
  · intro h
    rw [red, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h
    obtain ⟨j, hj⟩ := h
    refine ⟨j, ?_⟩
    rw [← ZMod.natCast_zmod_val t, hj]
    push_cast
    ring
  · rintro ⟨j, rfl⟩
    rw [map_mul, map_intCast]
    have : ((r₁ * n : ℤ) : ZMod (r₁ * n)) = 0 := by
      have := ZMod.natCast_self (r₁ * n)
      exact_mod_cast this
    rw [this, mul_zero]

/-- There are `r₂` labels in each class modulo `r₁ n`. -/
theorem card_red_eq (c : ZMod (r₁ * n)) :
    (Finset.univ.filter fun t => red r₁ r₂ n t = c).card = r₂ := by
  have h1 : ∀ c', (Finset.univ.filter fun t => red r₁ r₂ n t = c').card =
      (Finset.univ.filter fun t => red r₁ r₂ n t = c).card := fun c' =>
    AddMonoidHom.card_fiber_eq_of_mem_range (red r₁ r₂ n).toAddMonoidHom
      (red_surjective c') (red_surjective c)
  have h2 := Finset.card_eq_sum_card_fiberwise (f := red r₁ r₂ n)
    (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  rw [Finset.sum_congr rfl fun c' _ => h1 c', Finset.sum_const, Finset.card_univ, Finset.card_univ,
    ZMod.card, ZMod.card, smul_eq_mul] at h2
  have h3 : 0 < r₁ * n := NeZero.pos _
  exact (Nat.eq_of_mul_eq_mul_left h3 (by rw [← h2]; ring)).symm

omit [NeZero r₂] in
theorem mul_val_injective {k k' : ZMod n}
    (h : ((r₁ * k.val : ℕ) : ZMod (r₁ * n)) = (r₁ * k'.val : ℕ)) : k = k' := by
  have hr : 0 < r₁ := NeZero.pos _
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left k.val_lt hr),
    Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left k'.val_lt hr)] at h
  exact ZMod.val_injective n (Nat.eq_of_mul_eq_mul_left hr h)

omit [NeZero r₁] [NeZero r₂] [NeZero n] in
theorem natCast_mul_val (m : ℕ) :
    ((r₁ * (m : ZMod n).val : ℕ) : ZMod (r₁ * n)) = (r₁ * m : ℕ) := by
  rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
    Nat.mod_mod]

variable (r₁ r₂) in
/-- The codeword `|k̄⟩ = r₂^(-1/2) ∑_j |r₁ (k + n j)⟩`
(arXiv:quant-ph/0008040v3, eq. (17)). -/
noncomputable def word (k : ZMod n) : (Unit → ZMod (r₁ * r₂ * n)) → ℂ := fun s =>
  if red r₁ r₂ n (s ()) = (r₁ * k.val : ℕ) then ((Real.sqrt r₂)⁻¹ : ℂ) else 0

/-- A code vector is supported on the multiples of `r₁`. -/
theorem exists_red_eq_of_ne_zero {ψ : (Unit → ZMod (r₁ * r₂ * n)) → ℂ} (hψ : ψ ∈ code r₁ r₂ n)
    {t : ZMod (r₁ * r₂ * n)} (ht : ψ (fun _ => t) ≠ 0) :
    ∃ k : ZMod n, red r₁ r₂ n t = (r₁ * k.val : ℕ) := by
  have h := congrFun (mem_code.1 hψ).2 fun _ => t
  rw [pauli_mulVec_apply, Int.cast_zero, sub_zero] at h
  have h1 : QuditPauli.phaseChar (r₁ * r₂ * n) (((r₂ * n : ℕ) * (t.val : ℤ) : ℤ)) = 1 := by
    refine Eq.trans (congrArg _ ?_) (mul_right_cancel₀ ht (h.trans (one_mul _).symm))
    push_cast
    rw [ZMod.natCast_zmod_val]
  obtain ⟨m, hm⟩ := Int.natCast_dvd_natCast.1
    (phaseChar_mul_eq_one (r := r₁) (q := r₂ * n) (by ring) h1)
  refine ⟨m, ?_⟩
  rw [natCast_mul_val, red, ZMod.castHom_apply, ZMod.cast_eq_val, hm]

/-- A code vector depends only on the label modulo `r₁ n`. -/
theorem apply_eq_of_red_eq {ψ : (Unit → ZMod (r₁ * r₂ * n)) → ℂ} (hψ : ψ ∈ code r₁ r₂ n)
    {t t' : ZMod (r₁ * r₂ * n)} (h : red r₁ r₂ n t = red r₁ r₂ n t') :
    ψ (fun _ => t) = ψ fun _ => t' := by
  have h1 : ∀ t : ZMod (r₁ * r₂ * n),
      ψ (fun _ => t) = ψ fun _ => t - ((r₁ * n : ℤ) : ZMod (r₁ * r₂ * n)) := fun t => by
    have h := congrFun (mem_code.1 hψ).1 fun _ => t
    rw [pauli_mulVec_apply, Int.cast_zero, zero_mul, AddChar.map_zero_eq_one, one_mul] at h
    exact h.symm
  obtain ⟨j, hj⟩ := red_eq_zero_iff.1 (show red r₁ r₂ n (t - t') = 0 by rw [map_sub, h, sub_self])
  have h2 : ∀ j : ℕ, ψ (fun _ => t' + j * ((r₁ * n : ℤ) : ZMod (r₁ * r₂ * n))) =
      ψ fun _ => t' := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [h1, ← ih]
      congr 1
      funext
      push_cast
      ring
  rw [← h2 j, ← hj, add_sub_cancel]

theorem word_mem_code (k : ZMod n) : word r₁ r₂ k ∈ code r₁ r₂ n := by
  have h0 : red r₁ r₂ n ((r₁ * n : ℤ) : ZMod (r₁ * r₂ * n)) = 0 :=
    red_eq_zero_iff.2 ⟨1, by rw [Nat.cast_one, one_mul]⟩
  refine mem_code.2 ⟨ext_unit fun t => ?_, ext_unit fun t => ?_⟩
  · rw [pauli_mulVec_apply, Int.cast_zero, zero_mul, AddChar.map_zero_eq_one, one_mul, word, word,
      map_sub, h0, sub_zero]
  · rw [pauli_mulVec_apply, Int.cast_zero, sub_zero, word]
    split_ifs with h
    · rw [red, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_natCast_iff] at h
      have h1 : r₁ ∣ t.val :=
        (Nat.modEq_zero_iff_dvd.1 ((h.of_mul_right n).trans
          (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right _ _))))
      obtain ⟨m, hm⟩ := h1
      have h2 : ((r₂ * n : ℤ) : ZMod (r₁ * r₂ * n)) * t = 0 := by
        rw [← ZMod.natCast_zmod_val t, hm]
        have := ZMod.natCast_self (r₁ * r₂ * n)
        push_cast at this ⊢
        linear_combination (m : ZMod (r₁ * r₂ * n)) * this
      rw [h2, AddChar.map_zero_eq_one, one_mul]
    · rw [mul_zero]

theorem word_orthonormal (k k' : ZMod n) :
    star (word r₁ r₂ k) ⬝ᵥ word r₁ r₂ k' = if k = k' then 1 else 0 := by
  have hs : (∑ t : ZMod (r₁ * r₂ * n), if red r₁ r₂ n t = (r₁ * k.val : ℕ) ∧ k = k' then
      ((Real.sqrt r₂)⁻¹ : ℂ) * (Real.sqrt r₂ : ℂ)⁻¹ else 0) = if k = k' then 1 else 0 := by
    by_cases h : k = k'
    · simp only [h, and_true, ite_true]
      rw [← Finset.sum_filter, Finset.sum_const, card_red_eq, nsmul_eq_mul, ← mul_inv,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne r₂))]
    · simp [h]
  rw [← hs, dotProduct, ← (Equiv.funUnique Unit (ZMod (r₁ * r₂ * n))).symm.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  change star (word r₁ r₂ k fun _ => t) * word r₁ r₂ k' (fun _ => t) = _
  rw [word, word]
  by_cases h : red r₁ r₂ n t = (r₁ * k.val : ℕ)
  · by_cases h' : k = k'
    · subst h'
      rw [ite_eq_left h, ite_eq_left ⟨h, rfl⟩, star_inv₀]
      simp
    · have h2 : red r₁ r₂ n t ≠ (r₁ * k'.val : ℕ) := fun h2 =>
        h' (mul_val_injective (h.symm.trans h2))
      rw [ite_eq_right h2, mul_zero, ite_eq_right fun h3 => h' h3.2]
  · rw [ite_eq_right h, star_zero, zero_mul, ite_eq_right fun h3 => h h3.1]

/-- The code is spanned by the `n` codewords. -/
theorem span_word : Submodule.span ℂ (Set.range (word r₁ r₂ : ZMod n → _)) = code r₁ r₂ n := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun ψ hψ => ?_
  · rintro _ ⟨k, rfl⟩
    exact word_mem_code k
  · have h : ψ = ∑ k : ZMod n, ((Real.sqrt r₂ : ℂ) *
        ψ fun _ => ((r₁ * k.val : ℕ) : ZMod (r₁ * r₂ * n))) • word r₁ r₂ k := by
      refine ext_unit fun t => ?_
      have hr : (Real.sqrt r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
        (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (NeZero.pos r₂)))
      rw [Finset.sum_apply]
      by_cases ht : ∃ k : ZMod n, red r₁ r₂ n t = (r₁ * k.val : ℕ)
      · obtain ⟨k, hk⟩ := ht
        rw [Finset.sum_eq_single k]
        · rw [Pi.smul_apply, word, ite_eq_left hk, smul_eq_mul, mul_right_comm,
            mul_inv_cancel₀ hr, one_mul]
          exact apply_eq_of_red_eq hψ (hk.trans (map_natCast _ _).symm)
        · intro k' _ hk'
          rw [Pi.smul_apply, word, ite_eq_right, smul_zero]
          exact fun h => hk' (mul_val_injective (h.symm.trans hk))
        · simp
      · have h0 : ψ (fun _ => t) = 0 := by
          by_contra h0
          exact ht (exists_red_eq_of_ne_zero hψ h0)
        rw [h0, Finset.sum_eq_zero]
        intro k _
        rw [Pi.smul_apply, word, ite_eq_right fun h => ht ⟨k, h⟩, smul_zero]
    rw [h]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The code has `n` levels (arXiv:quant-ph/0008040v3, §II). -/
theorem finrank_code : Module.finrank ℂ (code r₁ r₂ n) = n := by
  rw [← span_word, finrank_span_eq_card, ZMod.card]
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have h := congrArg (star (word r₁ r₂ k) ⬝ᵥ ·) hg
  simpa [dotProduct_sum, word_orthonormal] using h

/-! ### Logical operators -/

/-- The logical operator `X̄ = X^{r₁}` adds one to the encoded label
(arXiv:quant-ph/0008040v3, eq. (13)). -/
theorem logicalX_word (k : ZMod n) :
    pauli (r₁ * r₂ * n) r₁ 0 *ᵥ word r₁ r₂ k = word r₁ r₂ (k + 1) := by
  refine ext_unit fun t => ?_
  rw [pauli_mulVec_apply, Int.cast_zero, zero_mul, AddChar.map_zero_eq_one, one_mul, word, word,
    map_sub, map_intCast]
  have h : ((r₁ * (k + 1).val : ℕ) : ZMod (r₁ * n)) = (r₁ * k.val : ℕ) + (r₁ : ℤ) := by
    have := natCast_mul_val (r₁ := r₁) (n := n) (k.val + 1)
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at this
    rw [this]
    push_cast
    ring
  simp only [h, sub_eq_iff_eq_add]

/-- The logical operator `Z̄ = Z^{r₂}` multiplies the encoded label `k` by `ω^(r₁ r₂ k)`, where
`ω^(r₁ r₂) = exp (2πi/n)` (arXiv:quant-ph/0008040v3, eqs. (13), (14)). -/
theorem logicalZ_word (k : ZMod n) :
    pauli (r₁ * r₂ * n) 0 r₂ *ᵥ word r₁ r₂ k =
      Complex.exp (2 * Real.pi * Complex.I * k.val / n) • word r₁ r₂ k := by
  refine ext_unit fun t => ?_
  rw [pauli_mulVec_apply, Int.cast_zero, sub_zero, Pi.smul_apply, smul_eq_mul, word]
  split_ifs with h
  · congr 1
    rw [red, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_natCast_iff] at h
    have h1 : ((r₂ * t.val : ℕ) : ZMod (r₁ * r₂ * n)) = (r₂ * (r₁ * k.val) : ℕ) := by
      rw [ZMod.natCast_eq_natCast_iff]
      have := h.mul_left' r₂
      rwa [← mul_assoc, mul_comm r₂] at this
    have h2 : ((r₂ : ℤ) : ZMod (r₁ * r₂ * n)) * t = ((r₂ * (r₁ * k.val) : ℕ) : ℤ) := by
      rw [Int.cast_natCast, Int.cast_natCast, ← h1, Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [h2, QuditPauli.phaseChar, ZMod.stdAddChar_coe]
    congr 1
    have h3 : (r₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r₁)
    have h4 : (r₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r₂)
    have h5 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    push_cast
    field_simp
  · rw [mul_zero, mul_zero]

end Code

/-! ### Encoded Clifford gates -/

section Clifford

/-- **An encoded Clifford gate that is not a Clifford gate of the qudit.** For `r₁ = 2`, `r₂ = 1`,
`n = 2` no unitary that takes Pauli operators to multiples of Pauli operators takes the logical
`X̄ = X²` to a multiple of the logical `Z̄ = Z` on the code. The source
(arXiv:quant-ph/0008040v3, §IX) says that every encoded Clifford gate is also a Clifford gate of the
qudit. -/
theorem not_exists_clifford_fourier :
    ¬ ∃ U : Matrix (Unit → ZMod (2 * 1 * 2)) (Unit → ZMod (2 * 1 * 2)) ℂ, Uᴴ * U = 1 ∧
      (∀ a b : ℤ, ∃ (c : ℂ) (a' b' : ℤ),
        U * pauli (2 * 1 * 2) a b * Uᴴ = c • pauli (2 * 1 * 2) a' b') ∧
      ∃ c : ℂ, ∀ ψ ∈ code 2 1 2,
        (U * pauli (2 * 1 * 2) 2 0 * Uᴴ) *ᵥ ψ = c • (pauli (2 * 1 * 2) 0 1 *ᵥ ψ) := by
  rintro ⟨U, hU, hC, c, h⟩
  obtain ⟨c₁, a, b, h1⟩ := hC 1 0
  -- the image of `X²` is the square of the image of `X`
  have h2 : U * pauli (2 * 1 * 2) 2 0 * Uᴴ =
      (c₁ * c₁ * QuditPauli.phaseChar (2 * 1 * 2) (b * a)) • pauli (2 * 1 * 2) (a + a) (b + b) := by
    have h3 : pauli (2 * 1 * 2) 2 0 = pauli (2 * 1 * 2) 1 0 * pauli (2 * 1 * 2) 1 0 := by
      rw [pauli_mul]; simp
    calc U * pauli (2 * 1 * 2) 2 0 * Uᴴ
        = (U * pauli (2 * 1 * 2) 1 0 * Uᴴ) * (U * pauli (2 * 1 * 2) 1 0 * Uᴴ) := by
          rw [h3]
          calc _ = U * pauli (2 * 1 * 2) 1 0 * 1 * pauli (2 * 1 * 2) 1 0 * Uᴴ := by
                rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by rw [← hU]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, smul_mul_smul_comm, pauli_mul, smul_smul]
  set K := c₁ * c₁ * QuditPauli.phaseChar (2 * 1 * 2) (b * a) with hK
  have h4 : ∀ (k : ZMod 2) (t : ZMod (2 * 1 * 2)),
      K * (QuditPauli.phaseChar (2 * 1 * 2) ((b + b : ℤ) * (t - (a + a : ℤ))) *
        word 2 1 k fun _ => t - (a + a : ℤ)) =
      c * (QuditPauli.phaseChar (2 * 1 * 2) t * word 2 1 k fun _ => t) := by
    intro k t
    have := congrFun (h _ (word_mem_code k)) fun _ => t
    rw [h2, smul_mulVec, Pi.smul_apply, Pi.smul_apply, pauli_mulVec_apply, pauli_mulVec_apply,
      Int.cast_one, Int.cast_zero, one_mul, sub_zero] at this
    exact this
  have hw : ∀ (k : ZMod 2) (t : ZMod (2 * 1 * 2)), (word 2 1 k fun _ => t) =
      if t = (2 * k.val : ℕ) then 1 else 0 := by
    intro k t
    have h5 : red 2 1 2 t = (2 * k.val : ℕ) ↔ t = (2 * k.val : ℕ) := by
      revert k t; decide
    rw [word]
    simp only [h5, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, inv_one]
  simp only [hw] at h4
  have hK0 : K = 0 := by
    have h5 : ((a + a : ℤ) : ZMod (2 * 1 * 2)) = 0 ∨ ((a + a : ℤ) : ZMod (2 * 1 * 2)) = 2 := by
      rw [Int.cast_add]
      generalize (a : ZMod (2 * 1 * 2)) = x
      revert x; decide
    have h6 : ∀ x : ℤ, ((x + x : ℤ) : ZMod (2 * 1 * 2)) * 2 = 0 := by
      intro x
      rw [Int.cast_add]
      generalize (x : ZMod (2 * 1 * 2)) = x
      revert x; decide
    rcases h5 with h5 | h5
    · have h7 := h4 0 0
      have h8 := h4 1 2
      rw [h5, sub_zero] at h7 h8
      rw [h6] at h8
      have e1 : (0 : ZMod (2 * 1 * 2)) = (2 * (0 : ZMod 2).val : ℕ) := by decide
      have e2 : (2 : ZMod (2 * 1 * 2)) = (2 * (1 : ZMod 2).val : ℕ) := by decide
      rw [ite_eq_left e1, mul_zero, AddChar.map_zero_eq_one, mul_one, mul_one, mul_one] at h7
      rw [ite_eq_left e2, AddChar.map_zero_eq_one, mul_one, mul_one, mul_one, h7] at h8
      have h9 : QuditPauli.phaseChar (2 * 1 * 2) 2 ≠ 1 := by
        intro h9
        rw [← AddChar.map_zero_eq_one (QuditPauli.phaseChar (2 * 1 * 2))] at h9
        exact absurd (QuditPauli.phaseChar_injective _ h9) (by decide)
      rw [h7]
      by_contra hc
      exact h9 (mul_left_cancel₀ hc (h8.symm.trans (mul_one c).symm))
    · have h7 := h4 0 2
      have e1 : (0 : ZMod (2 * 1 * 2)) = (2 * (0 : ZMod 2).val : ℕ) := by decide
      have e2 : (2 : ZMod (2 * 1 * 2)) ≠ (2 * (0 : ZMod 2).val : ℕ) := by decide
      rwa [h5, sub_self, ite_eq_left e1, ite_eq_right e2, mul_zero, mul_zero, mul_zero,
        AddChar.map_zero_eq_one, mul_one, mul_one] at h7
  -- so the image of `X²` is zero, but `X²` is unitary
  rw [hK0, zero_smul] at h2
  have h5 : pauli (2 * 1 * 2) 2 0 = 0 := by
    calc pauli (2 * 1 * 2) 2 0 = Uᴴ * U * pauli (2 * 1 * 2) 2 0 * (Uᴴ * U) := by
          rw [hU, Matrix.one_mul, Matrix.mul_one]
      _ = Uᴴ * (U * pauli (2 * 1 * 2) 2 0 * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h2, Matrix.mul_zero, Matrix.zero_mul]
  have h6 := conjTranspose_pauli_mul_self (d := 2 * 1 * 2) 2 0
  rw [h5, Matrix.mul_zero] at h6
  exact zero_ne_one h6

/-! ### Perfectness characterization: `r₁` and `r₂` odd -/

section Perfectness

/-- The finite set of integers `a` satisfying `2 * |a| < r`. -/
def shiftRange (r : ℕ) : Finset ℤ :=
  (Finset.Ioo (-(r : ℤ)) r).filter fun a => 2 * |a| < r

/-- The finite set of integer shift pairs `(a, b)` corrected by `code r₁ r₂ n`:
`|a| < r₁ / 2` and `|b| < r₂ / 2`. -/
def correctableShifts (r₁ r₂ : ℕ) : Finset (ℤ × ℤ) :=
  shiftRange r₁ ×ˢ shiftRange r₂

theorem mem_shiftRange {r : ℕ} {a : ℤ} : a ∈ shiftRange r ↔ 2 * |a| < r := by
  simp only [shiftRange, Finset.mem_filter, Finset.mem_Ioo, and_iff_right_iff_imp]
  intro h
  have h1 : -|a| ≤ a := neg_abs_le a
  have h2 : a ≤ |a| := le_abs_self a
  have h3 : 0 ≤ |a| := abs_nonneg a
  constructor <;> linarith

theorem mem_correctableShifts {r₁ r₂ : ℕ} {p : ℤ × ℤ} :
    p ∈ correctableShifts r₁ r₂ ↔ 2 * |p.1| < r₁ ∧ 2 * |p.2| < r₂ := by
  simp only [correctableShifts, Finset.mem_product, mem_shiftRange]

theorem card_shiftRange_odd {k : ℕ} : (shiftRange (2 * k + 1)).card = 2 * k + 1 := by
  have heq : shiftRange (2 * k + 1) = Finset.Icc (-(k : ℤ)) k := by
    ext a
    rw [mem_shiftRange, Finset.mem_Icc]
    have h := abs_le (a := a) (b := (k : ℤ))
    constructor
    · intro ha
      have : |a| ≤ k := by omega
      exact h.1 this
    · intro ha
      have : |a| ≤ k := h.2 ha
      omega
  rw [heq, Int.card_Icc]
  omega

theorem card_shiftRange_even {k : ℕ} (hk : 1 ≤ k) : (shiftRange (2 * k)).card = 2 * k - 1 := by
  have heq : shiftRange (2 * k) = Finset.Icc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ) := by
    ext a
    rw [mem_shiftRange, Finset.mem_Icc]
    have h := abs_le (a := a) (b := ((k - 1 : ℕ) : ℤ))
    constructor
    · intro ha
      have : |a| ≤ ((k - 1 : ℕ) : ℤ) := by omega
      exact h.1 this
    · intro ha
      have : |a| ≤ ((k - 1 : ℕ) : ℤ) := h.2 ha
      omega
  rw [heq, Int.card_Icc]
  omega

theorem card_shiftRange_le (r : ℕ) : (shiftRange r).card ≤ r := by
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : shiftRange (0 + 0) = ∅ := by
        ext a; simp only [mem_shiftRange, add_zero, Nat.cast_zero, Finset.notMem_empty, iff_false]
        have := abs_nonneg a; linarith
      rw [this]; simp
    · rw [← two_mul, card_shiftRange_even hk]; omega
  · rw [card_shiftRange_odd]

/-- **Perfectness characterization** (Gottesman–Kitaev–Preskill, arXiv:quant-ph/0008040v3, §II;
`docs/paper-gaps/gkp01_corrections.tex`): for `r₁, r₂ ≥ 1`, the number of correctable shifts
`|a| < r₁ / 2, |b| < r₂ / 2` equals `r₁ * r₂` (the number of syndromes, making the code perfect)
if and only if both `r₁` and `r₂` are odd. -/
theorem card_correctableShifts_eq_iff {r₁ r₂ : ℕ} [NeZero r₁] [NeZero r₂] :
    (correctableShifts r₁ r₂).card = r₁ * r₂ ↔ Odd r₁ ∧ Odd r₂ := by
  rw [correctableShifts, Finset.card_product]
  have hr₁ : 0 < r₁ := NeZero.pos r₁
  have hr₂ : 0 < r₂ := NeZero.pos r₂
  constructor
  · intro h
    have h1 := card_shiftRange_le r₁
    have h2 := card_shiftRange_le r₂
    have heq1 : (shiftRange r₁).card = r₁ := by
      by_contra hne
      have hlt : (shiftRange r₁).card < r₁ := lt_of_le_of_ne h1 hne
      rcases Nat.eq_zero_or_pos (shiftRange r₂).card with h0 | hpos
      · rw [h0, mul_zero] at h; exact absurd h.symm (Nat.mul_pos hr₁ hr₂).ne'
      · have hlt' : (shiftRange r₁).card * (shiftRange r₂).card < r₁ * (shiftRange r₂).card :=
          Nat.mul_lt_mul_of_pos_right hlt hpos
        have hle' : r₁ * (shiftRange r₂).card ≤ r₁ * r₂ := Nat.mul_le_mul_left r₁ h2
        omega
    have heq2 : (shiftRange r₂).card = r₂ := by
      rw [heq1] at h
      exact Nat.eq_of_mul_eq_mul_left hr₁ h
    have hodd : ∀ r : ℕ, 0 < r → (shiftRange r).card = r → Odd r := by
      intro r hr hcard
      rcases Nat.even_or_odd r with ⟨k, rfl⟩ | hodd
      · have hk : 1 ≤ k := by omega
        rw [← two_mul, card_shiftRange_even hk] at hcard
        omega
      · exact hodd
    exact ⟨hodd r₁ hr₁ heq1, hodd r₂ hr₂ heq2⟩
  · rintro ⟨⟨k₁, rfl⟩, ⟨k₂, rfl⟩⟩
    rw [card_shiftRange_odd, card_shiftRange_odd]

end Perfectness

/-! ### Encoded Clifford gates for equal shift parameters `r₁ = r₂` -/

section EqualShiftClifford

variable {d : ℕ} [NeZero d]

/-- Character orthogonality on `ZMod d`: `∑ k : ZMod d, ω^(k * c) = d` if `c = 0` and `0`
otherwise. -/
private theorem sum_phaseChar_mul (c : ZMod d) :
    ∑ k : ZMod d, QuditPauli.phaseChar d (k * c) = if c = 0 then (d : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp only [mul_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, ↓reduceIte]
  · rw [ite_eq_right hc]
    set S : ℂ := ∑ k : ZMod d, QuditPauli.phaseChar d (k * c) with hSdef
    have hshift : QuditPauli.phaseChar d c * S = S := by
      rw [hSdef, Finset.mul_sum]
      calc ∑ k : ZMod d, QuditPauli.phaseChar d c * QuditPauli.phaseChar d (k * c)
          = ∑ k : ZMod d, QuditPauli.phaseChar d ((k + 1) * c) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← AddChar.map_add_eq_mul]; congr 1; ring
        _ = ∑ k : ZMod d, QuditPauli.phaseChar d (k * c) :=
            Equiv.sum_comp (Equiv.addRight (1 : ZMod d))
              (fun k => QuditPauli.phaseChar d (k * c))
    have hne : QuditPauli.phaseChar d c ≠ 1 := by
      intro h1
      rw [← AddChar.map_zero_eq_one (QuditPauli.phaseChar d)] at h1
      exact hc (QuditPauli.phaseChar_injective d h1)
    have h0 : (QuditPauli.phaseChar d c - 1) * S = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne)

/-- The discrete Fourier transform gate `F_d` on one qudit of dimension `d`:
`(F_d)_{t, s} = d^(-1/2) ω^(t s)` (arXiv:quant-ph/0008040v3, §II & §IX). -/
noncomputable def fourierMat (d : ℕ) [NeZero d] :
    Matrix (Unit → ZMod d) (Unit → ZMod d) ℂ :=
  fun t s => ((Real.sqrt d : ℂ)⁻¹) * QuditPauli.phaseChar d (t () * s ())

/-- `F_d` is unitary. -/
theorem conjTranspose_fourierMat_mul_self : (fourierMat d)ᴴ * fourierMat d = 1 := by
  ext t s
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hsq : ((Real.sqrt d : ℂ)⁻¹) * ((Real.sqrt d : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d),
      Complex.ofReal_natCast]
  rw [Matrix.mul_apply, Matrix.one_apply,
    ← (Equiv.funUnique Unit (ZMod d)).symm.sum_comp]
  simp only [Matrix.conjTranspose_apply, fourierMat, star_mul', star_inv₀, Complex.star_def,
    Complex.conj_ofReal]
  have hterm : ∀ k : ZMod d,
      (Real.sqrt d : ℂ)⁻¹ *
        (starRingEnd ℂ)
          (QuditPauli.phaseChar d (((Equiv.funUnique Unit (ZMod d)).symm k) () * t ())) *
        ((Real.sqrt d : ℂ)⁻¹ *
          QuditPauli.phaseChar d (((Equiv.funUnique Unit (ZMod d)).symm k) () * s ())) =
      (d : ℂ)⁻¹ * QuditPauli.phaseChar d (k * (s () - t ())) := fun k => by
    have hk : ((Equiv.funUnique Unit (ZMod d)).symm k) () = k := by simp
    rw [hk]
    have hc : (starRingEnd ℂ) (QuditPauli.phaseChar d (k * t ())) *
        QuditPauli.phaseChar d (k * s ()) =
        QuditPauli.phaseChar d (k * (s () - t ())) := by
      have h := star_phaseChar_mul (d := d) (k * t ()) (k * s ())
      simpa [mul_sub] using h
    calc (Real.sqrt d : ℂ)⁻¹ * (starRingEnd ℂ) (QuditPauli.phaseChar d (k * t ())) *
          ((Real.sqrt d : ℂ)⁻¹ * QuditPauli.phaseChar d (k * s ()))
        = ((Real.sqrt d : ℂ)⁻¹ * (Real.sqrt d : ℂ)⁻¹) *
            ((starRingEnd ℂ) (QuditPauli.phaseChar d (k * t ())) *
              QuditPauli.phaseChar d (k * s ())) := by ring
      _ = (d : ℂ)⁻¹ * QuditPauli.phaseChar d (k * (s () - t ())) := by rw [hsq, hc]
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum, sum_phaseChar_mul]
  have heq : s () - t () = 0 ↔ t = s := by
    rw [sub_eq_zero]
    constructor
    · intro h; funext u; cases u; exact h.symm
    · intro h; exact congrFun h.symm ()
  split_ifs with h1 h2 h2
  · exact inv_mul_cancel₀ hd
  · exact absurd (heq.1 h1) h2
  · exact absurd (heq.2 h2) h1
  · rw [mul_zero]

theorem fourierMat_mul_conjTranspose : fourierMat d * (fourierMat d)ᴴ = 1 :=
  mul_eq_one_comm.1 conjTranspose_fourierMat_mul_self

/-- **Clifford action of the qudit Fourier gate**: `F_d (X^a Z^b) F_d† = ω^(-a b) X^(-b) Z^a`. -/
theorem fourierMat_conj_pauli (a b : ℤ) :
    fourierMat d * pauli d a b * (fourierMat d)ᴴ =
      QuditPauli.phaseChar d (-(a * b : ℤ)) • pauli d (-b) a := by
  have hmul : fourierMat d * pauli d a b =
      QuditPauli.phaseChar d (-(a * b : ℤ)) • (pauli d (-b) a * fourierMat d) := by
    ext t s
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (fun _ => s () + (a : ZMod d))]
    · rw [Finset.sum_eq_single (fun _ => t () - ((-b : ℤ) : ZMod d))]
      · simp only [pauli, QuditPauli.toMatrix_apply, fourierMat]
        rw [ite_eq_left (by funext u; cases u; rfl),
          ite_eq_left (by funext u; cases u; simp)]
        simp only [dotProduct, Fintype.sum_unique, AddChar.map_zero_eq_one, one_mul]
        calc (Real.sqrt d : ℂ)⁻¹ * QuditPauli.phaseChar d (t () * (s () + (a : ZMod d))) *
              QuditPauli.phaseChar d ((b : ZMod d) * s ())
            = (Real.sqrt d : ℂ)⁻¹ *
                QuditPauli.phaseChar d (t () * (s () + (a : ZMod d)) + (b : ZMod d) * s ()) := by
              rw [mul_assoc, ← AddChar.map_add_eq_mul]
          _ = (Real.sqrt d : ℂ)⁻¹ *
                QuditPauli.phaseChar d (-((a * b : ℤ) : ZMod d) +
                  ((a : ZMod d) * (t () - ((-b : ℤ) : ZMod d)) +
                    (t () - ((-b : ℤ) : ZMod d)) * s ())) := by
              congr 2; push_cast; ring
          _ = QuditPauli.phaseChar d (-((a * b : ℤ) : ZMod d)) *
                (QuditPauli.phaseChar d ((a : ZMod d) * (t () - ((-b : ℤ) : ZMod d))) *
                  ((Real.sqrt d : ℂ)⁻¹ *
                    QuditPauli.phaseChar d ((t () - ((-b : ℤ) : ZMod d)) * s ()))) := by
              rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]; ring
      · intro k _ hk
        rw [pauli, QuditPauli.toMatrix_apply, ite_eq_right, zero_mul]
        intro h
        refine hk (funext fun u => ?_)
        have := congrFun h u
        simp only [Pi.add_apply] at this
        cases u; rw [this, add_sub_cancel_right]
      · simp
    · intro k _ hk
      rw [pauli, QuditPauli.toMatrix_apply, ite_eq_right, mul_zero]
      intro h
      refine hk (funext fun u => ?_)
      have := congrFun h u
      simp only [Pi.add_apply] at this
      cases u; exact this
    · simp
  calc fourierMat d * pauli d a b * (fourierMat d)ᴴ
      = QuditPauli.phaseChar d (-(a * b : ℤ)) •
          (pauli d (-b) a * (fourierMat d * (fourierMat d)ᴴ)) := by
        rw [hmul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = QuditPauli.phaseChar d (-(a * b : ℤ)) • pauli d (-b) a := by
        rw [fourierMat_mul_conjTranspose, Matrix.mul_one]

/-- **Encoded Fourier gate when `r₁ = r₂ = r`** (positive counterpart to
`not_exists_clifford_fourier`; Gottesman–Kitaev–Preskill §IX,
`docs/paper-gaps/gkp01_corrections.tex`): the qudit Fourier unitary `F_{r² n}` preserves
`code r r n`, maps `X̄ = X^r` to `Z̄ = Z^r`, and maps `Z̄ = Z^r` to `X̄⁻¹ = X^(-r)`. -/
theorem fourierMat_mem_code {r n : ℕ} [NeZero r] [NeZero n] {ψ : (Unit → ZMod (r * r * n)) → ℂ}
    (hψ : ψ ∈ code r r n) : fourierMat (r * r * n) *ᵥ ψ ∈ code r r n := by
  have hX := (mem_code.1 hψ).1
  have hZ := (mem_code.1 hψ).2
  have hF1 : pauli (r * r * n) (r * n) 0 * fourierMat (r * r * n) =
      fourierMat (r * r * n) * pauli (r * r * n) 0 (-(r * n : ℤ)) := by
    have hc := fourierMat_conj_pauli (d := r * r * n) 0 (-(r * n : ℤ))
    simp only [zero_mul, neg_zero, Int.cast_zero, AddChar.map_zero_eq_one, one_smul, neg_neg] at hc
    calc pauli (r * r * n) (r * n) 0 * fourierMat (r * r * n)
        = (fourierMat (r * r * n) * pauli (r * r * n) 0 (-(r * n : ℤ)) *
            (fourierMat (r * r * n))ᴴ) * fourierMat (r * r * n) := by rw [hc]
      _ = fourierMat (r * r * n) * pauli (r * r * n) 0 (-(r * n : ℤ)) := by
          rw [Matrix.mul_assoc, conjTranspose_fourierMat_mul_self, Matrix.mul_one]
  have hZinv : pauli (r * r * n) 0 (-(r * n : ℤ)) *ᵥ ψ = ψ := by
    have hmul : pauli (r * r * n) 0 (-(r * n : ℤ)) * pauli (r * r * n) 0 (r * n) = 1 := by
      rw [pauli_mul, Int.cast_zero, mul_zero, AddChar.map_zero_eq_one, one_smul, add_zero,
        neg_add_cancel]
      exact ext_of_mulVec_single fun s => ext_unit fun t => by
        rw [pauli_mulVec_apply, Matrix.one_mulVec]; simp
    calc pauli (r * r * n) 0 (-(r * n : ℤ)) *ᵥ ψ
        = (pauli (r * r * n) 0 (-(r * n : ℤ)) * pauli (r * r * n) 0 (r * n)) *ᵥ ψ := by
          rw [← mulVec_mulVec, hZ]
      _ = ψ := by rw [hmul, Matrix.one_mulVec]
  have hF2 : pauli (r * r * n) 0 (r * n) * fourierMat (r * r * n) =
      fourierMat (r * r * n) * pauli (r * r * n) (r * n) 0 := by
    have hc := fourierMat_conj_pauli (d := r * r * n) (r * n) 0
    simp only [mul_zero, neg_zero, Int.cast_zero, AddChar.map_zero_eq_one, one_smul] at hc
    calc pauli (r * r * n) 0 (r * n) * fourierMat (r * r * n)
        = (fourierMat (r * r * n) * pauli (r * r * n) (r * n) 0 *
            (fourierMat (r * r * n))ᴴ) * fourierMat (r * r * n) := by rw [hc]
      _ = fourierMat (r * r * n) * pauli (r * r * n) (r * n) 0 := by
          rw [Matrix.mul_assoc, conjTranspose_fourierMat_mul_self, Matrix.mul_one]
  exact mem_code.2 ⟨by rw [mulVec_mulVec, hF1, ← mulVec_mulVec, hZinv],
    by rw [mulVec_mulVec, hF2, ← mulVec_mulVec, hX]⟩

/-- **Existence of the encoded Fourier Clifford gate when `r₁ = r₂ = r`** (direct positive twin
of `not_exists_clifford_fourier`): `F_{r² n}` is a qudit Clifford unitary preserving `code r r n`
and conjugating `X̄ = X^r` to `Z̄ = Z^r` and `Z̄ = Z^r` to `X̄⁻¹ = X^(-r)`. -/
theorem exists_clifford_fourier_equal (r n : ℕ) [NeZero r] [NeZero n] :
    ∃ U : Matrix (Unit → ZMod (r * r * n)) (Unit → ZMod (r * r * n)) ℂ,
      Uᴴ * U = 1 ∧
      (∀ a b : ℤ, ∃ (c : ℂ) (a' b' : ℤ),
        U * pauli (r * r * n) a b * Uᴴ = c • pauli (r * r * n) a' b') ∧
      (∀ ψ ∈ code r r n, U *ᵥ ψ ∈ code r r n) ∧
      (U * pauli (r * r * n) r 0 * Uᴴ = pauli (r * r * n) 0 r) ∧
      (U * pauli (r * r * n) 0 r * Uᴴ = pauli (r * r * n) (-r) 0) := by
  refine ⟨fourierMat (r * r * n), conjTranspose_fourierMat_mul_self,
    fun a b => ⟨QuditPauli.phaseChar (r * r * n) (-(a * b : ℤ)), -b, a,
      fourierMat_conj_pauli a b⟩,
    fun _ hψ => fourierMat_mem_code hψ, ?_, ?_⟩
  · simpa using fourierMat_conj_pauli (d := r * r * n) r 0
  · simpa using fourierMat_conj_pauli (d := r * r * n) 0 r

/-- Half-angle phase `exp (π i k / d)` used to define the qudit phase gate `S_d` uniformly for
even and odd dimensions `d`. -/
noncomputable def quadPhase (d : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * k / d)

private theorem quadPhase_add (d : ℕ) (k l : ℤ) :
    quadPhase d (k + l) = quadPhase d k * quadPhase d l := by
  rw [quadPhase, quadPhase, quadPhase, ← Complex.exp_add]
  congr 1; push_cast; ring

private theorem quadPhase_two_mul (d : ℕ) [NeZero d] (k : ℤ) :
    quadPhase d (2 * k) = QuditPauli.phaseChar d k := by
  have h1 : QuditPauli.phaseChar d (k : ZMod d) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / d) := by
    have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
    have hmod : (k : ℤ) = ((k : ZMod d).val : ℤ) + (k / (d : ℤ)) * (d : ℤ) := by
      have hdiv := Int.emod_add_mul_ediv k (d : ℤ)
      have hval : ((k : ZMod d).val : ℤ) = k % (d : ℤ) := by
        rw [ZMod.val_intCast]
      linarith
    rw [QuditPauli.phaseChar_apply]
    have hexp : 2 * Real.pi * Complex.I * (k : ℂ) / d =
        2 * Real.pi * Complex.I * ((k : ZMod d).val : ℂ) / d +
          (k / (d : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
      have hmodC : (k : ℂ) = ((k : ZMod d).val : ℂ) + (k / (d : ℤ) : ℤ) * (d : ℂ) := by
        exact_mod_cast hmod
      rw [hmodC]
      field_simp
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [h1, quadPhase]
  congr 1; push_cast; ring

private theorem quadPhase_two_mul_mul_d (d : ℕ) [NeZero d] (m : ℤ) :
    quadPhase d (2 * m * d) = 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [quadPhase]
  have h : Real.pi * Complex.I * ((2 * m * (d : ℤ) : ℤ) : ℂ) / d =
      m * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private theorem quadPhase_zmod_wellDef (d : ℕ) [NeZero d] (k : ℤ) :
    quadPhase d (((k : ZMod d).val : ℤ) * (((k : ZMod d).val : ℤ) + d)) =
      quadPhase d (k * (k + d)) := by
  have hdv : (d : ℤ) ∣ k - ((k : ZMod d).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨m, hm⟩ := hdv
  have hk : k = ((k : ZMod d).val : ℤ) + m * d := by linarith
  have heven : 2 ∣ m * (m + 1) := Int.even_mul_succ_self m |>.two_dvd
  obtain ⟨q, hq⟩ := heven
  have hdiff : k * (k + d) =
      ((k : ZMod d).val : ℤ) * (((k : ZMod d).val : ℤ) + d) +
        2 * (m * ((k : ZMod d).val : ℤ) + q * d) * d := by
    set v : ℤ := ((k : ZMod d).val : ℤ)
    calc k * (k + d) = (v + m * d) * (v + m * d + d) := by rw [hk]
      _ = v * (v + d) + 2 * m * v * d + (m * (m + 1)) * (d * d) := by ring
      _ = v * (v + d) + 2 * m * v * d + (2 * q) * (d * d) := by rw [hq]
      _ = v * (v + d) + 2 * (m * v + q * d) * d := by ring
  rw [hdiff, quadPhase_add, quadPhase_two_mul_mul_d, mul_one]

/-- The diagonal qudit phase gate `S_d = diag_j exp(π i j (j + d) / d)` on dimension `d`
(valid for both even and odd `d`). -/
noncomputable def phaseMat (d : ℕ) [NeZero d] :
    Matrix (Unit → ZMod d) (Unit → ZMod d) ℂ :=
  Matrix.diagonal fun s => quadPhase d (((s ()).val : ℤ) * (((s ()).val : ℤ) + d))

theorem conjTranspose_phaseMat_mul_self : (phaseMat d)ᴴ * phaseMat d = 1 := by
  rw [phaseMat, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext s
  simp only [Pi.star_apply, Complex.star_def, quadPhase, ← Complex.exp_conj, map_div₀, map_mul,
    Complex.conj_ofReal, Complex.conj_I, map_intCast, map_natCast, ← Complex.exp_add]
  set x : ℂ := (((((s ()).val : ℤ) * (((s ()).val : ℤ) + d) : ℤ)) : ℂ)
  have h0 : Real.pi * -Complex.I * x / d + Real.pi * Complex.I * x / d = 0 := by ring
  rw [h0, Complex.exp_zero]

theorem phaseMat_mul_conjTranspose : phaseMat d * (phaseMat d)ᴴ = 1 :=
  mul_eq_one_comm.1 conjTranspose_phaseMat_mul_self

/-- **Clifford action of the qudit phase gate**:
`S_d (X^a Z^b) S_d† = exp(π i a (a + d) / d) X^a Z^(b + a)`. -/
theorem phaseMat_conj_pauli (a b : ℤ) :
    phaseMat d * pauli d a b * (phaseMat d)ᴴ =
      quadPhase d (a * (a + d)) • pauli d a (b + a) := by
  have hmul : phaseMat d * pauli d a b =
      quadPhase d (a * (a + d)) • (pauli d a (b + a) * phaseMat d) := by
    refine ext_of_mulVec_single fun s => ext_unit fun t => ?_
    rw [← mulVec_mulVec, Matrix.smul_mulVec, Pi.smul_apply, ← mulVec_mulVec,
      phaseMat, Matrix.mulVec_diagonal, pauli_mulVec_apply, pauli_mulVec_apply,
      Matrix.mulVec_diagonal, smul_eq_mul]
    set k : ℤ := (t.val : ℤ)
    have ht : (k : ZMod d) = t := by simp [k]
    have hta : ((k - a : ℤ) : ZMod d) = t - (a : ZMod d) := by push_cast; rw [ht]
    have hq1 : quadPhase d (((t.val : ℤ)) * ((t.val : ℤ) + d)) = quadPhase d (k * (k + d)) := rfl
    have hq2 : quadPhase d (((t - (a : ZMod d)).val : ℤ) * (((t - (a : ZMod d)).val : ℤ) + d)) =
        quadPhase d ((k - a) * (k - a + d)) := by
      rw [← hta, quadPhase_zmod_wellDef]
    rw [hq1, hq2]
    have hident : k * (k + d) = a * (a + d) + 2 * (a * (k - a)) + (k - a) * (k - a + d) := by ring
    rw [hident, quadPhase_add, quadPhase_add, quadPhase_two_mul]
    have hcast : (((a * (k - a) : ℤ) : ZMod d)) = (a : ZMod d) * (t - (a : ZMod d)) := by
      push_cast; rw [ht]
    rw [hcast]
    have hph : QuditPauli.phaseChar d (((b + a : ℤ) : ZMod d) * (t - (a : ZMod d))) =
        QuditPauli.phaseChar d ((b : ZMod d) * (t - (a : ZMod d))) *
          QuditPauli.phaseChar d ((a : ZMod d) * (t - (a : ZMod d))) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; push_cast; ring
    rw [hph]
    ring
  calc phaseMat d * pauli d a b * (phaseMat d)ᴴ
      = quadPhase d (a * (a + d)) • (pauli d a (b + a) * (phaseMat d * (phaseMat d)ᴴ)) := by
        rw [hmul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = quadPhase d (a * (a + d)) • pauli d a (b + a) := by
        rw [phaseMat_mul_conjTranspose, Matrix.mul_one]

/-- The Pauli-corrected qudit phase gate `Z^c S_{r² n}` on `code r r n`, where `c = r / 2` when
`r` is even and `n` is odd, and `c = 0` otherwise. -/
noncomputable def encodedPhaseMat (r n : ℕ) [NeZero r] [NeZero n] :
    Matrix (Unit → ZMod (r * r * n)) (Unit → ZMod (r * r * n)) ℂ :=
  pauli (r * r * n) 0 (if Even r ∧ Odd n then (r / 2 : ℕ) else 0) * phaseMat (r * r * n)

theorem conjTranspose_encodedPhaseMat_mul_self (r n : ℕ) [NeZero r] [NeZero n] :
    (encodedPhaseMat r n)ᴴ * encodedPhaseMat r n = 1 := by
  rw [encodedPhaseMat, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (pauli _ _ _)ᴴ, conjTranspose_pauli_mul_self, Matrix.one_mul,
    conjTranspose_phaseMat_mul_self]

/-- **Encoded phase gate when `r₁ = r₂ = r`** (Gottesman–Kitaev–Preskill §IX,
`docs/paper-gaps/gkp01_corrections.tex`): `encodedPhaseMat r n` is a qudit Clifford unitary
preserving `code r r n`, fixing `Z̄ = Z^r`, and mapping `X̄ = X^r` to a nonzero phase multiple of
`X̄ Z̄ = X^r Z^r`. -/
theorem exists_clifford_phase_equal (r n : ℕ) [NeZero r] [NeZero n] :
    ∃ U : Matrix (Unit → ZMod (r * r * n)) (Unit → ZMod (r * r * n)) ℂ,
      Uᴴ * U = 1 ∧
      (∀ a b : ℤ, ∃ (c : ℂ) (a' b' : ℤ),
        U * pauli (r * r * n) a b * Uᴴ = c • pauli (r * r * n) a' b') ∧
      (∀ ψ ∈ code r r n, U *ᵥ ψ ∈ code r r n) ∧
      (∃ c : ℂ, c ≠ 0 ∧ U * pauli (r * r * n) r 0 * Uᴴ = c • pauli (r * r * n) r r) ∧
      (U * pauli (r * r * n) 0 r * Uᴴ = pauli (r * r * n) 0 r) := by
  set d := r * r * n
  set m : ℤ := if Even r ∧ Odd n then ((r / 2 : ℕ) : ℤ) else 0 with hmdef
  set U := encodedPhaseMat r n with hUdef
  have hconj : ∀ a b : ℤ, U * pauli d a b * Uᴴ =
      (quadPhase d (a * (a + d)) * QuditPauli.phaseChar d (m * a)) • pauli d a (b + a) := by
    intro a b
    have hZconj : ∀ a' b' : ℤ,
        pauli d 0 m * pauli d a' b' * (pauli d 0 m)ᴴ =
          QuditPauli.phaseChar d (m * a') • pauli d a' b' := by
      intro a' b'
      have hc := pauli_mul_comm (d := d) 0 m a' b'
      simp only [Int.cast_zero, mul_zero, sub_zero] at hc
      calc pauli d 0 m * pauli d a' b' * (pauli d 0 m)ᴴ
          = QuditPauli.phaseChar d (m * a') •
              (pauli d a' b' * (pauli d 0 m * (pauli d 0 m)ᴴ)) := by
            rw [hc, Matrix.smul_mul, Matrix.mul_assoc]
        _ = QuditPauli.phaseChar d (m * a') • pauli d a' b' := by
            rw [mul_eq_one_comm.1 (conjTranspose_pauli_mul_self (d := d) 0 m), Matrix.mul_one]
    calc U * pauli d a b * Uᴴ
        = pauli d 0 m * (phaseMat d * pauli d a b * (phaseMat d)ᴴ) * (pauli d 0 m)ᴴ := by
          rw [hUdef, encodedPhaseMat, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]; rfl
      _ = quadPhase d (a * (a + d)) • (pauli d 0 m * pauli d a (b + a) * (pauli d 0 m)ᴴ) := by
          rw [phaseMat_conj_pauli, Matrix.mul_smul, Matrix.smul_mul]
      _ = (quadPhase d (a * (a + d)) * QuditPauli.phaseChar d (m * a)) • pauli d a (b + a) := by
          rw [hZconj, smul_smul]
  have hphase_stab : quadPhase d ((r * n : ℤ) * ((r * n : ℤ) + d)) *
      QuditPauli.phaseChar d (m * (r * n : ℤ)) = 1 := by
    rw [← Int.cast_mul, ← quadPhase_two_mul, ← quadPhase_add]
    have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
    have hsum_even : ∃ t : ℤ,
        (r * n : ℤ) * ((r * n : ℤ) + d) + 2 * (m * (r * n : ℤ)) = 2 * t * d := by
      by_cases hpar : Even r ∧ Odd n
      · obtain ⟨kr, hkr⟩ := hpar.1
        obtain ⟨kn, hkn⟩ := hpar.2
        have hdiv : r / 2 = kr := by omega
        have hm' : m = (kr : ℤ) := by rw [hmdef, ite_eq_left hpar, hdiv]
        refine ⟨((kn + kr * (2 * kn + 1) + 1 : ℕ) : ℤ), ?_⟩
        rw [hm']
        change ((r * n : ℕ) : ℤ) * (((r * n : ℕ) : ℤ) + ((r * r * n : ℕ) : ℤ)) +
            2 * ((kr : ℤ) * ((r * n : ℕ) : ℤ)) =
          2 * ((kn + kr * (2 * kn + 1) + 1 : ℕ) : ℤ) * ((r * r * n : ℕ) : ℤ)
        have hrZ : (r : ℤ) = 2 * (kr : ℤ) := by omega
        have hnZ : (n : ℤ) = 2 * (kn : ℤ) + 1 := by omega
        push_cast
        rw [hrZ, hnZ]
        ring
      · have hm' : m = 0 := by rw [hmdef, ite_eq_right hpar]
        rw [hm', zero_mul, mul_zero, add_zero]
        have hev : Even ((1 + r) * n) := by
          rcases Nat.even_or_odd r with hr | ⟨kr, rfl⟩
          · rcases Nat.even_or_odd n with hn | hn
            · exact hn.mul_left _
            · exact absurd ⟨hr, hn⟩ hpar
          · exact ⟨(kr + 1) * n, by ring⟩
        obtain ⟨t, ht⟩ := hev
        refine ⟨(t : ℤ), ?_⟩
        have hht : ((1 + r) * n : ℤ) = 2 * (t : ℤ) := by
          exact_mod_cast (show (1 + r) * n = 2 * t by omega)
        change ((r * n : ℕ) : ℤ) * (((r * n : ℕ) : ℤ) + ((r * r * n : ℕ) : ℤ)) =
          2 * (t : ℤ) * ((r * r * n : ℕ) : ℤ)
        push_cast
        calc (r : ℤ) * n * ((r : ℤ) * n + (r : ℤ) * r * n)
            = ((1 + (r : ℤ)) * n) * ((r : ℤ) * r * n) := by ring
          _ = 2 * (t : ℤ) * ((r : ℤ) * r * n) := by rw [← hht]
    obtain ⟨t, ht⟩ := hsum_even
    rw [ht, quadPhase_two_mul_mul_d]
  refine ⟨U, conjTranspose_encodedPhaseMat_mul_self r n,
    fun a b => ⟨_, a, b + a, hconj a b⟩, fun ψ hψ => ?_, ?_, ?_⟩
  · have hX := (mem_code.1 hψ).1
    have hZ := (mem_code.1 hψ).2
    have hcommZ : pauli d 0 (r * n) * U = U * pauli d 0 (r * n) := by
      have hc := hconj 0 (r * n)
      simp only [zero_mul, mul_zero, Int.cast_zero, quadPhase, zero_div, Complex.exp_zero,
        AddChar.map_zero_eq_one, mul_one, one_smul, add_zero] at hc
      calc pauli d 0 (r * n) * U
          = (U * pauli d 0 (r * n) * Uᴴ) * U := by rw [hc]
        _ = U * pauli d 0 (r * n) := by
            rw [Matrix.mul_assoc, conjTranspose_encodedPhaseMat_mul_self, Matrix.mul_one]
    have hcommX : pauli d (r * n) 0 * U = U * pauli d (r * n) (-(r * n : ℤ)) := by
      have hc := hconj (r * n) (-(r * n : ℤ))
      rw [neg_add_cancel, hphase_stab, one_smul] at hc
      calc pauli d (r * n) 0 * U
          = (U * pauli d (r * n) (-(r * n : ℤ)) * Uᴴ) * U := by rw [hc]
        _ = U * pauli d (r * n) (-(r * n : ℤ)) := by
            rw [Matrix.mul_assoc, conjTranspose_encodedPhaseMat_mul_self, Matrix.mul_one]
    have hXZm : pauli d (r * n) (-(r * n : ℤ)) *ᵥ ψ = ψ := by
      have hZinv : pauli d 0 (-(r * n : ℤ)) *ᵥ ψ = ψ := by
        have hmul : pauli d 0 (-(r * n : ℤ)) * pauli d 0 (r * n) = 1 := by
          rw [pauli_mul, Int.cast_zero, mul_zero, AddChar.map_zero_eq_one, one_smul, add_zero,
            neg_add_cancel]
          exact ext_of_mulVec_single fun s => ext_unit fun t => by
            rw [pauli_mulVec_apply, Matrix.one_mulVec]; simp
        calc pauli d 0 (-(r * n : ℤ)) *ᵥ ψ
            = (pauli d 0 (-(r * n : ℤ)) * pauli d 0 (r * n)) *ᵥ ψ := by
              rw [← mulVec_mulVec, hZ]
          _ = ψ := by rw [hmul, Matrix.one_mulVec]
      have hmul : pauli d (r * n) 0 * pauli d 0 (-(r * n : ℤ)) =
          pauli d (r * n) (-(r * n : ℤ)) := by
        rw [pauli_mul, Int.cast_zero, zero_mul, AddChar.map_zero_eq_one, one_smul, add_zero,
          zero_add]
      rw [← hmul, ← mulVec_mulVec, hZinv, hX]
    exact mem_code.2 ⟨by rw [mulVec_mulVec, hcommX, ← mulVec_mulVec, hXZm],
      by rw [mulVec_mulVec, hcommZ, ← mulVec_mulVec, hZ]⟩
  · refine ⟨quadPhase d (r * (r + d)) * QuditPauli.phaseChar d (m * r), ?_, ?_⟩
    · refine mul_ne_zero (Complex.exp_ne_zero _) ?_
      intro h0
      have h1 : QuditPauli.phaseChar d (((m : ZMod d) * (r : ZMod d)) +
          -((m : ZMod d) * (r : ZMod d))) = 1 := by
        rw [add_neg_cancel, AddChar.map_zero_eq_one]
      rw [AddChar.map_add_eq_mul, h0, zero_mul] at h1
      exact zero_ne_one h1
    · simpa [zero_add] using hconj r 0
  · simpa [quadPhase] using hconj 0 r

end EqualShiftClifford

end Clifford

end ShiftResistant
