/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.CommunicationRank

/-!
# Exact communication complexity of EQ and DISJ, and the inner product function

* `CommunicationIP.trivial_protocol`: every `F : (Fin n → Bool) → Y → Bool` has a protocol of
  depth `n + 1` (Alice sends her input, Bob answers).
* `CommunicationIP.eq_exact`, `CommunicationIP.disj_exact`: hence the deterministic
  communication complexity of equality and of disjointness on `n ≥ 1` bits is exactly `n + 1`.
* `CommunicationIP.rank_ip`: the communication matrix of the inner product mod 2 has rank at
  least `2ⁿ - 1` (it differs from a Hadamard matrix by a rank-one matrix);
* `CommunicationIP.ip_lower_bound`: **inner product mod 2 needs `n` bits.**

## References

* E. Kushilevitz, N. Nisan, *Communication Complexity*, CUP 1997, §1.3–1.4.
-/

open Finset Matrix CommunicationComplexity CommunicationComplexity.Protocol CommunicationRank

namespace CommunicationIP

variable {n : ℕ} {Y : Type*}

/-- Alice sends the bits of `x` at the positions in `l`, recording them in `ρ`; then Bob
answers. -/
def send (F : (Fin n → Bool) → Y → Bool) : List (Fin n) → (Fin n → Bool) → Protocol (Fin n → Bool) Y
  | [], ρ => .bob (fun y => F ρ y) (.leaf false) (.leaf true)
  | i :: l, ρ => .alice (fun x => x i) (send F l (Function.update ρ i false))
      (send F l (Function.update ρ i true))

lemma eval_send (F : (Fin n → Bool) → Y → Bool) (l : List (Fin n)) (ρ : Fin n → Bool)
    (x : Fin n → Bool) (y : Y) :
    (send F l ρ).eval x y = F (fun j => if j ∈ l then x j else ρ j) y := by
  induction l generalizing ρ with
  | nil => simp only [send, eval]; split_ifs <;> simp_all
  | cons i l ih =>
    have key : ∀ b, x i = b → (send F (i :: l) ρ).eval x y =
        F (fun j => if j ∈ l then x j else Function.update ρ i b j) y := by
      intro b hb
      subst hb
      simp only [send, eval]
      cases x i <;> simp [ih]
    rw [key (x i) rfl]
    congr 1
    funext j
    by_cases hj : j ∈ l
    · simp [hj]
    · by_cases hji : j = i
      · subst hji; simp [hj]
      · simp [hj, hji]

lemma depth_send (F : (Fin n → Bool) → Y → Bool) (l : List (Fin n)) (ρ : Fin n → Bool) :
    (send F l ρ).depth = l.length + 1 := by
  induction l generalizing ρ with
  | nil => rfl
  | cons i l ih => simp [send, depth, ih]

/-- **The trivial protocol**: `n + 1` bits suffice for any function. -/
theorem trivial_protocol (F : (Fin n → Bool) → Y → Bool) :
    ∃ P : Protocol (Fin n → Bool) Y, P.Computes F ∧ P.depth = n + 1 := by
  refine ⟨send F (List.finRange n) (fun _ => false), fun x y => ?_, ?_⟩
  · rw [eval_send]
    simp
  · rw [depth_send, List.length_finRange]

/-- **Equality has communication complexity exactly `n + 1`.** -/
theorem eq_exact (hn : 0 < n) :
    (∃ P : Protocol (Fin n → Bool) (Fin n → Bool),
      P.Computes (fun x y => decide (x = y)) ∧ P.depth = n + 1) ∧
    ∀ P : Protocol (Fin n → Bool) (Fin n → Bool),
      P.Computes (fun x y => decide (x = y)) → n + 1 ≤ P.depth :=
  ⟨trivial_protocol _, fun _ hP => eq_lower_bound hn hP⟩

/-- **Disjointness has communication complexity exactly `n + 1`.** -/
theorem disj_exact (hn : 0 < n) :
    (∃ P : Protocol (Fin n → Bool) (Fin n → Bool), P.Computes (disj n) ∧ P.depth = n + 1) ∧
    ∀ P : Protocol (Fin n → Bool) (Fin n → Bool), P.Computes (disj n) → n + 1 ≤ P.depth :=
  ⟨trivial_protocol _, fun _ hP => disj_lower_bound hn hP⟩

/-! ### Inner product mod 2 -/

/-- The inner product mod 2. -/
def ip (n : ℕ) (x y : Fin n → Bool) : Bool :=
  decide (Odd (univ.filter fun i => x i = true ∧ y i = true).card)

/-- The `2 × 2` Hadamard kernel `(-1)^{ab}`. -/
def h (a b : Bool) : ℚ := if a = true ∧ b = true then -1 else 1

/-- The Sylvester–Hadamard matrix `(-1)^{⟨x, y⟩}`. -/
def had (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℚ := Matrix.of fun x y => ∏ i, h (x i) (y i)

lemma h_h (a c : Bool) : ∑ b, h a b * h b c = if a = c then 2 else 0 := by
  cases a <;> cases c <;> norm_num [h]

lemma had_mul_had : had n * had n = (2 ^ n : ℚ) • (1 : Matrix (Fin n → Bool) _ ℚ) := by
  ext x z
  rw [Matrix.mul_apply]
  simp only [had, of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => h (x i) b * h b (z i))]
  simp_rw [h_h]
  rw [Fintype.prod_ite_zero, prod_const, card_univ, Fintype.card_fin]
  by_cases hxz : x = z
  · simp [hxz]
  · have : ¬ ∀ i, x i = z i := fun h => hxz (funext h)
    simp [hxz, this]

lemma rank_had : (had n).rank = 2 ^ n := by
  refine le_antisymm ((rank_le_card_width _).trans (by simp)) ?_
  have h2 : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have := rank_mul_le_left (had n) (had n * ((2 ^ n : ℚ)⁻¹ • (1 : Matrix _ _ ℚ)))
  rw [← Matrix.mul_assoc, had_mul_had, smul_mul_smul_comm, mul_inv_cancel₀ h2, one_smul,
    Matrix.mul_one, rank_one] at this
  simpa using this

lemma prod_h (x y : Fin n → Bool) :
    ∏ i, h (x i) (y i) = (-1) ^ (univ.filter fun i => x i = true ∧ y i = true).card := by
  simp only [h]
  rw [prod_ite, prod_const_one, mul_one, prod_const]

/-- `had = J - 2 M_IP`. -/
lemma had_eq : had n = Matrix.of (fun _ _ => (1 : ℚ)) + (-2 : ℚ) • mat (ip n) := by
  ext x y
  simp only [had, of_apply, Matrix.add_apply, Matrix.smul_apply, prod_h, smul_eq_mul]
  simp only [mat, ip]
  rcases Nat.even_or_odd (univ.filter fun i => x i = true ∧ y i = true).card with he | ho
  · rw [he.neg_one_pow]
    simp [Nat.not_odd_iff_even.mpr he]
  · rw [ho.neg_one_pow]
    simp [ho]
    norm_num

/-- **The inner-product matrix has rank at least `2ⁿ - 1`.** -/
theorem rank_ip : 2 ^ n ≤ (mat (ip n)).rank + 1 := by
  have h1 := rank_add_le (Matrix.of (fun _ _ => (1 : ℚ)) : Matrix (Fin n → Bool) _ ℚ)
    ((-2 : ℚ) • mat (ip n))
  rw [← had_eq, rank_had] at h1
  have h2 : (Matrix.of (fun _ _ => (1 : ℚ)) : Matrix (Fin n → Bool) (Fin n → Bool) ℚ).rank ≤ 1 := by
    have : (Matrix.of (fun _ _ => (1 : ℚ)) : Matrix (Fin n → Bool) (Fin n → Bool) ℚ) =
        vecMulVec (fun _ => 1) fun _ => 1 := by ext; simp [vecMulVec_apply]
    rw [this]
    exact rank_vecMulVec_le _ _
  have h3 : ((-2 : ℚ) • mat (ip n)).rank ≤ (mat (ip n)).rank := by
    have : (-2 : ℚ) • mat (ip n) = diagonal (fun _ => (-2 : ℚ)) * mat (ip n) := by
      ext; simp [diagonal_mul]
    rw [this]
    exact rank_mul_le_right _ _
  omega

/-- **Inner product mod 2 needs `n` bits.** -/
theorem ip_lower_bound {P : Protocol (Fin n → Bool) (Fin n → Bool)} (hP : P.Computes (ip n)) :
    n ≤ P.depth := by
  have h0 : ip n (fun _ => false) (fun _ => false) = false := by simp [ip]
  have := (log_rank hP).2 _ _ h0
  have := rank_ip (n := n)
  by_contra hlt
  have : 2 ^ P.depth < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

end CommunicationIP
