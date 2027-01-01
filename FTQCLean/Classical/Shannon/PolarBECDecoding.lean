/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Shannon.PolarBECRate
import FTQCLean.Binary.F2

/-!
# Polar codes on the binary erasure channel: decoding

This file gives the erasure probabilities `PolarBEC.Z` their operational meaning and turns
`PolarBEC.exists_good_set` into a coding theorem.

**The polar transform.** Data `u` and codewords are indexed by words of length `n`. The transform
`PolarBEC.enc` splits the data by the first letter into `u₀ = u (0 ∷ ·)` and `u₁ = u (1 ∷ ·)`,
and sends the half of the positions starting with `0` the transform of `u₀ + u₁` and the half
starting with `1` the transform of `u₁`: Arıkan's butterfly `(u₀, u₁) ↦ (u₀ + u₁, u₁)` applied
to two independent blocks.

**Successive cancellation on the BEC.** Order the indices by `PolarBEC.rank`, the first letter
being least significant. Given the erasure pattern `E`, the bit at `w` is *undetermined*
(`PolarBEC.Bad`) if some data word vanishing before `w` and equal to `1` at `w` has a transform
vanishing on all unerased positions; otherwise `u w` is a function of the unerased symbols and
the earlier bits. The butterfly gives (`PolarBEC.bad_cons_false`, `PolarBEC.bad_cons_true`)

* `0 ∷ w` is undetermined iff `w` is undetermined in either half,
* `1 ∷ w` is undetermined iff `w` is undetermined in both halves.

The halves see independent erasure patterns, so with erasures independent of probability `ε`
the probability that `w` is undetermined satisfies the recursion of `PolarBEC.Z`
(`PolarBEC.prob_bad_eq`).

**The coding theorem.** If no index in the information set `A` is undetermined, then two data
words supported on `A` whose transforms agree on the unerased positions are equal
(`PolarBEC.eq_of_not_bad`): the first index where they differ would be undetermined. So the
polar code with information set `A` fails to be decodable with probability at most
`∑_{w ∈ A} Z w` (`PolarBEC.prob_fail_le`), and for every `R < 1 - ε` and `η > 0` there are
polar codes of rate at least `R` failing with probability at most `η`
(`PolarBEC.exists_polar_code`).

## References

* E. Arıkan, *Channel polarization: a method for constructing capacity-achieving codes for
  symmetric binary-input memoryless channels*, IEEE Trans. Inf. Theory 55, 3051 (2009), §III.
-/

open Finset

namespace PolarBEC

/-! ### Decoding order -/

/-- The position of an index in decoding order: the first letter is the least significant
binary digit. -/
def rank : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, w => (w 0).toNat + 2 * rank n (Fin.tail w)

theorem rank_injective : ∀ n, Function.Injective (rank n)
  | 0 => fun v w _ => funext fun i => Fin.elim0 i
  | n + 1 => fun v w h => by
    simp only [rank] at h
    have h0 : v 0 = w 0 := by
      cases hv : v 0 <;> cases hw : w 0 <;>
        simp only [hv, hw, Bool.toNat_true, Bool.toNat_false] at h <;> first | rfl | omega
    have ht : Fin.tail v = Fin.tail w := rank_injective n (by rw [h0] at h; omega)
    rw [← Fin.cons_self_tail v, ← Fin.cons_self_tail w, h0, ht]

theorem rank_cons (n : ℕ) (b : Bool) (w : Fin n → Bool) :
    rank (n + 1) (Fin.cons b w) = b.toNat + 2 * rank n w := by
  simp [rank]

theorem rank_cons_lt_cons {n : ℕ} {b b' : Bool} {v w : Fin n → Bool} :
    rank (n + 1) (Fin.cons b v) < rank (n + 1) (Fin.cons b' w) ↔
      rank n v < rank n w ∨ (v = w ∧ b = false ∧ b' = true) := by
  rw [rank_cons, rank_cons]
  constructor
  · intro h
    by_cases hvw : rank n v < rank n w
    · exact Or.inl hvw
    · right
      have : rank n v = rank n w := by
        cases b <;> cases b' <;> simp only [Bool.toNat_true, Bool.toNat_false] at h <;> omega
      refine ⟨rank_injective n this, ?_⟩
      cases b <;> cases b' <;> simp only [Bool.toNat_true, Bool.toNat_false] at h <;>
        first | exact ⟨rfl, rfl⟩ | omega
  · rintro (h | ⟨rfl, rfl, rfl⟩)
    · cases b <;> cases b' <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega
    · simp

/-! ### The polar transform -/

/-- The data on the indices starting with letter `b`. -/
def half {n : ℕ} {α : Type*} (b : Bool) (u : (Fin (n + 1) → Bool) → α) : (Fin n → Bool) → α :=
  fun w => u (Fin.cons b w)

/-- Assemble data from its two halves. -/
def join {n : ℕ} {α : Type*} (u₀ u₁ : (Fin n → Bool) → α) : (Fin (n + 1) → Bool) → α :=
  fun w => if w 0 then u₁ (Fin.tail w) else u₀ (Fin.tail w)

@[simp] theorem half_join {n : ℕ} {α : Type*} (u₀ u₁ : (Fin n → Bool) → α) :
    half false (join u₀ u₁) = u₀ ∧ half true (join u₀ u₁) = u₁ := by
  constructor <;> funext w <;> simp [half, join]

theorem join_half {n : ℕ} {α : Type*} (u : (Fin (n + 1) → Bool) → α) :
    join (half false u) (half true u) = u := by
  funext w
  rw [← Fin.cons_self_tail w]
  cases w 0 <;> simp [join, half]

/-- **Arıkan's polar transform**: `(u₀, u₁) ↦ (enc (u₀ + u₁), enc u₁)` on the two halves. -/
def enc : (n : ℕ) → ((Fin n → Bool) → F2) → ((Fin n → Bool) → F2)
  | 0, u => u
  | n + 1, u => join (enc n (half false u + half true u)) (enc n (half true u))

theorem enc_succ (n : ℕ) (u : (Fin (n + 1) → Bool) → F2) :
    enc (n + 1) u = join (enc n (half false u + half true u)) (enc n (half true u)) := rfl

theorem enc_add : ∀ n (u u' : (Fin n → Bool) → F2), enc n (u + u') = enc n u + enc n u'
  | 0, _, _ => rfl
  | n + 1, u, u' => by
    simp only [enc_succ]
    have h1 : half false (u + u') + half true (u + u') =
        (half false u + half true u) + (half false u' + half true u') := by
      funext w; simp only [half, Pi.add_apply]; ring
    have h2 : half true (u + u') = half true u + half true u' := rfl
    rw [h1, h2]
    simp only [enc_add n]
    funext w
    simp only [join, Pi.add_apply]
    split_ifs <;> rfl

theorem enc_zero : ∀ n, enc n 0 = 0
  | 0 => rfl
  | n + 1 => by
    simp only [enc_succ]
    have : half false (0 : (Fin (n + 1) → Bool) → F2) + half true 0 = 0 := by
      funext w; simp [half]
    rw [this, show half true (0 : (Fin (n + 1) → Bool) → F2) = 0 from rfl, enc_zero n]
    funext w
    simp [join]

/-! ### Undetermined bits -/

/-- The bit at `w` is **undetermined** under the erasure pattern `E` (`E p = true`: position `p`
erased) if a data word vanishing before `w` and equal to `1` at `w` has a transform vanishing on
the unerased positions. -/
def Bad (n : ℕ) (E : (Fin n → Bool) → Bool) (w : Fin n → Bool) : Prop :=
  ∃ a : (Fin n → Bool) → F2, (∀ v, rank n v < rank n w → a v = 0) ∧ a w = 1 ∧
    ∀ p, E p = false → enc n a p = 0

theorem pi_add_self {n : ℕ} (x : (Fin n → Bool) → F2) : x + x = 0 := by
  funext v
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize x v = a; revert a; decide

/-- The words of length `2^(n+1)` are the words `join (a + b) b`, with transform
`join (enc a) (enc b)`; the condition at `c ∷ w` in terms of `a` and `b`. -/
theorem bad_cons {n : ℕ} (E : (Fin (n + 1) → Bool) → Bool) (c : Bool) (w : Fin n → Bool) :
    Bad (n + 1) E (Fin.cons c w) ↔ ∃ a b : (Fin n → Bool) → F2,
      (∀ v, rank n v < rank n w → a v = 0 ∧ b v = 0) ∧
      (if c then a w + b w = 0 ∧ b w = 1 else a w + b w = 1) ∧
      (∀ p, half false E p = false → enc n a p = 0) ∧
      ∀ p, half true E p = false → enc n b p = 0 := by
  have hsurj : ∀ P : ((Fin (n + 1) → Bool) → F2) → Prop,
      (∃ u, P u) ↔ ∃ a b, P (join (a + b) b) := fun P =>
    ⟨fun ⟨u, hu⟩ => ⟨half false u + half true u, half true u, by
      rwa [add_assoc, pi_add_self, add_zero, join_half]⟩, fun ⟨a, b, h⟩ => ⟨_, h⟩⟩
  rw [Bad, hsurj]
  refine exists₂_congr fun a b => ?_
  simp only [Fin.forall_fin_succ_pi, Bool.forall_bool, rank_cons_lt_cons, enc_succ,
    (half_join _ _).1, (half_join _ _).2, add_assoc, pi_add_self, add_zero]
  simp only [join, half, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ite_false, ite_true,
    Pi.add_apply]
  have h : ∀ x y : F2, y = 0 → (x + y = 0 ↔ x = 0) := by decide
  cases c <;> simp only [Bool.false_eq_true, and_false, or_false, and_true, ite_false,
    ite_true, reduceCtorEq] <;> grind

/-- `0 ∷ w` is undetermined iff `w` is undetermined in one of the halves. -/
theorem bad_cons_false {n : ℕ} (E : (Fin (n + 1) → Bool) → Bool) (w : Fin n → Bool) :
    Bad (n + 1) E (Fin.cons false w) ↔ Bad n (half false E) w ∨ Bad n (half true E) w := by
  rw [bad_cons]
  constructor
  · rintro ⟨a, b, hv, hw, ha, hb⟩
    rcases F2.eq_zero_or_eq_one (a w) with h | h
    · exact Or.inr ⟨b, fun v h => (hv v h).2, by simpa [h] using hw, hb⟩
    · exact Or.inl ⟨a, fun v h => (hv v h).1, h, ha⟩
  · rintro (⟨a, hv, hw, ha⟩ | ⟨b, hv, hw, hb⟩)
    · exact ⟨a, 0, fun v h => ⟨hv v h, rfl⟩, by simp [hw], ha, by simp [enc_zero]⟩
    · exact ⟨0, b, fun v h => ⟨rfl, hv v h⟩, by simp [hw], by simp [enc_zero], hb⟩

/-- `1 ∷ w` is undetermined iff `w` is undetermined in both halves. -/
theorem bad_cons_true {n : ℕ} (E : (Fin (n + 1) → Bool) → Bool) (w : Fin n → Bool) :
    Bad (n + 1) E (Fin.cons true w) ↔ Bad n (half false E) w ∧ Bad n (half true E) w := by
  rw [bad_cons]
  constructor
  · rintro ⟨a, b, hv, hw, ha, hb⟩
    obtain ⟨hab, hbw⟩ : a w + b w = 0 ∧ b w = 1 := hw
    exact ⟨⟨a, fun v h => (hv v h).1, by rw [CharTwo.add_eq_zero.1 hab, hbw], ha⟩,
      b, fun v h => (hv v h).2, hbw, hb⟩
  · rintro ⟨⟨a, hva, hwa, ha⟩, b, hvb, hwb, hb⟩
    exact ⟨a, b, fun v h => ⟨hva v h, hvb v h⟩, by simp [hwa, hwb, CharTwo.add_self_eq_zero],
      ha, hb⟩

/-- At length zero the single bit is undetermined iff its position is erased. -/
theorem bad_zero (E : (Fin 0 → Bool) → Bool) (w : Fin 0 → Bool) : Bad 0 E w ↔ E w = true := by
  constructor
  · rintro ⟨a, -, hw, henc⟩
    by_contra h
    have := henc w (by simpa using h)
    simp only [enc] at this
    rw [hw] at this
    exact one_ne_zero this
  · intro h
    refine ⟨1, fun v hv => absurd hv (by simp [rank]), rfl, fun p hp => ?_⟩
    have : p = w := Subsingleton.elim _ _
    rw [this, h] at hp
    exact absurd hp (by simp)

/-! ### Erasure probabilities -/

/-- The probability of the erasure pattern `E` when each position is erased independently with
probability `ε`. -/
def weight (ε : ℝ) {n : ℕ} (E : (Fin n → Bool) → Bool) : ℝ := ∏ p, if E p then ε else 1 - ε

theorem weight_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {n : ℕ} (E : (Fin n → Bool) → Bool) :
    0 ≤ weight ε E :=
  Finset.prod_nonneg fun p _ => by split_ifs <;> linarith

theorem sum_weight (ε : ℝ) (n : ℕ) : ∑ E : (Fin n → Bool) → Bool, weight ε E = 1 := by
  simp only [weight]
  rw [← Fintype.prod_sum (fun (_ : Fin n → Bool) (b : Bool) => if b then ε else 1 - ε)]
  simp

/-- The weight of a pattern on `n + 1` letters is the product of the weights of its halves. -/
theorem weight_succ (ε : ℝ) {n : ℕ} (E : (Fin (n + 1) → Bool) → Bool) :
    weight ε E = weight ε (half false E) * weight ε (half true E) := by
  simp only [weight]
  rw [← Fintype.prod_equiv (Fin.consEquiv fun _ => Bool) (fun q => if E (Fin.cons q.1 q.2) then
    ε else 1 - ε) _ (fun q => rfl), Fintype.prod_prod_type, Fintype.prod_bool,
    mul_comm]
  rfl

/-- The erasure patterns on `n + 1` letters are the pairs of patterns on the halves. -/
def splitEquiv (n : ℕ) :
    ((Fin (n + 1) → Bool) → Bool) ≃ ((Fin n → Bool) → Bool) × ((Fin n → Bool) → Bool) where
  toFun E := (half false E, half true E)
  invFun p := join p.1 p.2
  left_inv E := join_half E
  right_inv p := by
    obtain ⟨u₀, u₁⟩ := p
    simp only [(half_join u₀ u₁).1, (half_join u₀ u₁).2]

theorem sum_succ_pattern (ε : ℝ) {n : ℕ}
    (f : ((Fin n → Bool) → Bool) → ((Fin n → Bool) → Bool) → ℝ) :
    ∑ E : (Fin (n + 1) → Bool) → Bool, weight ε E * f (half false E) (half true E) =
      ∑ E₀, ∑ E₁, weight ε E₀ * weight ε E₁ * f E₀ E₁ := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (splitEquiv n) _ _ fun E => ?_
  simp [splitEquiv, weight_succ]

open scoped Classical in
/-- The probability that the bit at `w` is undetermined. -/
noncomputable def probBad (ε : ℝ) (n : ℕ) (w : Fin n → Bool) : ℝ :=
  ∑ E : (Fin n → Bool) → Bool, weight ε E * if Bad n E w then 1 else 0

/-- **The synthetic channels are erasure channels**: the bit at `w` is undetermined with
probability `Z w`. -/
theorem prob_bad_eq (ε : ℝ) : ∀ n (w : Fin n → Bool), probBad ε n w = Z ε n w
  | 0, w => by
    classical
    simp only [probBad, bad_zero, Z]
    have : ∀ E : (Fin 0 → Bool) → Bool, weight ε E * (if E w = true then 1 else 0) =
        ∏ p, (if E p then ε else 0) := by
      intro E
      simp only [weight]
      rw [Fintype.prod_eq_single w (fun p hp => absurd (Subsingleton.elim p w) hp),
        Fintype.prod_eq_single w (fun p hp => absurd (Subsingleton.elim p w) hp)]
      split_ifs <;> simp
    rw [Fintype.sum_congr _ _ this, ← Fintype.prod_sum (fun (_ : Fin 0 → Bool) (b : Bool) =>
      if b then ε else 0)]
    simp
  | n + 1, w => by
    classical
    have ih := prob_bad_eq ε n (Fin.tail w)
    simp only [probBad] at ih ⊢
    rw [← Fin.cons_self_tail w]
    have hs := sum_weight ε n
    cases w 0
    · simp only [bad_cons_false]
      rw [sum_succ_pattern ε (fun E₀ E₁ =>
        if Bad n E₀ (Fin.tail w) ∨ Bad n E₁ (Fin.tail w) then 1 else 0)]
      have : ∀ E₀ E₁ : (Fin n → Bool) → Bool, weight ε E₀ * weight ε E₁ *
          (if Bad n E₀ (Fin.tail w) ∨ Bad n E₁ (Fin.tail w) then (1 : ℝ) else 0) =
          weight ε E₀ * (if Bad n E₀ (Fin.tail w) then 1 else 0) * weight ε E₁ +
          weight ε E₀ * (weight ε E₁ * if Bad n E₁ (Fin.tail w) then 1 else 0) -
          weight ε E₀ * (if Bad n E₀ (Fin.tail w) then 1 else 0) *
            (weight ε E₁ * if Bad n E₁ (Fin.tail w) then 1 else 0) := by
        intro E₀ E₁
        by_cases h0 : Bad n E₀ (Fin.tail w) <;> by_cases h1 : Bad n E₁ (Fin.tail w) <;>
          simp [h0, h1]
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, ih, hs]
      simp only [Z, step, Fin.cons_zero, Fin.tail_cons]
      ring
    · simp only [bad_cons_true]
      rw [sum_succ_pattern ε (fun E₀ E₁ =>
        if Bad n E₀ (Fin.tail w) ∧ Bad n E₁ (Fin.tail w) then 1 else 0)]
      have : ∀ E₀ E₁ : (Fin n → Bool) → Bool, weight ε E₀ * weight ε E₁ *
          (if Bad n E₀ (Fin.tail w) ∧ Bad n E₁ (Fin.tail w) then (1 : ℝ) else 0) =
          weight ε E₀ * (if Bad n E₀ (Fin.tail w) then 1 else 0) *
            (weight ε E₁ * if Bad n E₁ (Fin.tail w) then 1 else 0) := by
        intro E₀ E₁
        by_cases h0 : Bad n E₀ (Fin.tail w) <;> by_cases h1 : Bad n E₁ (Fin.tail w) <;>
          simp [h0, h1]
      simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, ih]
      simp only [Z, step, Fin.cons_zero, Fin.tail_cons]
      ring

/-! ### The coding theorem -/

/-- **Decodability.** If no index of `A` is undetermined, data words supported on `A` are
determined by the unerased symbols of their transforms. -/
theorem eq_of_not_bad {n : ℕ} {E : (Fin n → Bool) → Bool} {A : Finset (Fin n → Bool)}
    (hA : ∀ w ∈ A, ¬ Bad n E w) {u u' : (Fin n → Bool) → F2} (hu : ∀ v ∉ A, u v = 0)
    (hu' : ∀ v ∉ A, u' v = 0) (h : ∀ p, E p = false → enc n u p = enc n u' p) : u = u' := by
  classical
  by_contra hne
  set d := u + u'
  have hd : d ≠ 0 := by
    intro h0
    apply hne
    funext v
    have := congrFun h0 v
    simp only [d, Pi.add_apply, Pi.zero_apply] at this
    revert this; generalize u v = x; generalize u' v = y; revert x y; decide
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image ({v | d v ≠ 0} : Finset _) (rank n)
    (by
      obtain ⟨v, hv⟩ : ∃ v, d v ≠ 0 := by
        by_contra hc; push Not at hc; exact hd (funext hc)
      exact ⟨v, by simpa using hv⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hmin
  have hwA : w ∈ A := by
    by_contra hwA
    exact hw (by simp [d, hu w hwA, hu' w hwA])
  refine hA w hwA ⟨d, fun v hv => ?_, F2.eq_one_of_ne_zero hw, fun p hp => ?_⟩
  · by_contra hv0
    exact absurd (hmin v hv0) (not_le.2 hv)
  · simp only [d, enc_add, Pi.add_apply, h p hp]
    exact CharTwo.add_self_eq_zero _

open scoped Classical in
/-- **Union bound.** The polar code with information set `A` fails to be decodable with
probability at most `∑_{w ∈ A} Z w`. -/
theorem prob_fail_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {n : ℕ} (A : Finset (Fin n → Bool)) :
    ∑ E : (Fin n → Bool) → Bool, weight ε E * (if ∃ w ∈ A, Bad n E w then 1 else 0) ≤
      ∑ w ∈ A, Z ε n w := by
  simp_rw [← prob_bad_eq, probBad]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun E _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg h0 h1 E)
  split_ifs with h
  · obtain ⟨w, hw, hb⟩ := h
    calc (1 : ℝ) = if Bad n E w then 1 else 0 := by simp [hb]
      _ ≤ ∑ w ∈ A, if Bad n E w then 1 else 0 :=
          Finset.single_le_sum (f := fun w => if Bad n E w then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hw
  · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

open scoped Classical in
/-- **Polar codes achieve the capacity of the BEC.** For every rate `R < 1 - ε` and `η > 0`
there is a polar code of length `2^n` with information set `A` of size at least `R 2^n` such
that, with probability at least `1 - η` over the erasures, every data word supported on `A` is
determined by the unerased symbols of its transform. -/
theorem exists_polar_code {ε R η : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hR : R < 1 - ε) (hη : 0 < η) :
    ∃ n, ∃ A : Finset (Fin n → Bool), R * 2 ^ n ≤ #A ∧
      ∑ E : (Fin n → Bool) → Bool, weight ε E * (if ∃ w ∈ A, Bad n E w then 1 else 0) ≤ η := by
  obtain ⟨n, A, hA, hsum⟩ := exists_good_set h0 h1 hR hη
  exact ⟨n, A, hA, (prob_fail_le h0 h1 A).trans hsum⟩

end PolarBEC
