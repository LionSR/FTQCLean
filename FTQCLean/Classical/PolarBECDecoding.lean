/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.PolarBECRate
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

theorem F2_eq_one_of_ne_zero {x : F2} (h : x ≠ 0) : x = 1 := by
  revert x h; decide

/-- `0 ∷ w` is undetermined iff `w` is undetermined in one of the halves. -/
theorem bad_cons_false {n : ℕ} (E : (Fin (n + 1) → Bool) → Bool) (w : Fin n → Bool) :
    Bad (n + 1) E (Fin.cons false w) ↔ Bad n (half false E) w ∨ Bad n (half true E) w := by
  constructor
  · rintro ⟨u, hlt, hw, henc⟩
    set a := half false u + half true u
    set b := half true u
    have hzero : ∀ v, rank n v < rank n w → a v = 0 ∧ b v = 0 := by
      intro v hv
      have h0 := hlt (Fin.cons false v) (rank_cons_lt_cons.2 (Or.inl hv))
      have h1 := hlt (Fin.cons true v) (rank_cons_lt_cons.2 (Or.inl hv))
      simp only [a, b, half, Pi.add_apply]
      rw [h0, h1]; simp
    have hab : a w + b w = 1 := by
      simp only [a, b, half, Pi.add_apply]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]; exact hw
    have hencs : ∀ p, (E (Fin.cons false p) = false → enc n a p = 0) ∧
        (E (Fin.cons true p) = false → enc n b p = 0) := by
      intro p
      constructor
      · intro hp; have := henc _ hp; simpa [enc_succ, join] using this
      · intro hp; have := henc _ hp; simpa [enc_succ, join] using this
    by_cases ha : a w = 1
    · exact Or.inl ⟨a, fun v hv => (hzero v hv).1, ha, fun p hp => (hencs p).1 hp⟩
    · have hb : b w = 1 := by
        have : a w = 0 := by
          by_contra h; exact ha (F2_eq_one_of_ne_zero h)
        rw [this, zero_add] at hab; exact hab
      exact Or.inr ⟨b, fun v hv => (hzero v hv).2, hb, fun p hp => (hencs p).2 hp⟩
  · rintro (⟨a, hlt, hw, henc⟩ | ⟨b, hlt, hw, henc⟩)
    · refine ⟨join a 0, fun v hv => ?_, by simp [join, hw], fun p hp => ?_⟩
      · rw [← Fin.cons_self_tail v] at hv ⊢
        rcases rank_cons_lt_cons.1 hv with h | ⟨_, _, h⟩
        · cases v 0 <;> simp [join, hlt _ h]
        · exact absurd h (by simp)
      · rw [enc_succ, (half_join a 0).1, (half_join a 0).2, add_zero, enc_zero]
        rw [← Fin.cons_self_tail p] at hp ⊢
        cases hp0 : p 0
        · simp only [join, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ite_false]
          exact henc _ (by simpa [half, hp0] using hp)
        · simp [join]
    · refine ⟨join b b, fun v hv => ?_, by simp [join, hw], fun p hp => ?_⟩
      · rw [← Fin.cons_self_tail v] at hv ⊢
        rcases rank_cons_lt_cons.1 hv with h | ⟨_, _, h⟩
        · cases v 0 <;> simp [join, hlt _ h]
        · exact absurd h (by simp)
      · rw [enc_succ, (half_join b b).1, (half_join b b).2, pi_add_self, enc_zero]
        rw [← Fin.cons_self_tail p] at hp ⊢
        cases hp0 : p 0
        · simp [join]
        · simp only [join, Fin.cons_zero, Fin.tail_cons, ite_true]
          exact henc _ (by simpa [half, hp0] using hp)

/-- `1 ∷ w` is undetermined iff `w` is undetermined in both halves. -/
theorem bad_cons_true {n : ℕ} (E : (Fin (n + 1) → Bool) → Bool) (w : Fin n → Bool) :
    Bad (n + 1) E (Fin.cons true w) ↔ Bad n (half false E) w ∧ Bad n (half true E) w := by
  constructor
  · rintro ⟨u, hlt, hw, henc⟩
    set a := half false u + half true u
    set b := half true u
    have hzero : ∀ v, rank n v < rank n w → a v = 0 ∧ b v = 0 := by
      intro v hv
      have h0 := hlt (Fin.cons false v) (rank_cons_lt_cons.2 (Or.inl hv))
      have h1 := hlt (Fin.cons true v) (rank_cons_lt_cons.2 (Or.inl hv))
      simp only [a, b, half, Pi.add_apply]
      rw [h0, h1]; simp
    have hf : u (Fin.cons false w) = 0 :=
      hlt _ (rank_cons_lt_cons.2 (Or.inr ⟨rfl, rfl, rfl⟩))
    have hb : b w = 1 := hw
    have ha : a w = 1 := by simp only [a, half, Pi.add_apply]; rw [hf, zero_add]; exact hw
    refine ⟨⟨a, fun v hv => (hzero v hv).1, ha, fun p hp => ?_⟩,
      ⟨b, fun v hv => (hzero v hv).2, hb, fun p hp => ?_⟩⟩
    · have := henc (Fin.cons false p) hp; simpa [enc_succ, join] using this
    · have := henc (Fin.cons true p) hp; simpa [enc_succ, join] using this
  · rintro ⟨⟨a, hlta, hwa, henca⟩, ⟨b, hltb, hwb, hencb⟩⟩
    refine ⟨join (a + b) b, fun v hv => ?_, by simp [join, hwb], fun p hp => ?_⟩
    · rw [← Fin.cons_self_tail v] at hv ⊢
      rcases rank_cons_lt_cons.1 hv with h | ⟨h, h0, _⟩
      · cases v 0 <;> simp [join, hlta _ h, hltb _ h]
      · rw [h, h0]
        simp only [join, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ite_false,
          Pi.add_apply, hwa, hwb]
        decide
    · rw [enc_succ, (half_join (a + b) b).1, (half_join (a + b) b).2, add_assoc,
        pi_add_self, add_zero]
      rw [← Fin.cons_self_tail p] at hp ⊢
      cases hp0 : p 0
      · simp only [join, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ite_false]
        exact henca _ (by simpa [half, hp0] using hp)
      · simp only [join, Fin.cons_zero, Fin.tail_cons, ite_true]
        exact hencb _ (by simpa [half, hp0] using hp)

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
  refine hA w hwA ⟨d, fun v hv => ?_, F2_eq_one_of_ne_zero hw, fun p hp => ?_⟩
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
