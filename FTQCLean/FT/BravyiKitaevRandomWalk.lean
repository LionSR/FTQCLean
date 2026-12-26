/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AngleTeleportation
import Mathlib.Data.Nat.Choose.Central

/-!
# The random walk of the Bravyi–Kitaev `θ`-gadget

Bravyi–Kitaev, *Universal quantum computation with ideal Clifford gates and noisy ancillas*,
quant-ph/0403025, §3. One application of the gadget (a `σ^z ⊗ σ^z` measurement on
`|ψ⟩ ⊗ |A_θ⟩`, then `XOR` and discarding the ancilla) applies `Λ(e^{iθ})` or `Λ(e^{-iθ})`, each
with probability `1/2`, the sign known (`FT.Magic.zz_teleportation_zero`,
`FT.Magic.zz_teleportation_one`). "Applying the circuit repeatedly, we effect the transformations
`Λ(e^{i p_1 θ}), Λ(e^{i p_2 θ}), …` for integers `p_1, p_2, …` which obey the random walk
statistics … The probability that we will need more than `N` steps to succeed can be estimated as
`c N^{-1/2}` … if `θ` is a rational multiple of `2π`, we actually have a random walk on a cyclic
group `ℤ_q`. In this case, the probability that we will need more than `N` steps decreases
exponentially with `N`."

The outcome sequences of `N` steps are the `2^N` maps `Fin N → Bool`, all equally likely: each
outcome of one gadget has probability `1/2` whatever its input state
(`FaceStateConversion.zz_teleportation_prob`), so the outcomes of successive gadgets are
independent fair bits. The probability that the walk started at `x` has not reached the target
`t` by step `N` is `#{s | ∀ k ≤ N, x + p_k(s) ≠ t} / 2^N`.

## Main statements

* `BKRandomWalk.prod_phaseRot_eq`: after the outcomes `s`, the gadgets have applied
  `Λ(e^{i p_N θ})`, `p_N = ∑_i (±1)`; `phaseRot_eq_of_cast_eq`: for `θ = 2π a/q` the gate
  depends on `p_N` only modulo `q`.
* `BKRandomWalk.card_avoid_eq`: the number of outcome sequences avoiding the target is
  `avoidCount t N x`, given by the first-step recursion.
* `BKRandomWalk.avoidCount_zmod_le`, `prob_avoid_zmod_le`: on `ℤ_q` (`q ≥ 1`), the probability of
  not having reached the target after `m (q - 1) + r` steps is at most `(1 - 2^{-(q-1)})^m`
  (exponential tail, with the explicit rate).
* `BKRandomWalk.avoidCount_int_eq`: on `ℤ`, from `x ≤ 1` with target `1` the number of avoiding
  sequences is `∑_j C(N, j) [N - d ≤ 2j ≤ N + d - 1]`, `d = 1 - x` (the reflection principle, by
  induction on `N`); `avoidCount_int_zero`: from `0` it is `C(N, ⌊N/2⌋)`.
* `BKRandomWalk.sq_avoidCount_int_zero_mul_le`, `prob_avoid_int_le`: the probability of not having
  reached `1` after `N ≥ 1` steps is at most `N^{-1/2}` (the paper's `c N^{-1/2}` with `c = 1`).
-/

open Finset

namespace BKRandomWalk

/-- The step `±1` of the walk for the outcome `b` (Bravyi–Kitaev, quant-ph/0403025, §3: outcome
`+1` applies `Λ(e^{iθ})`, outcome `-1` applies `Λ(e^{-iθ})`). -/
def stepVal (b : Bool) : ℤ := if b then 1 else -1

/-- The position `p_k = ∑_{i < k} (±1)` of the walk after `k` steps of the outcome sequence `s`
(Bravyi–Kitaev, quant-ph/0403025, §3). -/
def walk {N : ℕ} (s : Fin N → Bool) (k : ℕ) : ℤ :=
  ∑ i : Fin N, if (i : ℕ) < k then stepVal (s i) else 0

@[simp] theorem walk_zero {N : ℕ} (s : Fin N → Bool) : walk s 0 = 0 := by
  simp [walk]

/-- Splitting off the first step: `p_{k+1}(b, s) = (±1) + p_k(s)` (Bravyi–Kitaev,
quant-ph/0403025, §3). -/
theorem walk_cons_succ {N : ℕ} (b : Bool) (s : Fin N → Bool) (k : ℕ) :
    walk (Fin.cons b s : Fin (N + 1) → Bool) (k + 1) = stepVal b + walk s k := by
  simp [walk, Fin.sum_univ_succ]

/-- After `N` steps of `s : Fin N → Bool`, `p_N = p_N(s)` is the sum of all the steps. -/
theorem walk_cons_self {N : ℕ} (s : Fin (N + 1) → Bool) :
    walk s (N + 1) = stepVal (s 0) + walk (Fin.tail s) N := by
  conv_lhs => rw [← Fin.cons_self_tail s]
  exact walk_cons_succ _ _ _

/-! ### The gates -/

open FT.Magic in
/-- `Λ(e^{ia}) Λ(e^{ib}) = Λ(e^{i(a+b)})`. -/
theorem phaseRot_mul_phaseRot (a b : ℝ) : phaseRot a * phaseRot b = phaseRot (a + b) := by
  rw [phaseRot, phaseRot, phaseRot, Matrix.diagonal_mul_diagonal]
  congr 1
  funext c
  rw [← mul_pow, ← Complex.exp_add]
  push_cast
  ring_nf

open FT.Magic in
/-- **The gadgets compose to a walk** (Bravyi–Kitaev, quant-ph/0403025, §3, "we effect the
transformations `Λ(e^{i p_1 θ}), Λ(e^{i p_2 θ}), …`"): the product of the gates `Λ(e^{±iθ})`
applied for the outcomes `s` is `Λ(e^{i p_N θ})`. -/
theorem prod_phaseRot_eq (θ : ℝ) : ∀ {N : ℕ} (s : Fin N → Bool),
    (List.ofFn fun i => phaseRot (stepVal (s i) * θ)).prod = phaseRot (walk s N * θ)
  | 0, s => by
    rw [List.ofFn_zero, List.prod_nil, walk_zero]
    ext a b
    simp [phaseRot, Matrix.one_apply]
  | N + 1, s => by
    rw [List.ofFn_succ, List.prod_cons, walk_cons_self]
    have := prod_phaseRot_eq θ (Fin.tail s)
    simp only [Fin.tail] at this
    rw [this, phaseRot_mul_phaseRot]
    push_cast
    ring_nf

open FT.Magic in
/-- **Rational angles** (Bravyi–Kitaev, quant-ph/0403025, §3, "if `θ` is a rational multiple of
`2π`, we actually have a random walk on a cyclic group `ℤ_q`"): for `θ = 2π a/q`, `Λ(e^{ipθ})`
depends on `p` only modulo `q`. -/
theorem phaseRot_eq_of_cast_eq {q : ℕ} (hq : q ≠ 0) (a : ℤ) {p p' : ℤ}
    (h : (p : ZMod q) = p') :
    phaseRot (p * (2 * Real.pi * a / q)) = phaseRot (p' * (2 * Real.pi * a / q)) := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub p' p q).1 h.symm
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hexp : Complex.exp (((p * (2 * Real.pi * a / q) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((p' * (2 * Real.pi * a / q) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨t * a, ?_⟩
    have hp : (p : ℂ) = p' + q * t := by
      rw [sub_eq_iff_eq_add'] at ht
      exact_mod_cast ht
    have hq'' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq
    push_cast
    rw [hp]
    field_simp
  rw [FT.Magic.phaseRot, FT.Magic.phaseRot, hexp]

/-! ### Counting the outcome sequences that avoid the target -/

section Count

variable {G : Type*} [AddCommGroupWithOne G] [DecidableEq G]

/-- The number of outcome sequences of `N` steps for which the walk started at `x` does not visit
`t` at the times `0, 1, …, N`, by the first-step recursion (Bravyi–Kitaev, quant-ph/0403025,
§3). -/
def avoidCount (t : G) : ℕ → G → ℕ
  | 0, x => if x = t then 0 else 1
  | N + 1, x => if x = t then 0 else avoidCount t N (x + 1) + avoidCount t N (x - 1)

/-- `avoidCount` is the number of avoiding outcome sequences (Bravyi–Kitaev, quant-ph/0403025,
§3). -/
theorem card_avoid_eq (t : G) : ∀ (N : ℕ) (x : G),
    #{s : Fin N → Bool | ∀ k ≤ N, x + ((walk s k : ℤ) : G) ≠ t} = avoidCount t N x
  | 0, x => by
    rw [Finset.card_filter, Fintype.sum_unique, avoidCount]
    simp
  | N + 1, x => by
    rw [Finset.card_filter, ← (Fin.consEquiv fun _ : Fin (N + 1) => Bool).sum_comp,
      Fintype.sum_prod_type, avoidCount]
    have hcond : ∀ (b : Bool) (s : Fin N → Bool),
        (∀ k ≤ N + 1, x + ((walk ((Fin.consEquiv fun _ : Fin (N + 1) => Bool) (b, s)) k : ℤ) : G)
          ≠ t) ↔ x ≠ t ∧ ∀ k ≤ N, (x + ((stepVal b : ℤ) : G)) + ((walk s k : ℤ) : G) ≠ t := by
      intro b s
      change (∀ k ≤ N + 1, x + ((walk (Fin.cons b s : Fin (N + 1) → Bool) k : ℤ) : G) ≠ t) ↔ _
      constructor
      · intro h
        refine ⟨by simpa using h 0 (Nat.zero_le _), fun k hk => ?_⟩
        have := h (k + 1) (by omega)
        rwa [walk_cons_succ, Int.cast_add, ← add_assoc] at this
      · rintro ⟨h0, h⟩ k hk
        rcases k with _ | k
        · simpa using h0
        · rw [walk_cons_succ, Int.cast_add, ← add_assoc]
          exact h k (by omega)
    simp_rw [if_congr (hcond _ _) rfl rfl]
    by_cases hx : x = t
    · simp [hx]
    · simp only [hx, ne_eq, not_false_eq_true, true_and, ite_false, Fintype.sum_bool]
      rw [← Finset.card_filter, ← Finset.card_filter, card_avoid_eq t N, card_avoid_eq t N]
      simp [stepVal, sub_eq_add_neg]

/-- The count is at most `2^N`; one more step at most doubles a uniform bound. -/
theorem avoidCount_le_pow {t : G} {N B : ℕ} (hB : ∀ y, avoidCount t N y ≤ B) :
    ∀ (e : ℕ) (y : G), avoidCount t (N + e) y ≤ 2 ^ e * B
  | 0, y => by simpa using hB y
  | e + 1, y => by
    rw [← add_assoc, avoidCount]
    split_ifs
    · exact Nat.zero_le _
    · have h1 := avoidCount_le_pow hB e (y + 1)
      have h2 := avoidCount_le_pow hB e (y - 1)
      rw [pow_succ]
      linarith

/-- **`d` steps of `+1` reach the target**: if `x + d = t`, then among the `2^d` choices of the
next `d` steps at least one reaches `t`, so `avoidCount t (N + d) x ≤ (2^d - 1) B` for a uniform
bound `B` at time `N` (Bravyi–Kitaev, quant-ph/0403025, §3, the cyclic walk). -/
theorem avoidCount_le_of_add_eq {t : G} {N B : ℕ} (hB : ∀ y, avoidCount t N y ≤ B) :
    ∀ (d : ℕ) (x : G), x + (d : G) = t → avoidCount t (N + d) x ≤ (2 ^ d - 1) * B
  | 0, x, hx => by
    simp only [Nat.cast_zero, add_zero] at hx
    subst hx
    cases N <;> simp [avoidCount]
  | d + 1, x, hx => by
    rw [← add_assoc, avoidCount]
    split_ifs
    · exact Nat.zero_le _
    · have h1 := avoidCount_le_of_add_eq hB d (x + 1) (by rw [← hx]; push_cast; abel)
      have h2 := avoidCount_le_pow hB d (x - 1)
      have h3 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      calc avoidCount t (N + d) (x + 1) + avoidCount t (N + d) (x - 1)
          ≤ (2 ^ d - 1) * B + 2 ^ d * B := add_le_add h1 h2
        _ = (2 ^ (d + 1) - 1) * B := by
          rw [← add_mul, pow_succ]
          congr 1
          omega

end Count

/-! ### The walk on `ℤ_q`: exponential tail -/

/-- One block of `q - 1` steps on `ℤ_q` multiplies a uniform bound by `2^{q-1} - 1` (Bravyi–Kitaev,
quant-ph/0403025, §3). -/
theorem avoidCount_zmod_block {q : ℕ} [NeZero q] {N B : ℕ}
    (hB : ∀ y, avoidCount (1 : ZMod q) N y ≤ B) (x : ZMod q) :
    avoidCount (1 : ZMod q) (N + (q - 1)) x ≤ (2 ^ (q - 1) - 1) * B := by
  set d := (1 - x).val with hd
  have hdq : d ≤ q - 1 := by have := ZMod.val_lt (1 - x); omega
  have hxd : x + (d : ZMod q) = 1 := by rw [hd, ZMod.natCast_zmod_val, add_sub_cancel]
  have hB' : ∀ y, avoidCount (1 : ZMod q) (N + (q - 1 - d)) y ≤ 2 ^ (q - 1 - d) * B :=
    avoidCount_le_pow hB _
  have h := avoidCount_le_of_add_eq hB' d x hxd
  rw [show N + (q - 1 - d) + d = N + (q - 1) by omega] at h
  refine h.trans ?_
  rw [← mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  have h1 : 1 ≤ 2 ^ (q - 1 - d) := Nat.one_le_two_pow
  rw [Nat.sub_mul, one_mul, ← pow_add, show d + (q - 1 - d) = q - 1 by omega]
  omega

/-- **Exponential tail on `ℤ_q`** (Bravyi–Kitaev, quant-ph/0403025, §3, "the probability that we
will need more than `N` steps decreases exponentially with `N`"): for `q ≥ 1`, from any start the
number of outcome sequences of `m (q - 1) + r` steps that have not reached `1 ∈ ℤ_q` is at most
`2^r (2^{q-1} - 1)^m`. -/
theorem avoidCount_zmod_le {q : ℕ} [NeZero q] (m r : ℕ) (x : ZMod q) :
    avoidCount (1 : ZMod q) (m * (q - 1) + r) x ≤ 2 ^ r * (2 ^ (q - 1) - 1) ^ m := by
  have hm : ∀ m : ℕ, ∀ y, avoidCount (1 : ZMod q) (m * (q - 1)) y ≤ (2 ^ (q - 1) - 1) ^ m := by
    intro m
    induction m with
    | zero => intro y; simp only [zero_mul, avoidCount, pow_zero]; split_ifs <;> simp
    | succ m ih =>
      intro y
      rw [Nat.succ_mul, pow_succ, mul_comm _ (2 ^ (q - 1) - 1)]
      exact avoidCount_zmod_block ih y
  exact avoidCount_le_pow (hm m) r x

/-- **Exponential tail, as a probability** (Bravyi–Kitaev, quant-ph/0403025, §3): for
`θ = 2π a/q` the probability that the gadget has not yet realized `Λ(e^{iθ})` (the walk has not
reached `1` modulo `q`) after `m (q - 1) + r` steps is at most `(1 - 2^{-(q-1)})^m`. -/
theorem prob_avoid_zmod_le {q : ℕ} [NeZero q] (m r : ℕ) (x : ZMod q) :
    (#{s : Fin (m * (q - 1) + r) → Bool | ∀ k ≤ m * (q - 1) + r,
        x + ((walk s k : ℤ) : ZMod q) ≠ 1} : ℝ) / 2 ^ (m * (q - 1) + r) ≤
      (1 - ((2 : ℝ) ^ (q - 1))⁻¹) ^ m := by
  rw [card_avoid_eq, div_le_iff₀ (by positivity)]
  have h := avoidCount_zmod_le m r x
  have h1 : 1 ≤ 2 ^ (q - 1) := Nat.one_le_two_pow
  have hc : ((2 ^ r * (2 ^ (q - 1) - 1) ^ m : ℕ) : ℝ) = 2 ^ r * ((2 : ℝ) ^ (q - 1) - 1) ^ m := by
    push_cast [Nat.cast_sub h1]
    ring
  have h2 : (0 : ℝ) < 2 ^ (q - 1) := by positivity
  calc (avoidCount (1 : ZMod q) (m * (q - 1) + r) x : ℝ)
      ≤ 2 ^ r * ((2 : ℝ) ^ (q - 1) - 1) ^ m := by rw [← hc]; exact_mod_cast h
    _ = (1 - ((2 : ℝ) ^ (q - 1))⁻¹) ^ m * 2 ^ (m * (q - 1) + r) := by
      rw [pow_add, show (2 : ℝ) ^ (m * (q - 1)) = ((2 : ℝ) ^ (q - 1)) ^ m by
        rw [← pow_mul, mul_comm], ← mul_assoc, ← mul_pow, sub_mul, inv_mul_cancel₀ h2.ne',
        one_mul]
      ring

/-! ### The walk on `ℤ`: the `N^{-1/2}` tail -/

/-- The reflection-principle count `∑_j C(N, j) [N - d ≤ 2j ≤ N + d - 1]` of walks of `N` steps
that end in `[-d, d - 1]`, `d = 1 - x` (Bravyi–Kitaev, quant-ph/0403025, §3). -/
def reflCount (N : ℕ) (x : ℤ) : ℕ :=
  ∑ j ∈ range (N + 1),
    if (N : ℤ) - (1 - x) ≤ 2 * j ∧ 2 * (j : ℤ) ≤ N + (1 - x) - 1 then N.choose j else 0

/-- Pascal's rule under an arbitrary indicator: `∑_{j ≤ N+1} [P j] C(N+1, j) =
∑_{j ≤ N} C(N, j) ([P (j+1)] + [P j])`. -/
theorem sum_ite_choose_succ (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ j ∈ range (N + 1 + 1), if P j then (N + 1).choose j else 0) =
      ∑ j ∈ range (N + 1),
        ((if P (j + 1) then N.choose j else 0) + if P j then N.choose j else 0) := by
  rw [Finset.sum_range_succ']
  simp_rw [Nat.choose_succ_succ', ite_add_zero]
  rw [Finset.sum_add_distrib, add_assoc, Finset.sum_add_distrib]
  congr 1
  have h := Finset.sum_range_succ' (fun j => if P j then N.choose j else 0) (N + 1)
  rw [Finset.sum_range_succ _ (N + 1), Nat.choose_succ_self, ite_self, add_zero] at h
  simp only [Nat.choose_zero_right] at h ⊢
  exact h.symm

/-- Pascal's rule for `reflCount`: for `x ≤ 0`, `reflCount (N + 1) x = reflCount N (x + 1) +
reflCount N (x - 1)`. -/
theorem reflCount_succ {N : ℕ} {x : ℤ} (hx : x ≤ 0) :
    reflCount (N + 1) x = reflCount N (x + 1) + reflCount N (x - 1) := by
  rw [reflCount, sum_ite_choose_succ, reflCount, reflCount, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  split_ifs <;> omega

/-- **The reflection principle** (Bravyi–Kitaev, quant-ph/0403025, §3, "such a random walk visits
each integer with probability one", quantified): from `x ≤ 1` the number of outcome sequences of
`N` steps that avoid `1` is `reflCount N x = ∑_j C(N, j) [N - d ≤ 2j ≤ N + d - 1]`, `d = 1 - x`. -/
theorem avoidCount_int_eq : ∀ (N : ℕ) {x : ℤ}, x ≤ 1 → avoidCount (1 : ℤ) N x = reflCount N x
  | 0, x, hx => by
    rw [avoidCount, reflCount]
    simp only [zero_add, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_zero]
    split_ifs <;> omega
  | N + 1, x, hx => by
    rw [avoidCount]
    split_ifs with h1
    · subst h1
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [ite_eq_right_iff]
      intro h
      push_cast at h
      omega
    · rw [avoidCount_int_eq N (by omega), avoidCount_int_eq N (by omega),
        reflCount_succ (by omega)]

/-- From `0`, the number of outcome sequences of `N` steps that avoid `1` is `C(N, ⌊N/2⌋)`
(Bravyi–Kitaev, quant-ph/0403025, §3). -/
theorem avoidCount_int_zero (N : ℕ) : avoidCount (1 : ℤ) N 0 = N.choose (N / 2) := by
  rw [avoidCount_int_eq N (by norm_num), reflCount]
  rw [Finset.sum_eq_single (N / 2)]
  · rw [ite_eq_left_iff.2 fun h => absurd ⟨by omega, by omega⟩ h]
  · intro j _ hj
    rw [ite_eq_right_iff]
    intro h
    omega
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- `C(2n, n)^2 (2n + 1) ≤ 16^n`. -/
theorem centralBinom_sq_mul_le (n : ℕ) : n.centralBinom ^ 2 * (2 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have hpos : 0 < (n + 1) ^ 2 := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc (n + 1) ^ 2 * ((n + 1).centralBinom ^ 2 * (2 * (n + 1) + 1))
        = ((n + 1) * (n + 1).centralBinom) ^ 2 * (2 * n + 3) := by ring
      _ = 4 * (2 * n + 3) * (2 * n + 1) * (n.centralBinom ^ 2 * (2 * n + 1)) := by
          rw [h]; ring
      _ ≤ 4 * (2 * n + 3) * (2 * n + 1) * 16 ^ n := Nat.mul_le_mul_left _ ih
      _ ≤ 4 * (2 * n + 2) ^ 2 * 16 ^ n := by
          refine Nat.mul_le_mul_right _ ?_
          nlinarith
      _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by ring

/-- `C(N, ⌊N/2⌋)^2 N ≤ 4^N`. -/
theorem choose_half_sq_mul_le (N : ℕ) : N.choose (N / 2) ^ 2 * N ≤ 4 ^ N := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' N
  · rw [show 2 * n / 2 = n by omega, ← Nat.centralBinom_eq_two_mul_choose, pow_mul,
      show (4 : ℕ) ^ 2 = 16 by norm_num]
    exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (centralBinom_sq_mul_le n)
  · rw [show (2 * n + 1) / 2 = n by omega]
    have h2 : 2 * (2 * n + 1).choose n = (n + 1).centralBinom := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (n + 1) = (2 * n + 1) + 1 by ring,
        Nat.choose_succ_succ', Nat.choose_symm_half]
      ring
    have h := centralBinom_sq_mul_le (n + 1)
    rw [← h2] at h
    have : 4 * ((2 * n + 1).choose n ^ 2 * (2 * n + 1)) ≤ 4 * 4 ^ (2 * n + 1) := by
      calc 4 * ((2 * n + 1).choose n ^ 2 * (2 * n + 1))
          ≤ (2 * (2 * n + 1).choose n) ^ 2 * (2 * (n + 1) + 1) := by nlinarith
        _ ≤ 16 ^ (n + 1) := h
        _ = 4 * 4 ^ (2 * n + 1) := by
          rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul]; ring
    omega

/-- **The `N^{-1/2}` tail, squared** (Bravyi–Kitaev, quant-ph/0403025, §3): from `0`, the number
`a_N` of outcome sequences of `N` steps whose walk has not reached `1` satisfies
`a_N^2 N ≤ 4^N`. -/
theorem sq_avoidCount_int_zero_mul_le (N : ℕ) : avoidCount (1 : ℤ) N 0 ^ 2 * N ≤ 4 ^ N := by
  rw [avoidCount_int_zero]
  exact choose_half_sq_mul_le N

/-- **The `N^{-1/2}` tail** (Bravyi–Kitaev, quant-ph/0403025, §3, "the probability that we will
need more than `N` steps to succeed can be estimated as `c N^{-1/2}`", here with `c = 1`): for
`N ≥ 1`, the probability that the walk started at `0` has not reached `1` within `N` steps is at
most `1/√N`. -/
theorem prob_avoid_int_le {N : ℕ} (hN : 1 ≤ N) :
    (#{s : Fin N → Bool | ∀ k ≤ N, (0 : ℤ) + walk s k ≠ 1} : ℝ) / 2 ^ N ≤
      1 / Real.sqrt N := by
  have hcard : #{s : Fin N → Bool | ∀ k ≤ N, (0 : ℤ) + walk s k ≠ 1} =
      avoidCount (1 : ℤ) N 0 := by
    rw [← card_avoid_eq]
    simp
  rw [hcard]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h := sq_avoidCount_int_zero_mul_le N
  have hR : ((avoidCount (1 : ℤ) N 0 : ℝ) / 2 ^ N) ^ 2 ≤ 1 / N := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hN', one_mul, ← pow_mul,
      show (2 : ℝ) ^ (N * 2) = 4 ^ N by rw [mul_comm, pow_mul]; norm_num]
    exact_mod_cast h
  rw [one_div, ← Real.sqrt_inv, ← one_div]
  exact Real.le_sqrt_of_sq_le hR

end BKRandomWalk
