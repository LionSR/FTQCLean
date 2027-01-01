/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.HammingBound

/-!
# The qutrit bridge: the transform identity and the exact two-ball counts

Tools for the qutrit lengths `72t/17 < n < 1 + 373t/84` (Zhang–Chen, arXiv:2606.22538v2,
eq. (8)), where the quantum Hamming bound needs the quadratic-filtered Lloyd square
`f_i = h(i) L(i)²`, `h(i) = (n − i)(9i + n + 7t − 1)` (their eq. (9)). Plan and numbers:
`docs/research/quantum-hamming/qhb_qudit_q3_routes.md`. The estimates using these identities are in
`QutritCore.lean`. The unconditional qutrit theorem is in `Qutrit.lean`.

* `QuditBridge.krawtchouk_dual`: the dual recurrence
  `(c+1) j K_j(z) = (c(n−z) + z)K_j(z) − c(n−z)K_j(z+1) − zK_j(z−1)`.
* `QuditBridge.tr_quadratic`: the transform of `(αi² + βi + γ) g(i)` through the dual operator
  `Top`. With `g = L²` and the two-centre identity it gives `Γ_s` as a combination of the
  intersections `C_{s−2}, …, C_{s+2}`.
* `QuditBridge.card_twoCentre_eq_Cnt`: the exact two-ball count. With `s = wt z`,
  `#{y : wt y ≤ t, wt (z − y) ≤ t} = ∑_{p, q ≤ t} [U^p V^q] Φ_s`, where
  `Φ_s = (1 + cUV)^{n−s} (U + V + (c−1)UV)^s` and `c = d² − 1`. It rests on the generating
  function `QuditBridge.sum_pow_wt`.
* `QuditBridge.Cnt_sub`: the balanced increment
  `C_s − C_{s+1} = [U^t V^t] (1 + cUV)^{n−s−1} (U + V + (c−1)UV)^s` (Zhang–Chen eq. (12)).
* `QuditBridge.coeff_Phi`: the explicit coefficients
  `[U^A V^B] Φ = ∑_{j+k=B} C(m,j) c^j C(s,k) C(k, A−j−s+k) (c−1)^{A−j−s+k}`.
-/

open Finset Polynomial

namespace QuditBridge

theorem one_sub_X_ne_zero : (1 - X : ℤ[X]) ≠ 0 := fun h => by
  have := congrArg (fun p : ℤ[X] => p.coeff 0) h
  simp at this

theorem one_add_CX_ne_zero (c : ℕ) : (1 + C (c : ℤ) * X : ℤ[X]) ≠ 0 := fun h => by
  have := congrArg (fun p : ℤ[X] => p.coeff 0) h
  simp at this

/-- The Krawtchouk generating polynomial `(1 + cX)^(n−w) (1 − X)^w`. -/
noncomputable def Gk (c n w : ℕ) : ℤ[X] := (1 + C (c : ℤ) * X) ^ (n - w) * (1 - X) ^ w

/-- **The dual recurrence of the Krawtchouk polynomials**, in the point `z`:
`(c+1) j K_j(z) = (c(n−z) + z) K_j(z) − c(n−z) K_j(z+1) − z K_j(z−1)` for `z ≤ n`. -/
theorem krawtchouk_dual (c n j z : ℕ) (hz : z ≤ n) :
    ((c : ℤ) + 1) * j * krawtchouk c n j z =
      ((c : ℤ) * ((n : ℤ) - z) + z) * krawtchouk c n j z -
        (c : ℤ) * ((n : ℤ) - z) * krawtchouk c n j (z + 1) - z * krawtchouk c n j (z - 1) := by
  set G : ℕ → ℤ[X] := Gk c n
  have hG : ∀ w, krawtchouk c n j w = (G w).coeff j := fun w => krawtchouk_eq_coeff c n j w
  -- the polynomial identity, after multiplying by `(1 − X)(1 + cX)`
  have key : (C ((c : ℤ) + 1) * X * derivative (G z)) * ((1 - X) * (1 + C (c : ℤ) * X)) =
      (C ((c : ℤ) * ((n : ℤ) - z) + z) * G z - C ((c : ℤ) * ((n : ℤ) - z)) * G (z + 1) -
        C (z : ℤ) * G (z - 1)) * ((1 - X) * (1 + C (c : ℤ) * X)) := by
    have hd := QuditLloyd.derivative_identity c (n - z) z
    have e1 : C ((c : ℤ) * ((n : ℤ) - z)) * G (z + 1) * (1 + C (c : ℤ) * X) =
        C ((c : ℤ) * ((n : ℤ) - z)) * G z * (1 - X) := by
      rcases Nat.lt_or_ge z n with h | h
      · simp only [G, Gk]
        rw [show n - z = n - (z + 1) + 1 by omega, pow_succ, pow_succ]; ring
      · have : (n : ℤ) - z = 0 := by omega
        simp [this]
    have e2 : C (z : ℤ) * G (z - 1) * (1 - X) = C (z : ℤ) * G z * (1 + C (c : ℤ) * X) := by
      rcases Nat.eq_zero_or_pos z with h | h
      · subst h; simp
      · simp only [G, Gk]
        rw [show n - (z - 1) = n - z + 1 by omega, show z = z - 1 + 1 by omega,
          Nat.add_sub_cancel, pow_succ, pow_succ]; ring
    have hcast : ((n - z : ℕ) : ℤ) = (n : ℤ) - z := by omega
    simp only [hcast] at hd
    have hd' : derivative (G z) * (1 - X) * (1 + C (c : ℤ) * X) = G z *
        (C ((c : ℤ) * ((n : ℤ) - z) - z) - C ((c : ℤ) * ((n : ℤ) - z + z)) * X) := hd
    calc (C ((c : ℤ) + 1) * X * derivative (G z)) * ((1 - X) * (1 + C (c : ℤ) * X))
        = C ((c : ℤ) + 1) * X * (derivative (G z) * (1 - X) * (1 + C (c : ℤ) * X)) := by ring
      _ = C ((c : ℤ) + 1) * X * (G z * (C ((c : ℤ) * ((n : ℤ) - z) - z) -
            C ((c : ℤ) * ((n : ℤ) - z + z)) * X)) := by rw [hd']
      _ = _ := by
          simp only [C_add, C_mul, C_sub, map_natCast, C_1] at e1 e2 ⊢
          linear_combination (1 - X) * e1 + (1 + (c : ℤ[X]) * X) * e2
  have hne : ((1 - X) * (1 + C (c : ℤ) * X) : ℤ[X]) ≠ 0 :=
    mul_ne_zero one_sub_X_ne_zero (one_add_CX_ne_zero c)
  have hpoly := mul_right_cancel₀ hne key
  have hc := congrArg (fun p : ℤ[X] => p.coeff j) hpoly
  simp only [coeff_sub, coeff_C_mul] at hc
  rw [hG z, hG (z + 1), hG (z - 1)]
  rw [← hc]
  rcases j with _ | j
  · simp [mul_assoc]
  · simp only [mul_assoc, coeff_C_mul, coeff_X_mul, coeff_derivative]
    push_cast
    ring

/-- The dual operator: `(Top u)(z) = (c(n−z) + z) u(z) − c(n−z) u(z+1) − z u(z−1)`. -/
def Top (c n : ℕ) (u : ℕ → ℤ) (z : ℕ) : ℤ :=
  ((c : ℤ) * ((n : ℤ) - z) + z) * u z - (c : ℤ) * ((n : ℤ) - z) * u (z + 1) - z * u (z - 1)

/-- The transform `ĝ(z) = ∑_{i ≤ n} g(i) K_i(z)`. -/
def tr (c n : ℕ) (g : ℕ → ℤ) (z : ℕ) : ℤ := ∑ i ∈ range (n + 1), g i * krawtchouk c n i z

/-- Multiplying by `i` on the Fourier side is `Top/(c+1)` on the distance side. -/
theorem tr_mul_id (c n : ℕ) (g : ℕ → ℤ) (z : ℕ) (hz : z ≤ n) :
    ((c : ℤ) + 1) * tr c n (fun i => i * g i) z = Top c n (tr c n g) z := by
  simp only [tr, Top, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have := krawtchouk_dual c n i z hz
  linear_combination g i * this

theorem Top_smul (c n : ℕ) (k : ℤ) (u : ℕ → ℤ) (z : ℕ) :
    Top c n (fun w => k * u w) z = k * Top c n u z := by
  simp only [Top]; ring

/-- `Top u z` does not see `u (z + 1)` at `z = n`. -/
theorem Top_congr' (c n : ℕ) (u v : ℕ → ℤ) (z : ℕ) (hz : z ≤ n)
    (h : ∀ w, w ≤ z → u w = v w) (h1 : z < n → u (z + 1) = v (z + 1)) :
    Top c n u z = Top c n v z := by
  simp only [Top, h z le_rfl, h (z - 1) (by omega)]
  rcases Nat.lt_or_ge z n with hl | hl
  · rw [h1 hl]
  · have : (n : ℤ) - z = 0 := by omega
    simp [this]

/-- **The transform of a quadratically weighted function.** For `z ≤ n`:
`(c+1)² ∑ (α i² + β i + γ) g(i) K_i(z) = α Top(Top ĝ)(z) + β (c+1) Top ĝ(z) + γ (c+1)² ĝ(z)`. -/
theorem tr_quadratic (c n : ℕ) (g : ℕ → ℤ) (α β γ : ℤ) (z : ℕ) (hz : z ≤ n) :
    ((c : ℤ) + 1) ^ 2 * tr c n (fun i => (α * i ^ 2 + β * i + γ) * g i) z =
      α * Top c n (Top c n (tr c n g)) z + β * ((c : ℤ) + 1) * Top c n (tr c n g) z +
        γ * ((c : ℤ) + 1) ^ 2 * tr c n g z := by
  have h1 : ∀ w, w ≤ n → ((c : ℤ) + 1) * tr c n (fun i => i * g i) w = Top c n (tr c n g) w :=
    fun w hw => tr_mul_id c n g w hw
  have h2 : ((c : ℤ) + 1) * tr c n (fun i => i * (i * g i)) z =
      Top c n (tr c n fun i => i * g i) z := tr_mul_id c n _ z hz
  have h2' : ((c : ℤ) + 1) ^ 2 * tr c n (fun i => i * (i * g i)) z =
      Top c n (Top c n (tr c n g)) z := by
    rw [sq, mul_assoc, h2, ← Top_smul]
    exact Top_congr' c n _ _ z hz (fun w hw => h1 w (by omega)) (fun hl => h1 _ hl)
  have e : tr c n (fun i => (α * i ^ 2 + β * i + γ) * g i) z =
      α * tr c n (fun i => i * (i * g i)) z + β * tr c n (fun i => i * g i) z +
        γ * tr c n g z := by
    simp only [tr, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, ← h2', ← h1 z hz]
  ring

/-! ### The exact two-ball intersection, by its generating function -/

section Gen

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [AddCommGroup A] [DecidableEq A]

/-- **The two-ball generating function** (Zhang–Chen, arXiv:2606.22538v2, eq. (12), in product
form): `∑_y U^{wt y} V^{wt (y + z)} = (1 + c UV)^{n − s} (U + V + (c − 1) UV)^s`, with
`|A| = c + 1` and `s = wt z`. -/
theorem sum_pow_wt {R : Type*} [CommRing R] (z : ι → A) (U V : R) :
    ∑ y : ι → A, U ^ hammingNorm y * V ^ hammingNorm (y + z) =
      (1 + ((Fintype.card A : R) - 1) * U * V) ^ #{p | z p = 0} *
        (U + V + ((Fintype.card A : R) - 2) * U * V) ^ #{p | z p ≠ 0} := by
  have hw : ∀ y : ι → A, U ^ hammingNorm y * V ^ hammingNorm (y + z) =
      ∏ p, (U ^ (if y p ≠ 0 then 1 else 0) * V ^ (if y p + z p ≠ 0 then 1 else 0)) := by
    intro y
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
    simp only [hammingNorm, card_filter, Pi.add_apply]
  simp only [hw]
  rw [← Fintype.prod_sum (fun p a => U ^ (if a ≠ 0 then 1 else 0) *
    V ^ (if a + z p ≠ 0 then 1 else 0))]
  have h0 : ∀ p, z p = 0 → ∑ a : A, U ^ (if a ≠ 0 then 1 else 0) *
      V ^ (if a + z p ≠ 0 then 1 else 0) = 1 + ((Fintype.card A : R) - 1) * U * V := by
    intro p hp
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : A))]
    simp only [hp, add_zero, ne_eq, not_true_eq_false, ↓reduceIte, pow_zero, mul_one]
    rw [sum_congr rfl fun a ha => show _ = U * V by simp [ne_of_mem_erase ha]]
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
      Nat.cast_sub Fintype.card_pos]
    push_cast; ring
  have h1 : ∀ p, z p ≠ 0 → ∑ a : A, U ^ (if a ≠ 0 then 1 else 0) *
      V ^ (if a + z p ≠ 0 then 1 else 0) = U + V + ((Fintype.card A : R) - 2) * U * V := by
    intro p hp
    have hne : (0 : A) ≠ -z p := fun h => hp (neg_eq_zero.1 h.symm)
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : A)),
      ← Finset.add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ (-z p)⟩)]
    simp only [zero_add, ne_eq, not_true_eq_false, ↓reduceIte, pow_zero, one_mul, hp,
      not_false_eq_true, pow_one, neg_add_cancel, mul_one, neg_eq_zero]
    rw [sum_congr rfl fun a ha => (by
      have h1 := ne_of_mem_erase ha
      have h2 := ne_of_mem_erase (mem_of_mem_erase ha)
      have h3 : a + z p ≠ 0 := fun h => h1 (eq_neg_of_add_eq_zero_left h)
      simp [h2, h3] : _ = U * V)]
    rw [sum_const, card_erase_of_mem (mem_erase.2 ⟨hne.symm, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul]
    have h2 : 2 ≤ Fintype.card A := by
      rw [← card_univ]; exact (card_pair hne).symm.le.trans (card_le_card (subset_univ _))
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  rw [← prod_filter_mul_prod_filter_not univ (fun p => z p = 0)]
  rw [prod_congr rfl fun p hp => h0 p (mem_filter.1 hp).2,
    prod_congr rfl fun p hp => h1 p (mem_filter.1 hp).2, prod_const, prod_const]

end Gen

/-! ### Coefficients of the bivariate generating function -/

/-- `∑_{q ≤ t} [X^q] (P (1 − X)) = [X^t] P`. -/
theorem sum_coeff_mul_one_sub {R : Type*} [CommRing R] (P : R[X]) (t : ℕ) :
    ∑ q ∈ range (t + 1), (P * (1 - X)).coeff q = P.coeff t := by
  induction t with
  | zero => simp [mul_sub]
  | succ t ih =>
    rw [sum_range_succ, ih, mul_sub, mul_one, coeff_sub, coeff_mul_X]
    ring

/-- The bivariate generating polynomial `Φ = (1 + c UV)^m (U + V + (c − 1) UV)^s`, with `U = C X`
(inner variable) and `V = X` (outer variable). -/
noncomputable def Phi (c : ℤ) (s m : ℕ) : ℤ[X][X] :=
  (1 + (c : ℤ[X][X]) * C X * X) ^ m * (C X + X + ((c : ℤ[X][X]) - 1) * C X * X) ^ s

/-- The sum of the coefficients `[U^p V^q] Φ` over `p, q ≤ t`. -/
noncomputable def Cnt (c : ℤ) (t s m : ℕ) : ℤ :=
  ∑ p ∈ range (t + 1), ∑ q ∈ range (t + 1), ((Phi c s m).coeff q).coeff p

/-- **The balanced increment identity** (Zhang–Chen, arXiv:2606.22538v2, eq. (12)):
`Cnt(s, m + 1) − Cnt(s + 1, m) = [U^t V^t] (1 + c UV)^m (U + V + (c − 1) UV)^s`. -/
theorem Cnt_sub (c : ℤ) (t s m : ℕ) :
    Cnt c t s (m + 1) - Cnt c t (s + 1) m = ((Phi c s m).coeff t).coeff t := by
  have e : Phi c s (m + 1) - Phi c (s + 1) m = Phi c s m * (1 - C X) * (1 - X) := by
    simp only [Phi, pow_succ]; ring
  simp only [Cnt, ← sum_sub_distrib, ← coeff_sub, e]
  have h1 : ∀ p, ∑ q ∈ range (t + 1), ((Phi c s m * (1 - C X) * (1 - X)).coeff q).coeff p =
      ((Phi c s m * (1 - C X)).coeff t).coeff p := by
    intro p
    rw [← finsetSum_coeff, sum_coeff_mul_one_sub]
  simp only [h1]
  have h2 : (Phi c s m * (1 - C X)).coeff t = (Phi c s m).coeff t * (1 - X) := by
    rw [mul_sub, mul_one, coeff_sub, coeff_mul_C, mul_sub, mul_one]
  rw [h2, sum_coeff_mul_one_sub]

/-- Coefficients of a sum of bivariate monomials count the indices. -/
theorem coeff_sum_monomial {α : Type*} (S : Finset α) (a b : α → ℕ) (p q : ℕ) :
    ((∑ y ∈ S, (C X : ℤ[X][X]) ^ a y * X ^ b y).coeff q).coeff p =
      (#{y ∈ S | a y = p ∧ b y = q} : ℤ) := by
  rw [finsetSum_coeff, finsetSum_coeff, card_filter]
  push_cast
  refine sum_congr rfl fun y _ => ?_
  rw [← C_pow, coeff_C_mul_X_pow]
  by_cases hq : q = b y
  · simp only [hq, ↓reduceIte, coeff_X_pow]
    by_cases hp : p = a y <;> simp [hp, eq_comm]
  · simp [hq, Ne.symm hq]

/-- **The exact two-ball count.** `#{y : wt y ≤ t, wt (y + z) ≤ t} = Cnt(|A| − 1, t, s, n − s)`
with `s = wt z`. -/
theorem card_inter_eq_Cnt {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [AddCommGroup A]
    [DecidableEq A] (t : ℕ) (z : ι → A) :
    (#(QuditCrude.inter t z) : ℤ) =
      Cnt ((Fintype.card A : ℤ) - 1) t #{p | z p ≠ 0} #{p | z p = 0} := by
  have hgen := sum_pow_wt (R := ℤ[X][X]) z (C X) X
  have hPhi : Phi ((Fintype.card A : ℤ) - 1) #{p | z p ≠ 0} #{p | z p = 0} =
      ∑ y : ι → A, (C X : ℤ[X][X]) ^ hammingNorm y * X ^ hammingNorm (y + z) := by
    rw [hgen, Phi]; push_cast; ring
  have per : ∀ a b : ℕ, (∑ p ∈ range (t + 1), ∑ q ∈ range (t + 1),
      if a = p ∧ b = q then (1 : ℤ) else 0) = if a ≤ t ∧ b ≤ t then 1 else 0 := by
    intro a b
    rw [sum_comm]
    have h1 : ∀ q, (∑ p ∈ range (t + 1), if a = p ∧ b = q then (1 : ℤ) else 0) =
        if a ≤ t ∧ b = q then 1 else 0 := by
      intro q
      by_cases hb : b = q
      · simp only [hb, and_true]; rw [sum_ite_eq]; simp
      · simp [hb]
    simp only [h1]
    by_cases ha : a ≤ t
    · simp only [ha, true_and]; rw [sum_ite_eq]; simp
    · simp [ha]
  rw [Cnt, hPhi]
  simp only [coeff_sum_monomial, card_filter]
  push_cast
  symm
  calc ∑ p ∈ range (t + 1), ∑ q ∈ range (t + 1), ∑ y : ι → A,
        (if hammingNorm y = p ∧ hammingNorm (y + z) = q then (1 : ℤ) else 0)
      = ∑ p ∈ range (t + 1), ∑ y : ι → A, ∑ q ∈ range (t + 1),
        (if hammingNorm y = p ∧ hammingNorm (y + z) = q then (1 : ℤ) else 0) :=
          sum_congr rfl fun p _ => sum_comm
    _ = ∑ y : ι → A, ∑ p ∈ range (t + 1), ∑ q ∈ range (t + 1),
        (if hammingNorm y = p ∧ hammingNorm (y + z) = q then (1 : ℤ) else 0) := sum_comm
    _ = ∑ y : ι → A, if hammingNorm y ≤ t ∧ hammingNorm (y + z) ≤ t then (1 : ℤ) else 0 :=
          sum_congr rfl fun y _ => per _ _
    _ = _ := by rw [QuditCrude.inter, card_filter]; push_cast; rfl

section Pauli

open QuditPauli

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The exact two-centre count for qudit Paulis.** The set of the two-centre identity
`QuditPauli.sum_lloyd_sq_mul_krawtchouk` has exactly `Cnt(d² − 1, t, s, n − s)` elements,
`s = wt z`. -/
theorem card_twoCentre_eq_Cnt (t : ℕ) (z : Symp ι (ZMod d)) :
    (#{y : Symp ι (ZMod d) | Symp.weight y ≤ t ∧ Symp.weight (z - y) ≤ t} : ℤ) =
      Cnt ((d : ℤ) ^ 2 - 1) t (Symp.weight z) (Fintype.card ι - Symp.weight z) := by
  have hw : #{p | sympWord ι d z p ≠ 0} = Symp.weight z := hammingNorm_sympWord z
  have hw0 : #{p | sympWord ι d z p = 0} = Fintype.card ι - Symp.weight z := by
    have := card_filter_add_card_filter_not (s := (univ : Finset ι))
      (fun p : ι => sympWord ι d z p ≠ 0)
    simp only [not_not, card_univ] at this
    omega
  have hcard : ((Fintype.card (ZMod d × ZMod d) : ℕ) : ℤ) - 1 = (d : ℤ) ^ 2 - 1 := by
    rw [Fintype.card_prod, ZMod.card]; push_cast; ring
  have h := card_inter_eq_Cnt t (sympWord ι d z)
  rw [hcard, hw, hw0] at h
  rw [← h]
  congr 1
  refine card_bij (fun y _ => -sympWord ι d y) (fun y hy => ?_) (fun y _ y' _ hyy => ?_)
    (fun w hw => ?_)
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hy
    refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
    · rw [← sympWord_neg, hammingNorm_sympWord, Symp.weight_neg]; exact h1
    · rw [neg_add_eq_sub, ← sympWord_sub, hammingNorm_sympWord]; exact h2
  · exact neg_injective ((sympWord ι d).injective (neg_injective (by simpa using hyy)))
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hw
    refine ⟨-(sympWord ι d).symm w, mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · rw [Symp.weight_neg, ← hammingNorm_sympWord, Equiv.apply_symm_apply]; exact h1
    · rw [← hammingNorm_sympWord, sympWord_sub, sympWord_neg, Equiv.apply_symm_apply,
        sub_neg_eq_add, add_comm]; exact h2
    · rw [sympWord_neg, Equiv.apply_symm_apply, neg_neg]

end Pauli

/-! ### The explicit coefficients -/

/-- The term `(j, k)` of the expansion of `Φ`:
`C(m,j) c^j C(s,k) U^{j+s−k} (1 + (c−1)U)^k V^{j+k}`. -/
noncomputable def term (c : ℤ) (s m j k : ℕ) : ℤ[X] :=
  C ((m.choose j : ℤ) * c ^ j * s.choose k) * X ^ (j + s - k) * (1 + C (c - 1) * X) ^ k

theorem Phi_expand (c : ℤ) (s m : ℕ) :
    Phi c s m = ∑ j ∈ range (m + 1), ∑ k ∈ range (s + 1), C (term c s m j k) * X ^ (j + k) := by
  have e1 : (1 + (c : ℤ[X][X]) * C X * X) ^ m =
      ∑ j ∈ range (m + 1), C (C ((m.choose j : ℤ) * c ^ j) * X ^ j) * X ^ j := by
    rw [add_comm, add_pow]
    refine sum_congr rfl fun j _ => ?_
    simp only [one_pow, mul_one, map_mul, map_pow, map_natCast, mul_pow]
    rw [show (c : ℤ[X][X]) = C (C c) by simp]
    ring
  have e2 : (C X + X + ((c : ℤ[X][X]) - 1) * C X * X) ^ s =
      ∑ k ∈ range (s + 1), C (C (s.choose k : ℤ) * X ^ (s - k) * (1 + C (c - 1) * X) ^ k) *
        X ^ k := by
    rw [show C X + X + ((c : ℤ[X][X]) - 1) * C X * X = X * C (1 + C (c - 1) * X) + C X by
      simp only [map_add, map_one, map_mul, map_sub]
      rw [show (c : ℤ[X][X]) = C (C c) by simp]
      ring, add_pow]
    refine sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_pow, map_natCast, mul_pow]
    ring
  rw [Phi, e1, e2, sum_mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k hk => ?_
  have hk' : k ≤ s := Nat.lt_succ_iff.1 (mem_range.1 hk)
  simp only [term, map_mul, map_pow, pow_add]
  rw [show (C X : ℤ[X][X]) ^ (j + s - k) = C X ^ j * C X ^ (s - k) by
    rw [← pow_add]; congr 1; omega]
  ring

/-- **The coefficients of `Φ`**: `[U^A V^B] Φ = ∑_{j + k = B, j + s − k ≤ A}
C(m,j) c^j C(s,k) C(k, A − (j + s − k)) (c − 1)^{A − (j + s − k)}`. -/
theorem coeff_Phi (c : ℤ) (s m A B : ℕ) :
    ((Phi c s m).coeff B).coeff A =
      ∑ j ∈ range (m + 1), ∑ k ∈ range (s + 1),
        if j + k = B ∧ j + s - k ≤ A then
          (m.choose j : ℤ) * c ^ j * s.choose k * (k.choose (A - (j + s - k)) : ℤ) *
            (c - 1) ^ (A - (j + s - k))
        else 0 := by
  rw [Phi_expand, finsetSum_coeff, finsetSum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [finsetSum_coeff, finsetSum_coeff]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul_X_pow]
  by_cases hB : B = j + k
  · rw [ite_eq_left hB]
    simp only [term]
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_one_add_C_mul_X_pow]
    by_cases hA : j + s - k ≤ A
    · rw [ite_eq_left hA, ite_eq_left ⟨hB.symm, hA⟩]; ring
    · rw [ite_eq_right hA, ite_eq_right (fun h => hA h.2)]; simp
  · rw [ite_eq_right hB, ite_eq_right (fun h => hB h.1.symm)]; simp

/-! ### The increments as single sums, and their ratios -/

/-- The increment `I(c, t, s, m) = [U^t V^t] Φ(c, s, m)` as a single sum over `j`:
`∑_{2j + s ≤ 2t} C(m,j) c^j C(s, t−j) C(t−j, 2t−2j−s) (c−1)^{2t−2j−s}`. -/
def Isum (c : ℤ) (t s m : ℕ) : ℤ :=
  ∑ j ∈ range (t + 1), if 2 * j + s ≤ 2 * t then
    (m.choose j : ℤ) * c ^ j * s.choose (t - j) * ((t - j).choose (2 * t - 2 * j - s) : ℤ) *
      (c - 1) ^ (2 * t - 2 * j - s) else 0

theorem coeff_Phi_tt (c : ℤ) (t s m : ℕ) :
    ((Phi c s m).coeff t).coeff t = Isum c t s m := by
  rw [coeff_Phi, Isum]
  -- in the double sum only `k = t − j` survives
  have hj : ∀ j ∈ range (m + 1), (∑ k ∈ range (s + 1),
      if j + k = t ∧ j + s - k ≤ t then
        (m.choose j : ℤ) * c ^ j * s.choose k * (k.choose (t - (j + s - k)) : ℤ) *
          (c - 1) ^ (t - (j + s - k)) else 0) =
      if j ≤ t ∧ 2 * j + s ≤ 2 * t then
        (m.choose j : ℤ) * c ^ j * s.choose (t - j) * ((t - j).choose (2 * t - 2 * j - s) : ℤ) *
          (c - 1) ^ (2 * t - 2 * j - s) else 0 := by
    intro j _
    by_cases h : j ≤ t ∧ 2 * j + s ≤ 2 * t
    · rw [ite_eq_left h]
      by_cases hk : t - j ≤ s
      · rw [sum_eq_single (t - j)]
        · rw [ite_eq_left ⟨by omega, by omega⟩]
          rw [show t - (j + s - (t - j)) = 2 * t - 2 * j - s by omega]
        · intro k _ hk'
          rw [ite_eq_right (fun h' => hk' (by omega))]
        · intro hk'; simp at hk'; omega
      · rw [Nat.choose_eq_zero_of_lt (by omega : s < t - j)]
        simp only [Nat.cast_zero, mul_zero, zero_mul]
        refine sum_eq_zero fun k hk' => ?_
        simp only [mem_range] at hk'
        rw [ite_eq_right (fun h' => by omega)]
    · rw [ite_eq_right h]
      refine sum_eq_zero fun k _ => ite_eq_right (fun h' => h ⟨by omega, by omega⟩)
  rw [sum_congr rfl hj]
  set g : ℕ → ℤ := fun j => if 2 * j + s ≤ 2 * t then
    (m.choose j : ℤ) * c ^ j * s.choose (t - j) * ((t - j).choose (2 * t - 2 * j - s) : ℤ) *
      (c - 1) ^ (2 * t - 2 * j - s) else 0
  have hcond : ∀ j, (if j ≤ t ∧ 2 * j + s ≤ 2 * t then
      (m.choose j : ℤ) * c ^ j * s.choose (t - j) * ((t - j).choose (2 * t - 2 * j - s) : ℤ) *
        (c - 1) ^ (2 * t - 2 * j - s) else 0) = g j := by
    intro j
    simp only [g]
    by_cases h : 2 * j + s ≤ 2 * t
    · rw [ite_eq_left ⟨by omega, h⟩, ite_eq_left h]
    · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h]
  simp only [hcond]
  have hg : ∀ j, (m < j ∨ t < j) → g j = 0 := by
    intro j hj
    simp only [g]
    by_cases h : 2 * j + s ≤ 2 * t
    · rw [ite_eq_left h]
      rcases hj with hj | hj
      · rw [Nat.choose_eq_zero_of_lt hj]; simp
      · omega
    · rw [ite_eq_right h]
  have hsub : ∀ a, a ≤ max m t → (∀ j, a < j → g j = 0) →
      ∑ j ∈ range (a + 1), g j = ∑ j ∈ range (max m t + 1), g j := by
    intro a hle ha
    refine sum_subset (range_mono (Nat.succ_le_succ hle)) fun j hj hj' => ?_
    simp only [mem_range, not_lt] at hj hj'
    exact ha j (by omega)
  rw [hsub m (le_max_left _ _) (fun j hj => hg j (Or.inl hj)),
    hsub t (le_max_right _ _) (fun j hj => hg j (Or.inr hj))]

/-- **The termwise ratio bound for the increments.** For `t ≤ s ≤ 2t`, `r = 2t − s`, `c ≥ 1`:
`(c − 1)(s − t)² I(s) ≤ s (r + 1) I(s − 1)`, where `I(s) = Isum c t s m` and
`I(s − 1) = Isum c t (s − 1) (m + 1)` (the same length `n = s + m + 1`). The bound comes from
comparing the terms with the same `j`. -/
theorem Isum_ratio (c : ℕ) (hc : 1 ≤ c) (t s m : ℕ) (hts : t ≤ s) (hs2 : s ≤ 2 * t) :
    ((c : ℤ) - 1) * ((s : ℤ) - t) ^ 2 * Isum c t s m ≤
      (s : ℤ) * (2 * t - s + 1) * Isum c t (s - 1) (m + 1) := by
  have hs : 1 ≤ s ∨ t = 0 := by omega
  rcases hs with hs | ht0
  swap
  · subst ht0; have : s = 0 := by omega
    subst this; simp
  simp only [Isum, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' : j ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have hw : (0 : ℤ) ≤ (c : ℤ) - 1 := by linarith
  by_cases h : 2 * j + s ≤ 2 * t
  · rw [ite_eq_left h, ite_eq_left (by omega : 2 * j + (s - 1) ≤ 2 * t)]
    set K := t - j
    set e := 2 * t - 2 * j - s
    have he : 2 * t - 2 * j - (s - 1) = e + 1 := by omega
    rw [he]
    -- the three binomial facts
    have hb : (s - 1).choose K * s = s.choose K * (s - K) := by
      have := Nat.choose_mul_succ_eq (s - 1) K
      rw [Nat.sub_add_cancel hs] at this; exact this
    have hcK : K.choose (e + 1) * (e + 1) = K.choose e * (K - e) := Nat.choose_succ_right_eq K e
    have ha : m.choose j ≤ (m + 1).choose j := Nat.choose_le_choose j (Nat.le_succ m)
    have hsK : s - K = s - t + j := by omega
    have hKe : K - e = s - t + j := by omega
    have hb' : ((s - 1).choose K : ℤ) * s = (s.choose K : ℤ) * ((s : ℤ) - t + j) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hb
      push_cast at this; rw [this, hsK]; push_cast; rw [Nat.cast_sub hts]
    have hcK' : ((K.choose (e + 1) : ℕ) : ℤ) * (e + 1) = (K.choose e : ℤ) * ((s : ℤ) - t + j) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hcK
      push_cast at this; rw [this, hKe]; push_cast; rw [Nat.cast_sub hts]
    have ha' : (m.choose j : ℤ) ≤ ((m + 1).choose j : ℤ) := by exact_mod_cast ha
    have he1 : ((e : ℕ) : ℤ) + 1 ≤ 2 * t - s + 1 := by
      have : e ≤ 2 * t - s := by omega
      have : ((e : ℕ) : ℤ) ≤ ((2 * t - s : ℕ) : ℤ) := by exact_mod_cast this
      rw [Nat.cast_sub hs2] at this; push_cast at this; linarith
    have hts' : (t : ℤ) ≤ s := by exact_mod_cast hts
    have hst : (0 : ℤ) ≤ (s : ℤ) - t := by linarith
    have hj0 : (0 : ℤ) ≤ j := by positivity
    -- assemble
    have P0 : (0 : ℤ) ≤ (c : ℤ) ^ j * (s.choose K : ℤ) * (K.choose e : ℤ) * ((c : ℤ) - 1) ^ e :=
      by positivity
    have key : ((c : ℤ) - 1) * ((s : ℤ) - t) ^ 2 *
        ((m.choose j : ℤ) * c ^ j * s.choose K * (K.choose e : ℤ) * ((c : ℤ) - 1) ^ e) ≤
        (s : ℤ) * (e + 1) * (((m + 1).choose j : ℤ) * c ^ j * (s - 1).choose K *
          (K.choose (e + 1) : ℤ) * ((c : ℤ) - 1) ^ (e + 1)) := by
      have eR : (s : ℤ) * (e + 1) * (((m + 1).choose j : ℤ) * c ^ j * (s - 1).choose K *
          (K.choose (e + 1) : ℤ) * ((c : ℤ) - 1) ^ (e + 1)) =
          ((m + 1).choose j : ℤ) * ((c : ℤ) - 1) * ((s : ℤ) - t + j) ^ 2 *
            ((c : ℤ) ^ j * (s.choose K : ℤ) * (K.choose e : ℤ) * ((c : ℤ) - 1) ^ e) := by
        rw [pow_succ]
        linear_combination ((m + 1).choose j : ℤ) * c ^ j * ((c : ℤ) - 1) ^ e * ((c : ℤ) - 1) *
          ((K.choose (e + 1) : ℤ) * (e + 1) * hb' + (s.choose K : ℤ) * ((s : ℤ) - t + j) * hcK')
      rw [eR]
      have h1 : ((s : ℤ) - t) ^ 2 ≤ ((s : ℤ) - t + j) ^ 2 := by nlinarith
      have h2 : (m.choose j : ℤ) * ((s : ℤ) - t) ^ 2 ≤
          ((m + 1).choose j : ℤ) * ((s : ℤ) - t + j) ^ 2 :=
        mul_le_mul ha' h1 (sq_nonneg _) (by positivity)
      have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hw P0)
      nlinarith [this]
    have hT : (0 : ℤ) ≤ ((m + 1).choose j : ℤ) * c ^ j * (s - 1).choose K *
        (K.choose (e + 1) : ℤ) * ((c : ℤ) - 1) ^ (e + 1) := by positivity
    calc ((c : ℤ) - 1) * ((s : ℤ) - t) ^ 2 *
          ((m.choose j : ℤ) * c ^ j * s.choose K * (K.choose e : ℤ) * ((c : ℤ) - 1) ^ e)
        ≤ (s : ℤ) * (e + 1) * (((m + 1).choose j : ℤ) * c ^ j * (s - 1).choose K *
          (K.choose (e + 1) : ℤ) * ((c : ℤ) - 1) ^ (e + 1)) := key
      _ ≤ (s : ℤ) * (2 * t - s + 1) * (((m + 1).choose j : ℤ) * c ^ j * (s - 1).choose K *
          (K.choose (e + 1) : ℤ) * ((c : ℤ) - 1) ^ (e + 1)) := by
          apply mul_le_mul_of_nonneg_right _ hT
          exact mul_le_mul_of_nonneg_left he1 (by positivity)
  · rw [ite_eq_right h, mul_zero]
    split_ifs
    · have : (0 : ℤ) ≤ (2 * t - s + 1 : ℤ) := by
        have : (s : ℤ) ≤ 2 * t := by exact_mod_cast hs2
        linarith
      positivity
    · simp

/-! ### Qutrits: the filtered square and its transform -/

/-- The qutrit Lloyd value `L_t(i)` (`c = 8`). -/
def Lq (t n i : ℕ) : ℤ := QuditLloyd.lloyd 8 t n i

/-- The exact two-ball count `C_z` for qutrits, from its generating function. -/
noncomputable def Cq (t n z : ℕ) : ℤ := Cnt 8 t z (n - z)

/-- **The two-centre identity for qutrits** (`QuditPauli.sum_lloyd_sq_mul_krawtchouk` with
the exact count): `∑_i L(i)² K_i(z) = 9ⁿ C_z` for `z ≤ n`. -/
theorem tr_Lq_sq (t n z : ℕ) (hz : z ≤ n) :
    tr 8 n (fun i => Lq t n i ^ 2) z = 9 ^ n * Cq t n z := by
  obtain ⟨u, hu⟩ := QuditPauli.exists_weight_eq (d := 3) (ι := Fin n) (by norm_num)
    (l := z) (by simpa using hz)
  have h := QuditPauli.sum_lloyd_sq_mul_krawtchouk (d := 3) (ι := Fin n) t u
  have hc := card_twoCentre_eq_Cnt (d := 3) (ι := Fin n) t u
  simp only [Fintype.card_fin, hu, show (3 : ℕ) ^ 2 - 1 = 8 by norm_num] at h hc
  rw [tr, Cq]
  simp only [Lq, QuditLloyd.lloyd]
  rw [h, hc]
  norm_num

/-- The quadratic filter `h(i) = (n − i)(9i + n + 7t − 1)`
(Zhang–Chen, arXiv:2606.22538v2, eq. (9)). -/
def hf (t n i : ℕ) : ℤ := ((n : ℤ) - i) * (9 * i + n + 7 * t - 1)

theorem hf_eq (t n i : ℕ) :
    hf t n i = -9 * (i : ℤ) ^ 2 + (8 * n - 7 * t + 1) * i + n * (n + 7 * t - 1) := by
  simp only [hf]; ring

/-- `Fq(z) = ∑_i h(i) L(i)² K_i(z)`, the transform of the filtered square. -/
def Fq (t n z : ℕ) : ℤ := tr 8 n (fun i => hf t n i * Lq t n i ^ 2) z

/-- The filtered transform through `Top`: `81 Fq = −9 TT + 9(8n − 7t + 1) T + 81 n(n + 7t − 1) Ĝ`
with `Ĝ = tr L²`, `T = Top Ĝ`, `TT = Top (Top Ĝ)`, for `z ≤ n`. -/
theorem Fq_eq (t n z : ℕ) (hz : z ≤ n) :
    81 * Fq t n z =
      -9 * Top 8 n (Top 8 n (tr 8 n fun i => Lq t n i ^ 2)) z +
        (8 * n - 7 * t + 1) * 9 * Top 8 n (tr 8 n fun i => Lq t n i ^ 2) z +
          n * (n + 7 * t - 1) * 81 * tr 8 n (fun i => Lq t n i ^ 2) z := by
  have h := tr_quadratic 8 n (fun i => Lq t n i ^ 2) (-9) (8 * n - 7 * t + 1)
    (n * (n + 7 * t - 1)) z hz
  have e : (fun i => hf t n i * Lq t n i ^ 2) =
      fun i : ℕ => (-9 * (i : ℤ) ^ 2 + (8 * n - 7 * t + 1) * i + n * (n + 7 * t - 1)) *
        Lq t n i ^ 2 := by
    funext i; rw [hf_eq]
  rw [Fq, e]
  push_cast at h
  linarith

theorem Isum_zero (t m : ℕ) : Isum 8 t 0 m = (m.choose t : ℤ) * 8 ^ t := by
  rw [Isum, sum_eq_single t]
  · simp
  · intro j hj hjt
    have : j < t := by simp at hj; omega
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 < t - j)]; simp
  · intro h; simp at h

theorem Isum_one (t m : ℕ) (ht : 1 ≤ t) :
    Isum 8 t 1 m = 7 * 8 ^ (t - 1) * (m.choose (t - 1) : ℤ) := by
  rw [Isum, sum_eq_single (t - 1)]
  · rw [ite_eq_left (by omega), show t - (t - 1) = 1 by omega,
      show 2 * t - 2 * (t - 1) - 1 = 1 by omega]
    simp only [Nat.choose_self, Nat.cast_one, mul_one, pow_one]
    norm_num; ring
  · intro j hj hjt
    simp only [mem_range] at hj
    by_cases h : 2 * j + 1 ≤ 2 * t
    · rw [ite_eq_left h, Nat.choose_eq_zero_of_lt (by omega : 1 < t - j)]; simp
    · rw [ite_eq_right h]
  · intro h; simp only [mem_range, not_lt] at h; omega

/-- The increments `C_0 − C_1` and `C_1 − C_2`. -/
theorem Cq_sub_zero (t n : ℕ) (hn : 1 ≤ n) :
    Cq t n 0 - Cq t n 1 = ((n - 1).choose t : ℤ) * 8 ^ t := by
  have h := Cnt_sub 8 t 0 (n - 1)
  rw [coeff_Phi_tt, Isum_zero, show n - 1 + 1 = n by omega] at h
  simpa [Cq] using h

theorem Cq_sub_one (t n : ℕ) (ht : 1 ≤ t) (hn : 2 ≤ n) :
    Cq t n 1 - Cq t n 2 = 7 * 8 ^ (t - 1) * ((n - 2).choose (t - 1) : ℤ) := by
  have h := Cnt_sub 8 t 1 (n - 2)
  rw [coeff_Phi_tt, Isum_one t _ ht, show n - 2 + 1 = n - 1 by omega] at h
  simpa [Cq] using h

/-- **The moment identity** (Zhang–Chen, Supplemental Material (S230)–(S232)): the filter does
not change the value at the origin, `Fq(0) = h(0) ∑_i L(i)² K_i(0)`. -/
theorem Fq_zero (t n : ℕ) (ht : 1 ≤ t) (hn : 2 ≤ n) :
    Fq t n 0 = n * (n + 7 * t - 1) * tr 8 n (fun i => Lq t n i ^ 2) 0 := by
  have h := Fq_eq t n 0 (by omega)
  have g0 := tr_Lq_sq t n 0 (by omega)
  have g1 := tr_Lq_sq t n 1 (by omega)
  have g2 := tr_Lq_sq t n 2 hn
  have d0 := Cq_sub_zero t n (by omega)
  have d1 := Cq_sub_one t n ht hn
  have hb : ((n : ℤ) - 1) * ((n - 2).choose (t - 1) : ℤ) = ((n - 1).choose t : ℤ) * t := by
    have := Nat.add_one_mul_choose_eq (n - 2) (t - 1)
    rw [show n - 2 + 1 = n - 1 by omega, show t - 1 + 1 = t by omega] at this
    have hc : (((n - 1 : ℕ) : ℤ)) = (n : ℤ) - 1 := by omega
    rw [← hc]; exact_mod_cast this
  have h8 : (8 : ℤ) ^ t = 8 * 8 ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
  simp only [Top] at h
  push_cast at h
  norm_num at h
  rw [g0, g1, g2] at h
  rw [g0]
  have key : 81 * Fq t n 0 = 81 * ((n : ℤ) * (n + 7 * t - 1) * (9 ^ n * Cq t n 0)) := by
    rw [h]
    linear_combination (72 * (n : ℤ) * 9 ^ n) *
      (8 * ((n : ℤ) - 1) * d1 - 7 * t * d0 + 56 * 8 ^ (t - 1) * hb -
        7 * t * ((n - 1).choose t : ℤ) * h8)
  linarith

/-- The filtered transform in terms of the exact counts:
`Qq(z) = −9 Top(Top C)(z) + 9(8n − 7t + 1) Top C(z) + 81 n(n + 7t − 1) C(z)`. -/
noncomputable def Qq (t n z : ℕ) : ℤ :=
  -9 * Top 8 n (Top 8 n (Cq t n)) z + (8 * n - 7 * t + 1) * 9 * Top 8 n (Cq t n) z +
    n * (n + 7 * t - 1) * 81 * Cq t n z

/-- **The filtered transform**: `81 ∑_i h(i) L(i)² K_i(z) = 9ⁿ Qq(z)` for `z ≤ n`. -/
theorem Fq_eq_Qq (t n z : ℕ) (hz : z ≤ n) : 81 * Fq t n z = 9 ^ n * Qq t n z := by
  have hG : ∀ w, w ≤ n → tr 8 n (fun i => Lq t n i ^ 2) w = 9 ^ n * Cq t n w :=
    fun w hw => tr_Lq_sq t n w hw
  have hT : ∀ w, w ≤ n → Top 8 n (tr 8 n fun i => Lq t n i ^ 2) w =
      9 ^ n * Top 8 n (Cq t n) w := by
    intro w hw
    rw [← Top_smul]
    exact Top_congr' 8 n _ _ w hw (fun v hv => hG v (by omega)) (fun hl => hG _ hl)
  have hTT : Top 8 n (Top 8 n (tr 8 n fun i => Lq t n i ^ 2)) z =
      9 ^ n * Top 8 n (Top 8 n (Cq t n)) z := by
    rw [← Top_smul]
    exact Top_congr' 8 n _ _ z hz (fun v hv => hT v (by omega)) (fun hl => hT _ hl)
  rw [Fq_eq t n z hz, hTT, hT z hz, hG z hz, Qq]
  ring

/-- The coefficients `[U^A V^B] Φ_s` vanish when `A + B < s`. -/
theorem coeff_Phi_eq_zero (c : ℤ) (s m A B : ℕ) (h : A + B < s) :
    ((Phi c s m).coeff B).coeff A = 0 := by
  rw [coeff_Phi]
  refine sum_eq_zero fun j _ => sum_eq_zero fun k hk => ite_eq_right fun h' => ?_
  simp only [mem_range] at hk
  omega

/-- Two balls of radius `t` at distance `z > 2t` are disjoint: `C_z = 0`. -/
theorem Cq_eq_zero (t n z : ℕ) (hz : 2 * t < z) : Cq t n z = 0 := by
  rw [Cq, Cnt]
  refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => coeff_Phi_eq_zero _ _ _ _ _ ?_
  simp only [mem_range] at hp hq
  omega

theorem Isum_nonneg (t s m : ℕ) : 0 ≤ Isum 8 t s m := by
  refine sum_nonneg fun j _ => ?_
  split_ifs
  · positivity
  · rfl

/-- `C_{2t} = I(2t)` and `C_{2t−1} = I(2t − 1) + C_{2t}`. -/
theorem Cq_two_t (t n : ℕ) (hn : 2 * t + 1 ≤ n) :
    Cq t n (2 * t) = Isum 8 t (2 * t) (n - 2 * t - 1) := by
  have h := Cnt_sub 8 t (2 * t) (n - 2 * t - 1)
  rw [coeff_Phi_tt, show n - 2 * t - 1 + 1 = n - 2 * t by omega] at h
  have h0 : Cnt 8 t (2 * t + 1) (n - 2 * t - 1) = 0 := by
    have := Cq_eq_zero t n (2 * t + 1) (by omega)
    rwa [Cq, show n - (2 * t + 1) = n - 2 * t - 1 by omega] at this
  rw [Cq, ← h, h0, sub_zero]

theorem Cq_two_t_sub (t n : ℕ) (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ n) :
    Cq t n (2 * t - 1) - Cq t n (2 * t) = Isum 8 t (2 * t - 1) (n - 2 * t) := by
  have h := Cnt_sub 8 t (2 * t - 1) (n - 2 * t)
  rw [coeff_Phi_tt, show 2 * t - 1 + 1 = 2 * t by omega] at h
  rw [Cq, Cq, ← h, show n - (2 * t - 1) = n - 2 * t + 1 by omega]

/-- **The filtered transform beyond the overlap is nonpositive** (Zhang–Chen, Supplemental
Material, after (S243)): `Qq(z) ≤ 0` for `z ≥ 2t + 1`, when `8n ≤ 7t² + 23t + 8`. -/
theorem Qq_nonpos (t n z : ℕ) (ht : 1 ≤ t) (hn : 2 * t + 1 ≤ n) (hz : 2 * t + 1 ≤ z)
    (hn2 : 8 * n ≤ 7 * t ^ 2 + 23 * t + 8) : Qq t n z ≤ 0 := by
  have hC : ∀ w, 2 * t < w → Cq t n w = 0 := fun w hw => Cq_eq_zero t n w hw
  -- `Top C` vanishes from `2t + 2` on
  have hT : ∀ w, 2 * t + 2 ≤ w → Top 8 n (Cq t n) w = 0 := by
    intro w hw
    simp only [Top, hC w (by omega), hC (w + 1) (by omega), hC (w - 1) (by omega)]; ring
  rcases Nat.lt_or_ge z (2 * t + 3) with hz3 | hz3
  · set A := Cq t n (2 * t)
    have hA : 0 ≤ A := by simp only [A]; rw [Cq_two_t t n hn]; exact Isum_nonneg _ _ _
    have hT1 : Top 8 n (Cq t n) (2 * t + 1) = -((2 * t + 1 : ℕ) : ℤ) * A := by
      simp only [Top, hC (2 * t + 1) (by omega), hC (2 * t + 1 + 1) (by omega),
        show 2 * t + 1 - 1 = 2 * t by omega, A]; push_cast; ring
    rcases Nat.lt_or_ge z (2 * t + 2) with hz2 | hz2
    · -- `z = 2t + 1`
      obtain rfl : z = 2 * t + 1 := by omega
      set B := Cq t n (2 * t - 1)
      have hR := QuditBridge.Isum_ratio 8 (by norm_num) t (2 * t) (n - 2 * t - 1) (by omega) le_rfl
      rw [show n - 2 * t - 1 + 1 = n - 2 * t by omega] at hR
      simp only [Nat.cast_ofNat] at hR
      rw [← Cq_two_t t n hn, ← Cq_two_t_sub t n ht hn] at hR
      push_cast at hR
      have hT0 : Top 8 n (Cq t n) (2 * t) =
          (8 * ((n : ℤ) - (2 * t : ℕ)) + (2 * t : ℕ)) * A - (2 * t : ℕ) * B := by
        simp only [Top, hC (2 * t + 1) (by omega), A, B]; ring
      have hTT : Top 8 n (Top 8 n (Cq t n)) (2 * t + 1) =
          (8 * ((n : ℤ) - (2 * t + 1 : ℕ)) + (2 * t + 1 : ℕ)) * (-((2 * t + 1 : ℕ) : ℤ) * A) -
            (2 * t + 1 : ℕ) * ((8 * ((n : ℤ) - (2 * t : ℕ)) + (2 * t : ℕ)) * A -
              (2 * t : ℕ) * B) := by
        rw [Top, hT1, hT (2 * t + 1 + 1) (by omega), show 2 * t + 1 - 1 = 2 * t by omega, hT0]
        ring
      simp only [Qq, hTT, hT1, hC (2 * t + 1) (by omega)]
      push_cast at hR ⊢
      have hn' : (8 : ℤ) * n ≤ 7 * t ^ 2 + 23 * t + 8 := by exact_mod_cast hn2
      have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
      nlinarith [mul_nonneg hA (by linarith : (0 : ℤ) ≤ 7 * t ^ 2 + 23 * t + 8 - 8 * n)]
    · -- `z = 2t + 2`
      obtain rfl : z = 2 * t + 2 := by omega
      have hTT : Top 8 n (Top 8 n (Cq t n)) (2 * t + 2) =
          ((2 * t + 2 : ℕ) : ℤ) * ((2 * t + 1 : ℕ) : ℤ) * A := by
        rw [Top, hT (2 * t + 2) le_rfl, hT (2 * t + 2 + 1) (by omega),
          show 2 * t + 2 - 1 = 2 * t + 1 by omega, hT1]; ring
      rw [Qq, hTT, hT (2 * t + 2) le_rfl, hC (2 * t + 2) (by omega)]
      push_cast
      nlinarith
  · -- `z ≥ 2t + 3`
    have hTT : Top 8 n (Top 8 n (Cq t n)) z = 0 := by
      rw [Top, hT z (by omega), hT (z + 1) (by omega), hT (z - 1) (by omega)]; ring
    rw [Qq, hTT, hT z (by omega), hC z (by omega)]; ring_nf; rfl

/-! ### The tail: `Qq ≤ 0` from ratio bounds on the increments -/

/-- The increment `I(k) = C_k − C_{k+1}` for qutrits. -/
theorem Cq_sub_succ (t n k : ℕ) (hk : k + 1 ≤ n) :
    Cq t n k - Cq t n (k + 1) = Isum 8 t k (n - k - 1) := by
  have h := Cnt_sub 8 t k (n - k - 1)
  rw [coeff_Phi_tt, show n - k - 1 + 1 = n - k by omega] at h
  rw [Cq, Cq, ← h, show n - (k + 1) = n - k - 1 by omega]

/-- The ratio bound `ℓ_k = 7 (k − t)² / (k (2t − k + 1))`. -/
def ell (t k : ℕ) : ℚ := 7 * ((k : ℚ) - t) ^ 2 / (k * (2 * t - k + 1))

/-- `ℓ_k I(k) ≤ I(k − 1)` for `t ≤ k ≤ 2t`, `k + 1 ≤ n`. -/
theorem ell_mul_le (t n k : ℕ) (htk : t ≤ k) (hk : k ≤ 2 * t) (hk1 : 1 ≤ k) (hn : k + 1 ≤ n) :
    ell t k * (Cq t n k - Cq t n (k + 1) : ℤ) ≤ (Cq t n (k - 1) - Cq t n k : ℤ) := by
  have hr := Isum_ratio 8 (by norm_num) t k (n - k - 1) htk hk
  rw [show n - k - 1 + 1 = n - (k - 1) - 1 by omega] at hr
  rw [Cq_sub_succ t n k hn, show Cq t n (k - 1) - Cq t n k = Cq t n (k - 1) - Cq t n (k - 1 + 1)
    by rw [Nat.sub_add_cancel hk1], Cq_sub_succ t n (k - 1) (by omega)]
  have hd : (0 : ℚ) < (k : ℚ) * (2 * t - k + 1) := by
    have : (k : ℚ) ≤ 2 * t := by exact_mod_cast hk
    have : (1 : ℚ) ≤ k := by exact_mod_cast hk1
    positivity
  rw [ell, div_mul_eq_mul_div, div_le_iff₀ hd]
  simp only [Nat.cast_ofNat] at hr
  have hr' : (((8 : ℤ) - 1) * ((k : ℤ) - t) ^ 2 * Isum 8 t k (n - k - 1) : ℚ) ≤
      ((k : ℤ) * (2 * t - k + 1) * Isum 8 t (k - 1) (n - (k - 1) - 1) : ℚ) := by
    exact_mod_cast hr
  push_cast at hr' ⊢
  linarith

/-- `ℓ` increases from `t` on. -/
theorem ell_mono (t k : ℕ) (htk : t ≤ k) (hk : k + 1 ≤ 2 * t) : ell t k ≤ ell t (k + 1) := by
  have h1 : (t : ℚ) ≤ k := by exact_mod_cast htk
  have h2 : (k : ℚ) + 1 ≤ 2 * t := by exact_mod_cast hk
  have ht : (1 : ℚ) ≤ t := by
    have : 1 ≤ t := by omega
    exact_mod_cast this
  rw [ell, ell, div_le_div_iff₀ (by nlinarith) (by push_cast; nlinarith)]
  push_cast
  have a : ((k : ℚ) - t) ^ 2 ≤ ((k : ℚ) + 1 - t) ^ 2 := by nlinarith
  have b : ((k : ℚ) + 1) * (2 * t - (k + 1) + 1) ≤ k * (2 * t - k + 1) := by nlinarith
  have c0 : (0 : ℚ) ≤ ((k : ℚ) + 1) * (2 * t - (k + 1) + 1) := by nlinarith
  nlinarith [mul_le_mul a b c0 (by positivity)]

/-- **The geometric tail bound.** If `ℓ_k > 1` then `(ℓ_k − 1) C_k ≤ I(k − 1)`, for
`t + 1 ≤ k ≤ 2t`, `2t + 1 ≤ n`. -/
theorem geom_tail (t n : ℕ) (hn : 2 * t + 1 ≤ n) :
    ∀ r, ∀ k, k + r = 2 * t → t + 1 ≤ k → 1 < ell t k →
      (ell t k - 1) * (Cq t n k : ℚ) ≤ (Cq t n (k - 1) - Cq t n k : ℤ) := by
  intro r
  induction r with
  | zero =>
    intro k hk htk hl
    rw [add_zero] at hk; subst hk
    have h := ell_mul_le t n (2 * t) (by omega) le_rfl (by omega) hn
    rw [Cq_eq_zero t n (2 * t + 1) (by omega), sub_zero] at h
    have hC : (0 : ℚ) ≤ Cq t n (2 * t) := by
      rw [Cq_two_t t n hn]; exact_mod_cast Isum_nonneg _ _ _
    push_cast at h ⊢
    nlinarith
  | succ r ih =>
    intro k hk htk hl
    have hmono := ell_mono t k (by omega) (by omega)
    have hl' : 1 < ell t (k + 1) := lt_of_lt_of_le hl hmono
    have h1 := ih (k + 1) (by omega) (by omega) hl'
    rw [Nat.add_sub_cancel] at h1
    have h2 := ell_mul_le t n k (by omega) (by omega) (by omega) (by omega)
    -- `C_k = I(k) + C_{k+1}` and `(ℓ_{k+1} − 1) C_{k+1} ≤ I(k)`
    have hI0 : (0 : ℚ) ≤ ((Cq t n k - Cq t n (k + 1) : ℤ) : ℚ) := by
      rw [Cq_sub_succ t n k (by omega)]; exact_mod_cast Isum_nonneg _ _ _
    have hpos : (0 : ℚ) < ell t (k + 1) - 1 := by linarith
    push_cast at h1 h2 hI0 ⊢
    -- `(ℓ_k − 1) C_k ≤ (ℓ_k − 1)(1 + 1/(ℓ_{k+1} − 1)) I(k) ≤ ℓ_k I(k) ≤ I(k − 1)`
    have hC1 : (Cq t n (k + 1) : ℚ) ≤ ((Cq t n k : ℚ) - Cq t n (k + 1)) / (ell t (k + 1) - 1) := by
      rw [le_div_iff₀ hpos]; linarith
    have key : (ell t k - 1) * (Cq t n k : ℚ) ≤ ell t k * ((Cq t n k : ℚ) - Cq t n (k + 1)) := by
      have e : (Cq t n k : ℚ) = ((Cq t n k : ℚ) - Cq t n (k + 1)) + Cq t n (k + 1) := by ring
      set x := (Cq t n k : ℚ) - Cq t n (k + 1)
      have hx : (Cq t n (k + 1) : ℚ) ≤ x / (ell t (k + 1) - 1) := hC1
      have hy : x / (ell t (k + 1) - 1) ≤ x / (ell t k - 1) :=
        div_le_div_of_nonneg_left hI0 (by linarith) (by linarith)
      have hz : (ell t k - 1) * (x / (ell t k - 1)) = x := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left (hx.trans hy) (by linarith : (0 : ℚ) ≤ ell t k - 1)]
    linarith

/-- The coefficients of `Qq(s) = ∑_{|d| ≤ 2} a_d C_{s+d}` (`A(w) = 8(n−w) + w`, `B(w) = 8(n−w)`). -/
def qa (t n s : ℕ) (d : ℤ) : ℚ :=
  let A : ℚ → ℚ := fun w => 8 * ((n : ℚ) - w) + w
  let B : ℚ → ℚ := fun w => 8 * ((n : ℚ) - w)
  let β : ℚ := 8 * n - 7 * t + 1
  let γ : ℚ := n * (n + 7 * t - 1)
  let s' : ℚ := s
  if d = 2 then -9 * B s' * B (s' + 1)
  else if d = 1 then 9 * (A s' * B s' + B s' * A (s' + 1)) - 9 * β * B s'
  else if d = 0 then -9 * (A s' ^ 2 + (s' + 1) * B s' + s' * B (s' - 1)) + 9 * β * A s' + 81 * γ
  else if d = -1 then 9 * s' * (A s' + A (s' - 1)) - 9 * β * s'
  else -9 * s' * (s' - 1)

theorem Qq_expand (t n s : ℕ) (hs : 2 ≤ s) :
    (Qq t n s : ℚ) = qa t n s (-2) * Cq t n (s - 2) + qa t n s (-1) * Cq t n (s - 1) +
      qa t n s 0 * Cq t n s + qa t n s 1 * Cq t n (s + 1) + qa t n s 2 * Cq t n (s + 2) := by
  simp only [Qq, Top, qa]
  rw [show s + 1 - 1 = s by omega, show s - 1 + 1 = s by omega, show s - 1 - 1 = s - 2 by omega,
    show s + 1 + 1 = s + 2 by omega]
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ s)]
  norm_num
  ring

/-- **The tail condition** at `s`: nonnegative increment coefficients (except the last), and
`k₋₁ + k₀/ℓ_s + (k₁ + k₂ g)/(ℓ_s ℓ_{s+1}) ≤ −k₋₂ ℓ_{s−1}` with `g = 1/(ℓ_{s+2} − 1)` (or `0`
past `2t`). -/
def TailOK (t n s : ℕ) : Prop :=
  let km2 := qa t n s (-2)
  let km1 := km2 + qa t n s (-1)
  let k0 := km1 + qa t n s 0
  let k1 := k0 + qa t n s 1
  let k2 := k1 + qa t n s 2
  let g : ℚ := if s + 2 ≤ 2 * t then 1 / (ell t (s + 2) - 1) else 0
  0 ≤ km1 ∧ 0 ≤ k0 ∧ 0 ≤ k1 ∧ 0 ≤ k2 ∧ (s + 2 ≤ 2 * t → 1 < ell t (s + 2)) ∧
    0 < ell t s ∧ (s + 1 ≤ 2 * t → 0 < ell t (s + 1)) ∧
    km1 + k0 / ell t s + (k1 + k2 * g) / (ell t s * ell t (s + 1)) ≤ -km2 * ell t (s - 1)

/-- **The tail.** If `TailOK t n s` for `t + 2 ≤ s ≤ 2t` and `2t + 1 ≤ n`, then `Qq(s) ≤ 0`. -/
theorem Qq_nonpos_of_tail (t n s : ℕ) (hts : t + 2 ≤ s) (hs : s ≤ 2 * t) (hn : 2 * t + 1 ≤ n)
    (h : TailOK t n s) : Qq t n s ≤ 0 := by
  obtain ⟨hm1, h0, h1, h2, hg1, hl0, hl1, hmain⟩ := h
  set km2 := qa t n s (-2)
  set km1 := km2 + qa t n s (-1)
  set k0 := km1 + qa t n s 0
  set k1 := k0 + qa t n s 1
  set k2 := k1 + qa t n s 2
  set g : ℚ := if s + 2 ≤ 2 * t then 1 / (ell t (s + 2) - 1) else 0
  set x : ℕ → ℚ := fun k => ((Cq t n k - Cq t n (k + 1) : ℤ) : ℚ)
  have hx0 : ∀ k, k + 1 ≤ n → 0 ≤ x k := fun k hk => by
    simp only [x]; rw [Cq_sub_succ t n k hk]; exact_mod_cast Isum_nonneg _ _ _
  -- the ratio facts
  have F1 : ell t (s - 1) * x (s - 1) ≤ x (s - 2) := by
    have := ell_mul_le t n (s - 1) (by omega) (by omega) (by omega) (by omega)
    simp only [x]; rw [show s - 1 - 1 = s - 2 by omega, show s - 1 + 1 = s by omega] at this
    rw [show s - 2 + 1 = s - 1 by omega, show s - 1 + 1 = s by omega]; exact this
  have F2 : ell t s * x s ≤ x (s - 1) := by
    have := ell_mul_le t n s (by omega) hs (by omega) (by omega)
    simp only [x]; rw [show s - 1 + 1 = s by omega]; exact this
  have F3 : ell t (s + 1) * x (s + 1) ≤ x s := by
    rcases Nat.lt_or_ge s (2 * t) with hl | hl
    · have := ell_mul_le t n (s + 1) (by omega) (by omega) (by omega) (by omega)
      simp only [x]; rw [Nat.add_sub_cancel] at this; exact this
    · have hz : x (s + 1) = 0 := by
        simp only [x, Cq_eq_zero t n (s + 1) (by omega), Cq_eq_zero t n (s + 1 + 1) (by omega)]
        simp
      rw [hz, mul_zero]; exact hx0 s (by omega)
  have F4 : (Cq t n (s + 2) : ℚ) ≤ g * x (s + 1) := by
    simp only [g]
    split_ifs with hs2
    · have hl := hg1 hs2
      have := geom_tail t n hn (2 * t - (s + 2)) (s + 2) (by omega) (by omega) hl
      rw [show s + 2 - 1 = s + 1 by omega] at this
      have hp : (0 : ℚ) < ell t (s + 2) - 1 := by linarith
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hp]
      simp only [x]; rw [show s + 1 + 1 = s + 2 by omega]; linarith
    · rw [Cq_eq_zero t n (s + 2) (by omega)]; simp
  -- the expansion in increments
  have hE := Qq_expand t n s (by omega)
  have hC : (Qq t n s : ℚ) = k2 * Cq t n (s + 2) + k1 * x (s + 1) + k0 * x s +
      km1 * x (s - 1) + km2 * x (s - 2) := by
    rw [hE]
    simp only [x, k2, k1, k0, km1, km2]
    rw [show s - 1 + 1 = s by omega, show s - 2 + 1 = s - 1 by omega,
      show s + 1 + 1 = s + 2 by omega]
    push_cast; ring
  -- bound everything by `y = x (s − 1)`
  set y := x (s - 1)
  have hy : 0 ≤ y := hx0 (s - 1) (by omega)
  have hxs : x s ≤ y / ell t s := by rw [le_div_iff₀ hl0]; linarith
  have hxs1 : x (s + 1) ≤ y / (ell t s * ell t (s + 1)) := by
    rcases Nat.lt_or_ge s (2 * t) with hl | hl
    · have hp := hl1 (by omega)
      rw [le_div_iff₀ (mul_pos hl0 hp)]
      nlinarith [mul_le_mul_of_nonneg_left F3 hl0.le]
    · have hz : x (s + 1) = 0 := by
        simp only [x, Cq_eq_zero t n (s + 1) (by omega), Cq_eq_zero t n (s + 1 + 1) (by omega)]
        simp
      have he : ell t (s + 1) = 0 := by
        have : (2 * (t : ℚ) - ((s + 1 : ℕ) : ℚ) + 1) = 0 := by
          push_cast; have : (s : ℚ) = 2 * t := by exact_mod_cast (by omega : s = 2 * t)
          linarith
        rw [ell, this, mul_zero, div_zero]
      rw [hz, he, mul_zero, div_zero]
  have hg0 : 0 ≤ g := by
    simp only [g]; split_ifs with hs2
    · have := hg1 hs2; exact div_nonneg zero_le_one (by linarith)
    · rfl
  have hkm2 : km2 ≤ 0 := by
    simp only [km2, qa]; norm_num
    have : (2 : ℚ) ≤ s := by exact_mod_cast (by omega : 2 ≤ s)
    nlinarith
  have hx2 : ell t (s - 1) * y ≤ x (s - 2) := F1
  have hfin : (Qq t n s : ℚ) ≤ y * (km1 + k0 / ell t s + (k1 + k2 * g) /
      (ell t s * ell t (s + 1)) + km2 * ell t (s - 1)) := by
    rw [hC]
    have e1 : k2 * (Cq t n (s + 2) : ℚ) ≤ k2 * g * (y / (ell t s * ell t (s + 1))) := by
      have := mul_le_mul_of_nonneg_left F4 h2
      have := mul_le_mul_of_nonneg_left hxs1 (mul_nonneg h2 hg0)
      nlinarith
    have e2 : k1 * x (s + 1) ≤ k1 * (y / (ell t s * ell t (s + 1))) :=
      mul_le_mul_of_nonneg_left hxs1 h1
    have e3 : k0 * x s ≤ k0 * (y / ell t s) := mul_le_mul_of_nonneg_left hxs h0
    have e4 : km2 * x (s - 2) ≤ km2 * (ell t (s - 1) * y) := mul_le_mul_of_nonpos_left hx2 hkm2
    have eq : y * (km1 + k0 / ell t s + (k1 + k2 * g) / (ell t s * ell t (s + 1)) +
        km2 * ell t (s - 1)) = k2 * g * (y / (ell t s * ell t (s + 1))) +
          k1 * (y / (ell t s * ell t (s + 1))) + k0 * (y / ell t s) + km1 * y +
            km2 * (ell t (s - 1) * y) := by ring
    rw [eq]; linarith
  have hneg : km1 + k0 / ell t s + (k1 + k2 * g) / (ell t s * ell t (s + 1)) +
      km2 * ell t (s - 1) ≤ 0 := by linarith
  have : (Qq t n s : ℚ) ≤ 0 := hfin.trans (mul_nonpos_of_nonneg_of_nonpos hy hneg)
  exact_mod_cast this

theorem Lq_zero (t n : ℕ) : Lq t n 0 = ∑ i ∈ range (t + 1), (8 : ℤ) ^ i * (n.choose i : ℤ) := by
  simp only [Lq, QuditLloyd.lloyd, krawtchouk_zero_right]; push_cast; rfl

theorem Cq_zero (t n : ℕ) : Cq t n 0 = ∑ i ∈ range (t + 1), (8 : ℤ) ^ i * (n.choose i : ℤ) := by
  have hc := card_twoCentre_eq_Cnt (d := 3) (ι := Fin n) t 0
  have hb := QuditPauli.card_ball (d := 3) (ι := Fin n) t
  have hw : Symp.weight (0 : Symp (Fin n) (ZMod 3)) = 0 := Symp.weight_eq_zero.2 rfl
  rw [hw] at hc
  simp only [Fintype.card_fin] at hc hb
  rw [hb] at hc
  push_cast at hc
  norm_num at hc
  rw [Cq, Nat.sub_zero, ← hc]

theorem Lq_zero_pos (t n : ℕ) : 0 < Lq t n 0 := by
  rw [Lq_zero, sum_range_succ']
  have : 0 ≤ ∑ i ∈ range t, (8 : ℤ) ^ (i + 1) * ((n.choose (i + 1) : ℕ) : ℤ) :=
    sum_nonneg fun i _ => by positivity
  simp; linarith

/-- The bridge inequality at a tail shell: `TailOK` gives `V Qq(j) ≤ 0 ≤ 81 h(j) L(j)²`. -/
theorem core_of_tail (t n j : ℕ) (htj : t + 2 ≤ j) (hj : j ≤ 2 * t) (hn : 2 * t + 1 ≤ n)
    (h : TailOK t n j) : Lq t n 0 * Qq t n j ≤ 81 * hf t n j * Lq t n j ^ 2 := by
  have hq := Qq_nonpos_of_tail t n j htj hj hn h
  have hV := Lq_zero_pos t n
  have hh : 0 ≤ hf t n j := by
    simp only [hf]
    have : (j : ℤ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
    have : (0 : ℤ) ≤ 9 * j + n + 7 * t - 1 := by
      have : (1 : ℤ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have : (0 : ℤ) ≤ j := by positivity
      have : (0 : ℤ) ≤ t := by positivity
      linarith
    nlinarith
  nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℤ) ≤ 81) hh) (sq_nonneg (Lq t n j)),
    mul_nonpos_of_nonneg_of_nonpos hV.le hq]


/-- **The remaining inequality of the qutrit bridge**, on the overlapping shells:
`V · Qq(j) ≤ 81 h(j) L(j)²` for `1 ≤ j ≤ 2t`, i.e. `F(j) ≤ (9ⁿ/V) f(j)` for the filtered
square. See `QuditBridge.Middle.core` for the range needed in `Qutrit.lean`. -/
def BridgeCore (t n : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ 2 * t → Lq t n 0 * Qq t n j ≤ 81 * hf t n j * Lq t n j ^ 2

end QuditBridge

namespace QCode

open Module QuditBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → ZMod 3))

/-- **The qutrit quantum Hamming bound from the bridge inequality.** Let `Q` be a qutrit code
with `K ≥ 2`, distance at least `2t + 1`, `t ≥ 2`, and length `n` with `8n ≤ 7t² + 23t + 8`. If
`BridgeCore t n` holds, then `K V_t(n) ≤ 3ⁿ`. The proof is the Li–Xing bound with Zhang–Chen's
quadratic-filtered Lloyd square `f_i = h(i) L(i)²` (arXiv:2606.22538v2, eq. (9)), the moment
identity `QuditBridge.Fq_zero`, and `QuditBridge.Qq_nonpos` beyond the overlap. The hypothesis
`BridgeCore t n` is discharged in the remaining range by `QuditBridge.Middle.core`. -/
theorem quditHammingBound_three_of_core (t : ℕ) (ht : 2 ≤ t) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => ZMod 3) Q (2 * t + 1))
    (hn2 : 8 * Fintype.card ι ≤ 7 * t ^ 2 + 23 * t + 8)
    (hcore : BridgeCore t (Fintype.card ι)) :
    finrank ℂ Q * quditVolume 3 t (Fintype.card ι) ≤ 3 ^ Fintype.card ι := by
  set n := Fintype.card ι
  have hQ : Q ≠ ⊥ := by rintro rfl; simp at hK
  have hn := two_mul_add_one_le_card_of_distGE hK (δ := 2 * t) hd
  set V : ℤ := Lq t n 0
  have hV : 0 < V := Lq_zero_pos t n
  have hVv : (quditVolume 3 t n : ℤ) = V := by
    simp only [V, Lq_zero, quditVolume]; push_cast; norm_num
  set f : ℕ → ℝ := fun i => ((hf t n i * Lq t n i ^ 2 : ℤ) : ℝ)
  have hsum : ∀ j, ∑ i ∈ range (n + 1), f i * (krawtchouk (3 ^ 2 - 1) n i j : ℝ) =
      ((Fq t n j : ℤ) : ℝ) := by
    intro j
    simp only [f, Fq, tr, show (3 : ℕ) ^ 2 - 1 = 8 by norm_num]; push_cast; rfl
  have h81 : ∀ j, j ≤ n → ((Fq t n j : ℤ) : ℝ) = 9 ^ n * (Qq t n j : ℝ) / 81 := by
    intro j hj
    have := Fq_eq_Qq t n j hj
    have h' : ((81 * Fq t n j : ℤ) : ℝ) = ((9 ^ n * Qq t n j : ℤ) : ℝ) := by rw [this]
    push_cast at h'; linarith
  have hVr : (0 : ℝ) < V := by exact_mod_cast hV
  have hlx := Q.quditLiXing hQ hd f (9 ^ n / V) (fun i hi => ?_) ?_ (fun j hj hj2 => ?_)
    (fun j hj hj2 => ?_)
  · -- conclusion
    rw [le_div_iff₀ hVr] at hlx
    have h9 : (9 : ℝ) ^ n = (3 : ℝ) ^ n * 3 ^ n := by rw [← mul_pow]; norm_num
    rw [h9] at hlx
    push_cast at hlx
    have h3 : (0 : ℝ) < 3 ^ n := by positivity
    have h4 : (3 : ℝ) ^ n * ((finrank ℂ Q : ℝ) * V) ≤ 3 ^ n * 3 ^ n := by linarith
    have : (finrank ℂ Q : ℝ) * V ≤ 3 ^ n := le_of_mul_le_mul_left h4 h3
    have hVq : ((quditVolume 3 t n : ℕ) : ℝ) = V := by exact_mod_cast hVv
    rw [← hVq] at this
    exact_mod_cast this
  · -- `f ≥ 0`
    have : 0 ≤ hf t n i := by
      simp only [hf]
      have : (i : ℤ) ≤ n := by exact_mod_cast hi
      have : (0 : ℤ) ≤ 9 * i + n + 7 * t - 1 := by
        have : (1 : ℤ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        have : (0 : ℤ) ≤ i := by positivity
        have : (0 : ℤ) ≤ t := by positivity
        linarith
      nlinarith
    have h' : (0 : ℤ) ≤ hf t n i * Lq t n i ^ 2 := mul_nonneg this (sq_nonneg _)
    simp only [f]; exact_mod_cast h'
  · -- `f 0 > 0`
    have h0 : (0 : ℤ) < hf t n 0 := by
      simp only [hf]; push_cast
      have : (1 : ℤ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    have h' : (0 : ℤ) < hf t n 0 * Lq t n 0 ^ 2 := mul_pos h0 (pow_pos hV 2)
    simp only [f]; exact_mod_cast h'
  · -- beyond the overlap
    rw [hsum, h81 j hj]
    have := Qq_nonpos t n j (by omega) (by omega) hj2 hn2
    have : (Qq t n j : ℝ) ≤ 0 := by exact_mod_cast this
    have : (0 : ℝ) < 9 ^ n := by positivity
    nlinarith
  · -- the overlapping shells and the origin
    rw [hsum]
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · have h0 := Fq_zero t n (by omega) (by omega)
      rw [tr_Lq_sq t n 0 (by omega), Cq_zero, ← Lq_zero] at h0
      refine le_of_eq ?_
      have h0' : ((Fq t n 0 : ℤ) : ℝ) = (n : ℝ) * (n + 7 * t - 1) * (9 ^ n * V) := by
        rw [h0]; push_cast; rfl
      simp only [f, hf]
      rw [h0']
      push_cast
      field_simp
      ring
    · rw [h81 j hj]
      have hc := hcore j hj1 (by omega)
      have hc' : (V : ℝ) * (Qq t n j : ℝ) ≤ 81 * (hf t n j : ℝ) * (Lq t n j : ℝ) ^ 2 := by
        exact_mod_cast hc
      simp only [f]; push_cast
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 81), div_mul_eq_mul_div, div_mul_eq_mul_div,
        le_div_iff₀ hVr]
      have : (0 : ℝ) < 9 ^ n := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hc' this.le]

/-- **The qutrit quantum Hamming bound at `t = 1`, `n = 5`**, the only bridge length for
`t = 1` (Zhang–Chen, arXiv:2606.22538v2, after eq. (8)), from the crude inequality, checked by
`decide`. -/
theorem quditHamming_three_one_five (hn : Fintype.card ι = 5) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => ZMod 3) Q 3) : finrank ℂ Q * quditVolume 3 1 5 ≤ 3 ^ 5 := by
  have hQ : Q ≠ ⊥ := by rintro rfl; simp at hK
  have h := Q.quditHammingBound_of_crude 1 hQ hd fun s h1 h2 h3 => by
    rw [hn]
    interval_cases s
    · rw [show quditVolume 3 1 5 = 41 by decide, show QuditCrude.Bq (3 ^ 2 - 1) 1 5 1 = 9 by decide,
        show QuditLloyd.lloyd (3 ^ 2 - 1) 1 5 1 = 32 by decide]; norm_num
    · rw [show quditVolume 3 1 5 = 41 by decide, show QuditCrude.Bq (3 ^ 2 - 1) 1 5 2 = 4 by decide,
        show QuditLloyd.lloyd (3 ^ 2 - 1) 1 5 2 = 23 by decide]; norm_num
  rwa [hn] at h

end QCode
