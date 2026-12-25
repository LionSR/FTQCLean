/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.Lloyd
import FTQCLean.Quantum.Code.Qudit.Crude

/-!
# The qutrit bridge: the transform identity and the exact two-ball counts

Tools for the qutrit lengths `72t/17 < n < 1 + 373t/84` (Zhang–Chen, arXiv:2606.22538v2,
eq. (8)), where the quantum Hamming bound needs the quadratic-filtered Lloyd square
`f_i = h(i) L(i)²`, `h(i) = (n − i)(9i + n + 7t − 1)` (their eq. (9)). Plan and numbers:
`docs/research/qhb_qudit_q3_routes.md`. This file proves only the identities. The bound itself
(the core and tail estimates and the certificate) is not proved here.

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

theorem Top_congr (c n : ℕ) (u v : ℕ → ℤ) (z : ℕ)
    (h : ∀ w, w + 1 ≤ z + 2 → u w = v w) : Top c n u z = Top c n v z := by
  simp only [Top, h z (by omega), h (z + 1) (by omega), h (z - 1) (by omega)]

theorem Top_smul (c n : ℕ) (k : ℤ) (u : ℕ → ℤ) (z : ℕ) :
    Top c n (fun w => k * u w) z = k * Top c n u z := by
  simp only [Top]; ring

/-- **The transform of a quadratically weighted function.** For `z + 1 ≤ n`:
`(c+1)² ∑ (α i² + β i + γ) g(i) K_i(z) = α Top(Top ĝ)(z) + β (c+1) Top ĝ(z) + γ (c+1)² ĝ(z)`. -/
theorem tr_quadratic (c n : ℕ) (g : ℕ → ℤ) (α β γ : ℤ) (z : ℕ) (hz : z + 1 ≤ n) :
    ((c : ℤ) + 1) ^ 2 * tr c n (fun i => (α * i ^ 2 + β * i + γ) * g i) z =
      α * Top c n (Top c n (tr c n g)) z + β * ((c : ℤ) + 1) * Top c n (tr c n g) z +
        γ * ((c : ℤ) + 1) ^ 2 * tr c n g z := by
  have h1 : ∀ w, w ≤ n → ((c : ℤ) + 1) * tr c n (fun i => i * g i) w = Top c n (tr c n g) w :=
    fun w hw => tr_mul_id c n g w hw
  have h2 : ((c : ℤ) + 1) * tr c n (fun i => i * (i * g i)) z =
      Top c n (tr c n fun i => i * g i) z := tr_mul_id c n _ z (by omega)
  have h2' : ((c : ℤ) + 1) ^ 2 * tr c n (fun i => i * (i * g i)) z =
      Top c n (Top c n (tr c n g)) z := by
    rw [sq, mul_assoc, h2, ← Top_smul]
    exact Top_congr c n _ _ z fun w hw => h1 w (by omega)
  have e : tr c n (fun i => (α * i ^ 2 + β * i + γ) * g i) z =
      α * tr c n (fun i => i * (i * g i)) z + β * tr c n (fun i => i * g i) z +
        γ * tr c n g z := by
    simp only [tr, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, ← h2', ← h1 z (by omega)]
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

end QuditBridge
