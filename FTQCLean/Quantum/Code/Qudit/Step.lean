/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.Crude

/-!
# The step inequality for the qudit crude count

Part of the proof of the crude inequality `V_t(n) B_c(t, n, s) ≤ L_t(s)²` for `c ≥ 24`
(`docs/research/quantum-hamming/qhb_qudit_uniform.md`, §§3–4), which gives the qudit quantum Hamming
bound (`QCode.quditHammingBound`, `Cert.lean`).

* `QuditStep.Bq_eq`, `Bq_eq_right`: the crude count as partial sums of coefficients of
  `G = (1 + cX²)^a (2 + (c−1)X)^s`; with `M = 2t − s`, `B(s) = F(M+1) + c F(M−1)` and
  `B(s+1) = 2F(M) + (c−1)F(M−1)`.
* `QuditStep.N_le_theta`: the pairing bound `N(y) ≤ 2λ N(y+1)` (the comparison `(θ)`), by a
  fractional split of each term over its two neighbours and AM-GM in squared form.
* `QuditStep.kappa_step`, `tail_le`: the comparison `(κ)`, `κ N(x) ≤ N(x+2)`, and the tail bound.
* `QuditStep.step`: the step inequality `B(s+1) ≤ ρ B(s)` under the condition `(*)`.
-/

open Finset Polynomial

namespace QuditStep

/-- Partial sums of coefficients: `S P k = ∑_{x < k} [X^x] P`. -/
noncomputable def S (P : ℕ[X]) (k : ℕ) : ℕ := ∑ x ∈ range k, P.coeff x

theorem S_add (P Q : ℕ[X]) (k : ℕ) : S (P + Q) k = S P k + S Q k := by
  simp [S, sum_add_distrib]

theorem S_C_mul (a : ℕ) (P : ℕ[X]) (k : ℕ) : S (C a * P) k = a * S P k := by
  simp [S, mul_sum]

theorem S_sum {ι : Type*} (I : Finset ι) (P : ι → ℕ[X]) (k : ℕ) :
    S (∑ i ∈ I, P i) k = ∑ i ∈ I, S (P i) k := by
  simp only [S, finsetSum_coeff]; exact sum_comm

theorem S_C_mul_X_pow (w e k : ℕ) : S (C w * X ^ e) k = if e < k then w else 0 := by
  simp only [S, coeff_C_mul_X_pow]
  rw [sum_ite_eq']; simp

theorem S_X_pow_mul (P : ℕ[X]) (a k : ℕ) : S (X ^ a * P) k = S P (k - a) := by
  simp only [S, coeff_X_pow_mul']
  rcases le_or_gt k a with h | h
  · rw [Nat.sub_eq_zero_of_le h, range_zero, sum_empty]
    exact sum_eq_zero fun x hx => by rw [ite_eq_right (by simp at hx; omega)]
  · rw [← sum_range_add_sum_Ico _ h.le, sum_eq_zero fun x hx => by
      rw [ite_eq_right (by simp at hx; omega)], zero_add, sum_Ico_eq_sum_range]
    exact sum_congr rfl fun y _ => by rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- The off-support factor `(1 + c X²)^a`, expanded. -/
theorem one_add_pow (c a : ℕ) : (1 + C c * X ^ 2 : ℕ[X]) ^ a =
    ∑ j ∈ range (a + 1), C (c ^ j * a.choose j) * X ^ (2 * j) := by
  rw [add_comm, add_pow]
  refine sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one, mul_pow, ← C_pow, ← pow_mul, ← Polynomial.C_eq_natCast, Nat.cast_id]
  simp only [C_mul]; ring

/-- The on-support factor `(2 + (c−1) X)^s`, expanded. -/
theorem two_add_pow (c s : ℕ) : (C 2 + C (c - 1) * X : ℕ[X]) ^ s =
    ∑ r ∈ range (s + 1), C (s.choose r * (c - 1) ^ r * 2 ^ (s - r)) * X ^ r := by
  rw [add_comm, add_pow]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_pow, ← C_pow, ← C_pow, ← Polynomial.C_eq_natCast, Nat.cast_id]
  simp only [C_mul]; ring

/-- The off- and on-support factors at `a` off and `s` on coordinates. -/
noncomputable def G (c a s : ℕ) : ℕ[X] := (1 + C c * X ^ 2) ^ a * (C 2 + C (c - 1) * X) ^ s

/-- **The crude count as a partial coefficient sum.** For `s ≤ 2t`,
`B_c(t, n, s) = ∑_{x ≤ 2t − s} [X^x] (1 + cX²)^{n−s} (2 + (c−1)X)^s`. -/
theorem Bq_eq (c t n s : ℕ) (hs : s ≤ 2 * t) :
    QuditCrude.Bq c t n s = S (G c (n - s) s) (2 * t - s + 1) := by
  rw [G, one_add_pow, two_add_pow, sum_mul, S_sum, QuditCrude.Bq]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, S_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [show C (c ^ j * (n - s).choose j) * X ^ (2 * j) *
      (C (s.choose r * (c - 1) ^ r * 2 ^ (s - r)) * X ^ r) =
      C (c ^ j * (n - s).choose j * (s.choose r * (c - 1) ^ r * 2 ^ (s - r))) *
        X ^ (2 * j + r) by simp only [C_mul, pow_add]; ring, S_C_mul_X_pow]
  by_cases h : s + r + 2 * j ≤ 2 * t
  · rw [ite_eq_left h, ite_eq_left (by omega)]; ring
  · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero]

/-- **The identity behind (S), at `s`.** With `G = G c (n−s−1) s`, `M = 2t − s` and `F k = S G k`:
`B(s) = F(M+1) + c F(M−1)`. -/
theorem Bq_eq_left (c t n s : ℕ) (hs : s ≤ 2 * t) (hn : s + 1 ≤ n) :
    QuditCrude.Bq c t n s =
      S (G c (n - s - 1) s) (2 * t - s + 1) + c * S (G c (n - s - 1) s) (2 * t - s - 1) := by
  obtain ⟨a, ha⟩ : ∃ a, n - s = a + 1 := ⟨n - s - 1, by omega⟩
  rw [Bq_eq c t n s hs, ha, Nat.add_sub_cancel,
    show G c (a + 1) s = G c a s + C c * (X ^ 2 * G c a s) by rw [G, G, pow_succ]; ring, S_add,
    S_C_mul,
    S_X_pow_mul, show 2 * t - s + 1 - 2 = 2 * t - s - 1 by omega]

/-- **The identity behind (S), at `s + 1`.** `B(s+1) = 2 F(M) + (c−1) F(M−1)`. -/
theorem Bq_eq_right (c t n s : ℕ) (hs : s + 1 ≤ 2 * t) :
    QuditCrude.Bq c t n (s + 1) =
      2 * S (G c (n - s - 1) s) (2 * t - s) + (c - 1) * S (G c (n - s - 1) s) (2 * t - s - 1) := by
  rw [Bq_eq c t n (s + 1) hs, show G c (n - (s + 1)) (s + 1) = C 2 * G c (n - s - 1) s +
      C (c - 1) * (X ^ 1 * G c (n - s - 1) s) by
    rw [G, G, show n - (s + 1) = n - s - 1 by omega, pow_succ]; ring, S_add, S_C_mul, S_C_mul,
    S_X_pow_mul, show 2 * t - (s + 1) + 1 = 2 * t - s by omega,
    show 2 * t - s - 1 = 2 * t - s - 1 by rfl]

/-! ### The coefficients `N(x)` and the two comparisons -/

/-- The off-support weight `w_j = c^j C(a, j)`. -/
def w (c a j : ℕ) : ℚ := (c : ℚ) ^ j * a.choose j

/-- The on-support weight `β_r = C(s, r) (c−1)^r 2^(s−r)`. -/
def bt (c s r : ℕ) : ℚ := (s.choose r : ℚ) * ((c - 1 : ℕ) : ℚ) ^ r * 2 ^ (s - r)

/-- `N(x) = ∑_{2j + r = x} w_j β_r`, the coefficient of `X^x` in `G c a s`. -/
def N (c a s x : ℕ) : ℚ :=
  ∑ j ∈ range (a + 1), ∑ r ∈ range (s + 1), if x = 2 * j + r then w c a j * bt c s r else 0

theorem coeff_G (c a s x : ℕ) : ((G c a s).coeff x : ℚ) = N c a s x := by
  rw [G, one_add_pow, two_add_pow, sum_mul, finsetSum_coeff, N]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, finsetSum_coeff]
  push_cast
  refine sum_congr rfl fun r _ => ?_
  rw [show C (c ^ j * a.choose j) * X ^ (2 * j) * (C (s.choose r * (c - 1) ^ r * 2 ^ (s - r)) *
      X ^ r) = C (c ^ j * a.choose j * (s.choose r * (c - 1) ^ r * 2 ^ (s - r))) *
        X ^ (2 * j + r) by simp only [C_mul, pow_add]; ring, coeff_C_mul_X_pow]
  split_ifs <;> simp [w, bt]

theorem S_G (c a s k : ℕ) : (S (G c a s) k : ℚ) = ∑ x ∈ range k, N c a s x := by
  rw [S]; push_cast; exact sum_congr rfl fun x _ => coeff_G c a s x

theorem w_nonneg (c a j : ℕ) : 0 ≤ w c a j := by unfold w; positivity

theorem bt_nonneg (c s r : ℕ) : 0 ≤ bt c s r := by unfold bt; positivity

theorem w_succ (c a j : ℕ) : w c a (j + 1) * (j + 1) = c * ((a - j : ℕ) : ℚ) * w c a j := by
  have h := Nat.choose_succ_right_eq a j
  have h' : ((a.choose (j + 1) : ℕ) : ℚ) * (j + 1) = (a.choose j : ℕ) * ((a - j : ℕ) : ℚ) := by
    exact_mod_cast h
  simp only [w, pow_succ]
  linear_combination (c : ℚ) ^ j * c * h'

theorem bt_succ (c s r : ℕ) :
    bt c s (r + 1) * (2 * (r + 1)) = ((s - r : ℕ) : ℚ) * ((c - 1 : ℕ) : ℚ) * bt c s r := by
  have h := Nat.choose_succ_right_eq s r
  have h' : ((s.choose (r + 1) : ℕ) : ℚ) * (r + 1) = (s.choose r : ℕ) * ((s - r : ℕ) : ℚ) := by
    exact_mod_cast h
  rcases lt_or_ge r s with hr | hr
  · have e : (2 : ℚ) ^ (s - r) = 2 * 2 ^ (s - (r + 1)) := by
      rw [← pow_succ']; congr 1; omega
    simp only [bt, e, pow_succ]
    linear_combination 2 * ((c - 1 : ℕ) : ℚ) ^ r * ((c - 1 : ℕ) : ℚ) * 2 ^ (s - (r + 1)) * h'
  · rw [Nat.choose_eq_zero_of_lt (by omega : s < r + 1)] at h'
    simp only [bt, Nat.choose_eq_zero_of_lt (by omega : s < r + 1), Nat.sub_eq_zero_of_le hr]
    simp

/-- Shifting the second index: `∑∑ f j (r+1) ≤ ∑∑ f j r` when `f ≥ 0` and `f j (s+1) = 0`. -/
theorem shift_r (a s : ℕ) (f : ℕ → ℕ → ℚ) (hf : ∀ j r, 0 ≤ f j r) (hs : ∀ j, f j (s + 1) = 0) :
    ∑ j ∈ range (a + 1), ∑ r ∈ range (s + 1), f j (r + 1) ≤
      ∑ j ∈ range (a + 1), ∑ r ∈ range (s + 1), f j r := by
  refine sum_le_sum fun j _ => ?_
  have h := sum_range_succ' (f j) (s + 1)
  rw [sum_range_succ, hs, add_zero] at h
  linarith [hf j 0]

/-- Shifting both indices: `∑∑ [r ≥ 1] f (j+1) (r−1) ≤ ∑∑ f j r` when `f ≥ 0`, `f (a+1) r = 0`. -/
theorem shift_jr (a s : ℕ) (f : ℕ → ℕ → ℚ) (hf : ∀ j r, 0 ≤ f j r) (ha : ∀ r, f (a + 1) r = 0) :
    ∑ j ∈ range (a + 1), ∑ r ∈ range (s + 1), (if r = 0 then 0 else f (j + 1) (r - 1)) ≤
      ∑ j ∈ range (a + 1), ∑ r ∈ range (s + 1), f j r := by
  have h1 : ∀ j, ∑ r ∈ range (s + 1), (if r = 0 then 0 else f (j + 1) (r - 1)) ≤
      ∑ r ∈ range (s + 1), f (j + 1) r := fun j => by
    rw [sum_range_succ', ite_eq_left rfl, add_zero, sum_range_succ (f (j + 1))]
    simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
    linarith [hf (j + 1) s]
  refine (sum_le_sum fun j _ => h1 j).trans ?_
  have h := sum_range_succ' (fun j => ∑ r ∈ range (s + 1), f j r) (a + 1)
  rw [sum_range_succ, show ∑ r ∈ range (s + 1), f (a + 1) r = 0 from
    sum_eq_zero fun r _ => ha r, add_zero] at h
  have : 0 ≤ ∑ r ∈ range (s + 1), f 0 r := sum_nonneg fun r _ => hf 0 r
  linarith

/-- `r(s−r)/((r+1)(s−r+1)) ≥ (s−1)/(2s)` for `1 ≤ r ≤ s − 1`. -/
theorem g_le (s r : ℕ) (hr : 1 ≤ r) (hrs : r + 1 ≤ s) :
    ((s : ℚ) - 1) / (2 * s) ≤ (r * (s - r) : ℚ) / ((r + 1) * (s - r + 1)) := by
  have h1 : (1 : ℚ) ≤ r := by exact_mod_cast hr
  have h2 : (r : ℚ) + 1 ≤ s := by exact_mod_cast hrs
  rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

/-- **The pairing (θ).** If `λ s (c−1) ≥ 2`, `(a − j) ≥ μ (j + 1)` for `2j ≤ y`, and (for `s ≥ 2`)
`4 λ² c μ (s−1)/(2s) ≥ 1`, then `N(y) ≤ 2λ N(y+1)`, when `y + s` is odd. Each term of `N(y)` is
split between its two neighbours `(j, r+1)` and `(j+1, r−1)` of `N(y+1)` in proportion to the
two ratios, and the sum of the ratios is bounded below by AM–GM. -/
theorem N_le_theta (c a s y : ℕ) (hc : 2 ≤ c) (hpar : (y + s) % 2 = 1) (lam μ : ℚ)
    (hlam : 0 ≤ lam) (h0 : 2 ≤ lam * s * ((c - 1 : ℕ) : ℚ))
    (hμ : ∀ j, 2 * j ≤ y → μ * (j + 1) ≤ ((a - j : ℕ) : ℚ))
    (hg : 2 ≤ s → 1 ≤ 4 * lam ^ 2 * c * μ * (((s : ℚ) - 1) / (2 * s))) :
    N c a s y ≤ 2 * lam * N c a s (y + 1) := by
  set f : ℕ → ℕ → ℚ := fun j r => if y + 1 = 2 * j + r then w c a j * bt c s r else 0
  have hf : ∀ j r, 0 ≤ f j r := fun j r => by
    simp only [f]; split_ifs
    · exact mul_nonneg (w_nonneg _ _ _) (bt_nonneg _ _ _)
    · rfl
  have hc1 : (1 : ℚ) ≤ ((c - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ c - 1)
  -- termwise
  have hterm : ∀ j r, r ≤ s → (if y = 2 * j + r then w c a j * bt c s r else 0) ≤
      lam * (f j (r + 1) + (if r = 0 then 0 else f (j + 1) (r - 1))) := by
    intro j r hrs
    by_cases hy : y = 2 * j + r
    swap
    · rw [ite_eq_right hy]
      exact mul_nonneg hlam (add_nonneg (hf _ _) (ite_nonneg le_rfl (hf _ _)))
    rw [ite_eq_left hy]
    have hrs' : r + 1 ≤ s := by
      rcases Nat.lt_or_ge r s with h | h
      · omega
      · exfalso; have : r = s := by omega
        subst this; omega
    have hf1 : f j (r + 1) = w c a j * bt c s (r + 1) := by
      simp only [f]; rw [ite_eq_left (by omega)]
    have hb1 := bt_succ c s r
    have hT := mul_nonneg (w_nonneg c a j) (bt_nonneg c s r)
    have hsr : (1 : ℚ) ≤ ((s - r : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ s - r)
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [ite_eq_left rfl, add_zero, hf1]
      simp only [Nat.sub_zero, CharP.cast_eq_zero, zero_add, mul_one] at hb1
      have : bt c s 1 = (s : ℚ) * ((c - 1 : ℕ) : ℚ) * bt c s 0 / 2 := by linarith
      rw [this]
      have hw := w_nonneg c a j
      have hb := bt_nonneg c s 0
      nlinarith [mul_nonneg hw hb]
    · rw [ite_eq_right (by omega), hf1]
      have hf2 : f (j + 1) (r - 1) = w c a (j + 1) * bt c s (r - 1) := by
        simp only [f]; rw [ite_eq_left (by omega)]
      rw [hf2]
      have hw1 := w_succ c a j
      have hb2 := bt_succ c s (r - 1)
      rw [Nat.sub_add_cancel hr, show s - (r - 1) = s - r + 1 by omega] at hb2
      push_cast at hb2
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, sub_add_cancel] at hb2
      have hj : μ * (j + 1) ≤ ((a - j : ℕ) : ℚ) := hμ j (by omega)
      have hr1 : (1 : ℚ) ≤ r := by exact_mod_cast hr
      have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
      set T := w c a j * bt c s r
      set R1 : ℚ := ((s - r : ℕ) : ℚ) * ((c - 1 : ℕ) : ℚ) / (2 * (r + 1))
      set R2 : ℚ := 2 * r * c * ((a - j : ℕ) : ℚ) /
        ((j + 1) * (((s - r : ℕ) : ℚ) + 1) * ((c - 1 : ℕ) : ℚ))
      have hT1 : w c a j * bt c s (r + 1) = R1 * T := by
        simp only [R1, T]; field_simp; linear_combination w c a j * hb1
      have hT2' : w c a (j + 1) * bt c s (r - 1) *
          ((j + 1) * (((s - r : ℕ) : ℚ) + 1) * ((c - 1 : ℕ) : ℚ)) =
            2 * r * c * ((a - j : ℕ) : ℚ) * T := by
        simp only [T]
        linear_combination (bt c s (r - 1) * (((s - r : ℕ) : ℚ) + 1) * ((c - 1 : ℕ) : ℚ)) * hw1 -
          (c * ((a - j : ℕ) : ℚ) * w c a j) * hb2
      have hT2 : w c a (j + 1) * bt c s (r - 1) = R2 * T := by
        have hpos : (0 : ℚ) < (j + 1) * (((s - r : ℕ) : ℚ) + 1) * ((c - 1 : ℕ) : ℚ) := by
          positivity
        simp only [R2]
        rw [div_mul_eq_mul_div, eq_div_iff hpos.ne', hT2']
      have hR1 : 0 ≤ R1 := by positivity
      have hR2 : 0 ≤ R2 := by positivity
      have hprod : (c : ℚ) * μ * (((s : ℚ) - 1) / (2 * s)) ≤ R1 * R2 := by
        have hgr := g_le s r hr hrs'
        have hsr' : ((s - r : ℕ) : ℚ) = s - r := by rw [Nat.cast_sub (by omega)]
        have hμj : μ ≤ ((a - j : ℕ) : ℚ) / (j + 1) := by rw [le_div_iff₀ (by positivity)]; exact hj
        have e : R1 * R2 = c * (((a - j : ℕ) : ℚ) / (j + 1)) *
            ((r * (s - r) : ℚ) / ((r + 1) * (s - r + 1))) := by
          simp only [R1, R2, hsr']; field_simp
        rw [e]
        have hs1 : (1 : ℚ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
        have hg0 : 0 ≤ ((s : ℚ) - 1) / (2 * s) := div_nonneg (by linarith) (by positivity)
        calc (c : ℚ) * μ * (((s : ℚ) - 1) / (2 * s))
            ≤ c * (((a - j : ℕ) : ℚ) / (j + 1)) * (((s : ℚ) - 1) / (2 * s)) := by gcongr
          _ ≤ _ := by gcongr
      have hamgm : 1 ≤ lam * (R1 + R2) := by
        have h4 := hg (by omega)
        have hsq : 4 * lam ^ 2 * (R1 * R2) ≤ (lam * (R1 + R2)) ^ 2 := by
          nlinarith [sq_nonneg (R1 - R2), sq_nonneg lam]
        have : 1 ≤ (lam * (R1 + R2)) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℚ) ≤ 4 * lam ^ 2)
          nlinarith
        nlinarith [mul_nonneg hlam (add_nonneg hR1 hR2)]
      rw [hT1, hT2]
      nlinarith
  calc N c a s y
      ≤ ∑ j ∈ range (a + 1), ∑ r ∈ range (s + 1),
          lam * (f j (r + 1) + (if r = 0 then 0 else f (j + 1) (r - 1))) :=
        sum_le_sum fun j _ => sum_le_sum fun r hr => hterm j r (by simp at hr; omega)
    _ = lam * (∑ j ∈ range (a + 1), ∑ r ∈ range (s + 1), f j (r + 1) +
          ∑ j ∈ range (a + 1), ∑ r ∈ range (s + 1), (if r = 0 then 0 else f (j + 1) (r - 1))) := by
        simp only [mul_sum, ← sum_add_distrib, mul_add]
    _ ≤ lam * (N c a s (y + 1) + N c a s (y + 1)) := by
        gcongr
        · exact shift_r a s f hf fun j => by
            simp only [f, bt, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self s)]; simp
        · exact shift_jr a s f hf fun r => by
            simp only [f, w, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self a)]; simp
    _ = 2 * lam * N c a s (y + 1) := by ring

/-- The lower bound `R₁ + R₂ ≥ (s−r)(c−1)/(2(r+1)) + 2rcμ/((c−1)(s−r+1))` on the two ratios of a
source `r`, with `μ ≤ (a − j)/(j + 1)`. -/
def Rlb (c : ℕ) (μ : ℚ) (s r : ℕ) : ℚ :=
  ((s : ℚ) - r) * ((c : ℚ) - 1) / (2 * (r + 1)) +
    2 * r * c * μ / (((c : ℚ) - 1) * ((s : ℚ) - r + 1))

/-- The load `1/(R₁ + R₂)` that a source `r < s` puts on each of its targets (`0` for `r ≥ s`). -/
def ell (c : ℕ) (μ : ℕ → ℚ) (s r : ℕ) : ℚ := if r < s then 1 / Rlb c (μ r) s r else 0

theorem ell_nonneg (c : ℕ) (hc : 2 ≤ c) (μ : ℕ → ℚ) (hμ : ∀ r, 0 ≤ μ r) (s r : ℕ) :
    0 ≤ ell c μ s r := by
  unfold ell Rlb
  split_ifs with h
  · have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
    have hsr : (r : ℚ) + 1 ≤ s := by exact_mod_cast h
    have := hμ r
    have : (0 : ℚ) ≤ (s - r) * (c - 1) / (2 * (r + 1)) := by
      apply div_nonneg <;> nlinarith
    have : (0 : ℚ) ≤ 2 * r * c * μ r / ((c - 1) * (s - r + 1)) :=
      div_nonneg (mul_nonneg (by positivity) (hμ r)) (by nlinarith)
    positivity
  · rfl

/-- **The pairing, neighbour-sum form.** Let `μ r (j + 1) ≤ a − j` for every source `(j, r)` of
`N(y)` (`y = 2j + r`, `r < s`), and let every target `k` of `N(y + 1)` receive at most `θ` from
its two neighbours: `ℓ(k−1) + ℓ(k+1) ≤ θ`, with `ℓ = ell c μ s`. Then `N(y) ≤ θ N(y+1)`, when
`y + s` is odd. Each source is split between its targets `(j, r+1)` and `(j+1, r−1)` in
proportion to the two ratios (`qhb_qudit_uniform.md` §8), so it loads each with `1/(R₁ + R₂)`. -/
theorem N_le_nb (c a s y : ℕ) (hc : 2 ≤ c) (hpar : (y + s) % 2 = 1) (μ : ℕ → ℚ)
    (hμ0 : ∀ r, 0 ≤ μ r)
    (hμ : ∀ j r, y = 2 * j + r → r + 1 ≤ s → μ r * (j + 1) ≤ ((a - j : ℕ) : ℚ)) (θ : ℚ)
    (hθ : ∀ k, (if k = 0 then 0 else ell c μ s (k - 1)) + ell c μ s (k + 1) ≤ θ) :
    N c a s y ≤ θ * N c a s (y + 1) := by
  set f : ℕ → ℕ → ℚ := fun j r => if y + 1 = 2 * j + r then w c a j * bt c s r else 0
  have hf : ∀ j r, 0 ≤ f j r := fun j r => by
    simp only [f]; exact ite_nonneg (mul_nonneg (w_nonneg _ _ _) (bt_nonneg _ _ _)) le_rfl
  set l := ell c μ s
  have hl : ∀ r, 0 ≤ l r := ell_nonneg c hc μ hμ0 s
  have hc1 : (1 : ℚ) ≤ ((c - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ c - 1)
  have hc1' : ((c - 1 : ℕ) : ℚ) = c - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hterm : ∀ j r, r ≤ s → (if y = 2 * j + r then w c a j * bt c s r else 0) ≤
      l r * f j (r + 1) + (if r = 0 then 0 else l r * f (j + 1) (r - 1)) := by
    intro j r hrs
    by_cases hy : y = 2 * j + r
    swap
    · rw [ite_eq_right hy]
      exact add_nonneg (mul_nonneg (hl _) (hf _ _)) (ite_nonneg le_rfl (mul_nonneg (hl _) (hf _ _)))
    rw [ite_eq_left hy]
    have hrs' : r + 1 ≤ s := by
      rcases Nat.lt_or_ge r s with h | h
      · omega
      · exfalso; have : r = s := by omega
        subst this; omega
    have hf1 : f j (r + 1) = w c a j * bt c s (r + 1) := by
      simp only [f]; rw [ite_eq_left (by omega)]
    have hb1 := bt_succ c s r
    have hT := mul_nonneg (w_nonneg c a j) (bt_nonneg c s r)
    set T := w c a j * bt c s r
    have hsr : ((s - r : ℕ) : ℚ) = s - r := by rw [Nat.cast_sub (by omega)]
    have hsr1 : (r : ℚ) + 1 ≤ s := by exact_mod_cast hrs'
    have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
    have hlr : l r = 1 / Rlb c (μ r) s r := by simp only [l, ell, show r < s by omega, ↓reduceIte]
    have hR1pos : (0 : ℚ) < ((s : ℚ) - r) * ((c : ℚ) - 1) / (2 * (r + 1)) := by
      apply div_pos <;> nlinarith
    have hR2nn : (0 : ℚ) ≤ 2 * r * c * μ r / (((c : ℚ) - 1) * ((s : ℚ) - r + 1)) :=
      div_nonneg (mul_nonneg (by positivity) (hμ0 r)) (by nlinarith)
    have hRpos : 0 < Rlb c (μ r) s r := by unfold Rlb; linarith
    -- `f j (r+1) = R₁ T`
    have hT1 : w c a j * bt c s (r + 1) =
        ((s : ℚ) - r) * ((c : ℚ) - 1) / (2 * (r + 1)) * T := by
      rw [← hsr, ← hc1']; simp only [T]; field_simp; linear_combination w c a j * hb1
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [ite_eq_left rfl, add_zero, hf1, hT1, hlr]
      have e : Rlb c (μ 0) s 0 = ((s : ℚ) - 0) * ((c : ℚ) - 1) / (2 * (0 + 1)) := by
        unfold Rlb; push_cast; ring
      rw [e]; push_cast at hR1pos ⊢
      rw [one_div, ← mul_assoc, inv_mul_cancel₀ hR1pos.ne', one_mul]
    · rw [ite_eq_right (by omega), hf1, hT1]
      have hf2 : f (j + 1) (r - 1) = w c a (j + 1) * bt c s (r - 1) := by
        simp only [f]; rw [ite_eq_left (by omega)]
      rw [hf2]
      have hw1 := w_succ c a j
      have hb2 := bt_succ c s (r - 1)
      rw [Nat.sub_add_cancel hr, show s - (r - 1) = s - r + 1 by omega] at hb2
      push_cast at hb2
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, sub_add_cancel] at hb2
      have hj : μ r * (j + 1) ≤ ((a - j : ℕ) : ℚ) := hμ j r hy hrs'
      have hr1 : (1 : ℚ) ≤ r := by exact_mod_cast hr
      set R2 : ℚ := 2 * r * c * ((a - j : ℕ) : ℚ) /
        ((j + 1) * (((s - r : ℕ) : ℚ) + 1) * ((c - 1 : ℕ) : ℚ))
      have hT2' : w c a (j + 1) * bt c s (r - 1) *
          ((j + 1) * (((s - r : ℕ) : ℚ) + 1) * ((c - 1 : ℕ) : ℚ)) =
            2 * r * c * ((a - j : ℕ) : ℚ) * T := by
        simp only [T]
        linear_combination (bt c s (r - 1) * (((s - r : ℕ) : ℚ) + 1) * ((c - 1 : ℕ) : ℚ)) * hw1 -
          (c * ((a - j : ℕ) : ℚ) * w c a j) * hb2
      have hT2 : w c a (j + 1) * bt c s (r - 1) = R2 * T := by
        have hpos : (0 : ℚ) < (j + 1) * (((s - r : ℕ) : ℚ) + 1) * ((c - 1 : ℕ) : ℚ) := by
          positivity
        simp only [R2]
        rw [div_mul_eq_mul_div, eq_div_iff hpos.ne', hT2']
      rw [hT2]
      -- `R₂ ≥ 2rcμ/((c−1)(s−r+1))`
      have hR2 : 2 * r * c * μ r / (((c : ℚ) - 1) * ((s : ℚ) - r + 1)) ≤ R2 := by
        simp only [R2, hsr, hc1']
        have hc0 : (0 : ℚ) < (c : ℚ) - 1 := by linarith
        have hs0 : (0 : ℚ) < (s : ℚ) - r + 1 := by linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hμr := hμ0 r
        have : (0 : ℚ) ≤ 2 * r * c * ((c - 1) * (s - r + 1)) := by
          have : (0 : ℚ) ≤ (c - 1) * (s - r + 1) := by nlinarith
          positivity
        nlinarith [mul_le_mul_of_nonneg_left hj this]
      have hle : Rlb c (μ r) s r ≤ ((s : ℚ) - r) * ((c : ℚ) - 1) / (2 * (r + 1)) + R2 := by
        unfold Rlb; linarith
      rw [hlr]
      have : 1 ≤ 1 / Rlb c (μ r) s r * (((s : ℚ) - r) * ((c : ℚ) - 1) / (2 * (r + 1)) + R2) := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hRpos, one_mul]; exact hle
      nlinarith
  -- the two weighted shifts
  set F1 : ℕ → ℕ → ℚ := fun j k => (if k = 0 then 0 else l (k - 1)) * f j k
  set F2 : ℕ → ℕ → ℚ := fun j k => l (k + 1) * f j k
  have hF1 : ∀ j k, 0 ≤ F1 j k := fun j k =>
    mul_nonneg (ite_nonneg le_rfl (hl _)) (hf _ _)
  have hF2 : ∀ j k, 0 ≤ F2 j k := fun j k => mul_nonneg (hl _) (hf _ _)
  have hfs : ∀ j, f j (s + 1) = 0 := fun j => by
    simp only [f, bt, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self s)]; simp
  have hfa : ∀ r, f (a + 1) r = 0 := fun r => by
    simp only [f, w, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self a)]; simp
  have s1 := shift_r a s F1 hF1 fun j => by simp only [F1, hfs, mul_zero]
  have s2 := shift_jr a s F2 hF2 fun r => by simp only [F2, hfa, mul_zero]
  calc N c a s y
      ≤ ∑ j ∈ range (a + 1), ∑ r ∈ range (s + 1),
          (F1 j (r + 1) + (if r = 0 then 0 else F2 (j + 1) (r - 1))) := by
        refine sum_le_sum fun j _ => sum_le_sum fun r hr => ?_
        refine (hterm j r (by simp at hr; omega)).trans (le_of_eq ?_)
        simp only [F1, F2, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
        split_ifs with h
        · rfl
        · rw [Nat.sub_add_cancel (by omega)]
    _ = ∑ j ∈ range (a + 1), ∑ r ∈ range (s + 1), F1 j (r + 1) +
          ∑ j ∈ range (a + 1), ∑ r ∈ range (s + 1), (if r = 0 then 0 else F2 (j + 1) (r - 1)) := by
        simp only [← sum_add_distrib]
    _ ≤ ∑ j ∈ range (a + 1), ∑ r ∈ range (s + 1), (F1 j r + F2 j r) := by
        simp only [sum_add_distrib]; linarith
    _ ≤ ∑ j ∈ range (a + 1), ∑ r ∈ range (s + 1), θ * f j r := by
        refine sum_le_sum fun j _ => sum_le_sum fun r _ => ?_
        simp only [F1, F2]
        nlinarith [hθ r, hf j r]
    _ = θ * N c a s (y + 1) := by
        rw [N, mul_sum]
        exact sum_congr rfl fun j _ => by rw [mul_sum]

/-- **The comparison (κ).** If `κ (j + 1) ≤ c (a − j)` for `2j ≤ x`, then `κ N(x) ≤ N(x + 2)`:
add one nonzero off-support coordinate. -/
theorem kappa_step (c a s x : ℕ) (κ : ℚ)
    (hκ : ∀ j, 2 * j ≤ x → κ * (j + 1) ≤ c * ((a - j : ℕ) : ℚ)) :
    κ * N c a s x ≤ N c a s (x + 2) := by
  set g : ℕ → ℚ := fun j => ∑ r ∈ range (s + 1),
    if x + 2 = 2 * j + r then w c a j * bt c s r else 0
  have hg : ∀ j, 0 ≤ g j := fun j => sum_nonneg fun r _ => by
    split_ifs
    · exact mul_nonneg (w_nonneg _ _ _) (bt_nonneg _ _ _)
    · rfl
  calc κ * N c a s x ≤ ∑ j ∈ range (a + 1), g (j + 1) := by
        rw [N, mul_sum]
        refine sum_le_sum fun j _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun r _ => ?_
        by_cases h : x = 2 * j + r
        · rw [ite_eq_left h, ite_eq_left (by omega)]
          have hw := w_succ c a j
          have hk := hκ j (by omega)
          have hw0 := w_nonneg c a j
          have hb := bt_nonneg c s r
          have : κ * w c a j ≤ w c a (j + 1) := by
            have h1 : κ * w c a j * (j + 1) ≤ w c a (j + 1) * (j + 1) := by
              rw [hw]; nlinarith
            exact le_of_mul_le_mul_right h1 (by positivity)
          nlinarith
        · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero]
    _ ≤ ∑ j ∈ range (a + 1), g j := by
        have h := sum_range_succ' g (a + 1)
        rw [sum_range_succ, show g (a + 1) = 0 from sum_eq_zero fun r _ => by
          simp [w], add_zero] at h
        linarith [hg 0]
    _ = N c a s (x + 2) := rfl

/-- The tail bound: `(κ − 1) ∑_{x < M−1} N(x) ≤ N(M−1) + N(M)`. -/
theorem tail_le (c a s M : ℕ) (hM : 1 ≤ M) (κ : ℚ)
    (hstep : ∀ x, x + 2 ≤ M → κ * N c a s x ≤ N c a s (x + 2)) :
    (κ - 1) * ∑ x ∈ range (M - 1), N c a s x ≤ N c a s (M - 1) + N c a s M := by
  have h1 : κ * ∑ x ∈ range (M - 1), N c a s x ≤ ∑ x ∈ range (M - 1), N c a s (x + 2) := by
    rw [mul_sum]; exact sum_le_sum fun x hx => hstep x (by simp at hx; omega)
  have h2 : ∑ x ∈ range (M - 1), N c a s (x + 2) + N c a s 0 + N c a s 1 =
      ∑ x ∈ range (M - 1), N c a s x + N c a s (M - 1) + N c a s M := by
    have e1 := sum_range_succ' (N c a s) (M - 1 + 1)
    have e2 := sum_range_succ' (fun x => N c a s (x + 1)) (M - 1)
    have e3 := sum_range_succ (N c a s) (M - 1 + 1)
    have e4 := sum_range_succ (N c a s) (M - 1)
    rw [show M - 1 + 1 = M by omega] at e1 e2 e3 e4
    simp only [Nat.add_assoc, Nat.reduceAdd, zero_add] at e2
    linarith
  have hn0 : 0 ≤ N c a s 0 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => 
    ite_nonneg (mul_nonneg (w_nonneg _ _ _) (bt_nonneg _ _ _)) le_rfl
  have hn1 : 0 ≤ N c a s 1 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => 
    ite_nonneg (mul_nonneg (w_nonneg _ _ _) (bt_nonneg _ _ _)) le_rfl
  linarith

/-- **The step inequality (S), from any pairing bound.** With `a = n − s − 1`, `M = 2t − s ≥ 1`:
if `N(M−1) ≤ θ N(M)`, the tail hypothesis holds with `κ`, and
`(c+1)(1−ρ)(1+θ)/(κ−1) + (2−ρ)θ ≤ ρ` (condition (*)), then `B(s+1) ≤ ρ B(s)`. -/
theorem step_core (c t n s : ℕ) (hc : 2 ≤ c) (hs : s + 1 ≤ 2 * t) (hn : s + 1 ≤ n)
    (ρ θ κ : ℚ) (hρ1 : ρ ≤ 1) (hκ1 : 1 < κ)
    (hθN : N c (n - s - 1) s (2 * t - s - 1) ≤ θ * N c (n - s - 1) s (2 * t - s))
    (hκ : ∀ j, 2 * j + 2 ≤ 2 * t - s → κ * (j + 1) ≤ c * ((n - s - 1 - j : ℕ) : ℚ))
    (hstar : ((c : ℚ) + 1) * (1 - ρ) * (1 + θ) / (κ - 1) + (2 - ρ) * θ ≤ ρ) :
    (QuditCrude.Bq c t n (s + 1) : ℚ) ≤ ρ * QuditCrude.Bq c t n s := by
  set a := n - s - 1
  set M := 2 * t - s
  have hM : 1 ≤ M := by omega
  have hB0 := Bq_eq_left c t n s (by omega) hn
  have hB1 := Bq_eq_right c t n s hs
  have e0 : M - 1 + 1 + 1 = M + 1 := by omega
  set F := ∑ x ∈ range (M - 1), N c a s x
  have hF0 : 0 ≤ F := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => 
    ite_nonneg (mul_nonneg (w_nonneg _ _ _) (bt_nonneg _ _ _)) le_rfl
  have hFM : (S (G c a s) M : ℚ) = F + N c a s (M - 1) := by
    rw [S_G, show M = M - 1 + 1 by omega, sum_range_succ, Nat.add_sub_cancel]
  have hFM1 : (S (G c a s) (M + 1) : ℚ) = F + N c a s (M - 1) + N c a s M := by
    rw [S_G, sum_range_succ, ← S_G, hFM]
  have hFm : (S (G c a s) (M - 1) : ℚ) = F := S_G c a s (M - 1)
  have htail := tail_le c a s M hM κ fun x hx => kappa_step c a s x κ fun j hj => hκ j (by omega)
  have hNM : 0 ≤ N c a s M := sum_nonneg fun _ _ => sum_nonneg fun _ _ => 
    ite_nonneg (mul_nonneg (w_nonneg _ _ _) (bt_nonneg _ _ _)) le_rfl
  have hc1 : ((c - 1 : ℕ) : ℚ) = c - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have eB0 : (QuditCrude.Bq c t n s : ℚ) = F + N c a s (M - 1) + N c a s M + c * F := by
    rw [hB0]; push_cast; rw [hFM1, show 2 * t - s - 1 = M - 1 by omega, hFm]
  have eB1 : (QuditCrude.Bq c t n (s + 1) : ℚ) = 2 * (F + N c a s (M - 1)) + (c - 1) * F := by
    rw [hB1]; push_cast; rw [hFM, show 2 * t - s - 1 = M - 1 by omega, hFm, hc1]
  rw [eB0, eB1]
  -- `(κ − 1) F ≤ N(M−1) + N(M) ≤ (1 + θ) N(M)`
  have hF : F * (κ - 1) ≤ (1 + θ) * N c a s M := by linarith
  have hst : ((c : ℚ) + 1) * (1 - ρ) * (1 + θ) + (2 - ρ) * θ * (κ - 1) ≤ ρ * (κ - 1) := by
    have := (div_add' _ _ _ (by linarith : κ - 1 ≠ 0)).symm ▸ hstar
    rwa [div_le_iff₀ (by linarith)] at this
  have hc0 : (0 : ℚ) ≤ (c : ℚ) + 1 := by positivity
  have hk : 0 < κ - 1 := by linarith
  -- the difference is `(c+1)(1−ρ)F + (2−ρ)N(M−1) − ρN(M)`
  nlinarith [mul_le_mul_of_nonneg_left hF (mul_nonneg hc0 (sub_nonneg.2 hρ1)),
    mul_le_mul_of_nonneg_left hθN (by linarith : (0 : ℚ) ≤ 2 - ρ),
    mul_nonneg hNM hk.le, mul_le_mul_of_nonneg_left hst hNM]

/-- **The step inequality (S).** With `a = n − s − 1`, `M = 2t − s ≥ 1`: if the pairing and tail
hypotheses hold with constants `θ`, `κ` and
`(c+1)(1−ρ)(1+θ)/(κ−1) + (2−ρ)θ ≤ ρ` (condition (*)), then `B(s+1) ≤ ρ B(s)`. -/
theorem step (c t n s : ℕ) (hc : 2 ≤ c) (hs : s + 1 ≤ 2 * t) (hn : s + 1 ≤ n)
    (ρ θ κ μ : ℚ) (hρ1 : ρ ≤ 1) (hκ1 : 1 < κ) (hθ : 0 ≤ θ)
    (h0 : 4 ≤ θ * s * ((c - 1 : ℕ) : ℚ))
    (hμ : ∀ j, 2 * j ≤ 2 * t - s - 1 → μ * (j + 1) ≤ ((n - s - 1 - j : ℕ) : ℚ))
    (hg : 2 ≤ s → 1 ≤ θ ^ 2 * c * μ * (((s : ℚ) - 1) / (2 * s)))
    (hκ : ∀ j, 2 * j + 2 ≤ 2 * t - s → κ * (j + 1) ≤ c * ((n - s - 1 - j : ℕ) : ℚ))
    (hstar : ((c : ℚ) + 1) * (1 - ρ) * (1 + θ) / (κ - 1) + (2 - ρ) * θ ≤ ρ) :
    (QuditCrude.Bq c t n (s + 1) : ℚ) ≤ ρ * QuditCrude.Bq c t n s := by
  refine step_core c t n s hc hs hn ρ θ κ hρ1 hκ1 ?_ hκ hstar
  have := N_le_theta c (n - s - 1) s (2 * t - s - 1) hc (by omega) (θ / 2) μ (by positivity)
    (by nlinarith) (fun j hj => hμ j (by omega)) (fun h2 => by nlinarith [hg h2])
  rwa [show 2 * t - s - 1 + 1 = 2 * t - s by omega, show 2 * (θ / 2) = θ by ring] at this

end QuditStep
