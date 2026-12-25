/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.ReedMuller.Distance

/-!
# McEliece's divisibility theorem for binary Reed–Muller codes

**Theorem** (McEliece, 1971). For `r ≥ 1`, every codeword of the binary Reed–Muller code
`R(r, m)` has weight divisible by `2^{⌈m/r⌉ - 1}` (`ReedMuller.two_pow_dvd_hammingNorm`).
For `r = 1` this is the divisibility of the first-order code by `2^{m-1}`; for `R(1, 4)` and
`R(2, 6)`, for instance, all weights are multiples of `8` and `4`.

The proof is by inclusion–exclusion. Write `c = ∑_{i ∈ I} x_{S_i}` as a sum of monomials of
degree at most `r` (`ReedMuller.exists_sum_of_mem`). Since `1 - 2 (a + b) = (1 - 2a)(1 - 2b)`
for `a, b ∈ {0, 1}` (`ReedMuller.sign_add`),

  `2^m - 2 wt(c) = ∑_x ∏_{i ∈ I} (1 - 2 x_{S_i}(x)) = ∑_{J ⊆ I} (-2)^{|J|} 2^{m - |S_J|}`,

with `S_J = ⋃_{i ∈ J} S_i`, because a product of monomials is the monomial of the union, of weight
`2^{m - |S_J|}`. Now `|S_J| ≤ min(m, r |J|)`, and `|J| + m - min(m, r|J|) ≥ ⌈m/r⌉`
(`ReedMuller.ceil_le`), so `2^{⌈m/r⌉}` divides `2^m - 2 wt(c)`.

## Consequences

* `ReedMuller.mul_mem_reedMuller`: `R(a, m) · R(b, m) ⊆ R(a + b, m)`.
* `ReedMuller.two_pow_dvd_hammingNorm_mul`, `ReedMuller.two_pow_dvd_hammingNorm_mul₃`: divisibility
  of the weights of pointwise products, the input to triorthogonality and transversal `T`/`CCZ`.
* `ReedMuller.four_dvd_hammingNorm` (`2r < m`) and `ReedMuller.eight_dvd_hammingNorm`
  (`3r < m`): `R(r, m)` is doubly, resp. triply, even.

## References

* R. J. McEliece, *Weight congruences for p-ary cyclic codes*, Discrete Math. 3 (1972).
* J. Ax, *Zeroes of polynomials over finite fields*, Amer. J. Math. 86 (1964).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 15, §11.
-/

open Finset

namespace ReedMuller

variable {m : ℕ}

/-- The `±1` sign `1 - 2a` of `a ∈ 𝔽₂`. -/
def sign (a : ZMod 2) : ℤ := 1 - 2 * (a.val : ℤ)

theorem sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  revert a b
  decide

theorem sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sign]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, sign_add, ih]

theorem val_eq_ite (a : ZMod 2) : (a.val : ℤ) = if a ≠ 0 then 1 else 0 := by
  revert a
  decide

/-- The `0/1` indicator of `{x : x_j = 1 for all j ∈ S}`, the support of the monomial `x_S`. -/
def chi (S : Finset (Fin m)) (x : Fin m → ZMod 2) : ℤ := if ∀ j ∈ S, x j = 1 then 1 else 0

theorem reedMullerMonomial_ne_zero_iff (S : Finset (Fin m)) (x : Fin m → ZMod 2) :
    reedMullerMonomial S x ≠ 0 ↔ ∀ j ∈ S, x j = 1 := by
  rw [reedMullerMonomial_apply, prod_ne_zero_iff]
  exact forall₂_congr fun j _ => ZMod.two_ne_zero_iff_eq_one (x j)

theorem sign_reedMullerMonomial (S : Finset (Fin m)) (x : Fin m → ZMod 2) :
    sign (reedMullerMonomial S x) = 1 + (-2) * chi S x := by
  rw [sign, val_eq_ite, chi]
  simp only [reedMullerMonomial_ne_zero_iff]
  split_ifs <;> ring

theorem prod_chi {ι : Type*} (J : Finset ι) (S : ι → Finset (Fin m)) (x : Fin m → ZMod 2) :
    ∏ i ∈ J, chi (S i) x = chi (J.biUnion S) x := by
  classical
  simp only [chi]
  rw [prod_boole]
  congr 1
  simp only [mem_biUnion]
  exact propext ⟨fun h j ⟨i, hi, hj⟩ => h i hi j hj, fun h i hi j hj => h j ⟨i, hi, hj⟩⟩

/-- The support of `x_U` has `2^{m - |U|}` points. -/
theorem sum_chi (U : Finset (Fin m)) : (∑ x, chi U x) * 2 ^ #U = 2 ^ m := by
  classical
  have h := hammingNorm_reedMullerMonomial U
  have e : (∑ x, chi U x) = (hammingNorm (reedMullerMonomial U) : ℤ) := by
    simp only [chi, hammingNorm, reedMullerMonomial_ne_zero_iff, sum_boole]
  rw [e]
  exact_mod_cast h

/-- A codeword of `R(r, m)` is a sum of monomials of degree at most `r`. -/
theorem exists_sum_of_mem {r : ℕ} {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ reedMuller r m) :
    ∃ (n : ℕ) (I : Finset (Fin n)) (S : Fin n → Finset (Fin m)), (∀ i, #(S i) ≤ r) ∧
      c = ∑ i ∈ I, reedMullerMonomial (S i) := by
  classical
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 hc
  choose S hS hSg using fun i => (g i).property
  refine ⟨n, univ.filter fun i => f i ≠ 0, S, hS, ?_⟩
  rw [← hfg, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [hSg i]
  have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  split_ifs with h
  · rw [this _ h, one_smul]
  · push Not at h
    rw [h, zero_smul]

/-- The exponent estimate: `⌈m/r⌉ ≤ j + (m - u)` whenever `u ≤ m` and `u ≤ r j`. -/
theorem ceil_le {r m j u : ℕ} (hr : 1 ≤ r) (hum : u ≤ m) (hur : u ≤ r * j) :
    (m + r - 1) / r ≤ j + (m - u) := by
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  rcases le_or_gt m (r * j) with h | h
  · have : r * j ≤ r * (j + (m - u)) := Nat.mul_le_mul_left _ (by omega)
    omega
  · obtain ⟨w, hw⟩ : ∃ w, m = r * j + w := ⟨m - r * j, by omega⟩
    have h1 : m - u ≥ w := by omega
    have h2 : r * (j + w) ≤ r * (j + (m - u)) := Nat.mul_le_mul_left _ (by omega)
    have h3 : w + r - 1 ≤ r * w := by
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
      rw [show (r' + 1) * (w' + 1) = r' * w' + r' + w' + 1 by ring]
      omega
    rw [mul_add] at h2
    omega

/-- **McEliece's theorem for Reed–Muller codes**: for `r ≥ 1`, every codeword of `R(r, m)` has
weight divisible by `2^{⌈m/r⌉ - 1}`. -/
theorem two_pow_dvd_hammingNorm {r : ℕ} (hr : 1 ≤ r) {c : (Fin m → ZMod 2) → ZMod 2}
    (hc : c ∈ reedMuller r m) : 2 ^ ((m + r - 1) / r - 1) ∣ hammingNorm c := by
  classical
  obtain ⟨n, I, S, hS, rfl⟩ := exists_sum_of_mem hc
  set k := (m + r - 1) / r
  have hkm : k ≤ m := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have : m ≤ r * m := Nat.le_mul_of_pos_left m hr
    omega
  -- `∑_x sign(c x) = 2^m - 2 wt(c)`
  set c := ∑ i ∈ I, reedMullerMonomial (S i)
  have hsum : ∑ x, sign (c x) = 2 ^ m - 2 * (hammingNorm c : ℤ) := by
    have e1 : (hammingNorm c : ℤ) = ∑ x, ((c x).val : ℤ) := by
      simp only [val_eq_ite, hammingNorm, sum_boole]
    rw [e1]
    simp only [sign, sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← mul_sum]
    push_cast
    ring
  -- inclusion–exclusion
  have hexp : ∑ x, sign (c x) =
      ∑ J ∈ I.powerset, (-2) ^ #J * ∑ x, chi (J.biUnion S) x := by
    have : ∀ x, sign (c x) = ∑ J ∈ I.powerset, (-2) ^ #J * chi (J.biUnion S) x := by
      intro x
      rw [show c x = ∑ i ∈ I, reedMullerMonomial (S i) x from Finset.sum_apply x I _, sign_sum]
      simp only [sign_reedMullerMonomial]
      rw [prod_one_add]
      refine sum_congr rfl fun J _ => ?_
      rw [prod_mul_distrib, prod_const, prod_chi]
    rw [sum_congr rfl fun x _ => this x, sum_comm]
    simp only [mul_sum]
  -- every term is divisible by `2^k`
  have hdvd : (2 : ℤ) ^ k ∣ ∑ J ∈ I.powerset, (-2) ^ #J * ∑ x, chi (J.biUnion S) x := by
    refine dvd_sum fun J _ => ?_
    set U := J.biUnion S
    have hU : #U ≤ m := (card_le_univ U).trans_eq (Fintype.card_fin m)
    have hUr : #U ≤ r * #J := by
      refine card_biUnion_le.trans ?_
      calc ∑ i ∈ J, #(S i) ≤ ∑ _i ∈ J, r := sum_le_sum fun i _ => hS i
        _ = r * #J := by rw [sum_const, smul_eq_mul, mul_comm]
    have hN : ∑ x, chi U x = 2 ^ (m - #U) := by
      have h := sum_chi U
      have h2 : (2 : ℤ) ^ m = 2 ^ (m - #U) * 2 ^ #U := by rw [← pow_add, Nat.sub_add_cancel hU]
      rw [h2] at h
      exact mul_right_cancel₀ (pow_ne_zero _ two_ne_zero) h
    rw [hN, neg_pow, mul_assoc, ← pow_add]
    exact Dvd.dvd.mul_left (pow_dvd_pow 2 (ceil_le hr hU hUr)) _
  rw [← hexp, hsum] at hdvd
  have h2m : (2 : ℤ) ^ k ∣ 2 ^ m := pow_dvd_pow 2 hkm
  have h3 : (2 : ℤ) ^ k ∣ 2 * (hammingNorm c : ℤ) := by
    have := dvd_sub h2m hdvd
    simpa using this
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · rw [hk0]
    simp
  · obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hk', pow_succ, mul_comm] at h3
    have h4 := (mul_dvd_mul_iff_left (two_ne_zero : (2 : ℤ) ≠ 0)).1 h3
    rw [hk', Nat.add_sub_cancel]
    exact_mod_cast h4

/-- The Reed–Muller codes are graded: `R(a, m) · R(b, m) ⊆ R(a + b, m)`. -/
theorem mul_mem_reedMuller {a b : ℕ} {c₁ c₂ : (Fin m → ZMod 2) → ZMod 2}
    (h₁ : c₁ ∈ reedMuller a m) (h₂ : c₂ ∈ reedMuller b m) : c₁ * c₂ ∈ reedMuller (a + b) m := by
  classical
  have hmul := Submodule.mul_mem_mul h₁ h₂
  rw [reedMuller, reedMuller, Submodule.span_mul_span] at hmul
  refine Submodule.span_le.2 ?_ hmul
  rintro _ ⟨u, ⟨S, hS, rfl⟩, v, ⟨T, hT, rfl⟩, rfl⟩
  change reedMullerMonomial S * reedMullerMonomial T ∈ _
  rw [reedMullerMonomial_mul]
  exact reedMullerMonomial_mem_reedMuller
    ((card_union_le S T).trans (Nat.add_le_add hS hT))

/-- Weights of products of two Reed–Muller codewords. -/
theorem two_pow_dvd_hammingNorm_mul {a b : ℕ} (hab : 1 ≤ a + b)
    {c₁ c₂ : (Fin m → ZMod 2) → ZMod 2} (h₁ : c₁ ∈ reedMuller a m) (h₂ : c₂ ∈ reedMuller b m) :
    2 ^ ((m + (a + b) - 1) / (a + b) - 1) ∣ hammingNorm (c₁ * c₂) :=
  two_pow_dvd_hammingNorm hab (mul_mem_reedMuller h₁ h₂)

/-- Weights of products of three Reed–Muller codewords. -/
theorem two_pow_dvd_hammingNorm_mul₃ {a b d : ℕ} (habd : 1 ≤ a + b + d)
    {c₁ c₂ c₃ : (Fin m → ZMod 2) → ZMod 2} (h₁ : c₁ ∈ reedMuller a m)
    (h₂ : c₂ ∈ reedMuller b m) (h₃ : c₃ ∈ reedMuller d m) :
    2 ^ ((m + (a + b + d) - 1) / (a + b + d) - 1) ∣ hammingNorm (c₁ * c₂ * c₃) :=
  two_pow_dvd_hammingNorm habd (mul_mem_reedMuller (mul_mem_reedMuller h₁ h₂) h₃)

/-- `2^j ∣ wt(c)` for `c ∈ R(r, m)` as soon as `j r < m`. -/
theorem two_pow_dvd_hammingNorm_of_mul_lt {r j : ℕ} (hr : 1 ≤ r) (h : j * r < m)
    {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ reedMuller r m) : 2 ^ j ∣ hammingNorm c := by
  refine (pow_dvd_pow 2 ?_).trans (two_pow_dvd_hammingNorm hr hc)
  have : j + 1 ≤ (m + r - 1) / r := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    rw [add_mul, one_mul]
    omega
  omega

/-- `R(r, m)` is doubly even for `2r < m`. -/
theorem four_dvd_hammingNorm {r : ℕ} (hr : 1 ≤ r) (h : 2 * r < m)
    {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ reedMuller r m) : 4 ∣ hammingNorm c :=
  two_pow_dvd_hammingNorm_of_mul_lt (j := 2) hr h hc

/-- `R(r, m)` is triply even for `3r < m`. -/
theorem eight_dvd_hammingNorm {r : ℕ} (hr : 1 ≤ r) (h : 3 * r < m)
    {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ reedMuller r m) : 8 ∣ hammingNorm c :=
  two_pow_dvd_hammingNorm_of_mul_lt (j := 3) hr h hc

/-- Triple products of codewords of `R(r, m)` have even weight for `3r < m`. -/
theorem two_dvd_hammingNorm_mul₃ {r : ℕ} (hr : 1 ≤ r) (h : 3 * r < m)
    {c₁ c₂ c₃ : (Fin m → ZMod 2) → ZMod 2} (h₁ : c₁ ∈ reedMuller r m)
    (h₂ : c₂ ∈ reedMuller r m) (h₃ : c₃ ∈ reedMuller r m) :
    2 ∣ hammingNorm (c₁ * c₂ * c₃) := by
  have hc := mul_mem_reedMuller (mul_mem_reedMuller h₁ h₂) h₃
  simpa using
    two_pow_dvd_hammingNorm_of_mul_lt (r := r + r + r) (j := 1) (by omega) (by omega) hc

end ReedMuller
