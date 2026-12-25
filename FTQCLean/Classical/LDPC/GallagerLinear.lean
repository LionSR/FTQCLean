/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.GallagerExpansion
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Linear-size expansion of Gallager's ensemble

`FTQCLean.Classical.LDPC.GallagerExpansion` bounds the probability that a set of bits (or of
checks) of a random Gallager matrix fails to expand, and sums these bounds over sets of size at
most `A` with crude estimates `C(m, k) ≤ m^k`, which only reach `A` polynomial in `n`. Sharper
binomial estimates reach a linear range.

With `C(m, k) k^k ≤ (3 m)^k` (`choose_mul_pow_le`, from `k^k ≤ 3^k k!`) and
`n^s ≤ C(n, s) (2 s)^s`, the expected number of sets `S` of `s` bits with at most `(c - 2) s`
checks is at most `(36^c r² s / n)^s`, and the expected number of sets `T` of `t` checks reading
at most `(r - 2) t` bits is at most `(36^r r³ t / (n r))^t`.

`exists_expanding_linear`: **for `4 ≤ c ≤ r` and `4 · 36^r r² A ≤ n = b r`, some Gallager matrix
has every nonempty set `S` of at most `A` bits with more than `(c - 2)|S|` checks and every
nonempty set `T` of at most `A` checks reading more than `(r - 2)|T|` bits.** The range `A` is
linear in `n`.

`exists_flipDecodable_linear`: for `8 ≤ c ≤ r`, some Gallager code has distance greater than `A`
and its Sipser–Spielman flip decoder corrects every error of weight at most `A / 2`, with `A`
linear in `n`. Each flip lowers the syndrome weight (`FlipDecoder.hammingNorm_step_lt`), so the
number of flips is linear in `n`. With a list of pending bits the number of tests is linear too
(`FlipDecoder.flip_decodes_linear` in `FTQCLean.Classical.LDPC.FlipDecoderTime`).

Sources: R. G. Gallager, *Low-Density Parity-Check Codes* (1963), Chapter 2; M. Sipser and
D. A. Spielman, *Expander codes*, IEEE Trans. Inf. Theory 42 (1996), Section 3; A. Leverrier,
J.-P. Tillich, G. Zémor, *Quantum expander codes*, arXiv:1504.00822, Section 2.
-/

open Finset Equiv Matrix Nat

namespace Gallager

/-! ### Binomial estimates -/

/-- `k^k ≤ 3^k k!`, from `k^k / k! ≤ e^k`. -/
theorem pow_self_le_three_pow_mul_factorial (k : ℕ) : k ^ k ≤ 3 ^ k * k ! := by
  have h := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (Nat.cast_nonneg k) k
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hf] at h
  have he : Real.exp k ≤ 3 ^ k := by
    rw [show (k : ℝ) = k * 1 by ring, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le k
  have : ((k ^ k : ℕ) : ℝ) ≤ ((3 ^ k * k ! : ℕ) : ℝ) := by
    push_cast
    calc (k : ℝ) ^ k ≤ Real.exp k * k ! := h
      _ ≤ 3 ^ k * k ! := by gcongr
  exact_mod_cast this

/-- **`C(m, k) ≤ (3 m / k)^k`**, in the form `C(m, k) k^k ≤ (3 m)^k`. -/
theorem choose_mul_pow_le (m k : ℕ) : m.choose k * k ^ k ≤ (3 * m) ^ k := by
  have h1 : m.choose k * k ! ≤ m ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m k
  calc m.choose k * k ^ k ≤ m.choose k * (3 ^ k * k !) :=
        Nat.mul_le_mul_left _ (pow_self_le_three_pow_mul_factorial k)
    _ = 3 ^ k * (m.choose k * k !) := by ring
    _ ≤ 3 ^ k * m ^ k := Nat.mul_le_mul_left _ h1
    _ = (3 * m) ^ k := by rw [mul_pow]

theorem thirtysix_pow (e : ℕ) : (36 : ℕ) ^ e = 6 ^ e * 3 ^ e * 2 ^ e := by
  rw [← mul_pow, ← mul_pow]; norm_num

/-! ### The per-size estimates -/

variable {b r c : ℕ}

/-- **The linear per-size estimate for bits**: for `K = (c - 2) s` and `4 · 36^c r² s ≤ n`,
`2 · 2^s C(n, s) C(c b, K) C(K r, c s) ≤ C(n, s)^c`. -/
theorem two_pow_mul_expansion_linear_le {s : ℕ} (hs : 0 < s) (hc4 : 4 ≤ c) (hc : c ≤ r)
    (hn : 4 * 36 ^ c * r ^ 2 * s ≤ b * r) :
    2 * 2 ^ s * (b * r).choose s * (c * b).choose ((c - 2) * s) *
      ((c - 2) * s * r).choose (c * s) ≤ ((b * r).choose s) ^ c := by
  obtain ⟨e, rfl⟩ : ∃ e, c = e + 2 := ⟨c - 2, by omega⟩
  have he : 2 ≤ e := by omega
  rw [show e + 2 - 2 = e by omega]
  have hr : 0 < r := by omega
  set n := b * r with hndef
  set C := n.choose s
  set A1 := ((e + 2) * b).choose (e * s)
  set A2 := (e * s * r).choose ((e + 2) * s)
  -- `n^s ≤ C(n, s) (2 s)^s`
  have h36 : 1 ≤ 36 ^ (e + 2) := Nat.one_le_pow _ _ (by norm_num)
  have hr2 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr
  have h4s : 4 * s ≤ n := by
    calc 4 * s = 4 * 1 * 1 * s := by ring
      _ ≤ 4 * 36 ^ (e + 2) * r ^ 2 * s := by gcongr
      _ ≤ n := hn
  have F1 : n ^ s ≤ C * (2 * s) ^ s := pow_le_choose_mul (by omega)
  -- `C(c b, e s) (s^e)^s ≤ (6^e b^e)^s`
  have F2 : A1 * (s ^ e) ^ s ≤ (6 ^ e * b ^ e) ^ s := by
    have h := choose_mul_pow_le ((e + 2) * b) (e * s)
    have h3 : 3 * ((e + 2) * b) ≤ 6 * e * b := by nlinarith
    have hepos : 0 < (e ^ e) ^ s := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hepos
    calc (e ^ e) ^ s * (A1 * (s ^ e) ^ s) = A1 * (e * s) ^ (e * s) := by
          rw [mul_pow, pow_mul, pow_mul, pow_right_comm s e s]; ring
      _ ≤ (3 * ((e + 2) * b)) ^ (e * s) := h
      _ ≤ (6 * e * b) ^ (e * s) := Nat.pow_le_pow_left h3 _
      _ = (e ^ e) ^ s * (6 ^ e * b ^ e) ^ s := by
          rw [pow_mul, ← mul_pow, ← mul_pow]; ring_nf
  -- `C(e s r, (e + 2) s) ≤ (3^(e+2) r^(e+2))^s`
  have F3 : A2 ≤ (3 ^ (e + 2) * r ^ (e + 2)) ^ s := by
    have h := choose_mul_pow_le (e * s * r) ((e + 2) * s)
    have h3 : 3 * (e * s * r) ≤ 3 * r * ((e + 2) * s) := by nlinarith
    have hmpos : 0 < ((e + 2) * s) ^ ((e + 2) * s) := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hmpos
    calc A2 * ((e + 2) * s) ^ ((e + 2) * s) ≤ (3 * (e * s * r)) ^ ((e + 2) * s) := h
      _ ≤ (3 * r * ((e + 2) * s)) ^ ((e + 2) * s) := Nat.pow_le_pow_left h3 _
      _ = (3 ^ (e + 2) * r ^ (e + 2)) ^ s * ((e + 2) * s) ^ ((e + 2) * s) := by
          rw [mul_pow (3 * r), ← mul_pow 3 r (e + 2), ← pow_mul (3 * r) (e + 2) s]
  -- the core inequality, raised to the power `s`
  have core : 4 * (6 ^ e * b ^ e) * (3 ^ (e + 2) * r ^ (e + 2)) * (2 * s) ^ (e + 1) ≤
      n ^ (e + 1) * s ^ e := by
    have hk : 4 * (18 * 36 ^ e) * r ^ 2 * s ≤ n := by
      have : 18 * 36 ^ e ≤ 36 ^ (e + 2) := by rw [pow_add]; omega
      calc 4 * (18 * 36 ^ e) * r ^ 2 * s ≤ 4 * 36 ^ (e + 2) * r ^ 2 * s := by gcongr
        _ ≤ n := hn
    calc 4 * (6 ^ e * b ^ e) * (3 ^ (e + 2) * r ^ (e + 2)) * (2 * s) ^ (e + 1)
        = (4 * (18 * 36 ^ e) * r ^ 2 * s) * (n ^ e * s ^ e) := by
          rw [thirtysix_pow, hndef]; ring
      _ ≤ n * (n ^ e * s ^ e) := Nat.mul_le_mul_right _ hk
      _ = n ^ (e + 1) * s ^ e := by ring
  have X : 2 * 2 ^ s * A1 * A2 * ((2 * s) ^ (e + 1)) ^ s ≤ (n ^ (e + 1)) ^ s := by
    have hspos : 0 < (s ^ e) ^ s := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hspos
    calc 2 * 2 ^ s * A1 * A2 * ((2 * s) ^ (e + 1)) ^ s * (s ^ e) ^ s
        = 2 * 2 ^ s * (A1 * (s ^ e) ^ s) * A2 * ((2 * s) ^ (e + 1)) ^ s := by ring
      _ ≤ 4 ^ s * (6 ^ e * b ^ e) ^ s * (3 ^ (e + 2) * r ^ (e + 2)) ^ s *
            ((2 * s) ^ (e + 1)) ^ s := by
          gcongr
          exact two_mul_two_pow_le hs
      _ = (4 * (6 ^ e * b ^ e) * (3 ^ (e + 2) * r ^ (e + 2)) * (2 * s) ^ (e + 1)) ^ s := by
          simp only [mul_pow]
      _ ≤ (n ^ (e + 1) * s ^ e) ^ s := Nat.pow_le_pow_left core s
      _ = (n ^ (e + 1)) ^ s * (s ^ e) ^ s := mul_pow _ _ _
  have hdpos : 0 < ((2 * s) ^ (e + 1)) ^ s := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hdpos
  calc 2 * 2 ^ s * C * A1 * A2 * ((2 * s) ^ (e + 1)) ^ s
      = C * (2 * 2 ^ s * A1 * A2 * ((2 * s) ^ (e + 1)) ^ s) := by ring
    _ ≤ C * (n ^ (e + 1)) ^ s := Nat.mul_le_mul_left _ X
    _ = C * (n ^ s) ^ (e + 1) := by rw [← pow_mul, ← pow_mul, mul_comm (e + 1) s]
    _ ≤ C * (C * (2 * s) ^ s) ^ (e + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left F1 _)
    _ = C ^ (e + 2) * ((2 * s) ^ (e + 1)) ^ s := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm s (e + 1)]; ring

/-- **The linear per-size estimate for checks**: for `L = (r - 2) t`, `c ≤ r` and
`4 · 36^r r² t ≤ n`, `2 · 2^t C(c b, t) C(n, L) L^{t r} ≤ n^{t r}`. -/
theorem two_pow_mul_expansionT_linear_le {t : ℕ} (ht : 0 < t) (hr4 : 4 ≤ r) (hc : c ≤ r)
    (hn : 4 * 36 ^ r * r ^ 2 * t ≤ b * r) :
    2 * 2 ^ t * (c * b).choose t * (b * r).choose ((r - 2) * t) * ((r - 2) * t) ^ (t * r) ≤
      (b * r) ^ (t * r) := by
  obtain ⟨e, rfl⟩ : ∃ e, r = e + 2 := ⟨r - 2, by omega⟩
  rw [show e + 2 - 2 = e by omega]
  set n := b * (e + 2) with hndef
  set A1 := (c * b).choose t
  set A2 := n.choose (e * t)
  have F2 : A1 * t ^ t ≤ (3 * (c * b)) ^ t := choose_mul_pow_le _ _
  have F3 : A2 * (e * t) ^ (e * t) ≤ (3 * n) ^ (e * t) := choose_mul_pow_le _ _
  have hk : 12 * 3 ^ e * c * e ^ 2 * t ≤ n * (e + 2) := by
    have h1 : 12 * 3 ^ e * c * e ^ 2 ≤ 4 * 36 ^ (e + 2) * (e + 2) ^ 2 * (e + 2) := by
      have h3 : 3 * 3 ^ e ≤ 36 ^ (e + 2) := by
        calc 3 * 3 ^ e ≤ 36 ^ 2 * 36 ^ e := by gcongr <;> norm_num
          _ = 36 ^ (e + 2) := by rw [pow_add, mul_comm]
      have hce : c * e ^ 2 ≤ (e + 2) ^ 2 * (e + 2) := by
        have : e ^ 2 ≤ (e + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        calc c * e ^ 2 ≤ (e + 2) * (e + 2) ^ 2 := Nat.mul_le_mul hc this
          _ = (e + 2) ^ 2 * (e + 2) := mul_comm _ _
      calc 12 * 3 ^ e * c * e ^ 2 = 4 * (3 * 3 ^ e) * (c * e ^ 2) := by ring
        _ ≤ 4 * 36 ^ (e + 2) * ((e + 2) ^ 2 * (e + 2)) := by gcongr
        _ = 4 * 36 ^ (e + 2) * (e + 2) ^ 2 * (e + 2) := by ring
    calc 12 * 3 ^ e * c * e ^ 2 * t ≤ 4 * 36 ^ (e + 2) * (e + 2) ^ 2 * (e + 2) * t :=
          Nat.mul_le_mul_right _ h1
      _ = (4 * 36 ^ (e + 2) * (e + 2) ^ 2 * t) * (e + 2) := by ring
      _ ≤ n * (e + 2) := Nat.mul_le_mul_right _ hn
  have core : 4 * (3 * (c * b)) * (3 * n) ^ e * (e * t) ^ 2 ≤ n ^ (e + 2) * t := by
    calc 4 * (3 * (c * b)) * (3 * n) ^ e * (e * t) ^ 2
        = (12 * 3 ^ e * c * e ^ 2 * t) * (b * n ^ e * t) := by rw [mul_pow, mul_pow]; ring
      _ ≤ (n * (e + 2)) * (b * n ^ e * t) := Nat.mul_le_mul_right _ hk
      _ = n ^ (e + 2) * t := by rw [hndef]; ring
  have F3' : A2 * ((e * t) ^ e) ^ t ≤ ((3 * n) ^ e) ^ t := by
    rw [← pow_mul, ← pow_mul]; exact F3
  have httpos : 0 < t ^ t := by positivity
  have hLpos : 0 < ((e * t) ^ e) ^ t := by
    rcases Nat.eq_zero_or_pos e with h | h
    · simp [h]
    · positivity
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos httpos hLpos)
  calc 2 * 2 ^ t * A1 * A2 * (e * t) ^ (t * (e + 2)) * (t ^ t * ((e * t) ^ e) ^ t)
      = 2 * 2 ^ t * (A1 * t ^ t) * (A2 * ((e * t) ^ e) ^ t) * ((e * t) ^ 2) ^ t *
          ((e * t) ^ e) ^ t := by
        rw [pow_mul', pow_add, mul_pow]; ring
    _ ≤ 4 ^ t * (3 * (c * b)) ^ t * ((3 * n) ^ e) ^ t * ((e * t) ^ 2) ^ t *
          ((e * t) ^ e) ^ t :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul (Nat.mul_le_mul (two_mul_two_pow_le ht) F2) F3'))
    _ = (4 * (3 * (c * b)) * (3 * n) ^ e * (e * t) ^ 2) ^ t * ((e * t) ^ e) ^ t := by
        simp only [mul_pow]
    _ ≤ (n ^ (e + 2) * t) ^ t * ((e * t) ^ e) ^ t :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left core t)
    _ = n ^ (t * (e + 2)) * (t ^ t * ((e * t) ^ e) ^ t) := by
        rw [mul_pow, ← pow_mul']; ring

/-! ### Linear-size expansion -/

/-- **Gallager's ensemble expands on sets of linear size, on both sides.** For `4 ≤ c ≤ r` and
`4 · 36^r r² A ≤ n = b r`, some choice of the permutations makes every nonempty set `S` of at most
`A` bits have more than `(c - 2)|S|` checks, and every nonempty set `T` of at most `A` checks read
more than `(r - 2)|T|` bits. -/
theorem exists_expanding_linear {A : ℕ} (hc4 : 4 ≤ c) (hc : c ≤ r)
    (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ σ : Fin c → Perm (Fin b × Fin r),
      (∀ S : Finset (Fin b × Fin r), S.Nonempty → #S ≤ A →
        (c - 2) * #S < #(FlipDecoder.nbhd (checkMatrix σ) S)) ∧
      ∀ T : Finset (Fin c × Fin b), T.Nonempty → #T ≤ A →
        (r - 2) * #T < #(FlipDecoder.nbhd (checkMatrix σ)ᵀ T) := by
  have hr : 0 < r := by omega
  have h36 : 1 ≤ 36 ^ r := Nat.one_le_pow _ _ (by norm_num)
  have hr2 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr
  have hw : ∀ w, w ≤ A → 4 * 36 ^ r * r ^ 2 * w ≤ b * r := fun w hwA =>
    le_trans (Nat.mul_le_mul_left _ hwA) hA
  have hwb : ∀ w, w ≤ A → w ≤ b := by
    intro w hwA
    have h := hw w hwA
    have : w * r ≤ b * r := by
      calc w * r = 1 * 1 * 1 * w * r := by ring
        _ ≤ 4 * 36 ^ r * r * w * r := by gcongr <;> omega
        _ = 4 * 36 ^ r * r ^ 2 * w := by ring
        _ ≤ b * r := h
    exact Nat.le_of_mul_le_mul_right this hr
  have h1 := two_mul_card_badL_lt_of (b := b) (r := r) (c := c) (A := A) (fun s => (c - 2) * s)
    fun w hw1 hwA => by
      refine ⟨(hwb w hwA).trans (Nat.le_mul_of_pos_right b hr), ?_,
        two_pow_mul_expansion_linear_le hw1 hc4 hc ?_⟩
      · calc (c - 2) * w ≤ c * w := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ ≤ c * b := Nat.mul_le_mul_left _ (hwb w hwA)
      · calc 4 * 36 ^ c * r ^ 2 * w ≤ 4 * 36 ^ r * r ^ 2 * w := by
              gcongr
          _ ≤ b * r := hw w hwA
  have h2 := two_mul_card_badR_lt_of (b := b) (r := r) (c := c) (A := A) (fun t => (r - 2) * t)
    fun w hw1 hwA => by
      have hwb' := hwb w hwA
      have hb : 0 < b := by omega
      refine ⟨Nat.mul_pos hb hr, ?_, two_pow_mul_expansionT_linear_le hw1 (by omega) hc
        (hw w hwA)⟩
      calc (r - 2) * w ≤ r * w := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ ≤ r * b := Nat.mul_le_mul_left _ hwb'
        _ = b * r := mul_comm _ _
  have hU := card_union_le (badL (b := b) (r := r) (c := c) (fun s => (c - 2) * s) A)
    (badR (b := b) (c := c) (r := r) (fun t => (r - 2) * t) A)
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := badL (b := b) (r := r) (c := c) (fun s => (c - 2) * s) A ∪
      badR (b := b) (c := c) (r := r) (fun t => (r - 2) * t) A) (t := univ)
    (by rw [Finset.card_univ, card_tuples]; omega)
  refine ⟨σ, fun S hS hSA => ?_, fun T hT hTA => ?_⟩
  · by_contra hle
    exact hσ (mem_union_left _ (mem_badL (K := fun s => (c - 2) * s) hS hSA (not_lt.1 hle)))
  · by_contra hle
    exact hσ (mem_union_right _ (mem_badR (L := fun t => (r - 2) * t) hT hTA (not_lt.1 hle)))

/-- **Flip-decodable Gallager codes with linear radius** (Sipser–Spielman, Theorem 10, for
Gallager's ensemble). For `8 ≤ c ≤ r` and `4 · 36^r r² A ≤ n = b r`, some Gallager code (row
weight `r`, column weight `c`, dimension at least `n - c b`) is an `(A, c)`-expander. Its distance
is greater than `A`, and the flip decoder corrects every error of weight at most `A / 2`. Here `A`
is linear in `n`. -/
theorem exists_flipDecodable_linear {A : ℕ} (hc8 : 8 ≤ c) (hc : c ≤ r)
    (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ ij, hammingNorm (H ij) = r) ∧ (∀ q, #(FlipDecoder.nbr H q) = c) ∧
      b * r ≤ Module.finrank F2 (LinearMap.ker H.mulVecLin) + c * b ∧
      FlipDecoder.Expands H c A ∧
      (∀ x, x ≠ 0 → H *ᵥ x = 0 → A < hammingNorm x) ∧
      ∀ e : Fin b × Fin r → F2, 2 * hammingNorm e ≤ A →
        (∃ s, Relation.ReflTransGen (FlipDecoder.Step H) (H *ᵥ e, 0) s ∧
          FlipDecoder.Terminal H s) ∧
        ∀ s, Relation.ReflTransGen (FlipDecoder.Step H) (H *ᵥ e, 0) s →
          FlipDecoder.Terminal H s → s.2 = e := by
  obtain ⟨σ, hσ, -⟩ := exists_expanding_linear (b := b) (A := A) (by omega) hc hA
  have hexp : FlipDecoder.Expands (checkMatrix σ) c A := by
    intro S hS hSA
    have h1 := hσ S hS hSA
    have h2 : 8 * #S ≤ c * #S := Nat.mul_le_mul_right _ hc8
    rw [Nat.sub_mul] at h1
    omega
  have hdeg : ∀ q, #(FlipDecoder.nbr (checkMatrix σ) q) ≤ c :=
    fun q => (card_nbr_checkMatrix σ q).le
  exact ⟨checkMatrix σ, hammingNorm_row σ, card_nbr_checkMatrix σ, finrank_ker_add σ, hexp,
    fun x hx hHx => FlipDecoder.lt_hammingNorm_of_mulVec_eq_zero hdeg hexp hx hHx,
    fun e he => FlipDecoder.flip_decodes hdeg hexp he⟩

end Gallager
