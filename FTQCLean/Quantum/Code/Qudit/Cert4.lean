/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.Cert

/-!
# The qudit quantum Hamming bound for `d ≥ 4`

The case `d = 4` (`c = d² − 1 = 15`) of the crude route, which with `Cert.lean` (`d ≥ 5`) gives:

* `QCode.quditHammingBound_four`: every qudit code `((n, K, 2t+1))_d` with `K ≥ 2` and `d ≥ 4`,
  degenerate codes included, has `K V_t(n) ≤ dⁿ`, `V_t(n) = ∑_{i ≤ t} (d² − 1)^i C(n, i)`;
  `QCode.quditHammingBound_four'` states it for any distance `δ`, `t = ⌊(δ − 1)/2⌋`.
* `QuditCert4.crude`: the crude inequality `V_t(n) B_{15}(t, n, s) ≤ L_t(s)²` for every `t ≥ 1`,
  `n ≥ 4t + 1`, `1 ≤ s ≤ 2t`.

At `c = 15` the closed-form pairing constant of `Cert.lean` is too weak
(`docs/research/quantum-hamming/qhb_qudit_q34.md`). The proof uses instead:

* Lemma 3_c with `β = 3` (`QuditLloyd.M_mul_le6`) and its factor `fac6` (`Chain.lean`);
* the pairing in neighbour-sum form, `QuditStep.N_le_nb`: target `k` receives
  `ℓ(k−1) + ℓ(k+1)` with `ℓ(r) = 1/(R₁ + R₂)`;
* the step `step4` from (*) (`Good4`) at `κ = 15A`.

The certificate, checked by `decide +kernel` in seven chunks (about 31 s of kernel time), has
two regions:

* Region I (`chkI4`): every `t ≤ 30` and `s < 2t` at `n = 4t + 1`. The neighbour sums are
  computed exactly in natural-number arithmetic with `μ = (6t+1−s)/(2t−s+1)`.
* Region II (`chkII4`): `t > 30`, by 100 intervals of `x = s/t`. For `s ≤ 20` the neighbour sums
  are exact, with a `t`-uniform `μ`. For `s ≥ 21` every load is bounded on 25 cells of `y = r/s`
  (`Rcell_le`), with a per-cell bound on `(a − j)/(j + 1)` (`μC_le`).

Monotonicity in `n` (`fac6_mono`, `Aq_mono`, and `μ` bounds valid for every `n ≥ 4t + 1`)
carries the checks at `n = 4t + 1` to every length. Not proved here: `d = 2, 3` (the qubit
case is `QCode.hamming_bound_qubit`); codes with `K = 1`.
-/

open Finset QuditStep QuditChain

namespace QuditCert4

/-! ### The loads in natural-number arithmetic -/

/-- With `μ = p/q`: `Rlb = numR/denR`. -/
def numR (c p q s r : ℕ) : ℕ :=
  (s - r) * (c - 1) * (c - 1) * (s - r + 1) * q + 4 * (r + 1) * r * c * p
def denR (c q s r : ℕ) : ℕ := 2 * (r + 1) * (c - 1) * (s - r + 1) * q

/-- The load of source `r` as a fraction `(numerator, denominator)`; `0/1` for `r ≥ s`. -/
def ellN (c p q s r : ℕ) : ℕ × ℕ := if r < s then (denR c q s r, numR c p q s r) else (0, 1)

theorem ellN_spec (c p q s r : ℕ) (hc : 2 ≤ c) (hq : 0 < q) :
    0 < (ellN c p q s r).2 ∧
      ell c (fun _ => (p : ℚ) / q) s r = ((ellN c p q s r).1 : ℚ) / (ellN c p q s r).2 := by
  unfold ellN ell
  split_ifs with h
  · have hn : 0 < numR c p q s r := by
      unfold numR
      have : 0 < (s - r) * (c - 1) * (c - 1) * (s - r + 1) * q := by
        apply Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos _ _) _) _) hq <;> omega
      omega
    refine ⟨hn, ?_⟩
    have hsr : ((s - r : ℕ) : ℚ) = s - r := by rw [Nat.cast_sub h.le]
    have hc1 : ((c - 1 : ℕ) : ℚ) = c - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
    have hs' : (r : ℚ) + 1 ≤ s := by exact_mod_cast h
    have hq' : (0 : ℚ) < q := by exact_mod_cast hq
    have hd : (0 : ℚ) < denR c q s r := by
      unfold denR; push_cast; rw [hsr, hc1]
      have : (0 : ℚ) < c - 1 := by linarith
      have : (0 : ℚ) < s - r + 1 := by linarith
      positivity
    have key : Rlb c ((p : ℚ) / q) s r = (numR c p q s r : ℚ) / denR c q s r := by
      rw [eq_div_iff hd.ne']
      have : (0 : ℚ) < c - 1 := by linarith
      have : (0 : ℚ) < s - r + 1 := by linarith
      unfold Rlb numR denR; push_cast; rw [hsr, hc1]
      field_simp
      ring
    rw [key, one_div_div]
  · exact ⟨one_pos, by simp⟩

/-- The neighbour sum at target `k`, at most `P/Q`. -/
def nbOK (c p q s P Q k : ℕ) : Bool :=
  let a := if k = 0 then ((0 : ℕ), (1 : ℕ)) else ellN c p q s (k - 1)
  let b := ellN c p q s (k + 1)
  decide ((a.1 * b.2 + b.1 * a.2) * Q ≤ P * (a.2 * b.2))

/-- Every neighbour sum is at most `P/Q`. -/
def thOK (c p q s P Q : ℕ) : Bool := (List.range (s + 2)).all (nbOK c p q s P Q)

/-- The largest neighbour sum, rounded up to a multiple of `10⁻⁴`, times `10⁴`. -/
def thN (c p q s : ℕ) : ℕ :=
  ((List.range (s + 2)).map fun k =>
    let a := if k = 0 then ((0 : ℕ), (1 : ℕ)) else ellN c p q s (k - 1)
    let b := ellN c p q s (k + 1)
    ((a.1 * b.2 + b.1 * a.2) * 10 ^ 4 + a.2 * b.2 - 1) / (a.2 * b.2)).foldl max 0

theorem thOK_spec (c p q s P Q : ℕ) (hc : 2 ≤ c) (hq : 0 < q) (hQ : 0 < Q)
    (h : thOK c p q s P Q = true) (k : ℕ) :
    (if k = 0 then 0 else ell c (fun _ => (p : ℚ) / q) s (k - 1)) +
      ell c (fun _ => (p : ℚ) / q) s (k + 1) ≤ (P : ℚ) / Q := by
  rcases Nat.lt_or_ge k (s + 2) with hk | hk
  · have hk' := List.all_eq_true.1 h k (List.mem_range.2 hk)
    obtain ⟨hb2, hb⟩ := ellN_spec c p q s (k + 1) hc hq
    set b := ellN c p q s (k + 1)
    have hQ' : (0 : ℚ) < Q := by exact_mod_cast hQ
    have hb2' : (0 : ℚ) < b.2 := by exact_mod_cast hb2
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [nbOK, decide_eq_true_eq, ↓reduceIte, zero_mul, zero_add, mul_one, one_mul] at hk'
      simp only [↓reduceIte, zero_add, hb]
      rw [div_le_div_iff₀ hb2' hQ']
      exact_mod_cast (by linarith [hk'] : b.1 * Q ≤ P * b.2)
    · have hk0' : k ≠ 0 := by omega
      simp only [nbOK, decide_eq_true_eq, hk0', ↓reduceIte] at hk'
      obtain ⟨ha2, ha⟩ := ellN_spec c p q s (k - 1) hc hq
      set a := ellN c p q s (k - 1)
      have ha2' : (0 : ℚ) < a.2 := by exact_mod_cast ha2
      simp only [hk0', ↓reduceIte, ha, hb]
      rw [div_add_div _ _ ha2'.ne' hb2'.ne', div_le_div_iff₀ (by positivity) hQ']
      have : (a.1 * b.2 + b.1 * a.2) * Q ≤ P * (a.2 * b.2) := hk'
      have : ((a.1 * b.2 + b.1 * a.2) * Q : ℚ) ≤ P * (a.2 * b.2) := by exact_mod_cast this
      linarith
  · have e1 : ell c (fun _ => (p : ℚ) / q) s (k + 1) = 0 := by
      simp only [ell]; rw [ite_eq_right (by omega)]
    have e2 : ell c (fun _ => (p : ℚ) / q) s (k - 1) = 0 := by
      simp only [ell]; rw [ite_eq_right (by omega)]
    rw [e1, e2, ite_self, add_zero]; positivity

/-! ### The condition (*) at `c = 15` and the step -/

/-- The condition (*) at `c = 15` (`d = 4`), with `κ = 15A`. -/
def Good4 (ρ A θ : ℚ) : Prop :=
  0 ≤ ρ ∧ ρ ≤ 1 ∧ 1 < 15 * A ∧ 0 ≤ θ ∧ 16 * (1 - ρ) * (1 + θ) / (15 * A - 1) + (2 - ρ) * θ ≤ ρ

/-- The Boolean form of `Good4`. -/
def goodB4 (ρ A θ : ℚ) : Bool :=
  decide (0 ≤ ρ) && decide (ρ ≤ 1) && decide (1 < 15 * A) && decide (0 ≤ θ) &&
    decide (16 * (1 - ρ) * (1 + θ) / (15 * A - 1) + (2 - ρ) * θ ≤ ρ)

theorem good4_of_goodB4 {ρ A θ : ℚ} (h : goodB4 ρ A θ = true) : Good4 ρ A θ := by
  simp only [goodB4, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

/-- (*) passes to larger `ρ ≤ 1` and `A`. -/
theorem good4_mono {ρ₀ ρ A₀ A θ : ℚ} (h : Good4 ρ₀ A₀ θ) (hρ : ρ₀ ≤ ρ) (hρ1 : ρ ≤ 1)
    (hA : A₀ ≤ A) : Good4 ρ A θ := by
  obtain ⟨h1, -, h3, h5, h8⟩ := h
  have hk0 : 0 < 15 * A₀ - 1 := by linarith
  refine ⟨by linarith, hρ1, by linarith, h5, ?_⟩
  have hfrac : (16 : ℚ) / (15 * A - 1) ≤ 16 / (15 * A₀ - 1) :=
    div_le_div_of_nonneg_left (by norm_num) hk0 (by linarith)
  have e1 : 16 * (1 - ρ) * (1 + θ) / (15 * A - 1) = 16 / (15 * A - 1) * ((1 - ρ) * (1 + θ)) := by
    ring
  have e0 : 16 * (1 - ρ₀) * (1 + θ) / (15 * A₀ - 1) =
      16 / (15 * A₀ - 1) * ((1 - ρ₀) * (1 + θ)) := by ring
  rw [e0] at h8
  rw [e1]
  have hpos : (0 : ℚ) ≤ 16 / (15 * A - 1) := div_nonneg (by norm_num) (by linarith)
  have : (1 - ρ) * (1 + θ) ≤ (1 - ρ₀) * (1 + θ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  calc 16 / (15 * A - 1) * ((1 - ρ) * (1 + θ)) + (2 - ρ) * θ
      ≤ 16 / (15 * A₀ - 1) * ((1 - ρ₀) * (1 + θ)) + (2 - ρ₀) * θ :=
        add_le_add (le_trans (mul_le_mul_of_nonneg_left this hpos)
          (mul_le_mul_of_nonneg_right hfrac (by nlinarith)))
          (mul_le_mul_of_nonneg_right (by linarith) h5)
    _ ≤ ρ₀ := h8
    _ ≤ ρ := hρ

/-- **The step at `c = 15`.** If `μ r ≤ (6t − s + 1 + r)/(2t − s + 1 − r)` (the value of
`(a − j)/(j + 1)` at `n = 4t + 1` for the source `r`), every neighbour sum of the loads is at most
`θ`, and (*) holds at `(ρ₀, A₀, θ)` with `ρ₀ ≤ fac6²` and `A₀ ≤ A(n)`, then
`B(s+1) ≤ fac6² B(s)`. -/
theorem step4 (t n s : ℕ) (hn : 4 * t + 1 ≤ n) (hs : 1 ≤ s) (hs2 : s + 1 ≤ 2 * t)
    (μ : ℕ → ℚ) (hμ0 : ∀ r, 0 ≤ μ r)
    (hμ : ∀ r, r + 1 ≤ s → r + 1 ≤ 2 * t - s →
      μ r * (2 * t - s + 1 - r) ≤ 6 * t - s + 1 + r)
    (θ ρ₀ A₀ : ℚ)
    (hθ : ∀ k, (if k = 0 then 0 else ell 15 μ s (k - 1)) + ell 15 μ s (k + 1) ≤ θ)
    (hg : Good4 ρ₀ A₀ θ) (hρ : ρ₀ ≤ fac6 15 t n s ^ 2) (hA : A₀ ≤ QuditCert.Aq t n s) :
    (QuditCrude.Bq 15 t n (s + 1) : ℚ) ≤ fac6 15 t n s ^ 2 * QuditCrude.Bq 15 t n s := by
  have hf0 := fac6_nonneg 15 t n s le_rfl hn hs2
  have hf1 := fac6_le_one 15 t n s le_rfl hn (by omega)
  obtain ⟨-, h2, h3, h5, h8⟩ := good4_mono hg hρ (pow_le_one₀ hf0 hf1) hA
  have hd : (0 : ℚ) < 2 * t - s := by
    have : (s : ℚ) + 1 ≤ 2 * t := by exact_mod_cast hs2
    linarith
  refine step_core 15 t n s (by norm_num) hs2 (by omega) _ θ (15 * QuditCert.Aq t n s) h2 h3
    ?_ (fun j hj => ?_) (by push_cast; norm_num; exact h8)
  · have := N_le_nb 15 (n - s - 1) s (2 * t - s - 1) (by norm_num) (by omega) μ hμ0
      (fun j r hjr hrs => ?_) θ hθ
    · rwa [show 2 * t - s - 1 + 1 = 2 * t - s by omega] at this
    have h := hμ r hrs (by omega)
    have e : ((n - s - 1 - j : ℕ) : ℚ) = n - s - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    have e2 : ((2 * t - s + 1 - r : ℕ) : ℚ) = 2 * j + 2 := by
      have : 2 * t - s + 1 - r = 2 * j + 2 := by omega
      rw [this]; push_cast; ring
    rw [e]
    have e3 : (2 * (t : ℚ) - s + 1 - r) = 2 * j + 2 := by
      have h' : ((2 * t + 1 : ℕ) : ℚ) = ((s + r + 2 * j + 2 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 2 * t + 1 = s + r + 2 * j + 2)
      push_cast at h'; linarith
    rw [e3] at h
    have hn' : (4 * t + 1 : ℚ) ≤ n := by exact_mod_cast hn
    have hr : (2 * (t : ℚ) + 1) = s + r + 2 * j + 2 := by
      have h' : ((2 * t + 1 : ℕ) : ℚ) = ((s + r + 2 * j + 2 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 2 * t + 1 = s + r + 2 * j + 2)
      push_cast at h'; linarith
    nlinarith
  · have e : ((n - s - 1 - j : ℕ) : ℚ) = n - s - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [e, QuditCert.Aq]
    have hj' : (2 : ℚ) * j + 2 ≤ 2 * t - s := by
      have h' : ((2 * j + 2 : ℕ) : ℚ) ≤ ((2 * t - s : ℕ) : ℚ) := by exact_mod_cast hj
      rw [Nat.cast_sub (by omega)] at h'; push_cast at h'; linarith
    have hns : (s : ℚ) + 1 ≤ n := by exact_mod_cast (by omega : s + 1 ≤ n)
    push_cast
    rw [mul_assoc, div_mul_eq_mul_div]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_iff₀ hd]
    nlinarith

/-! ### Monotonicity in `n` -/

theorem fac6_mono (t n s : ℕ) (hn : 4 * t + 1 ≤ n) (hs : s ≤ 2 * t) :
    fac6 15 t (4 * t + 1) s ≤ fac6 15 t n s := by
  have hD0 := den6_pos 15 t (4 * t + 1) s le_rfl le_rfl hs
  have hD := den6_pos 15 t n s le_rfl hn hs
  have hn' : ((4 * t + 1 : ℕ) : ℚ) ≤ n := by exact_mod_cast hn
  rw [fac6, fac6, sub_le_sub_iff_left]
  exact div_le_div_of_nonneg_left (by positivity) hD0 (by push_cast at hn' ⊢; nlinarith)

theorem Aq_mono (t n s : ℕ) (hn : 4 * t + 1 ≤ n) (hs : s + 1 ≤ 2 * t) :
    QuditCert.Aq t (4 * t + 1) s ≤ QuditCert.Aq t n s := by
  have hn' : ((4 * t + 1 : ℕ) : ℚ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℚ) < 2 * t - s := by
    have : (s : ℚ) + 1 ≤ 2 * t := by exact_mod_cast hs
    linarith
  rw [QuditCert.Aq, QuditCert.Aq]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

/-! ### Region I: `t ≤ 30`, every `s`, exact -/

/-- Region I at `t = t' + 1`: for every `1 ≤ s ≤ 2t − 1`, with `μ = (6t+1−s)/(2t−s+1)`, the
neighbour sums are at most `θ = thN/10⁴` and (*) holds at `n = 4t + 1`. -/
def chkI4 (t' : ℕ) : Bool :=
  (List.range (2 * t' + 1)).all fun s' =>
    let t := t' + 1
    let s := s' + 1
    let P := thN 15 (6 * t + 1 - s) (2 * t - s + 1) s
    thOK 15 (6 * t + 1 - s) (2 * t - s + 1) s P (10 ^ 4) &&
      goodB4 (fac6 15 t (4 * t + 1) s ^ 2) (QuditCert.Aq t (4 * t + 1) s) ((P : ℚ) / 10 ^ 4)

/-! The certificate, region I, in three chunks of ten values of `t`. -/

theorem chkI4_0 : (List.range' 0 10).all chkI4 = true := by decide +kernel
theorem chkI4_1 : (List.range' 10 10).all chkI4 = true := by decide +kernel
theorem chkI4_2 : (List.range' 20 10).all chkI4 = true := by decide +kernel

theorem chkI4_all (t' : ℕ) (ht : t' < 30) : chkI4 t' = true := by
  have h : ∀ k < 3, (List.range' (10 * k) 10).all chkI4 = true := by
    intro k hk
    interval_cases k
    exacts [chkI4_0, chkI4_1, chkI4_2]
  exact List.all_eq_true.1 (h (t' / 10) (by omega)) t'
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)

/-- The step at `c = 15` for `t ≤ 30`. -/
theorem step_regionI (t n s : ℕ) (ht : 1 ≤ t) (htT : t ≤ 30) (hn : 4 * t + 1 ≤ n) (hs : 1 ≤ s)
    (hs2 : s + 1 ≤ 2 * t) :
    (QuditCrude.Bq 15 t n (s + 1) : ℚ) ≤ fac6 15 t n s ^ 2 * QuditCrude.Bq 15 t n s := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have h := chkI4_all t' (by omega)
  simp only [chkI4, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  obtain ⟨hth, hg⟩ := h s' (by omega)
  set p := 6 * (t' + 1) + 1 - (s' + 1)
  set q := 2 * (t' + 1) - (s' + 1) + 1
  have hq : 0 < q := by omega
  have hp : ((p : ℕ) : ℚ) = 6 * ((t' + 1 : ℕ) : ℚ) - (s' + 1 : ℕ) + 1 := by
    simp only [p]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hq' : ((q : ℕ) : ℚ) = 2 * ((t' + 1 : ℕ) : ℚ) - (s' + 1 : ℕ) + 1 := by
    simp only [q]; rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  refine step4 (t' + 1) n (s' + 1) hn hs hs2 (fun _ => (p : ℚ) / q) (fun _ => by positivity)
    (fun r hr1 hr2 => ?_) _ _ _ (thOK_spec 15 p q _ _ _ (by norm_num) hq (by norm_num) hth)
    (good4_of_goodB4 hg) ?_ (Aq_mono _ n _ hn hs2)
  · have hq0 : (0 : ℚ) < q := by exact_mod_cast hq
    have hr : (r : ℚ) + 1 ≤ 2 * ((t' + 1 : ℕ) : ℚ) - (s' + 1 : ℕ) := by
      have h' : ((r + 1 : ℕ) : ℚ) ≤ ((2 * (t' + 1) - (s' + 1) : ℕ) : ℚ) := by exact_mod_cast hr2
      rw [Nat.cast_sub (by omega)] at h'; push_cast at h' ⊢; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hq0, hp, hq']
    push_cast at hr ⊢
    nlinarith
  · have := fac6_mono (t' + 1) n (s' + 1) hn (by omega)
    have h0 := fac6_nonneg 15 (t' + 1) (4 * (t' + 1) + 1) (s' + 1) le_rfl le_rfl hs2
    exact pow_le_pow_left₀ h0 this 2

/-! ### Region II: `t > 30`, 100 intervals of `x = s/t`, 25 cells of `y = r/s` -/

/-- The interval `[x₀, x₁] = [i/50, (i+1)/50]` of `x = s/t`. -/
def x0 (i : ℕ) : ℚ := i / 50
def x1 (i : ℕ) : ℚ := (i + 1) / 50
/-- Lower bounds on the interval: `fac6`, `A`, and `μ = (905 − 3i)/(305 − 3i)`
(`= 1 + 4/(2 − x₀ + 1/30)`). -/
def fI (i : ℕ) : ℚ := 1 - 32 / (120 - 36 * x1 i)
def AI (i : ℕ) : ℚ := (6 - x0 i) / (2 - x0 i)
def μIp (i : ℕ) : ℕ := 905 - 3 * i
def μIq (i : ℕ) : ℕ := 305 - 3 * i
def lo (i : ℕ) : ℕ := max 1 (3 * i / 5 + 1)
/-- The cell `k` of `y = r/s`: `[k/25, (k+1)/25]`, for `s ≥ 21`. A source `r` in it has
`(a − j)/(j + 1) ≥ (6 − x₁(1 − y_a))/(2 − x₀(1 + y_a) + 1/30)` when that denominator is
positive; otherwise the cell has no source, and any value will do. -/
def μC (i k : ℕ) : ℚ :=
  if 0 < 2 - x0 i * (1 + k / 25) + 1 / 30 then
    (6 - x1 i * (1 - k / 25)) / (2 - x0 i * (1 + k / 25) + 1 / 30) else 1000
def μcell (i k : ℕ) : ℚ := max ((μIp i : ℚ) / μIq i) (μC i k)
/-- The lower bound on `R₁ + R₂` in the cell. -/
def Rcell (i k : ℕ) : ℚ :=
  7 * (1 - (k + 1) / 25) / ((k + 1) / 25 + 1 / 21) +
    15 / 7 * μcell i k * ((k / 25) / (1 - k / 25 + 1 / 21))
def lam (i : ℕ) : ℚ := ((List.range 25).map fun k => 1 / Rcell i k).foldl max 0
/-- `θ · 10⁴` on the interval. -/
def PI (i : ℕ) : ℕ :=
  max (((List.range' (lo i) (21 - lo i)).map fun s => thN 15 (μIp i) (μIq i) s).foldl max 0)
    ⌈2 * lam i * 10 ^ 4⌉₊

/-- Region II on the interval `i`. -/
def chkII4 (i : ℕ) : Bool :=
  decide (0 < 120 - 36 * x1 i) && decide (0 ≤ fI i) &&
    (List.range 25).all (fun k => decide (0 < Rcell i k)) &&
    (List.range' (lo i) (21 - lo i)).all (fun s => thOK 15 (μIp i) (μIq i) s (PI i) (10 ^ 4)) &&
    goodB4 (fI i ^ 2) (AI i) ((PI i : ℚ) / 10 ^ 4)

theorem chkII4_0 : (List.range' 0 25).all chkII4 = true := by decide +kernel
theorem chkII4_1 : (List.range' 25 25).all chkII4 = true := by decide +kernel
theorem chkII4_2 : (List.range' 50 25).all chkII4 = true := by decide +kernel
theorem chkII4_3 : (List.range' 75 25).all chkII4 = true := by decide +kernel



theorem chkII4_all (i : ℕ) (hi : i < 100) : chkII4 i = true := by
  have h : ∀ k < 4, (List.range' (25 * k) 25).all chkII4 = true := by
    intro k hk
    interval_cases k
    exacts [chkII4_0, chkII4_1, chkII4_2, chkII4_3]
  exact List.all_eq_true.1 (h (i / 25) (by omega)) i (List.mem_range'_1.2 ⟨by omega, by omega⟩)

theorem le_foldl_max (l : List ℚ) (b x : ℚ) (h : x ∈ l ∨ x ≤ b) : x ≤ l.foldl max b := by
  induction l generalizing b with
  | nil => simpa using h
  | cons y l ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_
    rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr (le_max_right _ _)
      · exact Or.inl h
    · exact Or.inr (h.trans (le_max_left _ _))

/-- The interval bounds: `fI ≤ fac6` at `n = 4t + 1` when `s ≤ x₁ t`. -/
theorem fI_le (i t s : ℕ) (ht : 1 ≤ t) (hs2 : s + 1 ≤ 2 * t) (hD : 0 < 120 - 36 * x1 i)
    (hx1 : (s : ℚ) ≤ x1 i * t) : fI i ≤ fac6 15 t (4 * t + 1) s := by
  have hD0 := den6_pos 15 t (4 * t + 1) s le_rfl le_rfl (by omega)
  have ht' : (1 : ℚ) ≤ t := by exact_mod_cast ht
  rw [fI, fac6, sub_le_sub_iff_left, div_le_div_iff₀ hD0 hD]
  push_cast at hD0 ⊢
  nlinarith

theorem AI_le (i t s : ℕ) (hs2 : s + 1 ≤ 2 * t) (hx0 : x0 i * t ≤ s) (hx02 : x0 i < 2) :
    AI i ≤ QuditCert.Aq t (4 * t + 1) s := by
  have hst : (s : ℚ) + 1 ≤ 2 * t := by exact_mod_cast hs2
  rw [AI, QuditCert.Aq, div_le_div_iff₀ (by linarith) (by linarith)]
  push_cast
  nlinarith

/-- `μI ≤ (6t + 1 − s)/(2t − s + 1)` for `t ≥ 30` and `x₀ t ≤ s`, in cross-multiplied form. -/
theorem μI_le (i t s : ℕ) (hi : i < 100) (ht : 30 ≤ t) (hs2 : s + 1 ≤ 2 * t)
    (hx0 : x0 i * t ≤ s) (r : ℕ) (hr : r + 1 ≤ 2 * t - s) :
    (μIp i : ℚ) / μIq i * (2 * t - s + 1 - r) ≤ 6 * t - s + 1 + r := by
  have hq : (0 : ℚ) < μIq i := by unfold μIq; exact_mod_cast (by omega : 0 < 305 - 3 * i)
  have ep : (μIp i : ℚ) = 905 - 3 * i := by
    unfold μIp; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have eq : (μIq i : ℚ) = 305 - 3 * i := by
    unfold μIq; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hr' : (r : ℚ) + 1 ≤ 2 * t - s := by
    have h' : ((r + 1 : ℕ) : ℚ) ≤ ((2 * t - s : ℕ) : ℚ) := by exact_mod_cast hr
    rw [Nat.cast_sub (by omega)] at h'; push_cast at h'; linarith
  have ht' : (30 : ℚ) ≤ t := by exact_mod_cast ht
  have hx : (3 * i : ℚ) * t ≤ 150 * s := by rw [x0] at hx0; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hq, ep, eq]
  have hi' : (i : ℚ) ≤ 99 := by exact_mod_cast (by omega : i ≤ 99)
  have hr0 : (0 : ℚ) ≤ r := by positivity
  nlinarith

/-- The cell bound on the load: `Rlb ≥ Rcell` for `r < s`, `s ≥ 21`, `r` in cell `k`. -/
theorem Rcell_le (i s r k : ℕ) (hs : 21 ≤ s) (hr : r < s) (hk : k * s ≤ r * 25)
    (hk1 : r * 25 < (k + 1) * s) (μ : ℚ) (hμ : μcell i k ≤ μ) (hμ0 : 0 ≤ μcell i k) :
    Rcell i k ≤ Rlb 15 μ s r := by
  have hs' : (21 : ℚ) ≤ s := by exact_mod_cast hs
  have hr' : (r : ℚ) + 1 ≤ s := by exact_mod_cast hr
  have hk' : (k : ℚ) * s ≤ r * 25 := by exact_mod_cast hk
  have hk1' : (r : ℚ) * 25 < (k + 1) * s := by exact_mod_cast hk1
  have hkle : (k : ℚ) + 1 ≤ 25 := by
    have : k < 25 := by
      by_contra h; push Not at h
      have : 25 * s ≤ k * s := Nat.mul_le_mul_right s h
      omega
    exact_mod_cast this
  have hk0 : (0 : ℚ) ≤ k := by positivity
  rw [Rcell, Rlb]
  push_cast
  apply add_le_add
  · -- `(1 − y_b)/(y_b + 1/21) ≤ (s − r)/(r + 1)`
    have e : ((s : ℚ) - r) * (15 - 1) / (2 * (r + 1)) = 7 * (((s : ℚ) - r) / (r + 1)) := by
      field_simp; ring
    rw [e, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℚ) ≤ 7)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · -- `y_a/(1 − y_a + 1/21) ≤ r/(s − r + 1)`
    have hya : (k : ℚ) / 25 / (1 - k / 25 + 1 / 21) ≤ r / (s - r + 1) := by
      rw [div_div, div_le_div_iff₀ (by nlinarith) (by linarith)]
      nlinarith
    have e : 2 * (r : ℚ) * 15 * μ / ((15 - 1) * (s - r + 1)) = 15 / 7 * μ * (r / (s - r + 1)) := by
      field_simp; ring
    rw [e]
    have hy0 : (0 : ℚ) ≤ (k : ℚ) / 25 / (1 - k / 25 + 1 / 21) := div_nonneg (by positivity)
      (by nlinarith)
    calc 15 / 7 * μcell i k * ((k : ℚ) / 25 / (1 - k / 25 + 1 / 21))
        ≤ 15 / 7 * μ * ((k : ℚ) / 25 / (1 - k / 25 + 1 / 21)) := by gcongr
      _ ≤ 15 / 7 * μ * (r / (s - r + 1)) := by
        gcongr
        linarith

/-- The cell bound on `μ`: a source `r` in cell `k` has `(a − j)/(j + 1) ≥ μC`. -/
theorem μC_le (i t s r k : ℕ) (ht : 30 ≤ t) (hs2 : s + 1 ≤ 2 * t) (hx0 : x0 i * t ≤ s)
    (hx1 : (s : ℚ) ≤ x1 i * t) (hr : r + 1 ≤ 2 * t - s) (hrs : r < s) (hk : k * s ≤ r * 25) :
    μC i k * (2 * t - s + 1 - r) ≤ 6 * t - s + 1 + r := by
  unfold μC
  have hk25 : k < 25 := by
    by_contra h; push Not at h
    have : 25 * s ≤ k * s := Nat.mul_le_mul_right s h
    omega
  have hy1 : (k : ℚ) / 25 ≤ 1 := by
    rw [div_le_one (by norm_num)]; exact_mod_cast hk25.le
  have ht' : (30 : ℚ) ≤ t := by exact_mod_cast ht
  have hr' : (r : ℚ) + 1 ≤ 2 * t - s := by
    have h' : ((r + 1 : ℕ) : ℚ) ≤ ((2 * t - s : ℕ) : ℚ) := by exact_mod_cast hr
    rw [Nat.cast_sub (by omega)] at h'; push_cast at h'; linarith
  have hk' : (k : ℚ) / 25 * s ≤ r := by
    have : (k : ℚ) * s ≤ r * 25 := by exact_mod_cast hk
    linarith
  have hx00 : 0 ≤ x0 i := by unfold x0; positivity
  set ya : ℚ := k / 25
  have hya : 0 ≤ ya := by positivity
  -- `2t − s + 1 − r ≤ t · den`
  have hF : 2 * (t : ℚ) - s + 1 - r ≤ t * (2 - x0 i * (1 + ya) + 1 / 30) := by
    nlinarith [mul_le_mul_of_nonneg_left hx0 hya]
  split_ifs with hden
  · rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    have hF0 : (0 : ℚ) < 2 * t - s + 1 - r := by linarith
    -- `6 − x₁(1 − y_a) ≤ (6t − s(1 − y_a))/t`
    rcases le_or_gt 0 (6 - x1 i * (1 - ya)) with h6 | h6
    · have h1 : (6 - x1 i * (1 - ya)) * (2 * t - s + 1 - r) ≤
          (6 - x1 i * (1 - ya)) * (t * (2 - x0 i * (1 + ya) + 1 / 30)) :=
        mul_le_mul_of_nonneg_left hF h6
      have h2 : (6 - x1 i * (1 - ya)) * t ≤ 6 * t - s * (1 - ya) := by
        nlinarith [mul_le_mul_of_nonneg_right hx1 (by linarith : (0 : ℚ) ≤ 1 - ya)]
      have h3 : (6 * (t : ℚ) - s * (1 - ya)) ≤ 6 * t - s + 1 + r := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h2 hden.le, mul_le_mul_of_nonneg_right h3 hden.le]
    · have : (0 : ℚ) ≤ 6 * t - s + 1 + r := by linarith
      nlinarith [mul_nonneg this hden.le]
  · exfalso
    push Not at hden
    have : (t : ℚ) * (2 - x0 i * (1 + ya) + 1 / 30) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hden
    linarith

/-- The step at `c = 15` for `t > 30`. -/
theorem step_regionII (t n s : ℕ) (ht : 30 < t) (hn : 4 * t + 1 ≤ n) (hs : 1 ≤ s)
    (hs2 : s + 1 ≤ 2 * t) :
    (QuditCrude.Bq 15 t n (s + 1) : ℚ) ≤ fac6 15 t n s ^ 2 * QuditCrude.Bq 15 t n s := by
  have ht0 : 0 < t := by omega
  set i := s * 50 / t with hidef
  have hiN : i < 100 := by rw [hidef, Nat.div_lt_iff_lt_mul ht0]; omega
  have hmod := Nat.div_add_mod (s * 50) t
  have hlt := Nat.mod_lt (s * 50) ht0
  rw [← hidef] at hmod
  have hx0' : ((t * i : ℕ) : ℚ) ≤ s * 50 := by exact_mod_cast (by omega : t * i ≤ s * 50)
  have hx1' : ((s * 50 : ℕ) : ℚ) ≤ (t * (i + 1) : ℕ) := by exact_mod_cast (by nlinarith)
  push_cast at hx0' hx1'
  have hx0 : x0 i * t ≤ s := by rw [x0]; nlinarith
  have hx1 : (s : ℚ) ≤ x1 i * t := by rw [x1]; nlinarith
  have hst : (s : ℚ) + 1 ≤ 2 * t := by exact_mod_cast hs2
  have ht' : (31 : ℚ) ≤ t := by exact_mod_cast ht
  have hs' : (1 : ℚ) ≤ s := by exact_mod_cast hs
  have hx02 : x0 i < 2 := by nlinarith
  have hc := chkII4_all i hiN
  simp only [chkII4, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.mem_range'_1] at hc
  obtain ⟨⟨⟨⟨hD, hf0⟩, hR⟩, hth⟩, hg⟩ := hc
  have hfac := fI_le i t s (by omega) hs2 hD hx1
  have hρ : fI i ^ 2 ≤ fac6 15 t n s ^ 2 :=
    pow_le_pow_left₀ hf0 (hfac.trans (fac6_mono t n s hn (by omega))) 2
  have hA := (AI_le i t s hs2 hx0 hx02).trans (Aq_mono t n s hn hs2)
  have hq : 0 < μIq i := by unfold μIq; omega
  have hμI0 : (0 : ℚ) ≤ (μIp i : ℚ) / μIq i := by positivity
  rcases Nat.lt_or_ge s 21 with hs21 | hs21
  · -- small `s`: exact neighbour sums with the uniform `μ`
    have hlo : lo i ≤ s := by
      refine max_le hs (Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by norm_num)).2 ?_))
      have : (3 * i : ℚ) * t < 5 * s * t := by nlinarith
      have : (3 * i : ℚ) < 5 * s := lt_of_mul_lt_mul_right this (by positivity)
      have : 3 * i < 5 * s := by exact_mod_cast this
      omega
    have h1 := hth s ⟨hlo, by omega⟩
    exact step4 t n s hn hs hs2 _ (fun _ => hμI0)
      (fun r _ hr2 => μI_le i t s hiN (by omega) hs2 hx0 r hr2) _ _ _
      (thOK_spec 15 _ _ _ _ _ (by norm_num) hq (by norm_num) h1) (good4_of_goodB4 hg) hρ hA
  · -- large `s`: the cells
    set μ : ℕ → ℚ := fun r => μcell i (r * 25 / s)
    have hμ0 : ∀ r, 0 ≤ μ r := fun r => hμI0.trans (le_max_left _ _)
    refine step4 t n s hn hs hs2 μ hμ0 (fun r hr1 hr2 => ?_) _ _ _ (fun k => ?_)
      (good4_of_goodB4 hg) hρ hA
    · simp only [μ, μcell]
      rcases le_total ((μIp i : ℚ) / μIq i) (μC i (r * 25 / s)) with h | h
      · rw [max_eq_right h]
        exact μC_le i t s r _ (by omega) hs2 hx0 hx1 hr2 (by omega) (Nat.div_mul_le_self _ _)
      · rw [max_eq_left h]
        exact μI_le i t s hiN (by omega) hs2 hx0 r hr2
    · -- every load is at most `lam i`
      have hl : ∀ r, ell 15 μ s r ≤ lam i := by
        intro r
        unfold ell
        split_ifs with hr
        · have hkr : r * 25 / s < 25 := by
            rw [Nat.div_lt_iff_lt_mul (by omega)]; nlinarith
          have hRc := hR _ hkr
          have hle := Rcell_le i s r (r * 25 / s) hs21 hr (Nat.div_mul_le_self _ _)
            (by have := Nat.lt_div_mul_add (a := r * 25) (show 0 < s by omega); linarith)
            (μ r) le_rfl (hμ0 r)
          calc 1 / Rlb 15 (μ r) s r ≤ 1 / Rcell i (r * 25 / s) :=
                one_div_le_one_div_of_le hRc hle
            _ ≤ lam i := le_foldl_max _ _ _ (Or.inl (List.mem_map.2 ⟨_, List.mem_range.2 hkr, rfl⟩))
        · exact le_foldl_max _ _ _ (Or.inr le_rfl)
      have hl0 : ∀ r, 0 ≤ ell 15 μ s r := ell_nonneg 15 (by norm_num) μ hμ0 s
      have h2 : 2 * lam i ≤ (PI i : ℚ) / 10 ^ 4 := by
        rw [le_div_iff₀ (by norm_num)]
        have := Nat.le_ceil (2 * lam i * 10 ^ 4)
        have h' : (⌈2 * lam i * 10 ^ 4⌉₊ : ℚ) ≤ PI i := by exact_mod_cast le_max_right _ _
        linarith
      have : (if k = 0 then 0 else ell 15 μ s (k - 1)) ≤ lam i := by
        split_ifs
        · exact le_foldl_max _ _ _ (Or.inr le_rfl)
        · exact hl _
      linarith [hl (k + 1)]

/-! ### The crude inequality and the Hamming bound for `d = 4` -/

/-- **The crude inequality at `c = 15`** (`d = 4`): `V_t(n) B_{15}(t, n, s) ≤ L_t(s)²` for every
`t ≥ 1`, `n ≥ 4t + 1` and `1 ≤ s ≤ 2t`. -/
theorem crude (t n : ℕ) (ht : 1 ≤ t) (hn : 4 * t + 1 ≤ n) (s : ℕ) (hs : 1 ≤ s) (hs2 : s ≤ 2 * t) :
    vol 15 t n * QuditCrude.Bq 15 t n s ≤ (QuditLloyd.lloyd 15 t n s : ℚ) ^ 2 :=
  crude_of_factors 15 t n (by norm_num) ht hn (fac6 15 t n)
    (fun s _ hs2 => fac6_nonneg 15 t n s le_rfl hn hs2)
    (fun s hs hs2 => lloyd_succ_ge6 15 t n s le_rfl ht hn hs hs2)
    (fun s hs hs2 => by
      rcases le_or_gt t 30 with htT | htT
      · exact step_regionI t n s ht htT hn hs hs2
      · exact step_regionII t n s htT hn hs hs2) s hs hs2

end QuditCert4

namespace QCode

open Module

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → ZMod d))

/-- **The quantum Hamming bound for qudits of dimension `d ≥ 4`.** Every qudit code
`((n, K, 2t+1))_d` with `K ≥ 2` and `d ≥ 4` has `K V_t(n) ≤ dⁿ`, where
`V_t(n) = ∑_{i ≤ t} (d² − 1)^i C(n, i)` (`QCode.quditVolume`). Degenerate (impure) codes are
included. -/
theorem quditHammingBound_four (hd4 : 4 ≤ d) (t : ℕ) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => ZMod d) Q (2 * t + 1)) :
    finrank ℂ Q * quditVolume d t (Fintype.card ι) ≤ d ^ Fintype.card ι := by
  rcases Nat.lt_or_ge d 5 with h4 | h5
  swap
  · exact Q.quditHammingBound h5 t hK hd
  obtain rfl : d = 4 := by omega
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have h := Submodule.finrank_le Q
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card] at h
    simpa [quditVolume] using h
  have hQ : Q ≠ ⊥ := by
    rintro rfl; simp at hK
  have hn := two_mul_add_one_le_card_of_distGE hK (δ := 2 * t) hd
  refine Q.quditHammingBound_of_crude t hQ hd fun s hs hs2 _ => ?_
  have h := QuditCert4.crude t (Fintype.card ι) ht (by omega) s hs hs2
  have hv : (quditVolume 4 t (Fintype.card ι) : ℚ) = QuditChain.vol 15 t (Fintype.card ι) := by
    simp only [quditVolume, QuditChain.vol]; push_cast; rfl
  rw [← hv] at h
  exact_mod_cast h

/-- **The quantum Hamming bound for qudits of dimension `d ≥ 4`, any distance.** Every qudit
code `((n, K, δ))_d` with `K ≥ 2` and `d ≥ 4` has `K V_t(n) ≤ dⁿ` with `t = ⌊(δ − 1)/2⌋`. -/
theorem quditHammingBound_four' (hd4 : 4 ≤ d) (δ : ℕ) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => ZMod d) Q δ) :
    finrank ℂ Q * quditVolume d ((δ - 1) / 2) (Fintype.card ι) ≤ d ^ Fintype.card ι := by
  rcases Nat.eq_zero_or_pos ((δ - 1) / 2) with h0 | ht
  · rw [h0]
    have h := Submodule.finrank_le Q
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card] at h
    simpa [quditVolume] using h
  · exact Q.quditHammingBound_four hd4 _ hK (hd.mono (by omega))

end QCode
