/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.Chain
import FTQCLean.Quantum.Code.Qudit.HammingBound
import Mathlib.Data.Rat.Floor

/-!
# The qudit quantum Hamming bound for `d ≥ 5`

The certificate for the step inequality and the unconditional theorem:

* `QCode.quditHammingBound`: every qudit code `((n, K, 2t+1))_d` with `K ≥ 2` and `d ≥ 5`,
  degenerate codes included, has `K V_t(n) ≤ dⁿ`, `V_t(n) = ∑_{i ≤ t} (d² − 1)^i C(n, i)`;
  `QCode.quditHammingBound'` states it for any distance `δ`, `t = ⌊(δ − 1)/2⌋`.
* `QuditCert.crude`: the crude inequality `V_t(n) B_c(t, n, s) ≤ L_t(s)²` for every `c ≥ 24`,
  `t ≥ 1`, `n ≥ 4t + 1`, `1 ≤ s ≤ 2t`.

The bound `K V_t(n) ≤ qⁿ` for degenerate qudit codes is the qudit form of the quantum Hamming
bound question; Zhang and Chen treat `q ≥ 3` in arXiv:2606.22538, which was not read here, so
no statement of theirs is quoted. The proof is the crude route of
`docs/research/quantum-hamming/qhb_qudit_uniform.md`, with a sharper pairing constant
`θ = max(1/√(cμ(s−1)/(2s)), 4/(s(c−1)))` that lets one certificate at `c₀ = 24` (`d = 5`) cover
every `c ≥ 24`:

* `Good`: the condition `(*)` at one point; `good_mono`, `good_transfer`: it passes to larger
  `c`, `n`, `ρ`, `A`, `μ`, `s`.
* Region I (`chkI`): every `t ≤ T₀ = 40` and `s < 2t`, at `c₀` and `n = 4t + 1`.
* Region II (`chkII`): `t > T₀`, by 400 intervals of `x = s/t ∈ [0, 2]` with bounds uniform in
  `t`, and every `s ≤ 41` checked exactly on each interval.
* The checks are `decide +kernel` over `ℚ` in twelve chunks (about 70 s of kernel time in all).

Not proved here: the bound for `d = 2, 3, 4` (the qubit case is `QCode.hamming_bound_qubit`); and
codes with `K = 1` (for which the bound can fail).
-/

open Finset

namespace QuditCert

/-- The certificate condition (*) of `qhb_qudit_uniform.md`, with `κ = cA`, at one point. -/
def Good (c : ℕ) (ρ A μ θ : ℚ) (s : ℕ) : Prop :=
  0 ≤ ρ ∧ ρ ≤ 1 ∧ 1 < c * A ∧ 0 ≤ μ ∧ 0 ≤ θ ∧ 4 ≤ θ * s * ((c : ℚ) - 1) ∧
    (2 ≤ s → 1 ≤ θ ^ 2 * c * μ * (((s : ℚ) - 1) / (2 * s))) ∧
    ((c : ℚ) + 1) * (1 - ρ) * (1 + θ) / (c * A - 1) + (2 - ρ) * θ ≤ ρ

/-- The Boolean form of `Good`, for the kernel. -/
def goodB (c : ℕ) (ρ A μ θ : ℚ) (s : ℕ) : Bool :=
  decide (0 ≤ ρ) && decide (ρ ≤ 1) && decide (1 < c * A) && decide (0 ≤ μ) && decide (0 ≤ θ) &&
    decide (4 ≤ θ * s * ((c : ℚ) - 1)) &&
    (decide (s < 2) || decide (1 ≤ θ ^ 2 * c * μ * (((s : ℚ) - 1) / (2 * s)))) &&
    decide (((c : ℚ) + 1) * (1 - ρ) * (1 + θ) / (c * A - 1) + (2 - ρ) * θ ≤ ρ)

theorem good_of_goodB {c : ℕ} {ρ A μ θ : ℚ} {s : ℕ} (h : goodB c ρ A μ θ s = true) :
    Good c ρ A μ θ s := by
  simp only [goodB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, fun hs => h7.resolve_left (by omega), h8⟩

/-- **Transfer.** `Good` at `(c₀, ρ₀, A₀, μ₀)` gives `Good` at any `c ≥ c₀`, `ρ₀ ≤ ρ ≤ 1`,
`A ≥ A₀`, `μ ≥ μ₀` and `s' ≥ s`, with the same `θ`. -/
theorem good_mono {c₀ c : ℕ} {ρ₀ ρ A₀ A μ₀ μ θ : ℚ} {s s' : ℕ} (h : Good c₀ ρ₀ A₀ μ₀ θ s)
    (hc : c₀ ≤ c) (hρ : ρ₀ ≤ ρ) (hρ1 : ρ ≤ 1) (hA : A₀ ≤ A) (hμ : μ₀ ≤ μ) (hs : s ≤ s')
    (hc0 : 1 ≤ c₀) (hss : s' = s ∨ 2 ≤ s) : Good c ρ A μ θ s' := by
  obtain ⟨h1, -, h3, h4, h5, h6, h7, h8⟩ := h
  have hc' : (c₀ : ℚ) ≤ c := by exact_mod_cast hc
  have hc0' : (1 : ℚ) ≤ c₀ := by exact_mod_cast hc0
  have hs'' : (s : ℚ) ≤ s' := by exact_mod_cast hs
  have hA0 : 0 < A₀ := by
    by_contra hneg; push Not at hneg; nlinarith
  have hcA : (c₀ : ℚ) * A₀ ≤ c * A := mul_le_mul hc' hA hA0.le (by linarith)
  refine ⟨by linarith, hρ1, by linarith, by linarith, h5, ?_, fun hs2 => ?_, ?_⟩
  · have : θ * s * ((c₀ : ℚ) - 1) ≤ θ * s' * ((c : ℚ) - 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs'' h5) (by linarith) (by linarith) (by positivity)
    linarith
  · rcases Nat.lt_or_ge s 2 with hs1 | hs1
    · exfalso; rcases hss with h | h <;> omega
    · have h7' := h7 hs1
      have hg : ((s : ℚ) - 1) / (2 * s) ≤ ((s' : ℚ) - 1) / (2 * s') := by
        have : (2 : ℚ) ≤ s := by exact_mod_cast hs1
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hg0 : 0 ≤ ((s : ℚ) - 1) / (2 * s) := by
        have : (2 : ℚ) ≤ s := by exact_mod_cast hs1
        exact div_nonneg (by linarith) (by positivity)
      have k1 : θ ^ 2 * c₀ * μ₀ ≤ θ ^ 2 * c * μ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hc' (sq_nonneg θ)) hμ h4 (by positivity)
      have k0 : 0 ≤ θ ^ 2 * c₀ * μ₀ := by positivity
      calc (1 : ℚ) ≤ θ ^ 2 * c₀ * μ₀ * (((s : ℚ) - 1) / (2 * s)) := h7'
        _ ≤ θ ^ 2 * c * μ * (((s' : ℚ) - 1) / (2 * s')) := mul_le_mul k1 hg hg0 (by linarith)
  · have hk0 : 0 < (c₀ : ℚ) * A₀ - 1 := by linarith
    have hfrac : ((c : ℚ) + 1) / (c * A - 1) ≤ ((c₀ : ℚ) + 1) / (c₀ * A₀ - 1) := by
      rw [div_le_div_iff₀ (by linarith) hk0]
      have h1' : (c : ℚ) * A₀ ≤ c * A := mul_le_mul_of_nonneg_left hA (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left h1' (by positivity : (0 : ℚ) ≤ c₀ + 1),
        mul_nonneg (sub_nonneg.2 hc') (by linarith : (0 : ℚ) ≤ A₀ + 1)]
    have e1 : ((c : ℚ) + 1) * (1 - ρ) * (1 + θ) / (c * A - 1) =
        ((c : ℚ) + 1) / (c * A - 1) * ((1 - ρ) * (1 + θ)) := by ring
    have e0 : ((c₀ : ℚ) + 1) * (1 - ρ₀) * (1 + θ) / (c₀ * A₀ - 1) =
        ((c₀ : ℚ) + 1) / (c₀ * A₀ - 1) * ((1 - ρ₀) * (1 + θ)) := by ring
    rw [e0] at h8
    rw [e1]
    have hpos : 0 ≤ ((c : ℚ) + 1) / (c * A - 1) := div_nonneg (by positivity) (by linarith)
    have : (1 - ρ) * (1 + θ) ≤ (1 - ρ₀) * (1 + θ) := mul_le_mul_of_nonneg_right (by linarith)
      (by linarith)
    calc ((c : ℚ) + 1) / (c * A - 1) * ((1 - ρ) * (1 + θ)) + (2 - ρ) * θ
        ≤ ((c₀ : ℚ) + 1) / (c₀ * A₀ - 1) * ((1 - ρ₀) * (1 + θ)) + (2 - ρ₀) * θ :=
          add_le_add (le_trans (mul_le_mul_of_nonneg_left this hpos)
            (mul_le_mul_of_nonneg_right hfrac (by nlinarith)))
            (mul_le_mul_of_nonneg_right (by linarith) h5)
      _ ≤ ρ₀ := h8
      _ ≤ ρ := hρ

/-! ### From `Good` to the step inequality -/

/-- `A(n) = (2n − 2t − s − 1)/(2t − s)`, a lower bound for `(a − j)/(j + 1)` on `2j + 2 ≤ M`. -/
def Aq (t n s : ℕ) : ℚ := (2 * (n : ℚ) - 2 * t - s - 1) / (2 * t - s)

/-- `μ(n) = (2n − 2t − s − 1)/(2t − s + 1)`, a lower bound for `(a − j)/(j + 1)` on `2j ≤ M − 1`. -/
def μq (t n s : ℕ) : ℚ := (2 * (n : ℚ) - 2 * t - s - 1) / (2 * t - s + 1)

theorem step_of_good (c t n s : ℕ) (hc : 24 ≤ c) (hn : 4 * t + 1 ≤ n) (hs : 1 ≤ s)
    (hs2 : s + 1 ≤ 2 * t) (θ : ℚ)
    (hg : Good c (QuditChain.fac c t n s ^ 2) (Aq t n s) (μq t n s) θ s) :
    (QuditCrude.Bq c t n (s + 1) : ℚ) ≤ QuditChain.fac c t n s ^ 2 * QuditCrude.Bq c t n s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hg
  have hd : (0 : ℚ) < 2 * t - s := by
    have : (s : ℚ) + 1 ≤ 2 * t := by exact_mod_cast hs2
    linarith
  have hc1 : ((c - 1 : ℕ) : ℚ) = c - 1 := by rw [Nat.cast_sub (by omega)]; simp
  refine QuditStep.step c t n s (by omega) hs2 (by omega) _ θ (c * Aq t n s) (μq t n s) h2
    h3 h5 (by rw [hc1]; exact h6) (fun j hj => ?_) h7 (fun j hj => ?_) h8
  · have e : ((n - s - 1 - j : ℕ) : ℚ) = n - s - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [e, μq, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have hj' : (2 : ℚ) * j + 1 ≤ 2 * t - s := by
      have h' : ((2 * j + 1 : ℕ) : ℚ) ≤ ((2 * t - s : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * t - s)
      rw [Nat.cast_sub (by omega)] at h'; push_cast at h'; linarith
    have hns : (s : ℚ) + 1 ≤ n := by exact_mod_cast (by omega : s + 1 ≤ n)
    nlinarith
  · have e : ((n - s - 1 - j : ℕ) : ℚ) = n - s - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [e, Aq]
    have hj' : (2 : ℚ) * j + 2 ≤ 2 * t - s := by
      have h' : ((2 * j + 2 : ℕ) : ℚ) ≤ ((2 * t - s : ℕ) : ℚ) := by exact_mod_cast hj
      rw [Nat.cast_sub (by omega)] at h'; push_cast at h'; linarith
    have hns : (s : ℚ) + 1 ≤ n := by exact_mod_cast (by omega : s + 1 ≤ n)
    have hc0 : (0 : ℚ) ≤ c := by positivity
    rw [mul_assoc, div_mul_eq_mul_div]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    rw [div_le_iff₀ hd]
    nlinarith

/-- `fac` increases in `c` and `n`. -/
theorem fac_mono (c₀ c t n₀ n s : ℕ) (hc0 : 24 ≤ c₀) (hc : c₀ ≤ c) (ht : 1 ≤ t)
    (hn0 : 4 * t + 1 ≤ n₀) (hn : n₀ ≤ n) (hs : s ≤ 2 * t) :
    QuditChain.fac c₀ t n₀ s ≤ QuditChain.fac c t n s := by
  have hD0 := QuditChain.den_pos c₀ t n₀ s hc0 hn0 hs
  have hD := QuditChain.den_pos c t n s (by omega) (by omega) hs
  rw [QuditChain.fac, QuditChain.fac, sub_le_sub_iff_left, div_le_div_iff₀ hD hD0]
  have hc' : (c₀ : ℚ) ≤ c := by exact_mod_cast hc
  have hn' : (n₀ : ℚ) ≤ n := by exact_mod_cast hn
  have hs' : (s : ℚ) ≤ n₀ := by exact_mod_cast (by omega : s ≤ n₀)
  have ht0 : (0 : ℚ) ≤ t := by positivity
  have h5 : (5 : ℚ) ≤ 2 * n₀ + 3 * s := by
    have : (5 : ℚ) ≤ n₀ := by exact_mod_cast (by omega : 5 ≤ n₀)
    have : (0 : ℚ) ≤ s := by positivity
    linarith
  have key : ((c : ℚ) + 1) * (2 * c₀ * n₀ - (2 * c₀ + 5) * s + 5) ≤
      ((c₀ : ℚ) + 1) * (2 * c * n - (2 * c + 5) * s + 5) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hc') (by linarith : (0 : ℚ) ≤ 2 * n₀ + 3 * s - 5),
      mul_nonneg (by positivity : (0 : ℚ) ≤ (c₀ + 1) * c) (sub_nonneg.2 hn')]
  nlinarith [mul_le_mul_of_nonneg_left key (by positivity : (0 : ℚ) ≤ 2 * t)]

theorem fac_le_one (c t n s : ℕ) (hc : 24 ≤ c) (hn : 4 * t + 1 ≤ n) (hs : s ≤ 2 * t) :
    QuditChain.fac c t n s ≤ 1 := by
  have hD := QuditChain.den_pos c t n s hc hn hs
  rw [QuditChain.fac, sub_le_self_iff]; positivity

/-- Transfer from `(c₀, 4t + 1)` to `(c, n)`. -/
theorem good_transfer (c₀ c t n s : ℕ) (θ : ℚ) (hc0 : 24 ≤ c₀) (hc : c₀ ≤ c)
    (hn : 4 * t + 1 ≤ n) (hs : s + 1 ≤ 2 * t)
    (h : Good c₀ (QuditChain.fac c₀ t (4 * t + 1) s ^ 2) (Aq t (4 * t + 1) s)
      (μq t (4 * t + 1) s) θ s) :
    Good c (QuditChain.fac c t n s ^ 2) (Aq t n s) (μq t n s) θ s := by
  have hf0 := QuditChain.fac_nonneg c₀ t (4 * t + 1) s hc0 le_rfl hs
  have hf := fac_mono c₀ c t (4 * t + 1) n s hc0 hc (by omega) le_rfl hn (by omega)
  have hf1 := fac_le_one c t n s (by omega) hn (by omega)
  have hd : (0 : ℚ) < 2 * t - s := by
    have : (s : ℚ) + 1 ≤ 2 * t := by exact_mod_cast hs
    linarith
  have hn' : ((4 * t + 1 : ℕ) : ℚ) ≤ n := by exact_mod_cast hn
  refine good_mono h hc (pow_le_pow_left₀ hf0 hf 2) (by nlinarith) ?_ ?_ le_rfl (by omega)
    (Or.inl rfl)
  · rw [Aq, Aq]; exact div_le_div_of_nonneg_right (by linarith) hd.le
  · rw [μq, μq]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-! ### The certificate at `c₀ = 24` (`q = 5`) -/

/-- `c₀ = 24`, the smallest `c = q² − 1` with `q ≥ 5`; `T₀`, `S₁` and the number of intervals. -/
def c₀ : ℕ := 24
def T₀ : ℕ := 40
def S₁ : ℕ := 40
def NI : ℕ := 400

/-- A rational lower bound for `√(p/q)`: `⌊√(p q 10¹²)⌋/(q 10⁶)`. Only used to choose `θ`. -/
def sqrtLo (p q : ℕ) : ℚ := (Nat.sqrt (p * q * 10 ^ 12) : ℚ) / ((q : ℚ) * 10 ^ 6)

/-- The pairing constant: `4/(c−1)` for `s = 1`, else `max(1/√(cμ(s−1)/(2s)), 4/(s(c−1)))`
(rounded up). -/
def thetaF (c s : ℕ) (μ : ℚ) : ℚ :=
  if s = 1 then 4 / ((c : ℚ) - 1) else
    max (1 / sqrtLo (c * μ.num.toNat * (s - 1)) (μ.den * (2 * s)))
      (4 / ((s : ℚ) * ((c : ℚ) - 1)))

/-- **Region I** at one `t = t' + 1 ≤ T₀`: every `1 ≤ s ≤ 2t − 1`, at `c₀` and `n = 4t + 1`. -/
def chkI (t' : ℕ) : Bool :=
  (List.range (2 * t' + 1)).all fun s' =>
    goodB c₀ (QuditChain.fac c₀ (t' + 1) (4 * (t' + 1) + 1) (s' + 1) ^ 2)
      (Aq (t' + 1) (4 * (t' + 1) + 1) (s' + 1)) (μq (t' + 1) (4 * (t' + 1) + 1) (s' + 1))
      (thetaF c₀ (s' + 1) (μq (t' + 1) (4 * (t' + 1) + 1) (s' + 1))) (s' + 1)

/-- The interval `[x₀, x₁] = [2i/NI, 2(i+1)/NI]` of `x = s/t`, and the `t`-uniform bounds on it. -/
def x0 (i : ℕ) : ℚ := 2 * i / NI
def x1 (i : ℕ) : ℚ := 2 * (i + 1) / NI
def fI (i : ℕ) : ℚ := 1 - ((c₀ : ℚ) + 1) * 2 / (8 * c₀ - (2 * c₀ + 5) * x1 i)
def AI (i : ℕ) : ℚ := (6 - x0 i) / (2 - x0 i)
def μI (i : ℕ) : ℚ := 1 + 4 / (2 - x0 i + 1 / (T₀ : ℚ))
def lo (i : ℕ) : ℕ := max 1 (⌊x0 i * T₀⌋₊ + 1)
def hi (i : ℕ) : ℕ := max (lo i) (S₁ + 1)
def θI (i : ℕ) : ℚ :=
  ((List.range' (lo i) (hi i + 1 - lo i)).map fun s => thetaF c₀ s (μI i)).foldl max 0

/-- **Region II** on the interval `i`: every `s` from `lo i` to `hi i`, at `c₀`; it covers every
`t > T₀` with `s/t` in the interval. -/
def chkII (i : ℕ) : Bool :=
  decide (0 < 8 * (c₀ : ℚ) - (2 * c₀ + 5) * x1 i) && decide (0 ≤ fI i) &&
    (List.range' (lo i) (hi i + 1 - lo i)).all fun s =>
      goodB c₀ (fI i ^ 2) (AI i) (μI i) (θI i) s

/-! The certificate, checked by the kernel in chunks of ten values of `t` and fifty intervals. -/

theorem chkI_0 : (List.range' 0 10).all chkI = true := by decide +kernel
theorem chkI_1 : (List.range' 10 10).all chkI = true := by decide +kernel
theorem chkI_2 : (List.range' 20 10).all chkI = true := by decide +kernel
theorem chkI_3 : (List.range' 30 10).all chkI = true := by decide +kernel
theorem chkII_0 : (List.range' 0 50).all chkII = true := by decide +kernel
theorem chkII_1 : (List.range' 50 50).all chkII = true := by decide +kernel
theorem chkII_2 : (List.range' 100 50).all chkII = true := by decide +kernel
theorem chkII_3 : (List.range' 150 50).all chkII = true := by decide +kernel
theorem chkII_4 : (List.range' 200 50).all chkII = true := by decide +kernel
theorem chkII_5 : (List.range' 250 50).all chkII = true := by decide +kernel
theorem chkII_6 : (List.range' 300 50).all chkII = true := by decide +kernel
theorem chkII_7 : (List.range' 350 50).all chkII = true := by decide +kernel

/-! ### From the certificate to every `(t, s)` -/

theorem chkI_all (t' : ℕ) (ht : t' < T₀) : chkI t' = true := by
  have h : ∀ k < 4, (List.range' (10 * k) 10).all chkI = true := by
    intro k hk
    interval_cases k
    exacts [chkI_0, chkI_1, chkI_2, chkI_3]
  exact List.all_eq_true.1 (h (t' / 10) (by simp only [T₀] at ht; omega)) t'
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)

theorem chkII_all (i : ℕ) (hi : i < NI) : chkII i = true := by
  have h : ∀ k < 8, (List.range' (50 * k) 50).all chkII = true := by
    intro k hk
    interval_cases k
    exacts [chkII_0, chkII_1, chkII_2, chkII_3, chkII_4, chkII_5, chkII_6, chkII_7]
  exact List.all_eq_true.1 (h (i / 50) (by simp only [NI] at hi; omega)) i
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)

theorem hc₀ : ((c₀ : ℕ) : ℚ) = 24 := by norm_num [c₀]

/-- Region I: `Good` at `c₀`, `n = 4t + 1` for `1 ≤ t ≤ T₀`. -/
theorem good_regionI (t s : ℕ) (ht : 1 ≤ t) (htT : t ≤ T₀) (hs : 1 ≤ s) (hs2 : s + 1 ≤ 2 * t) :
    ∃ θ, Good c₀ (QuditChain.fac c₀ t (4 * t + 1) s ^ 2) (Aq t (4 * t + 1) s)
      (μq t (4 * t + 1) s) θ s := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have h := chkI_all t' (by omega)
  simp only [chkI, List.all_eq_true, List.mem_range] at h
  exact ⟨_, good_of_goodB (h s' (by omega))⟩

/-- `fac` at `c₀`, `n = 4t + 1` is at least `fI i` when `s ≤ x₁ t`. -/
theorem fI_le_fac (i t s : ℕ) (ht : 1 ≤ t) (hs2 : s + 1 ≤ 2 * t)
    (hD : 0 < 8 * (c₀ : ℚ) - (2 * c₀ + 5) * x1 i) (hx1 : (s : ℚ) ≤ x1 i * t) :
    fI i ≤ QuditChain.fac c₀ t (4 * t + 1) s := by
  have hD0 := QuditChain.den_pos c₀ t (4 * t + 1) s (by norm_num [c₀]) le_rfl (by omega)
  have ht' : (1 : ℚ) ≤ t := by exact_mod_cast ht
  rw [fI, QuditChain.fac, sub_le_sub_iff_left, div_le_div_iff₀ hD0 hD]
  rw [hc₀] at hD0 hD ⊢
  push_cast at hD0 ⊢
  nlinarith

/-- `A` at `n = 4t + 1` is at least `AI i` when `x₀ t ≤ s`. -/
theorem AI_le (i t s : ℕ) (hs2 : s + 1 ≤ 2 * t) (hx0 : x0 i * t ≤ s)
    (hx02 : x0 i < 2) : AI i ≤ Aq t (4 * t + 1) s := by
  have hst : (s : ℚ) + 1 ≤ 2 * t := by exact_mod_cast hs2
  rw [AI, Aq, div_le_div_iff₀ (by linarith) (by linarith)]
  push_cast
  nlinarith

/-- `μ` at `n = 4t + 1` is at least `μI i` when `x₀ t ≤ s` and `t ≥ T₀`. -/
theorem μI_le (i t s : ℕ) (ht : T₀ ≤ t) (hs2 : s + 1 ≤ 2 * t) (hx0 : x0 i * t ≤ s)
    (hx02 : x0 i < 2) : μI i ≤ μq t (4 * t + 1) s := by
  have hst : (s : ℚ) + 1 ≤ 2 * t := by exact_mod_cast hs2
  have ht' : (40 : ℚ) ≤ t := by simp only [T₀] at ht; exact_mod_cast ht
  have hT : (T₀ : ℚ) = 40 := by norm_num [T₀]
  have hF : (2 * (t : ℚ) - s + 1) ≠ 0 := by linarith
  have hq : μq t (4 * t + 1) s = 1 + 4 * t / (2 * t - s + 1) := by
    rw [μq]; push_cast; field_simp; ring
  rw [μI, hq, hT, add_le_add_iff_left, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Region II: `Good` at `c₀`, `n = 4t + 1` for `t > T₀`. -/
theorem good_regionII (t s : ℕ) (ht : T₀ < t) (hs : 1 ≤ s) (hs2 : s + 1 ≤ 2 * t) :
    ∃ θ, Good c₀ (QuditChain.fac c₀ t (4 * t + 1) s ^ 2) (Aq t (4 * t + 1) s)
      (μq t (4 * t + 1) s) θ s := by
  have hT : T₀ = 40 := rfl
  have ht0 : 0 < t := by omega
  set i := s * 200 / t with hidef
  have hiN : i < NI := by
    rw [hidef, Nat.div_lt_iff_lt_mul ht0]; simp only [NI]; omega
  have hmod := Nat.div_add_mod (s * 200) t
  have hlt := Nat.mod_lt (s * 200) ht0
  rw [← hidef] at hmod
  have hx0' : ((t * i : ℕ) : ℚ) ≤ s * 200 := by exact_mod_cast (by omega : t * i ≤ s * 200)
  have hx1' : ((s * 200 : ℕ) : ℚ) ≤ (t * (i + 1) : ℕ) := by exact_mod_cast (by nlinarith)
  push_cast at hx0' hx1'
  have hNI : (NI : ℚ) = 400 := by norm_num [NI]
  have hx0 : x0 i * t ≤ s := by rw [x0, hNI]; nlinarith
  have hx1 : (s : ℚ) ≤ x1 i * t := by rw [x1, hNI]; nlinarith
  have hx00 : 0 ≤ x0 i := by rw [x0]; positivity
  have ht' : (41 : ℚ) ≤ t := by exact_mod_cast (show 41 ≤ t by omega)
  have hst : (s : ℚ) + 1 ≤ 2 * t := by exact_mod_cast hs2
  have hs' : (1 : ℚ) ≤ s := by exact_mod_cast hs
  have hx02 : x0 i < 2 := by nlinarith
  have hc := chkII_all i hiN
  simp only [chkII, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range'_1] at hc
  obtain ⟨⟨hD, hf0⟩, hall⟩ := hc
  -- `lo i ≤ s`
  have hlo : lo i ≤ s := by
    refine max_le hs (Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 ?_))
    rw [show ((T₀ : ℕ) : ℚ) = 40 by norm_num [T₀]]
    nlinarith
  set s₀ := min s (hi i) with hs₀
  have hg := good_of_goodB (hall s₀ ⟨le_min hlo (le_max_left _ _), by
    have := min_le_right s (hi i); omega⟩)
  have hfac := fI_le_fac i t s (by omega) hs2 hD hx1
  have hfac1 := fac_le_one c₀ t (4 * t + 1) s (by norm_num [c₀]) le_rfl (by omega)
  refine ⟨θI i, good_mono hg le_rfl (pow_le_pow_left₀ hf0 hfac 2)
    (pow_le_one₀ (hf0.trans hfac) hfac1) (AI_le i t s hs2 hx0 hx02)
    (μI_le i t s (by omega) hs2 hx0 hx02) (min_le_left _ _) (by norm_num [c₀]) ?_⟩
  rcases le_total s (hi i) with h | h
  · left; rw [hs₀, min_eq_left h]
  · right; rw [hs₀, min_eq_right h]; simp only [hi, S₁]; omega

/-- The certificate condition at every point, for every `c ≥ 24` and `n ≥ 4t + 1`. -/
theorem good_all (c t n s : ℕ) (hc : 24 ≤ c) (hn : 4 * t + 1 ≤ n) (hs : 1 ≤ s)
    (hs2 : s + 1 ≤ 2 * t) :
    ∃ θ, Good c (QuditChain.fac c t n s ^ 2) (Aq t n s) (μq t n s) θ s := by
  obtain ⟨θ, h⟩ : ∃ θ, Good c₀ (QuditChain.fac c₀ t (4 * t + 1) s ^ 2) (Aq t (4 * t + 1) s)
      (μq t (4 * t + 1) s) θ s := by
    rcases le_or_gt t T₀ with htT | htT
    · exact good_regionI t s (by omega) htT hs hs2
    · exact good_regionII t s htT hs hs2
  exact ⟨θ, good_transfer c₀ c t n s θ (by norm_num [c₀]) hc hn hs2 h⟩

/-- **The crude inequality** `V_t(n) B_c(t, n, s) ≤ L_t(s)²` for every `c ≥ 24`, `t ≥ 1`,
`n ≥ 4t + 1` and `1 ≤ s ≤ 2t` (`qhb_qudit_uniform.md`). -/
theorem crude (c t n : ℕ) (hc : 24 ≤ c) (ht : 1 ≤ t) (hn : 4 * t + 1 ≤ n) (s : ℕ) (hs : 1 ≤ s)
    (hs2 : s ≤ 2 * t) :
    QuditChain.vol c t n * QuditCrude.Bq c t n s ≤ (QuditLloyd.lloyd c t n s : ℚ) ^ 2 :=
  QuditChain.crude_of_steps c t n hc ht hn (fun s hs hs2 => by
    obtain ⟨θ, h⟩ := good_all c t n s hc hn hs hs2
    exact step_of_good c t n s hc hn hs hs2 θ h) s hs hs2

end QuditCert

namespace QCode

open Module

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → ZMod d))

/-- **The quantum Hamming bound for qudits of dimension `d ≥ 5`.** Every qudit code
`((n, K, 2t+1))_d` with `K ≥ 2` and `d ≥ 5` has `K V_t(n) ≤ dⁿ`, where
`V_t(n) = ∑_{i ≤ t} (d² − 1)^i C(n, i)` (`QCode.quditVolume`). Degenerate (impure) codes are
included. -/
theorem quditHammingBound (hd5 : 5 ≤ d) (t : ℕ) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => ZMod d) Q (2 * t + 1)) :
    finrank ℂ Q * quditVolume d t (Fintype.card ι) ≤ d ^ Fintype.card ι := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have h := Submodule.finrank_le Q
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card] at h
    simpa [quditVolume] using h
  have hQ : Q ≠ ⊥ := by
    rintro rfl; simp at hK
  have hn := two_mul_add_one_le_card_of_distGE hK (δ := 2 * t) hd
  have hc : 24 ≤ d ^ 2 - 1 := by
    have : 25 ≤ d ^ 2 := by nlinarith
    omega
  refine Q.quditHammingBound_of_crude t hQ hd fun s hs hs2 _ => ?_
  have h := QuditCert.crude (d ^ 2 - 1) t (Fintype.card ι) hc ht (by omega) s hs hs2
  have hv : (quditVolume d t (Fintype.card ι) : ℚ) =
      QuditChain.vol (d ^ 2 - 1) t (Fintype.card ι) := by
    simp only [quditVolume, QuditChain.vol]; push_cast; rfl
  rw [← hv] at h
  exact_mod_cast h

/-- **The quantum Hamming bound for qudits of dimension `d ≥ 5`, any distance.** Every qudit
code `((n, K, δ))_d` with `K ≥ 2` and `d ≥ 5` has `K V_t(n) ≤ dⁿ` with `t = ⌊(δ − 1)/2⌋`. -/
theorem quditHammingBound' (hd5 : 5 ≤ d) (δ : ℕ) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => ZMod d) Q δ) :
    finrank ℂ Q * quditVolume d ((δ - 1) / 2) (Fintype.card ι) ≤ d ^ Fintype.card ι := by
  rcases Nat.eq_zero_or_pos ((δ - 1) / 2) with h0 | ht
  · rw [h0]
    have h := Submodule.finrank_le Q
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card] at h
    simpa [quditVolume] using h
  · exact Q.quditHammingBound hd5 _ hK (hd.mono (by omega))

end QCode
