/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadMemoryWitness

/-!
# Memory of a family of quantum expander codes below one threshold

For a family of quantum expander codes `hgp (H₁ i) (H₂ i)` with common degrees and expansion
constant `δ < 1/16`, the threshold `CSSCode.hgpWitThreshold Δ₁ Δ₂ w₁ w₂ c L` of
`CSSCode.hgp_memory_circuit_witnessed` is the same for every member, and the failure bound at the
largest admissible radius `d = min(m₁ i, m₂ i) + 1` is at most `T_i n_i 2^{-min(m₁ i, m₂ i)}`.
When that quantity tends to zero, for instance when `min(m₁, m₂)` grows like `√n` and the number
of rounds `T` polynomially in `n` (FGL, arXiv:1808.03821v1, Theorem 2 (`thm:main`), the failure
probability `e^{-Ω(√n)}`), every target failure probability `ε > 0` is met by all members from
some index `k₀` on, at one physical rate threshold independent of `i` and `ε`.

## Main statements

* `CSSCode.hgp_family_memory_le`: for every `ε > 0` there is `k₀` such that every member `i ≥ k₀`
  of the family fails with probability at most `ε` under circuit noise below
  `hgpWitThreshold Δ₁ Δ₂ w₁ w₂ c L`.
* `CSSCode.hgp_family_memory_le_of_sqrt`: the same when `γ √n ≤ min(m₁, m₂)`, the number of
  rounds is polynomial in `n` and `n → ∞`.

**Scope restriction (Z-errors, one stage; family given):** the statement is conditional on the
expansion of the family, `IsLTZExpanding (H₁ i) (H₂ i) Δ₁ Δ₂ (m₁ i) (m₂ i) δ δ` with
`4 ≤ (1 - 16 δ) c`, and on the decay of `T_i n_i 2^{-min(m₁ i, m₂ i)}`; no family of expanding
check matrices with `δ < 1/16` is constructed here. Only the `Z`-errors of the bit-flip
extraction circuit from a fresh block are treated (see
`FTQCLean.FT.ConstantOverheadMemoryWitness`).
-/

open Finset Matrix ConstantOverheadCircuit SmallSetFlip CircuitMemory Filter

namespace CSSCode

/-- `x ^ N (1/2) ^ (γ √x) → 0` as `x → ∞`, for `γ > 0`: a power of `x` against `e^{-Ω(√x)}`. -/
theorem tendsto_pow_mul_half_rpow_sqrt {γ : ℝ} (hγ : 0 < γ) (N : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ N * (1 / 2 : ℝ) ^ (γ * Real.sqrt x)) atTop (nhds 0) := by
  obtain ⟨a, ha⟩ : ∃ a, a = γ * Real.log 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ mul_pos hγ (Real.log_pos one_lt_two)
  have hy : Tendsto (fun x : ℝ ↦ a * Real.sqrt x) atTop atTop :=
    Real.tendsto_sqrt_atTop.const_mul_atTop ha0
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * N)).comp hy).const_mul
    ((a ^ (2 * N))⁻¹)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  have hs : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hr : (1 / 2 : ℝ) ^ (γ * Real.sqrt x) = Real.exp (-(a * Real.sqrt x)) := by
    rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv, ha]
    ring_nf
  have haN : a ^ (2 * N) ≠ 0 := pow_ne_zero _ ha0.ne'
  simp only [Function.comp]
  rw [hr, mul_pow, pow_mul (Real.sqrt x), hs, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ haN,
    one_mul]

/-- **One threshold for a family of quantum expander codes** (FGL, arXiv:1808.03821v1, Theorem 2
(`thm:main`) and Theorem 6 (`thm:correction`), lines 562–565, for the `Z`-errors of the
hypergraph product, in the form "for every `ε` the failure probability is eventually below
`ε`"). Let `hgp (H₁ i) (H₂ i)` be a family of quantum expander codes with
`IsLTZExpanding (H₁ i) (H₂ i) Δ₁ Δ₂ (m₁ i) (m₂ i) δ δ`, `0 ≤ δ`, rows of `H₁ i` of weight at most
`w₁ ≥ 1`, columns of `H₂ i` of weight at most `w₂`, and a witness constant `c` with
`4 ≤ (1 - 16 δ) c`, run for `T i` rounds of the bit-flip extraction circuit of depth `L`. If
`T_i n_i (1/2)^{min(m₁ i, m₂ i)} → 0`, with `n_i` the number of qubits, then for every `ε > 0`
there is `k₀` such that for every `i ≥ k₀`, every schedule, every local stochastic circuit noise
of rate `0 ≤ p ≤ hgpWitThreshold Δ₁ Δ₂ w₁ w₂ c L` and every adversarial kernel of faulty
operations, the memory fails (`MemFailsWit`) with probability at most `ε`.

**Scope restriction (Z-errors, one stage; family given):** see the module docstring. -/
theorem hgp_family_memory_le {r₁ n₁ r₂ n₂ : ℕ → Type} [∀ i, Fintype (r₁ i)]
    [∀ i, Fintype (n₁ i)] [∀ i, Fintype (r₂ i)] [∀ i, Fintype (n₂ i)] [∀ i, DecidableEq (r₁ i)]
    [∀ i, DecidableEq (n₁ i)] [∀ i, DecidableEq (r₂ i)] [∀ i, DecidableEq (n₂ i)]
    (H₁ : ∀ i, Matrix (r₁ i) (n₁ i) F2) (H₂ : ∀ i, Matrix (r₂ i) (n₂ i) F2)
    {Δ₁ Δ₂ w₁ w₂ c L : ℕ} {δ : ℝ} (m₁ m₂ T : ℕ → ℕ)
    (hL : ∀ i, IsLTZExpanding (H₁ i) (H₂ i) Δ₁ Δ₂ (m₁ i) (m₂ i) δ δ) (hδ0 : 0 ≤ δ)
    (hw₁ : ∀ i, (H₁ i).RowWeightLe w₁) (hw₂ : ∀ i, (H₂ i).ColWeightLe w₂) (hw₁0 : 1 ≤ w₁)
    (hc : 4 ≤ (1 - 16 * δ) * c)
    (hlim : Tendsto (fun i ↦ (T i : ℝ) * Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) *
      (1 / 2) ^ min (m₁ i) (m₂ i)) atTop (nhds 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀, ∀ i ≥ k₀, ∀ (τ : r₁ i × n₂ i → (n₁ i × n₂ i) ⊕ (r₁ i × r₂ i) → Fin L)
      (w : Finset (ExtLoc ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) (r₁ i × n₂ i) L (T i)) → ℝ) (p : ℝ)
      (κ : Finset (ExtLoc ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) (r₁ i × n₂ i) L (T i)) →
        (ExtLoc ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) (r₁ i × n₂ i) L (T i) → F2) → ℝ),
      IsLocalStochastic w (fun _ => p) → (∀ ω x, 0 ≤ κ ω x) → (∀ ω, ∑ x, κ ω x = 1) →
      0 ≤ p → p ≤ hgpWitThreshold Δ₁ Δ₂ w₁ w₂ c L →
      ∑ ω, ∑ x, (if MemFailsWit (hgpHX (H₁ i) (H₂ i)) (hgpFlips (H₁ i) (H₂ i))
          (CSSCode.hgp (H₁ i) (H₂ i)).C_Z (checkGraph (hgpHX (H₁ i) (H₂ i)) (hgpHZ (H₁ i) (H₂ i)))
          c (circuitBits (hgpHX (H₁ i) (H₂ i)) τ ω x) then w ω * κ ω x else 0) ≤ ε := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  refine ⟨k₀, fun i hi τ w p κ hw hκ0 hκ1 hp0 hp ↦ ?_⟩
  have h := (hgp_memory_circuit_witnessed (hL i) hδ0 (hw₁ i) (hw₂ i) hw₁0 hc (Nat.succ_pos _)
    le_rfl τ hw hκ0 hκ1 hp0 hp).1
  refine h.trans (le_trans ?_ (hk₀ i hi).le)
  set m := min (m₁ i) (m₂ i)
  set n : ℝ := ((Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) : ℕ) : ℝ)
  have hD1 : (1 : ℝ) ≤ hgpDeg Δ₁ Δ₂ w₁ w₂ := by
    exact_mod_cast one_le_hgpDeg (Δ₂ := Δ₂) (w₂ := w₂) (hL i).pos₁ hw₁0
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have heD : (1 : ℝ) ≤ Real.exp 1 * hgpDeg Δ₁ Δ₂ w₁ w₂ := by nlinarith
  have hA : 0 ≤ (T i : ℝ) * n * (1 / 2) ^ m := by positivity
  calc (T i : ℝ) * (n / (Real.exp 1 * hgpDeg Δ₁ Δ₂ w₁ w₂) * (1 / 2) ^ (m + 1) / (1 - 1 / 2))
      = (T i : ℝ) * n * (1 / 2) ^ m / (Real.exp 1 * hgpDeg Δ₁ Δ₂ w₁ w₂) := by
        rw [pow_succ]
        field_simp
        ring
    _ ≤ (T i : ℝ) * n * (1 / 2) ^ m := div_le_self hA heD

/-- **One threshold for a family with distance growing like `√n`** (FGL, arXiv:1808.03821v1,
Theorem 2 (`thm:main`): failure probability `e^{-Ω(√n)}` for codes whose expansion holds up to
`γ₀ √n`). Under the hypotheses of `hgp_family_memory_le`, with `γ √n_i ≤ min(m₁ i, m₂ i)` for
some `γ > 0`, at most `n_i ^ A` rounds and `n_i → ∞`, for every `ε > 0` there is `k₀` such that
every member `i ≥ k₀` fails with probability at most `ε` below `hgpWitThreshold Δ₁ Δ₂ w₁ w₂ c L`.

**Scope restriction (Z-errors, one stage; family given):** see the module docstring. -/
theorem hgp_family_memory_le_of_sqrt {r₁ n₁ r₂ n₂ : ℕ → Type} [∀ i, Fintype (r₁ i)]
    [∀ i, Fintype (n₁ i)] [∀ i, Fintype (r₂ i)] [∀ i, Fintype (n₂ i)] [∀ i, DecidableEq (r₁ i)]
    [∀ i, DecidableEq (n₁ i)] [∀ i, DecidableEq (r₂ i)] [∀ i, DecidableEq (n₂ i)]
    (H₁ : ∀ i, Matrix (r₁ i) (n₁ i) F2) (H₂ : ∀ i, Matrix (r₂ i) (n₂ i) F2)
    {Δ₁ Δ₂ w₁ w₂ c L : ℕ} {δ : ℝ} (m₁ m₂ T : ℕ → ℕ)
    (hL : ∀ i, IsLTZExpanding (H₁ i) (H₂ i) Δ₁ Δ₂ (m₁ i) (m₂ i) δ δ) (hδ0 : 0 ≤ δ)
    (hw₁ : ∀ i, (H₁ i).RowWeightLe w₁) (hw₂ : ∀ i, (H₂ i).ColWeightLe w₂) (hw₁0 : 1 ≤ w₁)
    (hc : 4 ≤ (1 - 16 * δ) * c) {γ : ℝ} (hγ : 0 < γ) {A : ℕ}
    (hm : ∀ i, γ * Real.sqrt ((Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) : ℕ) : ℝ) ≤
      ((min (m₁ i) (m₂ i) : ℕ) : ℝ))
    (hT : ∀ i, T i ≤ Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) ^ A)
    (hn : Tendsto (fun i ↦ Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i))) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀, ∀ i ≥ k₀, ∀ (τ : r₁ i × n₂ i → (n₁ i × n₂ i) ⊕ (r₁ i × r₂ i) → Fin L)
      (w : Finset (ExtLoc ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) (r₁ i × n₂ i) L (T i)) → ℝ) (p : ℝ)
      (κ : Finset (ExtLoc ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) (r₁ i × n₂ i) L (T i)) →
        (ExtLoc ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) (r₁ i × n₂ i) L (T i) → F2) → ℝ),
      IsLocalStochastic w (fun _ => p) → (∀ ω x, 0 ≤ κ ω x) → (∀ ω, ∑ x, κ ω x = 1) →
      0 ≤ p → p ≤ hgpWitThreshold Δ₁ Δ₂ w₁ w₂ c L →
      ∑ ω, ∑ x, (if MemFailsWit (hgpHX (H₁ i) (H₂ i)) (hgpFlips (H₁ i) (H₂ i))
          (CSSCode.hgp (H₁ i) (H₂ i)).C_Z (checkGraph (hgpHX (H₁ i) (H₂ i)) (hgpHZ (H₁ i) (H₂ i)))
          c (circuitBits (hgpHX (H₁ i) (H₂ i)) τ ω x) then w ω * κ ω x else 0) ≤ ε := by
  refine hgp_family_memory_le H₁ H₂ m₁ m₂ T hL hδ0 hw₁ hw₂ hw₁0 hc ?_ hε
  have hg := (tendsto_pow_mul_half_rpow_sqrt hγ (A + 1)).comp
    (tendsto_natCast_atTop_atTop.comp hn)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
    (fun i ↦ by positivity) (fun i ↦ ?_)
  simp only [Function.comp]
  have h1 : (T i : ℝ) ≤ ((Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) : ℕ) : ℝ) ^ A := by
    exact_mod_cast hT i
  have h2 : (1 / 2 : ℝ) ^ min (m₁ i) (m₂ i) ≤ (1 / 2 : ℝ) ^
      (γ * Real.sqrt ((Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (hm i)
  calc (T i : ℝ) * ((Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) : ℕ) : ℝ) *
        (1 / 2 : ℝ) ^ min (m₁ i) (m₂ i)
      ≤ ((Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) : ℕ) : ℝ) ^ A *
        ((Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) : ℕ) : ℝ) * (1 / 2 : ℝ) ^
          (γ * Real.sqrt ((Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) : ℕ) : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (by positivity)
          (by positivity)
    _ = ((Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) : ℕ) : ℝ) ^ (A + 1) * (1 / 2 : ℝ) ^
          (γ * Real.sqrt ((Fintype.card ((n₁ i × n₂ i) ⊕ (r₁ i × r₂ i)) : ℕ) : ℝ)) := by
        ring

end CSSCode
