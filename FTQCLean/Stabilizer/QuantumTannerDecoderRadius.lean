/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerDecoder

/-!
# Decoding radius of the sequential decoder

Theorem 13 of Leverrier–Zémor with explicit parameters. Suppose the local codes have relative
distance `δ` (`d ≥ δ Δ`), the Cayley graphs are spectral with `λ² ≤ L Δ` (Ramanujan graphs have
`L = 4`), and `α` is small: `512 L α ≤ (ε δ)²` and `4 α ≤ ε δ`. Then for degree
`Δ > 64 L² / (ε ρ α)²` the sequential decoder corrects every error `e` with

* `32 |e| ≤ ε (1 - ε) ρ² α Δ |G|`,
* `64 |e| ≤ ε (1 - ε) ρ δ Δ |G|`,
* `(2 + 8 / ((1 - ε) ρ)) |e|` below the weight from which low-weight words of `C_Z^⊥` lie in
  `C_X`.

The number of qubits is `n = |G| Δ²`, so the radius is linear in `n / Δ`.

## Main results

* `QuantumTanner.decoder_correct_of_large_degree`.
-/

open Finset LinearCode

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B}

/-- The mixing condition of Theorem 12 for large degree. -/
theorem hK_of_large_degree {ε ρ α δ L lamA lamB : ℝ} {Δ : ℕ} (hε : 0 < ε) (hρ : 0 < ρ)
    (hα : 0 < α) (hδ : 0 < δ) (hΔ : 0 < Δ) (hL : 0 ≤ L) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ) (hαL : 512 * L * α ≤ (ε * δ) ^ 2)
    (hbig : 64 * L ^ 2 < (ε * ρ * α) ^ 2 * Δ) :
    4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * (ε * δ * Δ / 4) ^ 2 +
        4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * (ε * ρ * α * Δ ^ 2 / 2) ^ 2 <
      (ε * ρ * α * Δ ^ 2 / 2) ^ 2 * (ε * δ * Δ / 4) ^ 2 := by
  have hΔr : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  set W := (ε * ρ * α * Δ ^ 2 / 2) ^ 2 with hW
  set M := (ε * δ * Δ / 4) ^ 2 with hM
  have hMpos : 0 < M := by positivity
  have hWnn : 0 ≤ W := by positivity
  -- the square-graph term
  have hlam2 : (lamA * lamB) ^ 2 ≤ (L * Δ) ^ 2 := by
    rw [mul_pow, sq (L * Δ)]
    exact mul_le_mul hlA hlB (sq_nonneg _) (by positivity)
  have h1 : 4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) ≤ 12 * L ^ 2 * Δ ^ 3 := by
    have : (1 + 2 * (Δ : ℝ)) ≤ 3 * Δ := by linarith
    calc 4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) ≤ 4 * (L * Δ) ^ 2 * (3 * Δ) :=
          mul_le_mul (by linarith) this (by positivity) (by positivity)
      _ = 12 * L ^ 2 * Δ ^ 3 := by ring
  have h2 : 16 * L ^ 2 * Δ ^ 3 < W := by
    have : 64 * L ^ 2 * Δ ^ 3 < (ε * ρ * α) ^ 2 * Δ * Δ ^ 3 :=
      mul_lt_mul_of_pos_right hbig (by positivity)
    rw [hW]
    nlinarith
  -- the line-graph term
  have h3 : 4 * α * Δ * (lamA ^ 2 + lamB ^ 2) ≤ M / 4 := by
    have : lamA ^ 2 + lamB ^ 2 ≤ 2 * L * Δ := by linarith
    calc 4 * α * Δ * (lamA ^ 2 + lamB ^ 2) ≤ 4 * α * Δ * (2 * L * Δ) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 8 * L * α * Δ ^ 2 := by ring
      _ ≤ (ε * δ) ^ 2 / 64 * Δ ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      _ = M / 4 := by rw [hM]; ring
  calc 4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * M + 4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * W
      ≤ 12 * L ^ 2 * Δ ^ 3 * M + M / 4 * W :=
        add_le_add (mul_le_mul_of_nonneg_right h1 hMpos.le) (mul_le_mul_of_nonneg_right h3 hWnn)
    _ < 3 / 4 * W * M + M / 4 * W := by nlinarith
    _ = W * M := by ring

/-- **The sequential decoder corrects errors of weight `Θ(Δ |G|)` for large degree.** -/
theorem decoder_correct_of_large_degree {ε ρ α δ L lamA lamB : ℝ} {Δ d : ℕ} (hε : 0 < ε)
    (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ) (hpe : IsProductExpanding CA CB ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) (hδd : δ * Δ ≤ d)
    (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x) (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x)
    (hL : 0 ≤ L) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 4 * α ≤ ε * δ)
    (hbig : 64 * L ^ 2 < (ε * ρ * α) ^ 2 * Δ)
    {dX : ℝ} (hdist : ∀ x ∈ (code CA CB).C_Z.dual, (hammingNorm x : ℝ) < dX →
      x ∈ (code CA CB).C_X)
    (e : Sq A B → F2)
    (he1 : 32 * hammingNorm e ≤ ε * (1 - ε) * ρ ^ 2 * α * Δ * Fintype.card G)
    (he2 : 64 * hammingNorm e ≤ ε * (1 - ε) * ρ * δ * Δ * Fintype.card G)
    (hX : 2 * hammingNorm e + 8 * hammingNorm e / ((1 - ε) * ρ) < dX) :
    (∃ L, Relation.ReflTransGen (Step CA CB (mismatch CA CB (locSyn CA CB e)) ε ρ)
        (Lines.zero CA CB) L ∧
      ∀ L', ¬ Step CA CB (mismatch CA CB (locSyn CA CB e)) ε ρ L L') ∧
    ∀ L, Relation.ReflTransGen (Step CA CB (mismatch CA CB (locSyn CA CB e)) ε ρ)
        (Lines.zero CA CB) L →
      (∀ L', ¬ Step CA CB (mismatch CA CB (locSyn CA CB e)) ε ρ L L') →
      e + output CA CB (locSyn CA CB e) L ∈ (code CA CB).C_X := by
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h1ε : 0 < 1 - ε := by linarith
  set E := (hammingNorm e : ℝ) with hE
  have hE0 : 0 ≤ E := Nat.cast_nonneg _
  have hN : 4 * E / (ρ * Δ) + 4 * E / ((1 - ε) * ρ * Δ) =
      4 * E * (2 - ε) / ((1 - ε) * ρ * Δ) := by
    field_simp
    ring
  refine decoder_correct (m := ε * δ * Δ / 4) hε hε1 hρ hα hpe hA hB hΔ hdA hdB hlamA hlamB
    hspA hspB (by positivity) ?_ (hK_of_large_degree hε hρ hα hδ hΔ hL hlA hlB hαL hbig)
    hdist e ?_ ?_ hX
  · have h1 : ε * (δ * Δ) ≤ ε * d := mul_le_mul_of_nonneg_left hδd hε.le
    have h2 : 4 * α * Δ ≤ ε * δ * Δ := mul_le_mul_of_nonneg_right hαδ hΔr.le
    nlinarith
  · rw [hN]
    have e1 : 2 * ((Δ : ℝ) ^ 2 / Fintype.card G) * (4 * E * (2 - ε) / ((1 - ε) * ρ * Δ)) =
        8 * Δ * E * (2 - ε) / ((1 - ε) * ρ * Fintype.card G) := by
      field_simp
      ring
    rw [e1, div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ Δ / 2)
    have h4 : 0 ≤ Δ * E * ε := by positivity
    nlinarith
  · rw [hN]
    have e1 : 2 * ((Δ : ℝ) / Fintype.card G) * (4 * E * (2 - ε) / ((1 - ε) * ρ * Δ)) =
        8 * E * (2 - ε) / ((1 - ε) * ρ * Fintype.card G) := by
      field_simp
      ring
    rw [e1, div_le_iff₀ (by positivity)]
    have h4 : 0 ≤ E * ε := by positivity
    nlinarith

end QuantumTanner
