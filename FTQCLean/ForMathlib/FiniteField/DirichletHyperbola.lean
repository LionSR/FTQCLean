/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.ElementaryEstimates
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Dirichlet's divisor theorem via the hyperbola method

`|∑_{m ≤ N} d(m) - (N log N + (2γ - 1) N)| ≤ 6 √N` for `N ≥ 1`, where `γ` is the
Euler–Mascheroni constant.

* `hyperbola`: with `D = ⌊√N⌋`, `∑_{m ≤ N} d(m) + D² = 2 ∑_{a ≤ D} ⌊N/a⌋`, by counting lattice
  points `a b ≤ N` with `a ≤ D` or `b ≤ D` (inclusion–exclusion and the swap symmetry);
* `H_D = log D + γ + O(1/D)` from mathlib's bounds
  `H_D - log (D + 1) < γ < H_D - log D`;
* `log √N - log D ≤ 1/D`, `0 ≤ N - D² ≤ 2D` and `N/D ≤ 2√N`.
-/

open Finset Real Nat

namespace DirichletHyperbola

lemma card_mul_le (N a : ℕ) (ha : 0 < a) : #{b ∈ Ioc 0 N | a * b ≤ N} = N / a := by
  have e : {b ∈ Ioc 0 N | a * b ≤ N} = Ioc 0 (N / a) := by
    ext b
    simp only [mem_filter, mem_Ioc]
    rw [Nat.le_div_iff_mul_le ha, mul_comm b a]
    constructor
    · rintro ⟨⟨h0, -⟩, h⟩; exact ⟨h0, h⟩
    · rintro ⟨h0, h⟩
      refine ⟨⟨h0, ?_⟩, h⟩
      nlinarith
  rw [e, Nat.card_Ioc, Nat.sub_zero]

/-- Pairs `(a, b)` with `a b ≤ N`, `a` restricted by a predicate. -/
lemma card_pairs (N : ℕ) (s : Finset ℕ) (hs : s ⊆ Ioc 0 N) :
    #{x ∈ Ioc 0 N ×ˢ Ioc 0 N | x.1 * x.2 ≤ N ∧ x.1 ∈ s} = ∑ a ∈ s, N / a := by
  rw [card_filter, sum_product]
  rw [← sum_subset hs (f := fun a => ∑ b ∈ Ioc 0 N, if a * b ≤ N ∧ a ∈ s then 1 else 0)]
  · refine sum_congr rfl fun a ha => ?_
    have ha0 : 0 < a := (mem_Ioc.mp (hs ha)).1
    rw [← card_mul_le N a ha0, card_filter]
    refine sum_congr rfl fun b _ => ?_
    simp only [ha, and_true]
  · intro a _ has
    exact sum_eq_zero fun b _ => by simp only [has, and_false, ↓reduceIte]

lemma sum_card_divisors_nat (N : ℕ) :
    ∑ m ∈ Ioc 0 N, #m.divisors = ∑ a ∈ Ioc 0 N, N / a := by
  have := ElementaryEstimates.sum_mul_div (fun _ => (1 : ℕ)) N
  simp only [smul_eq_mul, mul_one, sum_const] at this
  exact this.symm

/-- **Dirichlet's hyperbola identity**: with `D = ⌊√N⌋`,
`∑_{m ≤ N} d(m) + D² = 2 ∑_{a ≤ D} ⌊N/a⌋`. -/
theorem hyperbola (N : ℕ) :
    ∑ m ∈ Ioc 0 N, #m.divisors + Nat.sqrt N ^ 2 = 2 * ∑ a ∈ Ioc 0 (Nat.sqrt N), N / a := by
  set D := Nat.sqrt N
  have hDN : D ≤ N := Nat.sqrt_le_self N
  have hD2 : D ^ 2 ≤ N := Nat.sqrt_le' N
  have hlt : N < (D + 1) ^ 2 := Nat.lt_succ_sqrt' N
  set P := {x ∈ Ioc 0 N ×ˢ Ioc 0 N | x.1 * x.2 ≤ N ∧ x.1 ∈ Ioc 0 N}
  set A := {x ∈ Ioc 0 N ×ˢ Ioc 0 N | x.1 * x.2 ≤ N ∧ x.1 ∈ Ioc 0 D}
  set B := {x ∈ Ioc 0 N ×ˢ Ioc 0 N | x.1 * x.2 ≤ N ∧ x.2 ∈ Ioc 0 D}
  have hP : #P = ∑ m ∈ Ioc 0 N, #m.divisors := by
    rw [card_pairs N _ (subset_refl _), sum_card_divisors_nat]
  have hA : #A = ∑ a ∈ Ioc 0 D, N / a := card_pairs N _ (Ioc_subset_Ioc_right hDN)
  have hB : #B = #A := by
    refine card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
    · intro x hx
      simp only [A, B, coe_filter, Set.mem_ofPred_eq, mem_product] at hx ⊢
      exact ⟨⟨hx.1.2, hx.1.1⟩, by rw [mul_comm]; exact hx.2.1, hx.2.2⟩
    · intro x hx
      simp only [A, B, coe_filter, Set.mem_ofPred_eq, mem_product] at hx ⊢
      exact ⟨⟨hx.1.2, hx.1.1⟩, by rw [mul_comm]; exact hx.2.1, hx.2.2⟩
    · intro x _; rfl
    · intro x _; rfl
  have hU : A ∪ B = P := by
    ext ⟨a, b⟩
    simp only [A, B, P, mem_union, mem_filter, mem_product, mem_Ioc]
    constructor
    · rintro (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩) <;> exact ⟨h1, h2, h1.1⟩
    · rintro ⟨h1, h2, -⟩
      by_contra hc
      push Not at hc
      have ha : D + 1 ≤ a := by
        by_contra h; exact absurd (hc.1 h1 h2 h1.1.1) (by omega)
      have hb : D + 1 ≤ b := by
        by_contra h; exact absurd (hc.2 h1 h2 h1.2.1) (by omega)
      have : (D + 1) ^ 2 ≤ a * b := by rw [sq]; exact Nat.mul_le_mul ha hb
      omega
  have hI : A ∩ B = Ioc 0 D ×ˢ Ioc 0 D := by
    ext ⟨a, b⟩
    simp only [A, B, mem_inter, mem_filter, mem_product, mem_Ioc]
    constructor
    · rintro ⟨⟨-, -, ha⟩, -, -, hb⟩; exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩
      have hab : a * b ≤ N := by
        have : a * b ≤ D * D := Nat.mul_le_mul ha.2 hb.2
        nlinarith
      exact ⟨⟨⟨⟨ha.1, by omega⟩, hb.1, by omega⟩, hab, ha⟩,
        ⟨⟨ha.1, by omega⟩, hb.1, by omega⟩, hab, hb⟩
  have h := card_union_add_card_inter A B
  rw [hU, hI, card_product, Nat.card_Ioc, Nat.sub_zero, hP, hB, hA] at h
  rw [sq, h]
  ring


lemma log_succ_sub_le {D : ℕ} (hD : 1 ≤ D) : Real.log (D + 1) - Real.log D ≤ 1 / D := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  rw [← Real.log_div (by linarith) hD0.ne']
  have := Real.log_le_sub_one_of_pos (x := (D + 1) / D) (by positivity)
  have e : ((D : ℝ) + 1) / D - 1 = 1 / D := by field_simp; ring
  linarith

/-- **Dirichlet's divisor theorem**: for `N ≥ 1`,
`|∑_{m ≤ N} d(m) - (N log N + (2γ - 1) N)| ≤ 6 √N`. -/
theorem abs_sum_card_divisors_sub_le (N : ℕ) (hN : 1 ≤ N) :
    |∑ m ∈ Ioc 0 N, (#m.divisors : ℝ) -
        (N * Real.log N + (2 * eulerMascheroniConstant - 1) * N)| ≤ 6 * Real.sqrt N := by
  set D := Nat.sqrt N with hD
  have hD1 : 1 ≤ D := Nat.sqrt_pos.mpr hN
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hDs : (D : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
  have hsD : Real.sqrt N < D + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hs0 : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  -- the hyperbola identity, cast to `ℝ`
  have hyp : ∑ m ∈ Ioc 0 N, (#m.divisors : ℝ) =
      2 * ∑ a ∈ Ioc 0 D, ((N / a : ℕ) : ℝ) - (D : ℝ) ^ 2 := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (hyperbola N)
    push_cast at h
    linarith
  rw [hyp]
  -- harmonic number `H_D`
  set H := ∑ a ∈ Ioc 0 D, 1 / (a : ℝ)
  have hH := ElementaryEstimates.harmonic_eq D
  have hγ1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant D
  have hγ2 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' D
  simp only [Real.eulerMascheroniSeq, Real.eulerMascheroniSeq', Nat.pos_iff_ne_zero.mp hD1,
    ↓reduceIte, hH] at hγ1 hγ2
  have hls := log_succ_sub_le hD1
  -- fractional parts
  set F := ∑ a ∈ Ioc 0 D, ((N : ℝ) / a - ((N / a : ℕ) : ℝ))
  have hF0 : 0 ≤ F := sum_nonneg fun a _ => by
    have := Nat.cast_div_le (m := N) (n := a) (α := ℝ); linarith
  have hF1 : F ≤ D := by
    calc F ≤ ∑ _a ∈ Ioc 0 D, (1 : ℝ) := sum_le_sum fun a ha => by
          rw [mem_Ioc] at ha
          have ha0 : (0 : ℝ) < a := by exact_mod_cast ha.1
          have hb : (N : ℝ) < ((N / a : ℕ) : ℝ) * a + a := by
            exact_mod_cast Nat.lt_div_mul_add ha.1
          have : (N : ℝ) / a < ((N / a : ℕ) : ℝ) + 1 := by
            rw [div_lt_iff₀ ha0]; linarith
          linarith
      _ = D := by rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one]
  have hsumF : ∑ a ∈ Ioc 0 D, ((N / a : ℕ) : ℝ) = N * H - F := by
    simp only [F, H, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    ring
  rw [hsumF]
  -- `log √N - log D`
  have hlogs : Real.log (Real.sqrt N) = Real.log N / 2 := Real.log_sqrt hN0.le
  have hδ0 : Real.log D ≤ Real.log (Real.sqrt N) := Real.log_le_log hD0 hDs
  have hδ1 : Real.log (Real.sqrt N) ≤ Real.log (D + 1) := Real.log_le_log hs0 hsD.le
  -- `N - D²`
  have hND1 : (D : ℝ) ^ 2 ≤ N := by
    have := Nat.sqrt_le' N; exact_mod_cast this
  have hND2 : (N : ℝ) ≤ (D : ℝ) ^ 2 + 2 * D := by
    have h := Nat.lt_succ_sqrt' N
    have : N ≤ D ^ 2 + 2 * D := by rw [Nat.succ_eq_add_one] at h; nlinarith
    exact_mod_cast this
  -- `N / D ≤ 2 √N`
  have hND : (N : ℝ) / D ≤ 2 * Real.sqrt N := by
    rw [div_le_iff₀ hD0]
    have : (D : ℝ) + 1 ≤ 2 * D := by
      have : (1 : ℝ) ≤ D := by exact_mod_cast hD1
      linarith
    nlinarith
  -- the error decomposition
  set ε := H - Real.log D - eulerMascheroniConstant
  set δ := Real.log (Real.sqrt N) - Real.log D
  have hε0 : 0 < ε := by simp only [ε]; linarith
  have hε1 : ε ≤ 1 / D := by simp only [ε]; linarith
  have hδ0' : 0 ≤ δ := by simp only [δ]; linarith
  have hδ1' : δ ≤ 1 / D := by simp only [δ]; linarith
  have e : 2 * (N * H - F) - (D : ℝ) ^ 2 -
      (N * Real.log N + (2 * eulerMascheroniConstant - 1) * N) =
      2 * N * (ε - δ) + ((N - (D : ℝ) ^ 2) - 2 * F) := by
    simp only [ε, δ]; rw [hlogs]; ring
  rw [e]
  have hNe : (N : ℝ) * (1 / D) = N / D := by ring
  have h1 : |2 * N * (ε - δ)| ≤ 2 * (N / D) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have : |ε - δ| ≤ 1 / D := by rw [abs_le]; constructor <;> linarith
    calc 2 * (N : ℝ) * |ε - δ| ≤ 2 * N * (1 / D) := by gcongr
      _ = 2 * (N / D) := by ring
  have h2 : |((N : ℝ) - (D : ℝ) ^ 2) - 2 * F| ≤ 2 * (D : ℝ) := by
    rw [abs_le]; constructor <;> linarith
  calc |2 * N * (ε - δ) + ((N - (D : ℝ) ^ 2) - 2 * F)|
      ≤ |2 * N * (ε - δ)| + |((N : ℝ) - (D : ℝ) ^ 2) - 2 * F| := abs_add_le _ _
    _ ≤ 2 * (N / D) + 2 * D := add_le_add h1 h2
    _ ≤ 6 * Real.sqrt N := by linarith

end DirichletHyperbola
