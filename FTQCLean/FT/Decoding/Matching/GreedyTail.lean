/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.GreedyCantor
import FTQCLean.FT.Noise.Models.LocalStochastic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The greedy matching decoder below threshold: exponent `log_3 2`

Let the detector graph have at most `Δ` edges at every vertex that is not open, and at most
`Λ r ^ D` vertices within distance `r ≥ 1` of such a vertex, along walks that avoid the open
vertices. Put `K = 2 ^ (3 D + 4) Λ Δ`. For local stochastic noise of rate `p < 1 / K`:

* `prob_greedy_fail_le`: greedy fails with probability at most
  `|V| (K p) ^ ((d/4) ^ log_3 2) / (1 - K p)`;
* `prob_greedy_fail_le_closed`: without boundary, `(d/2) ^ log_3 2` in the exponent;
* `prob_greedy_jump_le`: greedy ever matches at a distance more than `t` with probability at most
  `|V| (K p) ^ ((t/2) ^ log_3 2) / (1 - K p)`; so all distances are
  `O((log |V|) ^ log_2 3)` with high probability (`prob_greedy_jump_le_of_log`).

* `prob_approx_fail_le`: a decoder that matches any pair within a factor `ρ ≥ 1` of the least
  distance has a threshold with exponent `(d / (1 + ρ) ^ 2) ^ log_(2 + ρ) 2`;
* `prob_greedy_fail_ge`: conversely, for independent noise of any rate `p` the probability is at
  least `p ^ (3 (d/2) ^ log_3 2)`, where `d` is the exact distance.

The proof counts the error sets of strands (`GreedyMatching.Strand`). A strand with `n` errors
from a given vertex is an edge, or two strands with `m + k = n` errors joined by a jump of length
at most `2 min(m, k) ^ log_2 3`. As this is polynomial in `min(m, k)`, their number `G_n`
satisfies `G_n ≤ Σ 2 ^ D Λ min(m, k) ^ (2 D) G_m G_k`, and by induction
`G_n ≤ A K ^ n / n ^ (2 D + 2)` (`card_strands_le`, for every `ρ`; greedy is the case `ρ = 1`).

## Comparison with the sources

Yoshida, Lake and Yamasaki, *Proof of a finite threshold for the union-find decoder*,
arXiv:2602.20238, Theorem 3, prove `(p/p_th)^Ω(d^η)` for the rotated surface code under
circuit-level local stochastic noise, with an unspecified `η > 0`. Here the exponent is
`Ω(d ^ log_3 2)`, which is the best possible one, and the detector graph is any graph of
polynomial growth. Wootton, arXiv:1310.2393, expected this decay `exp(-α(p) (c L) ^ log_3 2)` for
the planar code from the least weight of a failing error, and tested it numerically.
The detector graph of a particular circuit is not derived here: its degree and growth are
hypotheses. The threshold `1 / K` is not optimized.
-/

open Finset Peeling

namespace GreedyMatching

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
variable (ends : E → V × V) (O : V → Prop) (ρ : ℝ)

/-! ### Counting strands -/

section Counting

open Classical in
/-- The vertices reached from `u` by walks of length at most `r` that avoid open vertices. -/
noncomputable def ball (u : V) (r : ℕ) : Finset V :=
  univ.filter fun y => ∃ l, InnerWalk ends O u y l ∧ l.length ≤ r

open Classical in
/-- The edges at `u`. -/
noncomputable def edgesAt (u : V) : Finset E := univ.filter fun e => ∃ v, Joins ends e u v

open Classical in
/-- The strands with `n` errors from `u`, each given by its other end and its errors. -/
noncomputable def strands (u : V) (n : ℕ) : Finset (V × Finset E) :=
  univ.filter fun q => Strand ends O ρ u q.1 q.2 ∧ #q.2 = n

variable {ends O ρ}

theorem strands_one_card_le {u : V} : #(strands ends O ρ u 1) ≤ #(edgesAt ends u) := by
  classical
  let other : E → V := fun e => if h : ∃ v, Joins ends e u v ∧ ¬ O v then h.choose else u
  refine (card_le_card (t := (edgesAt ends u).image fun e => (other e, {e})) ?_).trans
    card_image_le
  rintro ⟨v, S⟩ h
  obtain ⟨hs, hc⟩ := (mem_filter.1 h).2
  dsimp only at hs hc
  have huniq : ∀ {e : E} {a b c : V}, Joins ends e a b → Joins ends e a c → b = c := by
    intro e a b c h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2 <;>
      simp only [Prod.mk.injEq] at h2
    · exact h2.2
    · exact h2.2.trans h2.1
    · exact h2.1.trans h2.2
    · exact h2.1
  cases hs with
  | @edge e _ _ hu hv he =>
    refine mem_image.2 ⟨e, mem_filter.2 ⟨mem_univ _, v, he⟩, ?_⟩
    have hex : ∃ v, Joins ends e u v ∧ ¬ O v := ⟨v, he, hv⟩
    have : other e = v := by
      simp only [other, dite_eq_left hex]
      exact huniq hex.choose_spec.1 he
    rw [this]
  | @half e _ o hu ho he =>
    refine mem_image.2 ⟨e, mem_filter.2 ⟨mem_univ _, o, he⟩, ?_⟩
    have hex : ¬ ∃ v, Joins ends e u v ∧ ¬ O v := fun ⟨v, h1, h2⟩ => h2 (huniq he h1 ▸ ho)
    have : other e = u := by simp only [other, dite_eq_right hex]
    rw [this]
  | join h1 h2 hd _ _ _ =>
    rw [card_union_of_disjoint hd] at hc
    have := h1.nonempty.card_pos
    have := h2.nonempty.card_pos
    omega

/-- The largest length of a jump between strands with `m` and `k` errors. -/
noncomputable def reach (ρ : ℝ) (m k : ℕ) : ℕ := ⌊ρ * (1 + ρ) * gpow ρ (min m k)⌋₊

theorem strands_subset {u : V} {n : ℕ} (hn : 2 ≤ n) [DecidableEq V] :
    strands ends O ρ u n ⊆ (Ico 1 n).biUnion fun m => (strands ends O ρ u m).biUnion fun q =>
      (ball ends O q.1 (reach ρ m (n - m))).biUnion fun y =>
        (strands ends O ρ y (n - m)).image fun q' => (q'.1, q.2 ∪ q'.2) := by
  classical
  rintro ⟨v, S⟩ h
  obtain ⟨hs, hc⟩ := (mem_filter.1 h).2
  dsimp only at hs hc
  cases hs with
  | edge => simp at hc; omega
  | half => simp at hc; omega
  | @join _ x y _ S₁ S₂ l h1 h2 hd hl hl1 hl2 =>
    rw [card_union_of_disjoint hd] at hc
    have p1 := h1.nonempty.card_pos
    have p2 := h2.nonempty.card_pos
    have e2 : #S₂ = n - #S₁ := by omega
    simp only [mem_biUnion, mem_image]
    refine ⟨#S₁, mem_Ico.2 (by omega), (x, S₁), mem_filter.2 ⟨mem_univ _, h1, rfl⟩, y,
      mem_filter.2 ⟨mem_univ _, l, hl, ?_⟩, (v, S₂), mem_filter.2 ⟨mem_univ _, h2, e2⟩, rfl⟩
    refine Nat.le_floor ?_
    rw [← e2]
    rcases le_total #S₁ #S₂ with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]

theorem gpow_le_pow (hρ : 0 ≤ ρ) {b : ℕ} (hb : 2 + ρ ≤ 2 ^ b) {n : ℕ} (hn : 1 ≤ n) :
    gpow ρ n ≤ (n : ℝ) ^ b := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : Real.logb 2 (2 + ρ) ≤ b := by
    rwa [Real.logb_le_iff_le_rpow (by norm_num) (by linarith), Real.rpow_natCast]
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le h1 h2

/-- One term of the recursion. -/
theorem term_le {c m k n : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hn : m + k = n) :
    ((min m k : ℕ) : ℝ) ^ (c) / ((m : ℝ) ^ (c + 2) * (k : ℝ) ^ (c + 2)) ≤
      2 ^ (c + 2) / (n : ℝ) ^ (c + 2) * (((m : ℝ) ^ 2)⁻¹ + ((k : ℝ) ^ 2)⁻¹) := by
  have key : ∀ a b : ℕ, 1 ≤ a → a ≤ b → a + b = n →
      (a : ℝ) ^ (c) / ((a : ℝ) ^ (c + 2) * (b : ℝ) ^ (c + 2)) ≤
        2 ^ (c + 2) / (n : ℝ) ^ (c + 2) * ((a : ℝ) ^ 2)⁻¹ := by
    intro a b ha hab hn
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    have hb0 : (0 : ℝ) < b := by exact_mod_cast ha.trans hab
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 : (n : ℝ) ≤ 2 * b := by exact_mod_cast (by omega : n ≤ 2 * b)
    have h2 : (n : ℝ) ^ (c + 2) ≤ 2 ^ (c + 2) * (b : ℝ) ^ (c + 2) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hn0.le h1 _
    have e : (a : ℝ) ^ (c) / ((a : ℝ) ^ (c + 2) * (b : ℝ) ^ (c + 2)) =
        1 / (b : ℝ) ^ (c + 2) * ((a : ℝ) ^ 2)⁻¹ := by
      rw [pow_add (a : ℝ)]
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hnn : (0 : ℝ) ≤ 2 ^ (c + 2) / (n : ℝ) ^ (c + 2) := by positivity
  rcases le_total m k with h | h
  · rw [min_eq_left h]
    refine (key m k hm h hn).trans (mul_le_mul_of_nonneg_left ?_ hnn)
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h, mul_comm ((m : ℝ) ^ _)]
    refine (key k m hk h (by omega)).trans (mul_le_mul_of_nonneg_left ?_ hnn)
    exact le_add_of_nonneg_left (by positivity)

theorem sum_term_le (c n : ℕ) :
    ∑ m ∈ Ico 1 n, ((min m (n - m) : ℕ) : ℝ) ^ (c) /
        ((m : ℝ) ^ (c + 2) * ((n - m : ℕ) : ℝ) ^ (c + 2)) ≤
      2 ^ (c + 4) / (n : ℝ) ^ (c + 2) := by
  have h1 : ∑ m ∈ Ico 1 n, ((m : ℝ) ^ 2)⁻¹ ≤ 2 := by
    have := sum_Ioo_inv_sq_le (α := ℝ) 0 n
    have e : Ioo 0 n = Ico 1 n := by ext; simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
    rw [e] at this
    simpa using this
  have h2 : ∑ m ∈ Ico 1 n, (((n - m : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
    refine le_of_eq_of_le ?_ h1
    refine sum_nbij' (fun m => n - m) (fun m => n - m) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
      · intro m hm
        have := mem_Ico.1 hm
        first
          | (rw [mem_Ico]; omega)
          | omega
  calc _ ≤ ∑ m ∈ Ico 1 n, 2 ^ (c + 2) / (n : ℝ) ^ (c + 2) *
        (((m : ℝ) ^ 2)⁻¹ + (((n - m : ℕ) : ℝ) ^ 2)⁻¹) := by
        refine sum_le_sum fun m hm => ?_
        have := mem_Ico.1 hm
        exact term_le this.1 (by omega) (by omega)
    _ ≤ 2 ^ (c + 2) / (n : ℝ) ^ (c + 2) * 4 := by
        rw [← mul_sum, sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

variable {Λ : ℝ} {D Δ b : ℕ}

/-- The constant `K = 2 ^ (b D + 4) (ρ (1 + ρ)) ^ D Λ Δ`, where `2 + ρ ≤ 2 ^ b`; the threshold
proved here is `1 / K`. -/
def approxConst (ρ Λ : ℝ) (b D Δ : ℕ) : ℝ := 2 ^ (b * D + 4) * (ρ * (1 + ρ)) ^ D * Λ * Δ

/-- **The number of strands** with `n` errors from a given vertex is at most
`K ^ n / (2 ^ (b D + 4) (ρ (1 + ρ)) ^ D Λ n ^ (b D + 2))`. -/
theorem card_strands_le (hρ : 1 ≤ ρ) (hb : 2 + ρ ≤ 2 ^ b) (hΛ : 1 ≤ Λ)
    (hΔ : ∀ u, ¬ O u → #(edgesAt ends u) ≤ Δ)
    (hball : ∀ u, ¬ O u → ∀ r, 1 ≤ r → (#(ball ends O u r) : ℝ) ≤ Λ * (r : ℝ) ^ D)
    {n : ℕ} (hn : 1 ≤ n) {u : V} (hu : ¬ O u) :
    (#(strands ends O ρ u n) : ℝ) ≤
      approxConst ρ Λ b D Δ ^ n /
        (2 ^ (b * D + 4) * (ρ * (1 + ρ)) ^ D * Λ * (n : ℝ) ^ (b * D + 2)) := by
  classical
  have hΛ0 : 0 < Λ := by linarith
  have hρ0 : 0 ≤ ρ := by linarith
  set R : ℝ := ρ * (1 + ρ) with hR
  have hR1 : 1 ≤ R := by nlinarith
  have hR0 : 0 < R := by linarith
  set K := approxConst ρ Λ b D Δ with hK
  have hK0 : 0 ≤ K := by rw [hK, approxConst]; positivity
  induction n using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    rcases hn.eq_or_lt with rfl | hn2
    · have h1 : (#(strands ends O ρ u 1) : ℝ) ≤ Δ := by
        exact_mod_cast strands_one_card_le.trans (hΔ u hu)
      refine h1.trans (le_of_eq ?_)
      rw [hK, approxConst, ← hR]
      simp only [Nat.cast_one, one_pow, mul_one, pow_one]
      field_simp
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      -- the number of vertices at the end of a jump
      have hreach : ∀ m ∈ Ico 1 n, ∀ q ∈ strands ends O ρ u m,
          (#(ball ends O q.1 (reach ρ m (n - m))) : ℝ) ≤
            Λ * R ^ D * ((min m (n - m) : ℕ) : ℝ) ^ (b * D) := by
        intro m hm q hq
        have hm := mem_Ico.1 hm
        have hs := (mem_filter.1 hq).2.1
        have h1 : 1 ≤ min m (n - m) := by omega
        have h2 : 1 ≤ gpow ρ (min m (n - m)) := one_le_gpow hρ0 h1
        have h3 : 1 ≤ reach ρ m (n - m) := Nat.le_floor (by push_cast; nlinarith)
        refine (hball q.1 hs.not_open.2 _ h3).trans ?_
        rw [mul_assoc, pow_mul, ← mul_pow]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _) hΛ0.le
        exact (Nat.floor_le (by positivity)).trans
          (mul_le_mul_of_nonneg_left (gpow_le_pow hρ0 hb h1) hR0.le)
      have hsub := card_le_card (strands_subset (ends := ends) (O := O) (ρ := ρ) (u := u) hn2)
      have hcard : (#(strands ends O ρ u n) : ℝ) ≤ ∑ m ∈ Ico 1 n, ∑ q ∈ strands ends O ρ u m,
          ∑ y ∈ ball ends O q.1 (reach ρ m (n - m)), (#(strands ends O ρ y (n - m)) : ℝ) := by
        refine (Nat.cast_le.2 hsub).trans ?_
        refine (Nat.cast_le.2 card_biUnion_le).trans ?_
        rw [Nat.cast_sum]
        refine sum_le_sum fun m _ => ?_
        refine (Nat.cast_le.2 card_biUnion_le).trans ?_
        rw [Nat.cast_sum]
        refine sum_le_sum fun q _ => ?_
        refine (Nat.cast_le.2 card_biUnion_le).trans ?_
        rw [Nat.cast_sum]
        exact sum_le_sum fun y _ => Nat.cast_le.2 card_image_le
      refine hcard.trans ?_
      set B : ℝ := 2 ^ (b * D + 4) * R ^ D * Λ with hB
      have hB0 : 0 < B := by positivity
      calc _ ≤ ∑ m ∈ Ico 1 n, K ^ n / B ^ 2 * (Λ * R ^ D) *
            (((min m (n - m) : ℕ) : ℝ) ^ (b * D) /
              ((m : ℝ) ^ (b * D + 2) * ((n - m : ℕ) : ℝ) ^ (b * D + 2))) := by
            refine sum_le_sum fun m hm => ?_
            have hm' := mem_Ico.1 hm
            have hk0 : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - m)
            have hm0 : (0 : ℝ) < m := by exact_mod_cast hm'.1
            set G : ℝ := K ^ (n - m) / (B * ((n - m : ℕ) : ℝ) ^ (b * D + 2)) with hG
            have hG0 : 0 ≤ G := by positivity
            calc _ ≤ ∑ q ∈ strands ends O ρ u m,
                  Λ * R ^ D * ((min m (n - m) : ℕ) : ℝ) ^ (b * D) * G := by
                  refine sum_le_sum fun q hq => ?_
                  calc _ ≤ ∑ y ∈ ball ends O q.1 (reach ρ m (n - m)), G := by
                        refine sum_le_sum fun y hy => ?_
                        obtain ⟨l, hl, -⟩ := (mem_filter.1 hy).2
                        exact ih (n - m) (by omega) (by omega) hl.reverse.left
                    _ = #(ball ends O q.1 (reach ρ m (n - m))) * G := by
                        rw [sum_const, nsmul_eq_mul]
                    _ ≤ _ := mul_le_mul_of_nonneg_right (hreach m hm q hq) hG0
              _ = #(strands ends O ρ u m) *
                  (Λ * R ^ D * ((min m (n - m) : ℕ) : ℝ) ^ (b * D) * G) := by
                  rw [sum_const, nsmul_eq_mul]
              _ ≤ K ^ m / (B * (m : ℝ) ^ (b * D + 2)) *
                  (Λ * R ^ D * ((min m (n - m) : ℕ) : ℝ) ^ (b * D) * G) :=
                  mul_le_mul_of_nonneg_right (ih m hm'.2 hm'.1 hu) (by positivity)
              _ = _ := by
                  have : K ^ n = K ^ m * K ^ (n - m) := by rw [← pow_add]; congr 1; omega
                  rw [hG, this]
                  field_simp
        _ ≤ K ^ n / B ^ 2 * (Λ * R ^ D) * (2 ^ (b * D + 4) / (n : ℝ) ^ (b * D + 2)) := by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_term_le (b * D) n) (by positivity)
        _ = K ^ n / (B * (n : ℝ) ^ (b * D + 2)) := by
            have : B = Λ * R ^ D * 2 ^ (b * D + 4) := by rw [hB]; ring
            field_simp
            rw [this]
            ring

end Counting

/-! ### Probabilities -/

section Probability

variable {ends O ρ} {Λ : ℝ} {D Δ b : ℕ} {w : Finset E → ℝ} {p : ℝ}

theorem approxConst_nonneg (hρ : 1 ≤ ρ) (hΛ : 1 ≤ Λ) : 0 ≤ approxConst ρ Λ b D Δ := by
  unfold approxConst; positivity

/-- The constant `K = 2 ^ (3 D + 4) Λ Δ` of the greedy decoder. -/
def rateConst (Λ : ℝ) (D Δ : ℕ) : ℝ := 2 ^ (3 * D + 4) * Λ * Δ

theorem approxConst_one : approxConst 1 Λ 2 D Δ = rateConst Λ D Δ := by
  unfold approxConst rateConst
  rw [show (1 : ℝ) * (1 + 1) = 2 by norm_num, ← pow_add]
  congr 3
  ring

theorem rateConst_nonneg (hΛ : 1 ≤ Λ) : 0 ≤ rateConst Λ D Δ := by
  unfold rateConst; positivity

open Classical in
/-- **Union bound over strands.** The probability that the faults contain the errors of a strand
with at least `n₀` errors. -/
theorem prob_exists_strand_le (hρ : 1 ≤ ρ) (hb : 2 + ρ ≤ 2 ^ b) (hΛ : 1 ≤ Λ)
    (hΔ : ∀ u, ¬ O u → #(edgesAt ends u) ≤ Δ)
    (hball : ∀ u, ¬ O u → ∀ r, 1 ≤ r → (#(ball ends O u r) : ℝ) ≤ Λ * (r : ℝ) ^ D)
    (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : approxConst ρ Λ b D Δ * p < 1)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    ∑ Φ with ∃ a b T, Strand ends O ρ a b T ∧ T ⊆ Φ ∧ n₀ ≤ #T, w Φ ≤
      Fintype.card V * (approxConst ρ Λ b D Δ * p) ^ n₀ / (1 - approxConst ρ Λ b D Δ * p) := by
  set K := approxConst ρ Λ b D Δ with hK
  have hK0 : 0 ≤ K := approxConst_nonneg hρ hΛ
  have hr0 : 0 ≤ K * p := mul_nonneg hK0 hp0
  let 𝒮 : Finset (Finset E) := univ.biUnion fun u : V =>
    (Ico n₀ (Fintype.card E + 1)).biUnion fun n => (strands ends O ρ u n).image Prod.snd
  have h1 := h.sum_le_sum_of_exists_subset
    (fun Φ => ∃ a b T, Strand ends O ρ a b T ∧ T ⊆ Φ ∧ n₀ ≤ #T) 𝒮 (by
      rintro Φ ⟨a, b, T, hs, hT, hn⟩
      refine ⟨T, ?_, hT⟩
      simp only [𝒮, mem_biUnion, mem_image, mem_univ, true_and]
      exact ⟨a, #T, mem_Ico.2 ⟨hn, Nat.lt_succ_of_le (card_le_univ T)⟩, (b, T),
        mem_filter.2 ⟨mem_univ _, hs, rfl⟩, rfl⟩)
  refine h1.trans ?_
  have hnn : ∀ T : Finset E, 0 ≤ ∏ _l ∈ T, p := fun T => prod_nonneg fun _ _ => hp0
  have h2 : ∀ (u : V), ∀ n ∈ Ico n₀ (Fintype.card E + 1),
      ∑ T ∈ (strands ends O ρ u n).image Prod.snd, ∏ _l ∈ T, p ≤ (K * p) ^ n := by
    intro u n hn
    have hn1 : 1 ≤ n := hn₀.trans (mem_Ico.1 hn).1
    have e : ∀ T ∈ (strands ends O ρ u n).image Prod.snd, ∏ _l ∈ T, p = p ^ n := by
      intro T hT
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hT
      rw [prod_const, (mem_filter.1 hq).2.2]
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp0 n)
    refine (Nat.cast_le.2 card_image_le).trans ?_
    by_cases hu : O u
    · have : strands ends O ρ u n = ∅ := by
        refine filter_eq_empty_iff.2 fun q _ hq => hq.1.not_open.1 hu
      rw [this]
      simpa using pow_nonneg hK0 n
    · refine (card_strands_le hρ hb hΛ hΔ hball hn1 hu).trans (div_le_self (pow_nonneg hK0 n) ?_)
      have a0 : (1 : ℝ) ≤ (ρ * (1 + ρ)) ^ D := one_le_pow₀ (by nlinarith)
      have a1 : (1 : ℝ) ≤ 2 ^ (b * D + 4) := one_le_pow₀ (by norm_num)
      have a2 : (1 : ℝ) ≤ (n : ℝ) ^ (b * D + 2) := one_le_pow₀ (by exact_mod_cast hn1)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le a1 a0) hΛ) a2
  have h3 : ∑ n ∈ Ico n₀ (Fintype.card E + 1), (K * p) ^ n ≤ (K * p) ^ n₀ / (1 - K * p) := by
    have hs := summable_geometric_of_lt_one hr0 hp
    calc _ = ∑ i ∈ range (Fintype.card E + 1 - n₀), (K * p) ^ n₀ * (K * p) ^ i := by
          rw [sum_Ico_eq_sum_range]
          exact sum_congr rfl fun i _ => pow_add _ _ _
      _ ≤ (K * p) ^ n₀ * (1 - K * p)⁻¹ := by
          rw [← mul_sum, ← tsum_geometric_of_lt_one hr0 hp]
          exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun i _ => pow_nonneg hr0 i)
            (pow_nonneg hr0 _)
      _ = _ := (div_eq_mul_inv _ _).symm
  calc _ ≤ ∑ u : V, ∑ n ∈ Ico n₀ (Fintype.card E + 1),
        ∑ T ∈ (strands ends O ρ u n).image Prod.snd, ∏ _l ∈ T, p := by
        refine (sum_biUnion_le_sum_of_nonneg _ _ _ hnn).trans (sum_le_sum fun u _ => ?_)
        exact sum_biUnion_le_sum_of_nonneg _ _ _ hnn
    _ ≤ ∑ _u : V, (K * p) ^ n₀ / (1 - K * p) :=
        sum_le_sum fun u _ => (sum_le_sum (h2 u)).trans h3
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_div_assoc]

theorem pow_ceil_le {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx : 0 < x) : r ^ ⌈x⌉₊ ≤ r ^ x := by
  rcases hr0.eq_or_lt with rfl | hr
  · rw [Real.zero_rpow hx.ne', zero_pow (Nat.ceil_pos.2 hx).ne']
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (Nat.le_ceil x)

variable [DecidableEq V] [DecidablePred O]

variable (ends O) in
/-- The greedy decoder can **fail** on the fault set `Φ`: for some error with support in `Φ`, some
run ends with a residual error outside `S`. -/
def Fails (S : Submodule F2 (E → F2)) (Φ : Finset E) : Prop :=
  ∃ z C, univ.filter (z · ≠ 0) ⊆ Φ ∧ Decodes ends O z C ∧ z + C ∉ S

variable (ends O) in
/-- For some error with support in the fault set `Φ`, some run of the greedy decoder adds a walk
with more than `t` edges to the correction. -/
def LongJump (t : ℕ) (Φ : Finset E) : Prop :=
  ∃ z A C x y l, univ.filter (z · ≠ 0) ⊆ Φ ∧ Run ends O (defects ends O z, 0) (A, C) ∧
    IsCand ends O A x y l ∧ (∀ x' y' l', IsCand ends O A x' y' l' → l.length ≤ l'.length) ∧
    t < l.length

theorem Fails.mono {S : Submodule F2 (E → F2)} {Φ Ψ : Finset E} (h : Fails ends O S Φ)
    (hΦ : Φ ⊆ Ψ) : Fails ends O S Ψ := by
  obtain ⟨z, C, h1, h2, h3⟩ := h
  exact ⟨z, C, h1.trans hΦ, h2, h3⟩

open Classical in
/-- **The exponent `log_3 2` cannot be improved.** Let `d` be the least weight of a relative cycle
outside `S`, and let there be no open vertex or all closed walks be trivial. Under independent
noise of rate `p`, the greedy decoder fails, on some error inside the set of faults, with
probability at least `p ^ (3 (d/2) ^ log_3 2)`. -/
theorem prob_greedy_fail_ge {S : Submodule F2 (E → F2)} {d : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    {w : E → F2} (hw : relBd ends O w = 0) (hwd : #(univ.filter (w · ≠ 0)) = d) (hwS : w ∉ S)
    (hcl : (∀ x, ¬ O x) ∨ ∀ u l, ¬ O u → Walk ends u u l → vec l ∈ S)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    p ^ (3 * ((d : ℝ) / 2) ^ Real.logb 3 2) ≤
      ∑ Φ with Fails ends O S Φ, faultWeight (fun _ => p) Φ := by
  obtain ⟨z, hz, hfail⟩ := exists_error_forall_fail hd hw hwd hwS hcl
  obtain ⟨C, hC⟩ := exists_decodes (ends := ends) (O := O) z
  have h1 : Fails ends O S (univ.filter (z · ≠ 0)) := ⟨z, C, Subset.rfl, hC, hfail C hC⟩
  calc p ^ (3 * ((d : ℝ) / 2) ^ Real.logb 3 2) ≤ p ^ #(univ.filter (z · ≠ 0)) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hp0 hp1 hz
    _ = ∑ Φ with univ.filter (z · ≠ 0) ⊆ Φ, faultWeight (fun _ => p) Φ := by
        rw [sum_faultWeight_superset, prod_const]
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ =>
          faultWeight_nonneg (fun _ => hp0.le) (fun _ => hp1) Φ
        exact mem_filter.2 ⟨mem_univ _, h1.mono (mem_filter.1 hΦ).2⟩

theorem logb_three_two_pos : 0 < Real.logb 3 2 := Real.logb_pos (by norm_num) (by norm_num)

omit [DecidableEq V] [DecidablePred O] in
open Classical in
/-- If an event forces a strand with `x ≤ c n ^ log_2 (2 + ρ)`, it has probability at most
`|V| (K p) ^ ((x/c) ^ log_(2 + ρ) 2) / (1 - K p)`. -/
theorem prob_le_of_strand' (hρ : 1 ≤ ρ) (hb : 2 + ρ ≤ 2 ^ b) (hΛ : 1 ≤ Λ)
    (hΔ : ∀ u, ¬ O u → #(edgesAt ends u) ≤ Δ)
    (hball : ∀ u, ¬ O u → ∀ r, 1 ≤ r → (#(ball ends O u r) : ℝ) ≤ Λ * (r : ℝ) ^ D)
    (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : approxConst ρ Λ b D Δ * p < 1)
    {Ev : Finset E → Prop} {x c : ℝ} (hx : 0 < x) (hc : 0 < c)
    (hEv : ∀ Φ, Ev Φ → ∃ a b T, Strand ends O ρ a b T ∧ T ⊆ Φ ∧ x ≤ c * gpow ρ #T) :
    ∑ Φ with Ev Φ, w Φ ≤ Fintype.card V *
      (approxConst ρ Λ b D Δ * p) ^ ((x / c) ^ Real.logb (2 + ρ) 2) /
        (1 - approxConst ρ Λ b D Δ * p) := by
  have hr0 : 0 ≤ approxConst ρ Λ b D Δ * p := mul_nonneg (approxConst_nonneg hρ hΛ) hp0
  have hy : 0 < (x / c) ^ Real.logb (2 + ρ) 2 := Real.rpow_pos_of_pos (by positivity) _
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ)
    ((prob_exists_strand_le hρ hb hΛ hΔ hball h hp0 hp (Nat.ceil_pos.2 hy)).trans ?_)
  · obtain ⟨a, b, T, hs, hT, hle⟩ := hEv Φ (mem_filter.1 hΦ).2
    refine mem_filter.2 ⟨mem_univ _, a, b, T, hs, hT, Nat.ceil_le.2 ?_⟩
    exact rpow_le_of_le_gpow' (by linarith) (by positivity) (by rw [div_le_iff₀ hc]; linarith)
  · refine div_le_div_of_nonneg_right ?_ (by linarith)
    exact mul_le_mul_of_nonneg_left (pow_ceil_le hr0 hp.le hy) (Nat.cast_nonneg _)

omit [DecidableEq V] [DecidablePred O] in
open Classical in
/-- The case `ρ = 1`. -/
theorem prob_le_of_strand (hΛ : 1 ≤ Λ) (hΔ : ∀ u, ¬ O u → #(edgesAt ends u) ≤ Δ)
    (hball : ∀ u, ¬ O u → ∀ r, 1 ≤ r → (#(ball ends O u r) : ℝ) ≤ Λ * (r : ℝ) ^ D)
    (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : rateConst Λ D Δ * p < 1)
    {Ev : Finset E → Prop} {x c : ℝ} (hx : 0 < x) (hc : 0 < c)
    (hEv : ∀ Φ, Ev Φ → ∃ a b T, Strand ends O 1 a b T ∧ T ⊆ Φ ∧ x ≤ c * gpow 1 #T) :
    ∑ Φ with Ev Φ, w Φ ≤ Fintype.card V *
      (rateConst Λ D Δ * p) ^ ((x / c) ^ Real.logb 3 2) / (1 - rateConst Λ D Δ * p) := by
  have hp' : approxConst 1 Λ 2 D Δ * p < 1 := by rwa [approxConst_one]
  have hb : (2 : ℝ) + 1 ≤ 2 ^ 2 := by norm_num
  have key := prob_le_of_strand' (ends := ends) (O := O) (ρ := 1) (Λ := Λ) (D := D) (Δ := Δ)
    (b := 2) (w := w) (p := p) (Ev := Ev) (x := x) (c := c) (le_refl 1) hb hΛ hΔ hball h hp0 hp'
    hx hc hEv
  have e : (2 : ℝ) + 1 = 3 := by norm_num
  rw [approxConst_one, e] at key
  exact key

variable (ends O ρ) in
/-- A decoder that matches within a factor `ρ` of the least distance can **fail** on the fault set
`Φ`: for some error with support in `Φ`, some run ends with a residual error outside `S`. -/
def ApproxFails (S : Submodule F2 (E → F2)) (Φ : Finset E) : Prop :=
  ∃ z C, univ.filter (z · ≠ 0) ⊆ Φ ∧ ApproxDecodes ends O ρ z C ∧ z + C ∉ S

open Classical in
/-- **Threshold theorem for matching within a factor `ρ ≥ 1` of the least distance.** Let every
relative cycle of weight less than `d ≥ 2` be a stabilizer, and let the degree and growth of the
detector graph be bounded by `Δ` and `Λ r ^ D` as for the greedy decoder. Let `2 + ρ ≤ 2 ^ b` and
`K = 2 ^ (b D + 4) (ρ (1 + ρ)) ^ D Λ Δ`. Under local stochastic noise of rate `p` with `K p < 1`,
the probability that for some error in the fault set some choices make the decoder fail is at most
`|V| (K p) ^ ((d / (1 + ρ) ^ 2) ^ log_(2 + ρ) 2) / (1 - K p)`. -/
theorem prob_approx_fail_le (hρ : 1 ≤ ρ) (hb : 2 + ρ ≤ 2 ^ b) {S : Submodule F2 (E → F2)} {d : ℕ}
    (hd2 : 2 ≤ d) (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hΛ : 1 ≤ Λ) (hΔ : ∀ u, ¬ O u → #(edgesAt ends u) ≤ Δ)
    (hball : ∀ u, ¬ O u → ∀ r, 1 ≤ r → (#(ball ends O u r) : ℝ) ≤ Λ * (r : ℝ) ^ D)
    (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : approxConst ρ Λ b D Δ * p < 1) :
    ∑ Φ with ApproxFails ends O ρ S Φ, w Φ ≤
      Fintype.card V *
        (approxConst ρ Λ b D Δ * p) ^ (((d : ℝ) / (1 + ρ) ^ 2) ^ Real.logb (2 + ρ) 2) /
          (1 - approxConst ρ Λ b D Δ * p) := by
  refine prob_le_of_strand' hρ hb hΛ hΔ hball h hp0 hp (by exact_mod_cast (by omega : 0 < d))
    (by positivity) ?_
  rintro Φ ⟨z, C, hz, hdec, hfail⟩
  obtain ⟨a, b, T, hs, hT, h1, -⟩ :=
    exists_strand_of_approx_fail (by linarith) hd2 hd hdec hfail
  exact ⟨a, b, T, hs, hT.trans hz, h1⟩

open Classical in
/-- **Threshold theorem for the greedy decoder with the exponent `log_3 2`.** Let every relative
cycle of weight less than `d ≥ 2` be a stabilizer, let at most `Δ` edges meet at a vertex that is
not open, and at most `Λ r ^ D` vertices be within distance `r ≥ 1` of it. Under local stochastic
noise of rate `p` with `K p < 1`, where `K = 2 ^ (3 D + 4) Λ Δ`, the greedy decoder fails with
probability at most `|V| (K p) ^ ((d/4) ^ log_3 2) / (1 - K p)`.

Yoshida, Lake and Yamasaki, arXiv:2602.20238, Theorem 3, have `Ω(d ^ η)` with an unspecified
`η > 0` in place of `(d/4) ^ log_3 2`. -/
theorem prob_greedy_fail_le {S : Submodule F2 (E → F2)} {d : ℕ} (hd2 : 2 ≤ d)
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S) (hΛ : 1 ≤ Λ)
    (hΔ : ∀ u, ¬ O u → #(edgesAt ends u) ≤ Δ)
    (hball : ∀ u, ¬ O u → ∀ r, 1 ≤ r → (#(ball ends O u r) : ℝ) ≤ Λ * (r : ℝ) ^ D)
    (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : rateConst Λ D Δ * p < 1) :
    ∑ Φ with Fails ends O S Φ, w Φ ≤ Fintype.card V *
      (rateConst Λ D Δ * p) ^ (((d : ℝ) / 4) ^ Real.logb 3 2) / (1 - rateConst Λ D Δ * p) := by
  refine prob_le_of_strand hΛ hΔ hball h hp0 hp (by exact_mod_cast (by omega : 0 < d))
    (by norm_num) ?_
  rintro Φ ⟨z, C, hz, hdec, hfail⟩
  obtain ⟨a, b, T, hs, hT, h1, -⟩ := exists_strand_of_fail hd2 hd hdec hfail
  exact ⟨a, b, T, hs, hT.trans hz, h1⟩

open Classical in
/-- **The same without boundary**, with `(d/2) ^ log_3 2` in the exponent. -/
theorem prob_greedy_fail_le_closed (hO : ∀ v, ¬ O v) {S : Submodule F2 (E → F2)} {d : ℕ}
    (hd2 : 2 ≤ d) (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hΛ : 1 ≤ Λ) (hΔ : ∀ u, #(edgesAt ends u) ≤ Δ)
    (hball : ∀ u, ∀ r, 1 ≤ r → (#(ball ends O u r) : ℝ) ≤ Λ * (r : ℝ) ^ D)
    (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : rateConst Λ D Δ * p < 1) :
    ∑ Φ with Fails ends O S Φ, w Φ ≤ Fintype.card V *
      (rateConst Λ D Δ * p) ^ (((d : ℝ) / 2) ^ Real.logb 3 2) / (1 - rateConst Λ D Δ * p) := by
  refine prob_le_of_strand hΛ (fun u _ => hΔ u) (fun u _ => hball u) h hp0 hp
    (by exact_mod_cast (by omega : 0 < d)) (by norm_num) ?_
  rintro Φ ⟨z, C, hz, hdec, hfail⟩
  obtain ⟨a, b, T, hs, hT, -, h1⟩ := exists_strand_of_fail hd2 hd hdec hfail
  exact ⟨a, b, T, hs, hT.trans hz, h1 hO⟩

open Classical in
/-- **Matching distances have a stretched exponential tail**: the probability that greedy ever
matches at a distance more than `t` is at most `|V| (K p) ^ ((t/2) ^ log_3 2) / (1 - K p)`. -/
theorem prob_greedy_jump_le (hΛ : 1 ≤ Λ) (hΔ : ∀ u, ¬ O u → #(edgesAt ends u) ≤ Δ)
    (hball : ∀ u, ¬ O u → ∀ r, 1 ≤ r → (#(ball ends O u r) : ℝ) ≤ Λ * (r : ℝ) ^ D)
    (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : rateConst Λ D Δ * p < 1)
    {t : ℕ} (ht : 1 ≤ t) :
    ∑ Φ with LongJump ends O t Φ, w Φ ≤ Fintype.card V *
      (rateConst Λ D Δ * p) ^ (((t : ℝ) / 2) ^ Real.logb 3 2) / (1 - rateConst Λ D Δ * p) := by
  refine prob_le_of_strand hΛ hΔ hball h hp0 hp (by exact_mod_cast ht) (by norm_num) ?_
  rintro Φ ⟨z, A, C, x, y, l, hz, hrun, hcand, hmin, hl⟩
  obtain ⟨a, b, T, hs, hT, h1⟩ := exists_strand_of_jump hrun hcand hmin
  exact ⟨a, b, T, hs, hT.trans hz, le_trans (Nat.cast_le.2 hl.le) h1⟩

open Classical in
/-- **All matching distances are `O((log n) ^ log_2 3)` with high probability**: greedy matches at
a distance more than `t` with probability at most `δ` as soon as
`t ≥ 2 (log (|V| / ((1 - K p) δ)) / log (1 / (K p))) ^ log_2 3`. -/
theorem prob_greedy_jump_le_of_log (hΛ : 1 ≤ Λ) (hΔ : ∀ u, ¬ O u → #(edgesAt ends u) ≤ Δ)
    (hball : ∀ u, ¬ O u → ∀ r, 1 ≤ r → (#(ball ends O u r) : ℝ) ≤ Λ * (r : ℝ) ^ D)
    (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 < rateConst Λ D Δ * p)
    (hp : rateConst Λ D Δ * p < 1) {t : ℕ} (ht : 1 ≤ t) {δ : ℝ} (hδ : 0 < δ) [Nonempty V]
    (hL : 0 ≤ Real.log (Fintype.card V / ((1 - rateConst Λ D Δ * p) * δ)))
    (htL : 2 * (Real.log (Fintype.card V / ((1 - rateConst Λ D Δ * p) * δ)) /
      Real.log (1 / (rateConst Λ D Δ * p))) ^ Real.logb 2 3 ≤ t) :
    ∑ Φ with LongJump ends O t Φ, w Φ ≤ δ := by
  have hp1 : 0 ≤ p := by
    by_contra hneg
    exact absurd hp0 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (rateConst_nonneg hΛ)
      (not_le.1 hneg).le))
  refine (prob_greedy_jump_le hΛ hΔ hball h hp1 hp ht).trans ?_
  set r := rateConst Λ D Δ * p
  have hr1 : 0 < 1 - r := by linarith
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hlog : 0 < Real.log (1 / r) := Real.log_pos (by rw [lt_div_iff₀ hp0]; linarith)
  set M := Real.log (Fintype.card V / ((1 - r) * δ))
  have h1 : M / Real.log (1 / r) ≤ ((t : ℝ) / 2) ^ Real.logb 3 2 := by
    have h0 : 0 ≤ M / Real.log (1 / r) := div_nonneg hL hlog.le
    have := Real.rpow_le_rpow (by positivity)
      (show (M / Real.log (1 / r)) ^ Real.logb 2 3 ≤ (t : ℝ) / 2 by linarith)
      logb_three_two_pos.le
    rwa [← Real.rpow_mul h0, Real.logb, Real.logb, div_mul_div_comm, mul_comm (Real.log 3),
      div_self (by positivity), Real.rpow_one] at this
  have h2 : r ^ (((t : ℝ) / 2) ^ Real.logb 3 2) ≤ (1 - r) * δ / Fintype.card V := by
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hp0 _) (by positivity), Real.log_rpow hp0]
    have e1 : Real.log ((1 - r) * δ / Fintype.card V) = -M := by
      rw [← Real.log_inv, inv_div]
    have e2 : Real.log r = -Real.log (1 / r) := by rw [one_div, Real.log_inv, neg_neg]
    rw [e1, e2]
    rw [div_le_iff₀ hlog] at h1
    linarith
  rw [div_le_iff₀ hr1]
  calc _ ≤ (Fintype.card V : ℝ) * ((1 - r) * δ / Fintype.card V) :=
        mul_le_mul_of_nonneg_left h2 hV.le
    _ = δ * (1 - r) := by field_simp

end Probability

end GreedyMatching
