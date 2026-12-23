/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.LinkRates

/-!
# The threshold theorem for Fowler's circuit

Fowler (`1206.0800v2`) proves that the surface code with minimum-weight matching has a threshold
under circuit-level noise. His Theorem 1 assumes a bound for the probability of every line of the
matching graph. Here the theorem is proved for the circuit of his Fig. 1, for every distance
`d = m + 1 ≥ 2` and every number `T + 1` of rounds, with no assumption on the lines: the lines and
their rates come from the circuit (`Links.lean`, `LinkRates.lean`).

A minimum-cost matching decoder, where the cost of a line is `-log` of the bound for its rate, fails
to preserve the logical `Z` operator of a memory experiment with probability at most

  `5 (T + 2) d √(p / p₀) ^ d / (1 - √(p / p₀))`,

* with `p₀ = 1/980 > 10⁻³` for the printed circuit with eight steps in a round
  (`eightStep_logicalFail_le`);
* with `p₀ = 1/760 > 1.3 · 10⁻³` for the circuit with six steps in a round, in which the ancillas of
  the `X`-checks are prepared and measured in the `X` basis (`sixStep_logicalFail_le`). It is the
  printed circuit with noise-free steps 1 and 6.

The noise is circuit-level depolarizing noise (`FT/Noise/TimedDepolarizing.lean`): state
preparation, waiting, gates and measurements all fail with probability `p`.

The theorem covers the detectors of the `Z`-checks, that is `X` errors. The outcomes of the
`X`-checks are not used by the decoder.

## Main definitions

* `directions`: the twelve directions of the lines; `dirRate p h`: the bound for their rates.
* `IsMatchingDecoder`: decoders of least cost.
-/

open Finset Matrix

namespace FowlerCircuit

variable {m T : ℕ}

/-- One of each two opposite directions of the lines `(t, X, Y)` of the matching graph. -/
def positiveDirections : Finset (ℤ × ℤ × ℤ) :=
  {(0, 1, 0), (1, 0, 0), (0, 0, 1), (1, 0, 1), (1, -1, 1), (1, 1, 0)}

/-- The directions of the lines of the matching graph. -/
def directions : Finset (ℤ × ℤ × ℤ) :=
  positiveDirections ∪ positiveDirections.image Neg.neg

/-- The bound for the rate of a line, as a function of its direction. -/
noncomputable def dirRate (p h : ℝ) (x : ℤ × ℤ × ℤ) : ℝ :=
  if x = (0, 1, 0) ∨ x = -(0, 1, 0) ∨ x = (1, 0, 0) ∨ x = -(1, 0, 0) then (52 * p + 20 * h) / 15
  else if x = (0, 0, 1) ∨ x = -(0, 0, 1) then (28 * p + 20 * h) / 15
  else if x = (1, 0, 1) ∨ x = -(1, 0, 1) then 16 * p / 15
  else 8 * p / 15

theorem dirRate_space (p h : ℝ) : dirRate p h (0, 1, 0) = (52 * p + 20 * h) / 15 :=
  ite_eq_left (by decide)

theorem dirRate_time (p h : ℝ) : dirRate p h (1, 0, 0) = (52 * p + 20 * h) / 15 :=
  ite_eq_left (by decide)

theorem dirRate_row (p h : ℝ) : dirRate p h (0, 0, 1) = (28 * p + 20 * h) / 15 :=
  (ite_eq_right (by decide)).trans (ite_eq_left (by decide))

theorem dirRate_rowDiag (p h : ℝ) : dirRate p h (1, 0, 1) = 16 * p / 15 :=
  (ite_eq_right (by decide)).trans ((ite_eq_right (by decide)).trans (ite_eq_left (by decide)))

theorem dirRate_antiDiag (p h : ℝ) : dirRate p h (1, -1, 1) = 8 * p / 15 :=
  (ite_eq_right (by decide)).trans ((ite_eq_right (by decide)).trans (ite_eq_right (by decide)))

theorem dirRate_spaceDiag (p h : ℝ) : dirRate p h (1, 1, 0) = 8 * p / 15 :=
  (ite_eq_right (by decide)).trans ((ite_eq_right (by decide)).trans (ite_eq_right (by decide)))

theorem dirRate_neg (p h : ℝ) (x : ℤ × ℤ × ℤ) : dirRate p h (-x) = dirRate p h x := by
  unfold dirRate
  simp only [neg_eq_iff_eq_neg, neg_neg, or_comm, or_left_comm]

theorem neg_mem_directions : ∀ x ∈ directions, -x ∈ directions := by decide

/-- Sums over the directions. -/
theorem sum_directions (f : ℤ × ℤ × ℤ → ℝ) (hf : ∀ x, f (-x) = f x) :
    ∑ x ∈ directions, f x = 2 * (f (0, 1, 0) + f (1, 0, 0) + f (0, 0, 1) + f (1, 0, 1) +
      f (1, -1, 1) + f (1, 1, 0)) := by
  rw [directions, sum_union (by decide), sum_image fun x _ y _ h => neg_injective h]
  simp only [hf]
  rw [← two_mul]
  congr 1
  simp only [positiveDirections]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  ring

/-- **Every line has one of the twelve directions.** -/
theorem sub_mem_directions {μ : (circuit m T).Mech} {u v : ℤ × ℤ × ℤ}
    (h : (matchingGraph m T).lab μ = some s(u, v)) : v - u ∈ directions := by
  obtain ⟨⟨n, q⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  have key : ∀ a b : ℤ × ℤ × ℤ, b - a ∈ directions → s(a, b) = s(u, v) → v - u ∈ directions := by
    intro a b hab he
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact neg_sub b a ▸ neg_mem_directions _ hab
  cases q with
  | h X Y =>
    refine key _ _ ?_ (link_h_eq_some.1 h).2
    rcases (by omega : (n + 4) / 8 = (n + 3) / 8 ∨ (n + 4) / 8 = (n + 3) / 8 + 1) with h | h <;>
      simp [h, directions, positiveDirections]
  | v i Y =>
    refine key _ _ ?_ (link_v_eq_some.1 h).2
    rcases (by omega : (n + 5) / 8 = (n + 2) / 8 ∨ (n + 5) / 8 = (n + 2) / 8 + 1) with h | h <;>
      simp [h, directions, positiveDirections]
  | za r i Y =>
    exact key _ _ (by simp [directions, positiveDirections, Prod.ext_iff]) (link_za_eq_some.1 h).2
  | xa r X Y =>
    rcases link_xa_eq_some.1 h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
      exact key _ _ (by simp [directions, positiveDirections]) h

theorem boundaryFactor_eq (κ : ℝ) (u v : ℤ × ℤ × ℤ) :
    (matchingGraph m T).boundaryFactor κ s(u, v) =
      if (u.2.1 = 0 ∨ u.2.1 = m + 1) ∨ v.2.1 = 0 ∨ v.2.1 = m + 1 then κ else 1 := by
  classical
  unfold MatchingGraph.boundaryFactor
  congr 1
  simp [matchingGraph, boundaryA, boundaryB]

/-- **The rate of every line** is at most the bound for its direction, times two at the boundary. -/
theorem linkRate_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hm : 1 ≤ m) (u : ℤ × ℤ × ℤ) :
    ∀ x ∈ directions, linkRate (matchingGraph m T).lab
      ((circuit m T).faultRate (strength p h)) s(u, u + x) ≤
        (matchingGraph m T).boundaryFactor 2 s(u, u + x) * dirRate p h x := by
  have hpos : ∀ u : ℤ × ℤ × ℤ, ∀ x ∈ positiveDirections, rate m T p h s(u, u + x) ≤
      (matchingGraph m T).boundaryFactor 2 s(u, u + x) * dirRate p h x := by
    rintro ⟨t, X, Y⟩ x hx
    have h1 : ∀ {c : Prop} [Decidable c] {a : ℝ}, 0 ≤ a → a ≤ (if c then 2 else 1) * a := by
      intro c _ a ha
      split_ifs <;> linarith
    have hiff : ∀ {c c' : Prop} [Decidable c] [Decidable c'] {a : ℝ}, (c → c') → 0 ≤ a →
        (if c then (2 : ℝ) else 1) * a ≤ (if c' then 2 else 1) * a := by
      intro c c' _ _ a h ha
      split_ifs <;> first | linarith | (exfalso; tauto)
    rw [boundaryFactor_eq]
    simp only [positiveDirections, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Prod.mk_add_mk, add_zero, ← sub_eq_add_neg, dirRate_space, dirRate_time,
        dirRate_row, dirRate_rowDiag, dirRate_antiDiag, dirRate_spaceDiag]
    · exact (rate_space_le hp hh hm t X Y).trans (hiff (by omega) (by positivity))
    · exact (rate_time_le hp hh hm t X Y).trans (h1 (by positivity))
    · exact (rate_row_le hp hh t X Y).trans (h1 (by positivity))
    · exact (rate_rowDiag_le hp hh t X Y).trans (h1 (by positivity))
    · exact (rate_antiDiag_le hp hh t X Y).trans (hiff (by omega) (by positivity))
    · exact (rate_spaceDiag_le hp hh t X Y).trans (hiff (by omega) (by positivity))
  intro x hx
  rcases mem_union.1 hx with hx | hx
  · exact hpos u x hx
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    have := hpos (u + -y) y hy
    rw [neg_add_cancel_right, Sym2.eq_swap] at this
    rwa [dirRate_neg]

/-- **A matching decoder**: the correction has the right syndrome and the least cost, where the cost
of a line of direction `x` is `-log (dirRate p h x)`. -/
def IsMatchingDecoder (p h : ℝ) (dec : Decoder (problem m T)) : Prop :=
  dec.IsMinCost ((matchingGraph m T).linkCost (dirRate p h) (dirRate_neg p h))

/-- Matching decoders exist. -/
theorem exists_isMatchingDecoder (p h : ℝ) :
    ∃ dec : Decoder (problem m T), IsMatchingDecoder p h dec :=
  ⟨_, (problem m T).isMinCost_minCostDecoder _⟩

/-- The probability that the correction of the decoder leaves an error that flips the logical
`Z` operator, for noise of strength `h` in the steps with Hadamard gates and `p` in the others. -/
noncomputable def logicalFail (p h : ℝ) (dec : Decoder (problem m T)) : ℝ :=
  ∑ Φ with (problem m T).L *ᵥ (F2.indicator Φ +
    dec.decode ((problem m T).H *ᵥ F2.indicator Φ)) ≠ 0,
    (circuit m T).depolWeight (strength p h) Φ

/-- The vertices of the boundary `X = 0`. -/
def startVertices (m T : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (range (T + 2) ×ˢ range (m + 1)).image fun a => ((a.1 : ℤ), 0, (a.2 : ℤ))

theorem card_startVertices_le : (startVertices m T).card ≤ (T + 2) * (m + 1) :=
  card_image_le.trans (by simp)

/-- **The failure probability under a summability condition.** Let `ρ` satisfy
`∑ x, 2 √(ε x) / (ρ + 2 √(ε x)) ≤ 1`, where `x` ranges over the directions and `ε x` is the
bound for the rate of the lines of direction `x`. Then the failure probability decays like `ρ ^ m`. -/
theorem logicalFail_le_of_sum_le {p h : ℝ} (hp : 0 < p) (hp1 : p ≤ 1 / 100) (hh : 0 ≤ h)
    (hh1 : h ≤ 1 / 100) (hm : 1 ≤ m) {dec : Decoder (problem m T)}
    (hdec : IsMatchingDecoder p h dec) {ρ K : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsum : ∑ x ∈ directions, 2 * √(dirRate p h x) / (ρ + 2 * √(dirRate p h x)) ≤ 1)
    (hK : ∀ x ∈ directions, ρ + 2 * √(dirRate p h x) ≤ K) :
    logicalFail p h dec ≤ ((T + 2) * (m + 1) : ℕ) * (2 ^ 2 * (K * (ρ ^ m / (1 - ρ)))) := by
  have hK0 : 0 ≤ K := (by positivity : (0 : ℝ) ≤ _).trans (hK (0, 1, 0) (by decide))
  refine ((matchingGraph m T).prob_logicalFail_le (hε := dirRate_neg p h) neg_mem_directions
    (fun μ u v => sub_mem_directions) (fun x _ => ?_) (fun x _ => ?_)
    (h := (AddMonoidHom.fst ℤ ℤ).comp (AddMonoidHom.snd ℤ (ℤ × ℤ))) (by decide) (d := m + 1)
    (fun a ha => le_of_eq ha) (fun b hb => ?_) (by omega) (S := startVertices m T)
    (fun a ha μ e he hae => ?_) hdec
    ((circuit m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hh) fun n => ?_)
    (κ := 2) one_le_two (linkRate_le hp.le hh hm) hρ0 hρ1 hsum hK0 hK).trans ?_
  · unfold dirRate
    split_ifs <;> linarith
  · unfold dirRate
    split_ifs <;> positivity
  · have : b.2.1 = m + 1 := hb
    simp [this]
  · obtain ⟨w, -, he⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨ht, -, hY⟩ := mem_box_of_link he hae
    obtain ⟨t, X, Y⟩ := a
    obtain rfl : X = 0 := ha
    simp only at ht hY
    refine mem_image.2 ⟨(t.toNat, Y.toNat), ?_, ?_⟩
    · refine mem_product.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩ <;> simp only <;> omega
    · simp only [Prod.mk.injEq, true_and]
      omega
  · unfold strength
    split_ifs <;> linarith
  · rw [Nat.add_sub_cancel]
    have : 0 ≤ 1 - ρ := by linarith
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_startVertices_le) (by positivity)

/-- One term of the summability condition, for a rate `ε ≤ (W ρ / 2) ^ 2`. -/
theorem step_term_le {ε ρ W : ℝ} (hρ : 0 < ρ) (hW : 0 ≤ W) (h : ε ≤ W ^ 2 / 4 * ρ ^ 2) :
    2 * √ε ≤ W * ρ ∧ 2 * √ε / (ρ + 2 * √ε) ≤ W / (1 + W) := by
  have h1 : 2 * √ε ≤ W * ρ := by
    have : √ε ≤ W * ρ / 2 := Real.sqrt_le_iff.2 ⟨by positivity, h.trans_eq (by ring)⟩
    linarith
  have h2 : 0 ≤ √ε := Real.sqrt_nonneg _
  refine ⟨h1, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The failure probability from numerical bounds: `N` is the inverse of the threshold, and
`W₁, …, W₄` bound `2 √(ε N / p)` for the four rates `ε`. -/
theorem logicalFail_le_of_bounds {p h N W₁ W₂ W₃ W₄ : ℝ} (hN : 100 ≤ N) (hp : 0 < p)
    (hpN : p < 1 / N) (hh : 0 ≤ h) (hhp : h ≤ p) (hm : 1 ≤ m) {dec : Decoder (problem m T)}
    (hdec : IsMatchingDecoder p h dec) (hW₁ : 0 ≤ W₁) (hW₂ : 0 ≤ W₂) (hW₃ : 0 ≤ W₃) (hW₄ : 0 ≤ W₄)
    (h₁ : (52 * p + 20 * h) / 15 ≤ W₁ ^ 2 / 4 * (N * p))
    (h₂ : (28 * p + 20 * h) / 15 ≤ W₂ ^ 2 / 4 * (N * p))
    (h₃ : 16 / 15 ≤ W₃ ^ 2 / 4 * N) (h₄ : 8 / 15 ≤ W₄ ^ 2 / 4 * N)
    (hsum : 2 * (2 * (W₁ / (1 + W₁)) + W₂ / (1 + W₂) + W₃ / (1 + W₃) + 2 * (W₄ / (1 + W₄))) ≤ 1)
    (hW : W₁ ≤ 1 / 4 ∧ W₂ ≤ 1 / 4 ∧ W₃ ≤ 1 / 4 ∧ W₄ ≤ 1 / 4) :
    logicalFail p h dec ≤
      5 * (T + 2) * (m + 1) * √(p * N) ^ (m + 1) / (1 - √(p * N)) := by
  have hN0 : 0 < N := by linarith
  have hpN' : p * N < 1 := (lt_div_iff₀ hN0).1 hpN
  have hp1 : p ≤ 1 / 100 := by nlinarith
  set ρ := √(p * N) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ1 : ρ < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hpN')
  have hρ2 : ρ ^ 2 = N * p := by rw [hρ, Real.sq_sqrt (by positivity), mul_comm]
  have s₁ := step_term_le hρ0 hW₁ (hρ2 ▸ h₁)
  have s₂ := step_term_le hρ0 hW₂ (hρ2 ▸ h₂)
  have s₃ := step_term_le (ε := 16 * p / 15) hρ0 hW₃ (by rw [hρ2]; nlinarith)
  have s₄ := step_term_le (ε := 8 * p / 15) hρ0 hW₄ (by rw [hρ2]; nlinarith)
  refine (logicalFail_le_of_sum_le hp hp1 hh (hhp.trans hp1) hm hdec hρ0 hρ1 (K := 5 / 4 * ρ)
    ?_ ?_).trans_eq ?_
  · rw [sum_directions _ fun x => by rw [dirRate_neg]]
    refine le_trans ?_ hsum
    simp only [dirRate_space, dirRate_time, dirRate_row, dirRate_rowDiag, dirRate_antiDiag,
      dirRate_spaceDiag]
    linarith [s₁.2, s₂.2, s₃.2, s₄.2]
  · intro x _
    have key : ∀ {W : ℝ}, W ≤ 1 / 4 → W * ρ ≤ 1 / 4 * ρ :=
      fun h => mul_le_mul_of_nonneg_right h hρ0.le
    unfold dirRate
    split_ifs
    · linarith [s₁.1, key hW.1]
    · linarith [s₂.1, key hW.2.1]
    · linarith [s₃.1, key hW.2.2.1]
    · linarith [s₄.1, key hW.2.2.2]
  · push_cast
    ring

/-- **The threshold theorem for Fowler's circuit** (Fowler `1206.0800v2`, Theorem 1 and Fig. 1, for
`X` errors). Take the surface code of distance `d = m + 1 ≥ 2` and `T + 1` rounds of the printed
eight-step circuit, where every preparation, waiting qubit, gate and measurement fails with
probability `p < 1/980 ≈ 1.02 · 10⁻³`. A matching decoder fails with probability at most
`5 (T + 2) d ρ ^ d / (1 - ρ)`, with `ρ = √(980 p) < 1`. Nothing is assumed about the lines of the
matching graph. -/
theorem eightStep_logicalFail_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 980) (hm : 1 ≤ m)
    {dec : Decoder (problem m T)} (hdec : IsMatchingDecoder p p dec) :
    logicalFail p p dec ≤
      5 * (T + 2) * (m + 1) * √(p * 980) ^ (m + 1) / (1 - √(p * 980)) :=
  logicalFail_le_of_bounds (W₁ := 0.13998) (W₂ := 0.11429) (W₃ := 0.06599) (W₄ := 0.04666)
    (by norm_num) hp hp0 hp.le le_rfl hm hdec (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- **The threshold theorem for the six-step circuit**, in which the ancillas of the `X`-checks are
prepared in `|+⟩` and measured in the `X` basis. It is the printed circuit with noise-free
Hadamard steps. The threshold is `1/760 ≈ 1.31 · 10⁻³`. -/
theorem sixStep_logicalFail_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 760) (hm : 1 ≤ m)
    {dec : Decoder (problem m T)} (hdec : IsMatchingDecoder p 0 dec) :
    logicalFail p 0 dec ≤
      5 * (T + 2) * (m + 1) * √(p * 760) ^ (m + 1) / (1 - √(p * 760)) :=
  logicalFail_le_of_bounds (W₁ := 0.13508) (W₂ := 0.09912) (W₃ := 0.07493) (W₄ := 0.05299)
    (by norm_num) hp hp0 le_rfl hp.le hm hdec (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end FowlerCircuit
