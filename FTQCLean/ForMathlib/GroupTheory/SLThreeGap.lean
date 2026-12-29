/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.GroupTheory.SLThreeElimination
import FTQCLean.ForMathlib.GroupTheory.CayleyVariance

/-!
# A uniform Cayley spectral gap for `SL₃(𝔽_p)`

For the twelve elementary steps and the identity, the squared norm of
the unnormalized adjacency operator on mean-zero functions is at most
`169 − 13/204800`, uniformly over primes. This discharges the hypothesis
of `SLThree.exists_labelled_families`.

The proof specializes the relative property (T) and bounded generation
method of Y. Shalom, *Bounded generation and Kazhdan's property (T)*,
IHÉS 90 (1999), to finite fields of prime order. The explicit constants
come from the chord estimates in `PlaneSectors` and ten row additions.
No automorphic spectral estimate is used.
-/

open CayleyFamily Finset

namespace SLThree

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {M N : Mat F} {m : ℕ}

theorem Adds.movement_le (h : Adds M m N) (w : Mat F → ℝ) {B : ℝ}
    (hb : ∀ (i j : Fin 3) (h : i ≠ j) (x : F), movement w (elem h x) ≤ B) :
    movement w (N * M⁻¹) ≤ (m : ℝ)^2 * B := by
  induction h with
  | start => simp
  | @step n P i j prev h x ih =>
    rw [mul_assoc]
    rcases Nat.eq_zero_or_pos n with he|he
    · subst n
      cases prev
      simpa using hb _ _ h x
    push_cast
    exact movement_step w _ _ (by positivity) (hb _ _ h x) ih

variable (p : ℕ) [Fact p.Prime]

theorem movement_all (w : Mat (ZMod p) → ℝ) {B : ℝ}
    (hw : ∀ (i j : Fin 3) (h : i ≠ j), movement w (elem h 1) ≤ B) (g : Mat (ZMod p)) :
    movement w g ≤ 204800 * B := by
  have h := (ten_steps g).movement_le w (B := 2048 * B)
    (fun _ _ h x => movement_elem w hw h x)
  rw [one_mul,movement_inv] at h
  norm_num at h
  linarith only [h]

/-- Squared operator norm bound, in the unnormalized convention. -/
def spectral : ℝ := 13^2 - 13/204800

theorem spectral_nonneg : 0 ≤ spectral := by norm_num [spectral]

theorem spectral_lt : spectral < 13^2 := by norm_num [spectral]

/-- **Uniform spectral gap for the elementary generating set of
`SL₃(𝔽_p)`.** This also works for `p=2` with repeated labels. -/
theorem uniform_gap : SpectralBound (gen p) spectral := by
  intro w hw
  let B := 2 * (13^2 * ∑ g, w g ^ 2 - ∑ g, (∑ j, w (g * gen p j)) ^ 2) / 13
  have hb (i j : Fin 3) (h : i ≠ j) : movement w (elem h 1) ≤ B := by
    have hh := movement_spread (gen p) (o := none) rfl w (some (⟨(i,j),h⟩,true))
    rw [card_label,Nat.cast_ofNat] at hh
    change 13 * movement w (elem h 1) ≤ _ at hh
    unfold B
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 13),mul_comm]
    exact hh
  have h := movement_dominates w hw (movement_all p w hb)
  unfold B at h
  unfold spectral
  linarith only [h]

/-- The gap holds for left translations as well. -/
theorem uniform_gap_left : LeftSpectralBound (gen p) spectral :=
  (uniform_gap p).left invLabel (gen_inv p)

/-- **Growing families with uniformly small spectral ratio.** All words
of a fixed sufficiently large length are used as labels. The degree
is independent of the group size. Word values may repeat. -/
theorem labelled_expanders {c : ℝ} (hc : 0 < c) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∃ (G : ℕ → Type) (_ : ∀ m, Group (G m))
      (_ : ∀ m, Fintype (G m)) (a : ∀ m, Fin (13 ^ k) → G m) (e : Fin (13 ^ k) ≃ Fin (13 ^ k)),
      (∀ m, SpectralBound (a m) ((c * (13 ^ k : ℕ)) ^ 2)) ∧
      (∀ m, LeftSpectralBound (a m) ((c * (13 ^ k : ℕ)) ^ 2)) ∧
      (∀ m i, (a m i)⁻¹ = a m (e i)) ∧
      StrictMono (fun m => Fintype.card (G m)) ∧
      ∀ m, Fintype.card (G (m + 1)) ≤ 512 * Fintype.card (G m) :=
  exists_labelled_families spectral_nonneg spectral_lt (fun p _ _ => uniform_gap p) hc

end

end SLThree
