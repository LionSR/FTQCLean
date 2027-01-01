/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.FaultClusters.ClusterCount

/-!
# Clusters fill less than half of a connected set

* `radius s = 5 s (log₂ s + 1)²`, `gap s = 3 radius s`: the clusters are those of
  `ClusterCount.lean` with `g = gap`.
* `Connected δ γ`: every division of `γ` into two parts has points at distance at most `1` in the
  two parts.
* `card_inter_le`: **if all clusters of `Φ` have `radius` at most `#γ`, at most `2/5` of the points
  of a connected set `γ` belong to `Φ`.** Every cluster distributes its points among the points of
  `γ` within its radius. If a point receives something from two clusters, their sizes differ by a
  factor of two, and `∑ 1/(l+1)² ≤ 2`.
-/

open Finset ClusterBound ClusterCount

namespace ClusterDensity

/-- The radius in which a cluster of size `s` distributes its points. -/
def radius (s : ℕ) : ℕ := 5 * (s * (Nat.log 2 s + 1) ^ 2)

/-- The distance of clusters. -/
def gap (s : ℕ) : ℕ := 3 * radius s

theorem radius_mono : Monotone radius := fun s t h => by
  unfold radius
  have := Nat.log_mono_right (b := 2) h
  gcongr

theorem gap_mono : Monotone gap := fun _ _ h => Nat.mul_le_mul_left _ (radius_mono h)

theorem radius_pos {s : ℕ} (hs : 0 < s) : 0 < radius s := by unfold radius; positivity

/-- Sizes with the same logarithm have radii that differ by less than a factor of two. -/
theorem log_ne {s t : ℕ} (hs : 0 < s) (h : 2 * radius s < radius t) :
    Nat.log 2 s ≠ Nat.log 2 t := by
  intro hl
  have h1 : 2 ^ Nat.log 2 s ≤ s := Nat.pow_log_le_self 2 hs.ne'
  have h2 : t < 2 ^ (Nat.log 2 t + 1) := Nat.lt_pow_succ_log_self (by norm_num) t
  rw [← hl, pow_succ] at h2
  have h3 : t ≤ 2 * s := by omega
  unfold radius at h
  rw [← hl] at h
  have h4 := Nat.mul_le_mul_right ((Nat.log 2 s + 1) ^ 2) h3
  rw [Nat.mul_assoc] at h4
  omega

theorem sum_inv_sq_succ_le (n : ℕ) :
    ∑ l ∈ range (n + 1), 1 / ((l : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    have h1 : 1 / ((n : ℝ) + 1 + 1) ^ 2 ≤ 1 / ((n + 1) * (n + 1 + 1)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have h2 : 1 / (((n : ℝ) + 1) * (n + 1 + 1)) = 1 / (n + 1) - 1 / (n + 1 + 1) := by
      field_simp; ring
    linarith

theorem sum_inv_sq_le (s : Finset ℕ) : ∑ l ∈ s, 1 / ((l : ℝ) + 1) ^ 2 ≤ 2 := by
  have h : s ⊆ range (s.sup id + 1) := fun l hl =>
    mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hl))
  refine (sum_le_sum_of_subset_of_nonneg h fun l _ _ => by positivity).trans
    ((sum_inv_sq_succ_le _).trans ?_)
  have : (0 : ℝ) ≤ 1 / (((s.sup id : ℕ) : ℝ) + 1) := by positivity
  linarith

/-! ### Connected sets -/

variable {V : Type*} {δ : V → V → ℕ}

/-- Every division of `γ` into two parts has points at distance at most `1` in the two parts. -/
def Connected (δ : V → V → ℕ) (γ : Finset V) : Prop :=
  ∀ A ⊆ γ, A.Nonempty → A ≠ γ → ∃ a ∈ A, ∃ b ∈ γ, b ∉ A ∧ δ a b ≤ 1

/-- The points of `γ` within distance `r` of `S`. -/
def ball (δ : V → V → ℕ) (γ S : Finset V) (r : ℕ) : Finset V :=
  γ.filter fun v => ∃ s ∈ S, δ s v ≤ r

theorem mem_ball {γ S : Finset V} {r : ℕ} {v : V} :
    v ∈ ball δ γ S r ↔ v ∈ γ ∧ ∃ s ∈ S, δ s v ≤ r := mem_filter

/-- A ball in a connected set has at least as many points as its radius. -/
theorem le_card_ball (h0 : ∀ x, δ x x = 0) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    {γ S : Finset V} (hγ : Connected δ γ) (hS : ¬ Disjoint S γ) (r : ℕ) (hr : r ≤ #γ) :
    r ≤ #(ball δ γ S r) := by
  classical
  have key : ∀ r, min (r + 1) #γ ≤ #(ball δ γ S r) := by
    intro r
    have hne : ∀ r, (ball δ γ S r).Nonempty := by
      intro r
      obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 hS
      exact ⟨x, mem_ball.2 ⟨hx', x, hx, by rw [h0]; exact Nat.zero_le _⟩⟩
    induction r with
    | zero => exact (min_le_left _ _).trans (card_pos.2 (hne 0))
    | succ r ih =>
      have hmono : ball δ γ S r ⊆ ball δ γ S (r + 1) := fun v hv => by
        obtain ⟨h1, s, hs, h2⟩ := mem_ball.1 hv
        exact mem_ball.2 ⟨h1, s, hs, h2.trans (Nat.le_succ r)⟩
      by_cases hfull : ball δ γ S r = γ
      · exact (min_le_right _ _).trans (card_le_card (hfull.ge.trans hmono))
      · obtain ⟨a, ha, b, hb, hbn, hab⟩ := hγ _ (filter_subset _ _) (hne r) hfull
        obtain ⟨-, s, hs, h2⟩ := mem_ball.1 ha
        have h3 : b ∈ ball δ γ S (r + 1) :=
          mem_ball.2 ⟨hb, s, hs, (htri s a b).trans (by omega)⟩
        have h4 : #(ball δ γ S r) < #(ball δ γ S (r + 1)) :=
          card_lt_card ⟨hmono, fun h => hbn (h h3)⟩
        omega
  have := key r
  omega

/-- **Clusters fill at most `2/5` of a connected set**, if their radii are at most its size. -/
theorem card_inter_le [DecidableEq V] (h0 : ∀ x, δ x x = 0) (hsymm : ∀ x y, δ x y = δ y x)
    (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) {Φ γ : Finset V} {D : Finset (Finset V)}
    (hD : IsDecomp (farRel δ gap) Φ D) (hγ : Connected δ γ)
    (hr : ∀ S ∈ D, radius #S ≤ #γ) : 5 * #(Φ ∩ γ) ≤ 2 * #γ := by
  classical
  let w : Finset V → ℝ := fun S => 1 / ((Nat.log 2 #S : ℝ) + 1) ^ 2
  set D' := D.filter fun S => ¬ Disjoint S γ with hD'
  -- the faults in `γ` belong to clusters that meet `γ`
  have h1 : #(Φ ∩ γ) ≤ ∑ S ∈ D', #S := by
    refine (card_le_card fun v hv => ?_).trans card_biUnion_le
    obtain ⟨hv1, hv2⟩ := mem_inter.1 hv
    obtain ⟨S, hS, hvS⟩ := (hD.mem_iff v).1 hv1
    exact mem_biUnion.2 ⟨S, mem_filter.2 ⟨hS, not_disjoint_iff.2 ⟨v, hvS, hv2⟩⟩, hvS⟩
  -- each distributes its points
  have h2 : ∀ S ∈ D', 5 * (#S : ℝ) ≤ ∑ v ∈ ball δ γ S (radius #S), w S := by
    intro S hS
    obtain ⟨hSD, hSγ⟩ := mem_filter.1 hS
    have h3 : (radius #S : ℝ) ≤ #(ball δ γ S (radius #S)) := by
      exact_mod_cast le_card_ball h0 htri hγ hSγ _ (hr S hSD)
    rw [sum_const, nsmul_eq_mul]
    have hw : (radius #S : ℝ) * w S = 5 * #S := by
      simp only [w, radius]
      push_cast
      field_simp
    rw [← hw]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  -- a point receives at most `2`
  have h4 : ∀ v, ∑ S ∈ D' with v ∈ ball δ γ S (radius #S), w S ≤ 2 := by
    intro v
    refine le_trans (le_of_eq ?_) (sum_inv_sq_le
      ((D'.filter fun S => v ∈ ball δ γ S (radius #S)).image fun S => Nat.log 2 #S))
    rw [sum_image]
    intro S hS T hT hlog
    by_contra hne
    obtain ⟨hS1, hS2⟩ := mem_filter.1 hS
    obtain ⟨hT1, hT2⟩ := mem_filter.1 hT
    have hSD := (mem_filter.1 hS1).1
    have hTD := (mem_filter.1 hT1).1
    obtain ⟨-, s, hs, h5⟩ := mem_ball.1 hS2
    obtain ⟨-, t, ht, h6⟩ := mem_ball.1 hT2
    have h7 := hD.far S hSD T hTD hne s hs t ht
    have h8 := htri s v t
    rw [hsymm v t] at h8
    have hSc := card_pos.2 (hD.nonempty S hSD)
    have hTc := card_pos.2 (hD.nonempty T hTD)
    dsimp only at hlog
    rcases le_total #S #T with h | h
    · rw [min_eq_left h, gap] at h7
      exact log_ne hSc (by omega) hlog
    · rw [min_eq_right h, gap] at h7
      exact log_ne hTc (by omega) hlog.symm
  have h5 : 5 * (#(Φ ∩ γ) : ℝ) ≤ 2 * #γ := by
    calc 5 * (#(Φ ∩ γ) : ℝ) ≤ 5 * ∑ S ∈ D', (#S : ℝ) := by
          have : (#(Φ ∩ γ) : ℝ) ≤ ∑ S ∈ D', (#S : ℝ) := by exact_mod_cast h1
          linarith
      _ = ∑ S ∈ D', 5 * (#S : ℝ) := mul_sum _ _ _
      _ ≤ ∑ S ∈ D', ∑ v ∈ ball δ γ S (radius #S), w S := sum_le_sum h2
      _ = ∑ v ∈ γ, ∑ S ∈ D' with v ∈ ball δ γ S (radius #S), w S := by
          refine sum_comm' fun S v => ?_
          simp only [mem_filter]
          constructor
          · rintro ⟨hS, hv⟩
            exact ⟨⟨hS, hv⟩, (mem_ball.1 hv).1⟩
          · rintro ⟨⟨hS, hv⟩, -⟩
            exact ⟨hS, hv⟩
      _ ≤ ∑ _v ∈ γ, 2 := sum_le_sum fun v _ => h4 v
      _ = 2 * #γ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  exact_mod_cast h5

end ClusterDensity
