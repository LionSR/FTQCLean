/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Cuts.Cut
import FTQCLean.FT.Reliability.Cuts.Interior
import FTQCLean.FT.Reliability.Cuts.Reset

/-!
# From local reset and perturbation identities to an inequality at a cut

There are t ordinary layers, numbered from zero, and one terminal layer.
The last layer is kept in its vacuum. The local incidence graph is used
only in the positive moment. The negative moment uses a multilinear
response and its values on admissible choices of the local maps.
-/

namespace Reliability

open Finset Real

variable {G : Type*} [Fintype G] [DecidableEq G] {k t : ℕ}

/-- Layer t is terminal. Lower ranks can be empty, including all of them.
(Formerly `Schedule`.) -/
structure LayeredSchedule (G : Type*) [Fintype G] [DecidableEq G] (k t : ℕ) where
  layer : G → ℕ
  successors : G → Finset G
  bound : ∀ i, layer i ≤ t
  forward : ∀ i, ∀ j ∈ successors i, layer j = layer i + 1
  out_degree : ∀ i, (successors i).card ≤ k
  in_degree : ∀ j, (univ.filter fun i ↦ j ∈ successors i).card ≤ k

namespace LayeredSchedule

variable (S : LayeredSchedule G k t) {R : Type*}

/-- Gates at level j. -/
def level (j : ℕ) : Finset G := univ.filter fun i ↦ S.layer i = j

/-- Those gates of level j whose labels are not vacuum. -/
def active (j : ℕ) (x : G → Option R) : Finset G :=
  (S.level j).filter fun i ↦ (x i).isSome

theorem mem_active (j : ℕ) (x : G → Option R) (i : G) :
    i ∈ S.active j x ↔ S.layer i = j ∧ (x i).isSome := by
  simp [active, level]

theorem total_degree {x : G → Option R} (ht : S.active t x = ∅) :
    ∑ j ∈ range t, ((S.active j x).card : ℝ) =
      ((univ.filter fun i ↦ (x i).isSome).card : ℝ) := by
  let U := univ.filter fun i ↦ (x i).isSome
  have h (i : G) (hi : i ∈ U) : S.layer i ∈ range t := by
    refine mem_range.mpr (lt_of_le_of_ne (S.bound i) fun h ↦ ?_)
    have hx := (S.mem_active t x i).mpr ⟨h, (mem_filter.mp hi).2⟩
    simp [ht] at hx
  have hs (j : ℕ) : S.active j x = U.filter fun i ↦ S.layer i = j := by
    ext i
    simp [mem_active, U, and_comm]
  have hcount := sum_fiberwise_of_maps_to h (fun _ ↦ (1 : ℝ))
  simpa [hs, U] using hcount

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Pulling a measurement through the terminal layer keeps precisely the terms
whose terminal labels are all vacuum. -/
def vacuum (h : (G → Option R) → E) (x : G → Option R) : E :=
  if S.active t x = ∅ then h x else 0

/-- The terminal degree is zero on every coefficient retained. -/
theorem vac_last (h : (G → Option R) → E) (x : G → Option R) :
    ‖S.vacuum h x‖ ^ 2 * (S.active t x).card = 0 := by
  by_cases ht : S.active t x = ∅ <;> simp [vacuum, ht]

/-- Every site receives the same exponential penalty for a non-vacuum label. -/
theorem decay_product {x : G → Option R} (ht : S.active t x = ∅)
    {Λ ρ : ℝ} (he : exp (-Λ) = ρ) :
    exp (-Λ * ∑ j ∈ range t, ((S.active j x).card : ℝ)) =
      ∏ i : G, (x i).elim 1 (fun _ ↦ ρ) := by
  rw [S.total_degree ht, mul_comm, exp_natCast_mul, he, ← prod_const, prod_filter]
  refine prod_congr rfl fun i _ ↦ ?_
  cases x i <;> simp

variable [Fintype R]

/-- The negative moment given by admissible perturbations applies also after
projection onto the terminal vacuum. -/
theorem negative {h : (G → Option R) → E} {Λ ρ M : ℝ} (he : exp (-Λ) = ρ)
    (hl : (∑ x, (∏ i : G, (x i : Option R).elim 1 (fun _ ↦ ρ)) * ‖h x‖ ^ 2) ≤ M) :
    (∑ x, ‖S.vacuum h x‖ ^ 2 * exp (-Λ * ∑ j ∈ range t, ((S.active j x).card : ℝ))) ≤ M := by
  refine le_trans (sum_le_sum fun x _ ↦ ?_) hl
  by_cases ht : S.active t x = ∅
  · rw [S.decay_product ht he, vacuum, ite_eq_left ht, mul_comm]
  · have hρ : 0 ≤ ρ := he ▸ (exp_pos _).le
    rw [vacuum, ite_eq_right ht, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    refine mul_nonneg (prod_nonneg fun i _ ↦ ?_) (sq_nonneg _)
    cases x i <;> simp [hρ]

variable [NormedSpace ℝ E]

/-- Separation of the reset components of the maps at level j+1. -/
def HasResets (p q : ℝ) (h : (G → Option R) → E) : Prop :=
  ∀ j < t, Resolved p q S.successors (S.active j) (S.active (j + 1))
    (S.level (j + 1)) (S.vacuum h)

end LayeredSchedule

/-- The two coefficients in the positive exponential moment. -/
noncomputable def rise (p : ℝ) (k : ℕ) : ℝ := p ^ k / k / 2 ^ k
noncomputable def loss (p : ℝ) (k : ℕ) : ℝ := log 2 + k * rise p k

theorem rise_pos {p : ℝ} (hp : 0 < p) (hk : 0 < k) : 0 < rise p k := by
  unfold rise
  positivity

theorem loss_nonneg {p : ℝ} (hp : 0 < p) (hk : 0 < k) : 0 ≤ loss p k :=
  add_nonneg (log_nonneg (by norm_num)) (mul_nonneg (by positivity) (rise_pos hp hk).le)

namespace LayeredSchedule

variable (S : LayeredSchedule G k t) {R E : Type*} [Fintype R]
variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The positive moment for arbitrary consecutive layers of the schedule. -/
theorem positive {p q : ℝ} (hp : 0 < p) (h1 : p ≤ 1) (hk : 0 < k)
    {h : (G → Option R) → E} (hr : S.HasResets p q h) (j : ℕ) (hj : j < t) :
    ∑ x, ‖S.vacuum h x‖ ^ 2 *
      exp (rise p k * (S.active j x).card - loss p k * (S.active (j + 1) x).card) ≤ q := by
  have ho (x : G → Option R) (i : G) (_ : i ∈ S.active j x) :
      (S.successors i).card ≤ k := S.out_degree i
  have hi (x : G → Option R) (v : G) :
      ((S.active j x).filter fun i ↦ v ∈ S.successors i).card ≤ k :=
    (card_le_card (filter_subset_filter _ (subset_univ _))).trans (S.in_degree v)
  have he (x : G → Option R) (i : G) (hx : i ∈ S.active j x) :
      S.successors i ⊆ S.level (j + 1) := by
    intro v hv
    have hc := (S.mem_active j x i).mp hx
    simp [level, S.forward i v hv, hc.1]
  exact step_moment (fun x ↦ sq_nonneg ‖S.vacuum h x‖) (by positivity) he ho
    (fun x v _ ↦ hi x v) (fun _ ↦ filter_subset _ _)
    (from_resets hp.le h1 hk ho hi (hr j hj))

end LayeredSchedule

namespace Interior

variable {A R E : Type*} [Fintype R] [Nonempty R]
variable [AddCommGroup A] [Module ℂ A]
variable [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]

/-- The exponent in the readout bound. -/
noncomputable def exponent (p : ℝ) (k : ℕ) (Λ : ℝ) (t : ℕ) : ℝ :=
  gain (rise p k) (loss p k) Λ t

theorem exponent_pos {p Λ : ℝ} (hp : 0 < p) (hk : 0 < k) (hΛ : 0 ≤ Λ) :
    0 < exponent p k Λ t :=
  gain_pos (rise_pos hp hk) (loss_nonneg hp hk) hΛ t

variable (S : LayeredSchedule G k t) (K : Interior G A R)
variable (F : MultilinearMap (RingHom.id ℂ) (fun _ : G ↦ A) E)
variable (q b : Scalar G A)

/-- A rare-outcome estimate from the local response identities. No moment
estimate is assumed. The unital positive-map interpretation of the pointwise
bound and the dilation supplying the reset identities are external inputs. -/
theorem rare {p Λ : ℝ} (hp : 0 < p) (h1 : p ≤ 1) (hk : 0 < k)
    (hΛ : 0 ≤ Λ) (he : exp (-Λ) = K.decay)
    (hpos : K.Pointwise F q b)
    (hres : S.HasResets p (q K.center).re (fun x ↦ F (K.columns K.center x))) :
    ∑ x, ‖S.vacuum (fun x ↦ F (K.columns K.center x)) x‖ ^ 2 ≤
      (q K.center).re * (b K.center).re ^ exponent p k Λ t := by
  obtain ⟨hq, hb, _⟩ := hpos K.center K.central
  exact interpolate (n := fun j x ↦ ((S.active j x).card : ℝ))
    (rise_pos hp hk) (loss_nonneg hp hk) hΛ hq hb (fun _ ↦ sq_nonneg _)
    (S.vac_last _) (S.positive hp h1 hk hres)
    (S.negative he (K.negative_moment F q b hpos))

end Interior

end Reliability
