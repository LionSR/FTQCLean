/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.FiniteVBackground

/-!
# Erosion from arbitrary messages fails at finite speed

`LakeFin.ErosionV v C C₀` (`FiniteVBackground.lean`) asks that an error set inside `[c, d)`, with
**arbitrary** message fields, be cleared after `C (d - c) + C₀` steps. It is the hypothesis of
`LakeFin.iterate_eq_empty_of_islandsV'` and `LakeFin.background_decodedV`, taken as the 1D form of
Lake, arXiv:2506.03266 v4, Cor. 4.6.

## Main result

* `LakeFin.not_erosionV`: for every speed `v ≥ 2` and all constants `C, C₀`, `ErosionV v C C₀` is
  **false**.

## The counterexample

Two anyons at `0` and `v + 1` (the error set `[0, v + 1)`, width `v + 1`). With the initial fields
`m⁺₀(r) = 2N + 1 + r / v` and `m⁻₀(r) = 2N + 2 - r / v` (and `m⁺₀(1) = 1`), the pair oscillates:
- at even times both anyons move left;
- at odd times both move right.

Each move away from the partner reads a stale message through a leak (the partner had just moved
away); each move towards the partner reads the partner. So the error set alternates between
`[0, v + 1)` and `[-1, v)`, and it is not empty at time `2N`. The clearing time grows with the size
of the initial messages, not with the width. The decreasing sequence `2N - t` of compared stale
values is what eventually ends the oscillation.

So `LakeFin.background_decodedV` and `LakeFin.iterate_eq_empty_of_islandsV'` hold vacuously as
stated. A usable erosion hypothesis must restrict the initial messages.

## Relation to Lake's Corollary 4.6

This does not contradict Lake's statement:
- Lake's messages are capped at `m_max = ⌈log₂ L⌉` (Sec. 4), and the oscillation here lasts about
  as many steps as the size of the initial messages.
- Cor. 4.6 is stated for the decoder with the modified feedback rules (Def. 4.3).

The library's `St` has uncapped messages and the original feedback, so its `ErosionV` asks for more
than Lake proves.
-/

open Finset

namespace LakeFin

open LakeInf

namespace Osc

/-- The error set of the oscillation at time `t`. -/
def Eo (v t : ℕ) : Finset ℤ := if t % 2 = 0 then Ico 0 ((v : ℤ) + 1) else Ico (-1) (v : ℤ)

/-- The initial `m⁺` field. -/
def P (N v : ℕ) (r : ℤ) : ℕ := if r = 1 then 1 else (2 * (N : ℤ) + 1 + r / v).toNat

/-- The initial `m⁻` field. -/
def M (N v : ℕ) (r : ℤ) : ℕ := (2 * (N : ℤ) + 2 - r / v).toNat

/-- The initial state. -/
def s₀ (N v : ℕ) : St := ⟨Ico 0 ((v : ℤ) + 1), P N v, M N v⟩

theorem mem_anyons_Eo {v t : ℕ} {x : ℤ} :
    x ∈ anyons (Eo v t) ↔
      (t % 2 = 0 ∧ (x = 0 ∨ x = v + 1)) ∨ (t % 2 = 1 ∧ (x = -1 ∨ x = v)) := by
  rw [mem_anyons]
  unfold Eo
  split_ifs with h
  · simp only [mem_Ico, ne_eq, decide_eq_decide]
    omega
  · simp only [mem_Ico, ne_eq, decide_eq_decide]
    omega

theorem div_of_le {v t k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ v) : ((t + 1) * v - k) / v = t := by
  have e : (t + 1) * v = t * v + v := by ring
  apply Nat.div_eq_of_lt_le <;> rw [e] at * <;> omega

theorem div_of_lt {v t k : ℕ} (hk1 : v < k) (hk : k ≤ 2 * v) (ht : 1 ≤ t) :
    ((t + 1) * v - k) / v = t - 1 := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have e : (u + 1 + 1) * v = u * v + v + v := by ring
  have e' : (u + 1 - 1 + 1) * v = u * v + v := by simp; ring
  apply Nat.div_eq_of_lt_le
  · rw [e, show u + 1 - 1 = u by omega]; omega
  · rw [e, e']; omega

variable {N v : ℕ}

theorem hist_eq {t σ : ℕ} (hH : ∀ k ≤ t, (runFrom v (s₀ N v) k).E = Eo v k) (hv : 1 ≤ v)
    (hσ : σ < (t + 1) * v) : histFrom v (s₀ N v) σ = anyons (Eo v (σ / v)) := by
  unfold histFrom
  rw [hH]
  exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 hσ)

/-- Where the backward light ray of step `t` can meet an anyon, by the substep offset `k`. -/
theorem site_cases {t k : ℕ} (hH : ∀ k ≤ t, (runFrom v (s₀ N v) k).E = Eo v k) (hv : 2 ≤ v)
    (hk1 : 1 ≤ k) (hk : k ≤ (t + 1) * v) {x : ℤ}
    (hx : x ∈ histFrom v (s₀ N v) ((t + 1) * v - k)) :
    (k ≤ v ∧ ((t % 2 = 0 ∧ (x = 0 ∨ x = v + 1)) ∨ (t % 2 = 1 ∧ (x = -1 ∨ x = v)))) ∨
      (v < k ∧ k ≤ 2 * v ∧
        ((t % 2 = 1 ∧ (x = 0 ∨ x = v + 1)) ∨ (t % 2 = 0 ∧ (x = -1 ∨ x = v)))) ∨
      (2 * v < k ∧ (x = -1 ∨ x = 0 ∨ x = v ∨ x = v + 1)) := by
  rw [hist_eq hH (by omega) (by omega), mem_anyons_Eo] at hx
  by_cases h1 : k ≤ v
  · rw [div_of_le hk1 h1] at hx
    exact Or.inl ⟨h1, hx⟩
  by_cases h2 : k ≤ 2 * v
  · have ht : 1 ≤ t := by
      by_contra h0
      have : t = 0 := by omega
      subst this
      omega
    rw [div_of_lt (by omega) h2 ht] at hx
    refine Or.inr (Or.inl ⟨by omega, h2, ?_⟩)
    omega
  · right; right
    exact ⟨by omega, by omega⟩

theorem mem_hist_of {t k : ℕ} (hH : ∀ k ≤ t, (runFrom v (s₀ N v) k).E = Eo v k) (hv : 2 ≤ v)
    (hk1 : v < k) (hk2 : k ≤ 2 * v) (ht : 1 ≤ t) {x : ℤ}
    (hx : ((t - 1) % 2 = 0 ∧ (x = 0 ∨ x = v + 1)) ∨ ((t - 1) % 2 = 1 ∧ (x = -1 ∨ x = v))) :
    x ∈ histFrom v (s₀ N v) ((t + 1) * v - k) := by
  have hk : k ≤ (t + 1) * v := by
    have e : (t + 1) * v = t * v + v := by ring
    have : v ≤ t * v := Nat.le_mul_of_pos_left v ht
    omega
  rw [hist_eq hH (by omega) (by omega), mem_anyons_Eo, div_of_lt hk1 hk2 ht]
  exact hx

theorem ediv_neg_mul {v : ℕ} (hv : 1 ≤ v) (a : ℤ) : (-(a * v)) / (v : ℤ) = -a := by
  rw [show -(a * v) = (-a) * v by ring]
  exact Int.mul_ediv_cancel _ (by exact_mod_cast (show v ≠ 0 by omega))

theorem ediv_mul {v : ℕ} (hv : 1 ≤ v) (a : ℤ) : (a * v) / (v : ℤ) = a :=
  Int.mul_ediv_cancel _ (by exact_mod_cast (show v ≠ 0 by omega))

/-- The state after one step, in terms of the next state's message fields. -/
theorem runFrom_succ_E (s : St) (t : ℕ) :
    (runFrom v s (t + 1)).E =
      ((runFrom v s t).E \ flipsF (anyons (runFrom v s t).E) (runFrom v s (t + 1)).mp
          (runFrom v s (t + 1)).mm) ∪
        (flipsF (anyons (runFrom v s t).E) (runFrom v s (t + 1)).mp (runFrom v s (t + 1)).mm \
          (runFrom v s t).E) := by
  have hrun : runFrom v s (t + 1) = stepF v (runFrom v s t) := by
    simp only [runFrom]; rw [Function.iterate_succ_apply']
  rw [hrun]
  rfl

theorem mp_eq (t : ℕ) (x : ℤ) :
    (runFrom v (s₀ N v) (t + 1)).mp x =
      msgPi (histFrom v (s₀ N v)) (P N v) ((t + 1) * v) x := by
  rw [(runFrom_msg v (s₀ N v) (t + 1)).1]
  rfl

theorem mm_eq (t : ℕ) (x : ℤ) :
    (runFrom v (s₀ N v) (t + 1)).mm x =
      msgMi (histFrom v (s₀ N v)) (M N v) ((t + 1) * v) x := by
  rw [(runFrom_msg v (s₀ N v) (t + 1)).2]
  rfl

theorem flipsF_eq_image {A : Finset ℤ} {mp mm : ℤ → ℕ} (h : ∀ x ∈ A, MoveLF mp mm x ∧
    ¬ MoveRF mp mm x) : flipsF A mp mm = A.image (· - 1) := by
  unfold flipsF
  rw [filter_false_of_mem (fun x hx => (h x hx).2), filter_true_of_mem (fun x hx => (h x hx).1),
    empty_union]

theorem flipsF_eq_self {A : Finset ℤ} {mp mm : ℤ → ℕ} (h : ∀ x ∈ A, MoveRF mp mm x ∧
    ¬ MoveLF mp mm x) : flipsF A mp mm = A := by
  unfold flipsF
  rw [filter_false_of_mem (fun x hx => (h x hx).2), filter_true_of_mem (fun x hx => (h x hx).1),
    image_empty, union_empty]

/-- **The even step**: both anyons move left. -/
theorem step_even {t : ℕ} (hv : 2 ≤ v) (htN : t < 2 * N) (ht : t % 2 = 0)
    (hH : ∀ k ≤ t, (runFrom v (s₀ N v) k).E = Eo v k) :
    ∀ x ∈ anyons (runFrom v (s₀ N v) t).E,
      MoveLF (runFrom v (s₀ N v) (t + 1)).mp (runFrom v (s₀ N v) (t + 1)).mm x ∧
        ¬ MoveRF (runFrom v (s₀ N v) (t + 1)).mp (runFrom v (s₀ N v) (t + 1)).mm x := by
  intro x hx
  rw [hH t le_rfl, mem_anyons_Eo] at hx
  unfold MoveLF MoveRF
  rw [mp_eq, mm_eq]
  rcases hx with ⟨-, rfl | rfl⟩ | ⟨h, -⟩
  · -- the left anyon at `0`: both rays are stale
    rw [msgPi_of_no_hit (fun k h1 h2 hk => by
        rcases site_cases hH hv h1 h2 hk with h | h | h <;> omega),
      msgMi_of_no_hit (fun k h1 h2 hk => by
        rcases site_cases hH hv h1 h2 hk with h | h | h <;> omega)]
    have e1 : (0 : ℤ) - ((t + 1) * v : ℕ) ≠ 1 := by push_cast; nlinarith
    have hP : P N v (0 - ((t + 1) * v : ℕ)) = 2 * N - t := by
      unfold P
      simp only [e1, ↓reduceIte]
      rw [zero_sub, Nat.cast_mul, ediv_neg_mul (by omega)]
      omega
    have hM : M N v (0 + ((t + 1) * v : ℕ)) = 2 * N + 1 - t := by
      unfold M
      rw [zero_add, Nat.cast_mul, ediv_mul (by omega)]
      omega
    rw [hP, hM]
    split_ifs <;> simp_all <;> omega
  · -- the right anyon at `v + 1`
    rcases Nat.eq_zero_or_pos t with rfl | ht1
    · rw [msgPi_of_no_hit (fun k h1 h2 hk => by
          rcases site_cases hH hv h1 h2 hk with h | h | h <;> omega),
        msgMi_of_no_hit (fun k h1 h2 hk => by
          rcases site_cases hH hv h1 h2 hk with h | h | h <;> omega)]
      have hP : P N v ((v : ℤ) + 1 - ((0 + 1) * v : ℕ)) = 1 := by
        have e : (v : ℤ) + 1 - ((0 + 1) * v : ℕ) = 1 := by push_cast; ring
        unfold P; simp only [e, ↓reduceIte]
      have hM : M N v ((v : ℤ) + 1 + ((0 + 1) * v : ℕ)) = 2 * N := by
        unfold M
        have hd : ((v : ℤ) + 1 + ((0 + 1) * v : ℕ)) / v = 2 := by
          rw [show ((v : ℤ) + 1 + ((0 + 1) * v : ℕ)) = 1 + 2 * v by push_cast; ring,
            Int.add_mul_ediv_right _ _ (by exact_mod_cast (show v ≠ 0 by omega)),
            Int.ediv_eq_zero_of_lt (by norm_num) (by exact_mod_cast (show 1 < v by omega))]
          rfl
        rw [hd]
        omega
      rw [hP, hM]
      split_ifs <;> simp_all
      omega
    · have hτ : 2 * v ≤ (t + 1) * v := Nat.mul_le_mul_right v (by omega)
      rw [msgPi_of_hit (k := v + 2) (by omega)
          (by
            have e : (t + 1) * v = t * v + v := by ring
            have : v ≤ t * v := Nat.le_mul_of_pos_left v ht1
            omega)
          (by
            push_cast
            refine mem_hist_of hH hv (by omega) (by omega) ht1 (Or.inr ⟨by omega, Or.inl ?_⟩)
            ring)
          (fun k h1 h2 hk => by
            rcases site_cases hH hv h1 (by
              have e : (t + 1) * v = t * v + v := by ring
              have : v ≤ t * v := Nat.le_mul_of_pos_left v ht1
              omega) hk with h | h | h <;> omega),
        msgMi_of_no_hit (fun k h1 h2 hk => by
          rcases site_cases hH hv h1 h2 hk with h | h | h <;> omega)]
      split_ifs <;> simp_all
      omega
  · omega

/-- **The odd step**: both anyons move right. -/
theorem step_odd {t : ℕ} (hv : 2 ≤ v) (htN : t < 2 * N) (ht : t % 2 = 1)
    (hH : ∀ k ≤ t, (runFrom v (s₀ N v) k).E = Eo v k) :
    ∀ x ∈ anyons (runFrom v (s₀ N v) t).E,
      MoveRF (runFrom v (s₀ N v) (t + 1)).mp (runFrom v (s₀ N v) (t + 1)).mm x ∧
        ¬ MoveLF (runFrom v (s₀ N v) (t + 1)).mp (runFrom v (s₀ N v) (t + 1)).mm x := by
  intro x hx
  rw [hH t le_rfl, mem_anyons_Eo] at hx
  have ht1 : 1 ≤ t := by omega
  have hτ : 2 * v ≤ (t + 1) * v := Nat.mul_le_mul_right v (by omega)
  have hkτ : v + 2 ≤ (t + 1) * v := by omega
  unfold MoveLF MoveRF
  rw [mp_eq, mm_eq]
  rcases hx with ⟨h, -⟩ | ⟨-, rfl | rfl⟩
  · omega
  · -- the left anyon at `-1`: it reads its partner at distance `v + 2`
    rw [msgMi_of_hit (k := v + 2) (by omega) hkτ
          (by
            push_cast
            refine mem_hist_of hH hv (by omega) (by omega) ht1 (Or.inl ⟨by omega, Or.inr ?_⟩)
            ring)
          (fun k h1 h2 hk => by
            rcases site_cases hH hv h1 (by omega) hk with h | h | h <;> omega),
        msgPi_of_no_hit (fun k h1 h2 hk => by
          rcases site_cases hH hv h1 h2 hk with h | h | h <;> omega)]
    split_ifs <;> simp_all
    omega
  · -- the right anyon at `v`: both rays are stale
    rw [msgPi_of_no_hit (fun k h1 h2 hk => by
        rcases site_cases hH hv h1 h2 hk with h | h | h <;> omega),
      msgMi_of_no_hit (fun k h1 h2 hk => by
        rcases site_cases hH hv h1 h2 hk with h | h | h <;> omega)]
    have e1 : (v : ℤ) - ((t + 1) * v : ℕ) ≠ 1 := by push_cast; nlinarith
    have hP : P N v ((v : ℤ) - ((t + 1) * v : ℕ)) = 2 * N + 1 - t := by
      unfold P
      simp only [e1, ↓reduceIte]
      rw [show (v : ℤ) - ((t + 1) * v : ℕ) = -((t : ℤ) * v) by push_cast; ring,
        ediv_neg_mul (by omega)]
      omega
    have hM : M N v ((v : ℤ) + ((t + 1) * v : ℕ)) = 2 * N - t := by
      unfold M
      rw [show (v : ℤ) + ((t + 1) * v : ℕ) = ((t : ℤ) + 2) * v by push_cast; ring,
        ediv_mul (by omega)]
      omega
    rw [hP, hM]
    split_ifs <;> simp_all <;> omega

theorem anyons_Eo_eq (v t : ℕ) : anyons (Eo v t) =
    if t % 2 = 0 then {0, (v : ℤ) + 1} else {-1, (v : ℤ)} := by
  ext x
  rw [mem_anyons_Eo]
  split_ifs with h <;> simp only [mem_insert, mem_singleton] <;> omega

/-- **The oscillation**: up to time `2N` the error set alternates between `[0, v + 1)` and
`[-1, v)`. -/
theorem runFrom_E (hv : 2 ≤ v) : ∀ t ≤ 2 * N, ∀ k ≤ t, (runFrom v (s₀ N v) k).E = Eo v k := by
  intro t
  induction t with
  | zero =>
    intro _ k hk
    obtain rfl : k = 0 := by omega
    simp [runFrom, s₀, Eo]
  | succ t ih =>
    intro htN k hk
    have hH := ih (by omega)
    rcases Nat.lt_or_ge k (t + 1) with hk' | hk'
    · exact hH k (by omega)
    obtain rfl : k = t + 1 := by omega
    rw [runFrom_succ_E, hH t le_rfl]
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · have hf := flipsF_eq_image (step_even hv (by omega) ht hH)
      rw [hH t le_rfl] at hf
      have h1 : ¬ (t + 1) % 2 = 0 := by omega
      rw [hf, anyons_Eo_eq]
      ext x
      unfold Eo
      simp only [ht, h1, ↓reduceIte]
      simp only [image_insert, image_singleton, mem_union, mem_sdiff, mem_Ico, mem_insert,
        mem_singleton]
      omega
    · have hf := flipsF_eq_self (step_odd hv (by omega) ht hH)
      rw [hH t le_rfl] at hf
      have h0 : ¬ t % 2 = 0 := by omega
      have h1 : (t + 1) % 2 = 0 := by omega
      rw [hf, anyons_Eo_eq]
      ext x
      unfold Eo
      simp only [h0, h1, ↓reduceIte]
      simp only [mem_union, mem_sdiff, mem_Ico, mem_insert, mem_singleton]
      omega

end Osc

/-- **Erosion from arbitrary messages is false at every finite speed `v ≥ 2`.** For all `C, C₀`
the hypothesis `ErosionV v C C₀` fails: the error set `[0, v + 1)` with suitable initial messages
of size about `2 (C (v + 1) + C₀)` is not cleared after `C (v + 1) + C₀` steps.

So the 1D erosion statement used in `LakeFin.background_decodedV` cannot hold for arbitrary
initial messages; the clearing time must depend on the messages. -/
theorem not_erosionV {v : ℕ} (hv : 2 ≤ v) (C C₀ : ℕ) : ¬ ErosionV v C C₀ := by
  intro h
  set N := C * (v + 1) + C₀
  have hE := h (Osc.s₀ N v) 0 ((v : ℤ) + 1) (by simp [Osc.s₀]) (2 * N) (by
    simp only [N]
    push_cast
    nlinarith)
  rw [Osc.runFrom_E hv (2 * N) le_rfl (2 * N) le_rfl] at hE
  unfold Osc.Eo at hE
  simp only [show 2 * N % 2 = 0 by omega, ↓reduceIte] at hE
  have : (0 : ℤ) ∈ Ico (0 : ℤ) ((v : ℤ) + 1) := by simp
  rw [hE] at this
  simp at this

end LakeFin
