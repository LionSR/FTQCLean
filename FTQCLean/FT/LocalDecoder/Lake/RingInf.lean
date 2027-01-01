/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.InfRuns

/-!
# Lake's decoder with instantaneous messages on a ring

E. Lake, arXiv:2506.03266v4, works on the torus `ℤ_L^D` (Sec. 2.1). This file defines the
decoder of `LakeInf` (`v = ∞`) on the ring `ℤ_L`. The edges are `⟨x, x+1 mod L⟩`, `x ∈ [0, L)`,
and an error set is a `Finset ℤ` inside `[0, L)`.

* `LakeRing.anyons`: the sites `x` whose two edges `x - 1 mod L` and `x` differ.
* `LakeRing.MoveR`, `LakeRing.MoveL`: an anyon moves clockwise if its nearest other anyon clockwise,
  at distance `(y - x) mod L`, is strictly nearer than every other anyon anticlockwise, at distance
  `(x - z) mod L`; symmetrically. It does not move on a tie.
* `LakeRing.step`: OR feedback, as on the line.

## Main results

* `LakeRing.step_eq_lift`: the ring step is the line step of five copies of the configuration,
  restricted to `[0, L)`. So the ring decoder sees, from each site, exactly what the line decoder
  sees from the middle copy.
-/

open Finset

namespace LakeRing

variable {L : ℤ}

/-- The anyons of `E ⊆ [0, L)` on the ring `ℤ_L`. -/
def anyons (L : ℤ) (E : Finset ℤ) : Finset ℤ :=
  (Ico 0 L).filter fun x => decide ((x - 1) % L ∈ E) ≠ decide (x ∈ E)

/-- The clockwise distance from `x` to `y`. -/
def cw (L x y : ℤ) : ℤ := (y - x) % L

/-- The anyon at `x` moves clockwise. -/
def MoveR (L : ℤ) (E : Finset ℤ) (x : ℤ) : Prop :=
  ∃ y ∈ anyons L E, y ≠ x ∧ ∀ z ∈ anyons L E, z ≠ x → cw L x y < cw L z x

/-- The anyon at `x` moves anticlockwise. -/
def MoveL (L : ℤ) (E : Finset ℤ) (x : ℤ) : Prop :=
  ∃ z ∈ anyons L E, z ≠ x ∧ ∀ y ∈ anyons L E, y ≠ x → cw L z x < cw L x y

open Classical in
/-- The edges flipped: `⟨e, e+1⟩` if the anyon at `e` moves clockwise or the anyon at `e + 1 mod L`
moves anticlockwise. -/
noncomputable def flips (L : ℤ) (E : Finset ℤ) : Finset ℤ :=
  (Ico 0 L).filter fun e => (e ∈ anyons L E ∧ MoveR L E e) ∨
    ((e + 1) % L ∈ anyons L E ∧ MoveL L E ((e + 1) % L))

/-- One step of the decoder on the ring. -/
noncomputable def step (L : ℤ) (E : Finset ℤ) : Finset ℤ :=
  (E \ flips L E) ∪ (flips L E \ E)

/-- Five copies of `E`, at offsets `-2L, …, 2L`. -/
def lift (L : ℤ) (E : Finset ℤ) : Finset ℤ :=
  (range 5).biUnion fun k => E.image (· + ((k : ℤ) - 2) * L)

/-- `E` lies in `[0, L)`. -/
def InRange (L : ℤ) (E : Finset ℤ) : Prop := ∀ e ∈ E, 0 ≤ e ∧ e < L

theorem emod_decomp (hL : 0 < L) (e : ℤ) :
    e = e % L + L * (e / L) ∧ 0 ≤ e % L ∧ e % L < L :=
  ⟨by have := Int.emod_add_ediv_mul e L; linarith, Int.emod_nonneg _ hL.ne',
    Int.emod_lt_of_pos _ hL⟩

theorem mem_lift (hL : 0 < L) {E : Finset ℤ} (hE : InRange L E) {e : ℤ} :
    e ∈ lift L E ↔ -2 * L ≤ e ∧ e < 3 * L ∧ e % L ∈ E := by
  unfold lift
  simp only [mem_biUnion, mem_range, mem_image]
  constructor
  · rintro ⟨k, hk, a, ha, rfl⟩
    have := hE a ha
    have hmod : (a + ((k : ℤ) - 2) * L) % L = a := by
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt this.1 this.2]
    refine ⟨?_, ?_, by rw [hmod]; exact ha⟩
    · have : (0 : ℤ) ≤ k := by positivity
      nlinarith
    · have : (k : ℤ) ≤ 4 := by exact_mod_cast (show k ≤ 4 by omega)
      nlinarith
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨he, hr0, hr1⟩ := emod_decomp hL e
    set q := e / L
    have hq1 : -2 ≤ q := by
      by_contra h; push Not at h
      have : L * q ≤ L * (-3) := mul_le_mul_of_nonneg_left (by omega) hL.le
      linarith
    have hq2 : q ≤ 2 := by
      by_contra h; push Not at h
      have : L * 3 ≤ L * q := mul_le_mul_of_nonneg_left (by omega) hL.le
      linarith
    refine ⟨(q + 2).toNat, by omega, e % L, h3, ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    linarith


theorem mem_anyons {E : Finset ℤ} {x : ℤ} :
    x ∈ anyons L E ↔ (0 ≤ x ∧ x < L) ∧ decide ((x - 1) % L ∈ E) ≠ decide (x ∈ E) := by
  simp [anyons]

theorem sub_one_emod (x : ℤ) : (x % L - 1) % L = (x - 1) % L := by
  rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl L), ← Int.sub_emod]

/-- The anyons of the lift are the copies of the ring's anyons. -/
theorem mem_anyons_lift (hL : 0 < L) {E : Finset ℤ} (hE : InRange L E) {x : ℤ}
    (h1 : -2 * L < x) (h2 : x < 3 * L) :
    x ∈ LakeInf.anyons (lift L E) ↔ x % L ∈ anyons L E := by
  obtain ⟨-, hr0, hr1⟩ := emod_decomp hL x
  have hA : x - 1 ∈ lift L E ↔ (x - 1) % L ∈ E := by
    rw [mem_lift hL hE]; exact ⟨fun h => h.2.2, fun h => ⟨by omega, by omega, h⟩⟩
  have hB : x ∈ lift L E ↔ x % L ∈ E := by
    rw [mem_lift hL hE]; exact ⟨fun h => h.2.2, fun h => ⟨by omega, by omega, h⟩⟩
  rw [LakeInf.mem_anyons, mem_anyons]
  simp only [hA, hB, sub_one_emod, hr0, hr1, and_self, true_and]

theorem cw_pos {x y : ℤ} (hx : 0 ≤ x ∧ x < L) (hy : 0 ≤ y ∧ y < L) (hxy : y ≠ x) :
    0 < cw L x y ∧ cw L x y < L := by
  have hL : 0 < L := by omega
  obtain ⟨he, hr0, hr1⟩ := emod_decomp hL (y - x)
  refine ⟨lt_of_le_of_ne hr0 fun h => hxy ?_, hr1⟩
  unfold cw at h
  have : y - x = L * ((y - x) / L) := by rw [← h] at he; linarith
  set q := (y - x) / L
  have hq : q = 0 := by
    by_contra hq
    rcases lt_or_gt_of_ne hq with hq | hq
    · have : L * q ≤ L * (-1) := mul_le_mul_of_nonneg_left (by omega) hL.le
      linarith
    · have : L * 1 ≤ L * q := mul_le_mul_of_nonneg_left (by omega) hL.le
      linarith
  rw [hq, mul_zero] at this
  linarith

theorem emod_of_mem {x : ℤ} (h0 : 0 ≤ x) (h1 : x < L) : x % L = x := Int.emod_eq_of_lt h0 h1

theorem cw_eq (x d : ℤ) (hd0 : 0 ≤ d) (hd1 : d < L) :
    cw L (x % L) ((x + d) % L) = d := by
  unfold cw
  rw [← Int.sub_emod, add_sub_cancel_left, Int.emod_eq_of_lt hd0 hd1]

theorem cw_eq' (x d : ℤ) (hd0 : 0 ≤ d) (hd1 : d < L) :
    cw L ((x - d) % L) (x % L) = d := by
  unfold cw
  rw [← Int.sub_emod, sub_sub_cancel, Int.emod_eq_of_lt hd0 hd1]

theorem add_cw_emod {x y : ℤ} (hy : 0 ≤ y ∧ y < L) :
    (x + cw L (x % L) y) % L = y := by
  unfold cw
  have h1 := Int.emod_add_ediv_mul (y - x % L) L
  have h2 := Int.emod_add_ediv_mul x L
  have : x + (y - x % L) % L = y + L * (x / L - (y - x % L) / L) := by linarith
  rw [this, Int.add_mul_emod_self_left, emod_of_mem hy.1 hy.2]

theorem sub_cw_emod {x z : ℤ} (hz : 0 ≤ z ∧ z < L) :
    (x - cw L z (x % L)) % L = z := by
  unfold cw
  have h1 := Int.emod_add_ediv_mul (x % L - z) L
  have h2 := Int.emod_add_ediv_mul x L
  have : x - (x % L - z) % L = z + L * (x / L + (x % L - z) / L) := by linarith
  rw [this, Int.add_mul_emod_self_left, emod_of_mem hz.1 hz.2]


theorem mem_range_of_mem_anyons {E : Finset ℤ} {x : ℤ} (h : x ∈ anyons L E) : 0 ≤ x ∧ x < L :=
  (mem_anyons.1 h).1

theorem sub_L_emod (x : ℤ) : (x - L) % L = x % L := by
  rw [show x - L = x + L * (-1) by ring, Int.add_mul_emod_self_left]

/-- **Clockwise moves agree**: an anyon of the lift at `x ∈ [0, L]` moves right on the line iff
its image moves clockwise on the ring. -/
theorem moveR_lift_iff (hL : 0 < L) {E : Finset ℤ} (hE : InRange L E) {x : ℤ} (hx0 : 0 ≤ x)
    (hxL : x ≤ L) (hxa : x ∈ LakeInf.anyons (lift L E)) :
    LakeInf.MoveR (lift L E) x ↔ MoveR L E (x % L) := by
  classical
  have hxR : x % L ∈ anyons L E := (mem_anyons_lift hL hE (by omega) (by omega)).1 hxa
  have hx' := mem_range_of_mem_anyons hxR
  constructor
  · rintro ⟨y, hyA, hxy, hall⟩
    set S := (anyons L E).filter (· ≠ x % L)
    have hyx : ∀ y ∈ LakeInf.anyons (lift L E), x < y → y - x < L →
        (y % L ∈ S ∧ cw L (x % L) (y % L) = y - x) := by
      intro y hyA hxy hyL
      have hc := cw_eq (L := L) x (y - x) (by omega) hyL
      rw [add_sub_cancel] at hc
      have hyR := (mem_anyons_lift hL hE (by omega) (by omega)).1 hyA
      refine ⟨mem_filter.2 ⟨hyR, fun h => ?_⟩, hc⟩
      rw [h] at hc; unfold cw at hc; rw [sub_self, Int.zero_emod] at hc; omega
    by_cases hS : S.Nonempty
    · obtain ⟨w, hwS, hmin⟩ := S.exists_min_image (cw L (x % L)) hS
      obtain ⟨hwR, hwx⟩ := mem_filter.1 hwS
      refine ⟨w, hwR, hwx, fun z' hz' hzx => ?_⟩
      have hz'r := mem_range_of_mem_anyons hz'
      obtain ⟨he0, he1⟩ := cw_pos hz'r hx' (Ne.symm hzx)
      set e := cw L z' (x % L)
      have hzA : x - e ∈ LakeInf.anyons (lift L E) := by
        rw [mem_anyons_lift hL hE (by omega) (by omega), sub_cw_emod hz'r]; exact hz'
      have h1 := hall (x - e) hzA (by omega)
      have h2 : cw L (x % L) w ≤ y - x := by
        by_cases hyL : y - x < L
        · obtain ⟨hyS, hc⟩ := hyx y hyA hxy hyL
          exact hc ▸ hmin _ hyS
        · exact ((cw_pos hx' (mem_range_of_mem_anyons hwR) hwx).2.le).trans (by omega)
      omega
    · exfalso
      have hzA : x - L ∈ LakeInf.anyons (lift L E) := by
        rw [mem_anyons_lift hL hE (by omega) (by omega), sub_L_emod]; exact hxR
      have h1 := hall (x - L) hzA (by omega)
      exact hS ⟨_, (hyx y hyA hxy (by omega)).1⟩
  · rintro ⟨y', hy'R, hne, hall⟩
    have hy'r := mem_range_of_mem_anyons hy'R
    obtain ⟨hd0, hd1⟩ := cw_pos hx' hy'r hne
    set d := cw L (x % L) y'
    refine ⟨x + d, ?_, by omega, fun z hzA hzx => ?_⟩
    · rw [mem_anyons_lift hL hE (by omega) (by omega), add_cw_emod hy'r]; exact hy'R
    · rw [add_sub_cancel_left]
      by_cases hzL : x - z < L
      · have hzR := (mem_anyons_lift hL hE (by omega) (by omega)).1 hzA
        have hc := cw_eq' (L := L) x (x - z) (by omega) hzL
        rw [sub_sub_cancel] at hc
        have hzx' : z % L ≠ x % L := fun h => by
          rw [h] at hc; unfold cw at hc; rw [sub_self, Int.zero_emod] at hc; omega
        have := hall _ hzR hzx'
        omega
      · omega


theorem add_L_emod (x : ℤ) : (x + L) % L = x % L := by
  rw [show x + L = x + L * 1 by ring, Int.add_mul_emod_self_left]

/-- **Anticlockwise moves agree.** -/
theorem moveL_lift_iff (hL : 0 < L) {E : Finset ℤ} (hE : InRange L E) {x : ℤ} (hx0 : 0 ≤ x)
    (hxL : x ≤ L) (hxa : x ∈ LakeInf.anyons (lift L E)) :
    LakeInf.MoveL (lift L E) x ↔ MoveL L E (x % L) := by
  classical
  have hxR : x % L ∈ anyons L E := (mem_anyons_lift hL hE (by omega) (by omega)).1 hxa
  have hx' := mem_range_of_mem_anyons hxR
  constructor
  · rintro ⟨z, hzA, hzx, hall⟩
    set S := (anyons L E).filter (· ≠ x % L)
    have hzx' : ∀ z ∈ LakeInf.anyons (lift L E), z < x → x - z < L →
        (z % L ∈ S ∧ cw L (z % L) (x % L) = x - z) := by
      intro z hzA hzx hzL
      have hc := cw_eq' (L := L) x (x - z) (by omega) hzL
      rw [sub_sub_cancel] at hc
      have hzR := (mem_anyons_lift hL hE (by omega) (by omega)).1 hzA
      refine ⟨mem_filter.2 ⟨hzR, fun h => ?_⟩, hc⟩
      rw [h] at hc; unfold cw at hc; rw [sub_self, Int.zero_emod] at hc; omega
    by_cases hS : S.Nonempty
    · obtain ⟨w, hwS, hmin⟩ := S.exists_min_image (fun w => cw L w (x % L)) hS
      obtain ⟨hwR, hwx⟩ := mem_filter.1 hwS
      refine ⟨w, hwR, hwx, fun y' hy' hyx => ?_⟩
      have hy'r := mem_range_of_mem_anyons hy'
      obtain ⟨he0, he1⟩ := cw_pos hx' hy'r hyx
      set e := cw L (x % L) y'
      have hyA : x + e ∈ LakeInf.anyons (lift L E) := by
        rw [mem_anyons_lift hL hE (by omega) (by omega), add_cw_emod hy'r]; exact hy'
      have h1 := hall (x + e) hyA (by omega)
      have h2 : cw L w (x % L) ≤ x - z := by
        by_cases hzL : x - z < L
        · obtain ⟨hzS, hc⟩ := hzx' z hzA hzx hzL
          exact hc ▸ hmin _ hzS
        · exact ((cw_pos (mem_range_of_mem_anyons hwR) hx' (Ne.symm hwx)).2.le).trans (by omega)
      omega
    · exfalso
      have hyA : x + L ∈ LakeInf.anyons (lift L E) := by
        rw [mem_anyons_lift hL hE (by omega) (by omega), add_L_emod]; exact hxR
      have h1 := hall (x + L) hyA (by omega)
      exact hS ⟨_, (hzx' z hzA hzx (by omega)).1⟩
  · rintro ⟨z', hz'R, hne, hall⟩
    have hz'r := mem_range_of_mem_anyons hz'R
    obtain ⟨hd0, hd1⟩ := cw_pos hz'r hx' (Ne.symm hne)
    set d := cw L z' (x % L)
    refine ⟨x - d, ?_, by omega, fun y hyA hyx => ?_⟩
    · rw [mem_anyons_lift hL hE (by omega) (by omega), sub_cw_emod hz'r]; exact hz'R
    · rw [sub_sub_cancel]
      by_cases hyL : y - x < L
      · have hyR := (mem_anyons_lift hL hE (by omega) (by omega)).1 hyA
        have hc := cw_eq (L := L) x (y - x) (by omega) hyL
        rw [add_sub_cancel] at hc
        have hyx' : y % L ≠ x % L := fun h => by
          rw [h] at hc; unfold cw at hc; rw [sub_self, Int.zero_emod] at hc; omega
        have := hall _ hyR hyx'
        omega
      · omega


theorem mem_step {E : Finset ℤ} {e : ℤ} : e ∈ step L E ↔ (e ∈ E ↔ e ∉ flips L E) := by
  unfold step
  rw [mem_union, mem_sdiff, mem_sdiff]
  tauto

theorem mem_flips {E : Finset ℤ} {e : ℤ} :
    e ∈ flips L E ↔ (0 ≤ e ∧ e < L) ∧ ((e ∈ anyons L E ∧ MoveR L E e) ∨
      ((e + 1) % L ∈ anyons L E ∧ MoveL L E ((e + 1) % L))) := by
  classical
  unfold flips
  rw [mem_filter, mem_Ico]

theorem step_inRange {E : Finset ℤ} (hE : InRange L E) : InRange L (step L E) := by
  intro e he
  rw [step, mem_union, mem_sdiff, mem_sdiff] at he
  rcases he with ⟨h, -⟩ | ⟨h, -⟩
  · exact hE e h
  · exact (mem_flips.1 h).1

/-- **The ring step is the line step of the lift, restricted to `[0, L)`.** -/
theorem step_eq_lift (hL : 0 < L) {E : Finset ℤ} (hE : InRange L E) :
    step L E = (LakeInf.step (lift L E)).filter fun e => 0 ≤ e ∧ e < L := by
  ext e
  rw [mem_filter]
  by_cases hr : 0 ≤ e ∧ e < L
  · simp only [hr, and_true]
    rw [mem_step, LakeInf.mem_step]
    have he : e ∈ lift L E ↔ e ∈ E := by
      rw [mem_lift hL hE, emod_of_mem hr.1 hr.2]
      exact ⟨fun h => h.2.2, fun h => ⟨by omega, by omega, h⟩⟩
    have h1 : e ∈ LakeInf.anyons (lift L E) ↔ e ∈ anyons L E := by
      rw [mem_anyons_lift hL hE (by omega) (by omega), emod_of_mem hr.1 hr.2]
    have h2 : e + 1 ∈ LakeInf.anyons (lift L E) ↔ (e + 1) % L ∈ anyons L E :=
      mem_anyons_lift hL hE (by omega) (by omega)
    have h3 : e ∈ LakeInf.anyons (lift L E) → (LakeInf.MoveR (lift L E) e ↔ MoveR L E e) :=
      fun ha => by
        rw [moveR_lift_iff hL hE hr.1 hr.2.le ha, emod_of_mem hr.1 hr.2]
    have h4 : e + 1 ∈ LakeInf.anyons (lift L E) →
        (LakeInf.MoveL (lift L E) (e + 1) ↔ MoveL L E ((e + 1) % L)) :=
      fun ha => moveL_lift_iff hL hE (by omega) (by omega) ha
    have key : e ∉ LakeInf.flips (lift L E) ↔ e ∉ flips L E := by
      rw [LakeInf.mem_flips, mem_flips]
      constructor
      · rintro hn ⟨-, (⟨ha, hm⟩ | ⟨ha, hm⟩)⟩
        · exact hn (Or.inl ⟨h1.2 ha, (h3 (h1.2 ha)).2 hm⟩)
        · exact hn (Or.inr ⟨h2.2 ha, (h4 (h2.2 ha)).2 hm⟩)
      · rintro hn (⟨ha, hm⟩ | ⟨ha, hm⟩)
        · exact hn ⟨hr, Or.inl ⟨h1.1 ha, (h3 ha).1 hm⟩⟩
        · exact hn ⟨hr, Or.inr ⟨h2.1 ha, (h4 ha).1 hm⟩⟩
    rw [he, key]
  · simp only [hr, and_false, iff_false]
    intro h
    exact hr (step_inRange hE e h)

end LakeRing
