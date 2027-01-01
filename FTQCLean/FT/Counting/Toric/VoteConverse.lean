/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Toric.VoteAmbiguity

/-!
# A quadratic obstruction for toric memory near random readout

New converse to the voting guarantee. When `δ = 1/2 - q` is small, even
an arbitrary decoder using the complete measurement record can be forced
to fail with probability at least one half at data rate `125 δ²`. There
must be enough time for a block of order `δ⁻²`. The same construction gives
a quantitative finite-size lower bound at smaller data rates.

This is a worst-case **local stochastic** obstruction. It uses specifically
correlated readouts and does not assert an impossibility for iid errors.
-/

open Finset BalancedMask IsLocalStochastic.DisjointExperiments

namespace Toric.Spacetime.Vote

variable {L T n m : ℕ} {p q a : ℝ}

abbrev Recovery (L T : ℕ) := (Fin (T + 2) → Site L → F2) → Edge L → F2

open Classical in
/-- The event being charged is physical failure modulo Z stabilizers. -/
noncomputable def failure (hL : 2 ≤ L) (d : Recovery L T) (w : Finset (Location L T) → ℝ) : ℝ :=
  ∑ S with project (ofSet S) + d (record (ofSet S)) ∉ (toricCode L hL).C_Z, w S

/-- A single distribution defeats every record-only recovery. -/
def Hard (hL : 2 ≤ L) (T : ℕ) (p q u : ℝ) : Prop :=
  ∃ w : Finset (Location L T) → ℝ, IsLocalStochastic w (Sum.elim (fun _ => p) fun _ => q) ∧
    ∀ d, u ≤ failure hL d w

namespace Converse

private theorem partition (L : ℕ) : ∃ C : Finset (Fin L),
    C.card ≤ (L + 1) / 2 ∧ Cᶜ.card ≤ (L + 1) / 2 := by
  have h : L / 2 ≤ L := by omega
  refine ⟨univ.image (Fin.castLE h), ?_⟩
  rw [card_compl, card_image_of_injective _ (Fin.castLE_injective _), card_univ,
    Fintype.card_fin, Fintype.card_fin]
  omega

private def arm (C : Finset (Fin L)) : Bool → Draw (Fin L) n → Finset (Slot (Fin L) n)
  | false, x => faults (finRotate L) C x
  | true, x => faults (finRotate L) Cᶜ (opposite x)

private theorem arm_le (hL : 2 ≤ L)
    (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (hm : (1 / 2 - q) * m ≤ 1 / 10)
    (hn : 4 * n * (1 / 2 - q) ≤ m) (hn' : 0 < n)
    (hp : 0 ≤ p) (ha : 0 ≤ a) (ha' : a ≤ 1) (hap : 25 / 16 * a ≤ 2 * n * p)
    {C : Finset (Fin L)} (hC : C.card ≤ (L + 1) / 2) (hC' : Cᶜ.card ≤ (L + 1) / 2)
    (i : Bool) (b : Region L T n) (R : Finset (Slot (Fin L) n)) :
    a ^ ((L + 1) / 2) * ((univ.filter fun x => R ⊆ arm C i x).card : ℝ) ≤
      Fintype.card (Draw (Fin L) n) *
        ∏ z ∈ R, Sum.elim (fun _ => p) (fun _ => q) (label (b,z)) := by
  have eq (z : Slot (Fin L) n) :
      Sum.elim (fun _ => p) (fun _ => q) (label (b,z)) =
      Sum.elim (fun _ => p) (fun _ => q) z := by cases z <;> rfl
  simp only [eq]
  have lim {D : Finset (Fin L)} (hd : D.card ≤ (L + 1) / 2) :=
    faults_le (finRotate L) (rotate_ne hL) hq hq' hm hn hn' hp ha ha' hap hd R
  cases i with
  | false => exact lim hC
  | true =>
    refine le_trans ?_ (lim hC')
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (by positivity)
    exact card_le_card_of_injOn opposite
      (fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩) opposite.injective.injOn

/-- **Finite-size lower bound.** In each disjoint block of `2 n` rounds on a
row, the unrestricted pair of histories costs at most `⌈L/2⌉` data errors.
The dilution `a` may be as large as `min 1 (32 n p / 25)`. -/
theorem hard (hL : 2 ≤ L)
    (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (hm : (1 / 2 - q) * m ≤ 1 / 10)
    (hn : 4 * n * (1 / 2 - q) ≤ m) (hn' : 0 < n) (hT : 2 * n ≤ T)
    (hp : 0 ≤ p) (ha : 0 ≤ a) (ha' : a ≤ 1) (hap : 25 / 16 * a ≤ 2 * n * p) :
    Hard hL T p q (min 1 ((L : ℝ) * (T / (2 * n) : ℕ) * a ^ ((L + 1) / 2)) / 2) := by
  classical
  obtain ⟨C,hC,hC'⟩ := partition L
  have hcard : 0 < Fintype.card (Region L T n × Draw (Fin L) n) := by
    have hdiv := Nat.div_pos hT (by omega)
    have hdraw := draws_pos (Fin L) hn'
    rw [Fintype.card_prod, show Fintype.card (Region L T n) = L * (T / (2 * n)) by
      simp [Region]]
    exact Nat.mul_pos (Nat.mul_pos (by omega) hdiv) hdraw
  obtain ⟨w,noise,lower⟩ := exists_law
    (p := (Sum.elim (fun _ => p) fun _ => q : Location L T → ℝ))
    (by rintro (_ | _) <;> assumption) label label_inj (arm C) hcard
    (pow_nonneg ha ((L + 1) / 2)) (arm_le hL hq hq' hm hn hn' hp ha ha' hap hC hC')
  refine ⟨w,noise,fun d => ?_⟩
  have h := lower (fun S => project (ofSet S) + d (record (ofSet S)) ∉ (toricCode L hL).C_Z)
    (fun z => miss hL d z.1 C z.2)
  rw [show Fintype.card (Region L T n) = L * (T / (2 * n)) by simp [Region], Nat.cast_mul] at h
  exact h

end Converse

/-- Crossover of the short-run scale and the long-run readout scale.
The factor 40 is a convenient choice of normalization. -/
noncomputable def scale (T : ℕ) (q : ℝ) : ℝ := max (1 / T) (40 * (1 / 2 - q) ^ 2)

theorem scale_pos (hT : 1 ≤ T) (q : ℝ) : 0 < scale T q := by
  have ht : 0 < T := hT
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem scale_time (hT : 1 ≤ T) (q : ℝ) : 1 ≤ T * scale T q := by
  have ht : 0 < T := hT
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < T)).mp (le_max_left _ _)

theorem scale_readout (T : ℕ) (q : ℝ) : 40 * (1 / 2 - q) ^ 2 ≤ scale T q := le_max_right _ _

namespace Converse

private theorem block_exists (hT : 2 ≤ T) (hq : 2 / 5 ≤ q) (hq' : q ≤ 1 / 2) :
    ∃ n : ℕ, 0 < n ∧ 2 * n ≤ T ∧
      1 / 2 ≤ 2 * n * scale T q ∧ 2 * n * scale T q ≤ 1 := by
  have hs := scale_pos (by omega : 1 ≤ T) q
  have ht : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hmax : scale T q ≤ 1 / 2 := by
    refine max_le (one_div_le_one_div_of_le (by norm_num) ht) ?_
    nlinarith
  let n := ⌊1 / (2 * scale T q)⌋₊
  have hn : 0 < n :=
    Nat.floor_pos.mpr ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have he : 2 * n * scale T q ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * scale T q)).mp
      (Nat.floor_le (show 0 ≤ 1 / (2 * scale T q) by positivity))
    unfold n
    linarith
  have ht' : 2 * (n : ℝ) ≤ T := le_of_mul_le_mul_right
    (he.trans (scale_time (by omega : 1 ≤ T) q)) hs
  refine ⟨n,hn,by exact_mod_cast ht',?_,he⟩
  have hf : (1 : ℝ) < (n + 1 : ℝ) * (2 * scale T q) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_right hn' hs.le]

private theorem bias_parameter (hq : 2 / 5 ≤ q) (hq' : q ≤ 1 / 2)
    (he : 2 * n * scale T q ≤ 1) :
    ∃ m : ℕ, (1 / 2 - q) * m ≤ 1 / 10 ∧ 4 * n * (1 / 2 - q) ≤ m := by
  rcases hq'.eq_or_lt with rfl | h
  · exact ⟨0,by norm_num,by norm_num⟩
  have hd := sub_pos.mpr h
  let m := ⌊(1 / 10) / (1 / 2 - q)⌋₊
  have hm : 1 ≤ m := Nat.floor_pos.mpr ((le_div_iff₀ hd).mpr (by linarith))
  refine ⟨m, ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  apply le_of_mul_le_mul_right _ hd
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hf : (1 : ℝ) / 10 < (m + 1 : ℝ) * (1 / 2 - q) :=
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have hn := mul_le_mul_of_nonneg_left (scale_readout T q) (Nat.cast_nonneg (α := ℝ) n)
  nlinarith [mul_le_mul_of_nonneg_right hm' hd.le]

private theorem copies_le (hn : 0 < n) (ht : 2 * n ≤ T) (he : 2 * n * scale T q ≤ 1) :
    max 1 (T * scale T q / 2) ≤ (↑(T / (2 * n)) : ℝ) := by
  have hd : 0 < 2 * n := by omega
  have hpos : (1 : ℝ) ≤ (↑(T / (2 * n)) : ℝ) := by exact_mod_cast Nat.div_pos ht hd
  refine max_le hpos ?_
  let k := T / (2 * n)
  have hmul : T < (k + 1) * (2 * n) := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hm : (T : ℝ) < ((k : ℝ) + 1) * (2 * n) := by exact_mod_cast hmul
  have hu := mul_lt_mul_of_pos_right hm (scale_pos (by omega : 1 ≤ T) q)
  rw [mul_assoc] at hu
  have hb : T * scale T q < k + (1 : ℝ) :=
    hu.trans_le (mul_le_of_le_one_right (by positivity) he)
  change (T : ℝ) * scale T q / 2 ≤ k
  change (1 : ℝ) ≤ k at hpos
  linarith

end Converse

/-- **Uniform finite-size converse.** This includes arbitrarily short runs
(`T ≥ 2`) and the endpoint `q = 1/2`. For any `0 ≤ a ≤ 1`, the obstruction has
the power `a^⌈L/2⌉`, times a row count and a number of temporal blocks. -/
theorem hard_scale (hL : 2 ≤ L) (hT : 2 ≤ T) (hq : 2 / 5 ≤ q) (hq' : q ≤ 1 / 2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 25 / 8 * scale T q * a ≤ p) :
    Hard hL T p q (min 1 ((L : ℝ) * max 1 (T * scale T q / 2) * a ^ ((L + 1) / 2)) / 2) := by
  obtain ⟨n,hn,ht,hs,he⟩ := Converse.block_exists hT hq hq'
  obtain ⟨m,hm,hb⟩ := Converse.bias_parameter hq hq' he
  have h₀ := scale_pos (by omega : 1 ≤ T) q
  have hap : 25 / 16 * a ≤ 2 * n * p := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2 * (n : ℝ)))
    nlinarith [mul_le_mul_of_nonneg_right hs ha]
  obtain ⟨w,hw,fail⟩ := Converse.hard hL (by linarith) hq' hm hb hn ht
    (le_trans (by positivity) hp) ha ha' hap
  refine ⟨w,hw,fun d => le_trans ?_ (fail d)⟩
  have h := Converse.copies_le hn ht he
  gcongr

/-- **Quadratic obstruction.** At `p ≥ max (25 / (8 T)) (125 δ²)` there is a
single admissible law on which no record-only correction beats a coin flip. -/
theorem hard_half (hL : 2 ≤ L) (hT : 2 ≤ T) (hq : 2 / 5 ≤ q) (hq' : q ≤ 1 / 2)
    (hp : 25 / 8 * scale T q ≤ p) : Hard hL T p q (1 / 2) := by
  have h := hard_scale hL hT hq hq' (a := 1) zero_le_one le_rfl (by simpa using hp)
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  rwa [one_pow, mul_one, min_eq_left (one_le_mul_of_one_le_of_one_le hl (le_max_left _ _))] at h

end Toric.Spacetime.Vote
