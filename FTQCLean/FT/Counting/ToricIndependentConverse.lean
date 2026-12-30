/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricErasureBounds
import FTQCLean.FT.Counting.ToricVotePauli

/-!
# A converse for independent data and readout noise

New finite-size result for the phenomenological toric memory. Compare
binary prediction with independent erasures, lift erased cycles to hidden
histories, and use dual percolation in disjoint time windows. Controlling
all three nonconstant characters bounds the probability of correctly
recovering *both* winding bits. The decoder can use every noisy sample
and the perfect terminal record. No computational limitation is assumed.
-/

open Finset BinaryInformation Toric.Percolation

namespace Toric.Spacetime.Erased

variable {L T B M : ℕ} {p q u v r : ℝ}

/-- A finite comparison using `M` full, disjoint blocks of length `B`.
The number `r` bounds each block's dual obstruction probability. -/
structure Windows (L T B M : ℕ) (p q r : ℝ) : Prop where
  time : 1 ≤ T
  data : 0 ≤ p
  data' : p ≤ 1
  meas : 0 ≤ q
  meas' : q ≤ 1
  full : M * B ≤ T
  nonneg : 0 ≤ r
  single : ∀ o j, (j + 1) * B ≤ T → eventProb (faultWeight (erasure (iidRate p q)))
    (fun E : Finset (Location L T) => Wraps o (dualEdges (plane B j E)ᶜ)) ≤ r

/-- The site estimate charges each missing column once, including checks. -/
theorem Windows.of_sites (hL : 2 ≤ L) (hT : 1 ≤ T) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hfull : M * B ≤ T) (hu : (1 - 2 * p) ^ (2 * B) ≤ u)
    (hv : 4 * B * (1 / 2 - q) ^ 2 ≤ v) (hsmall : 2 * u + v ≤ r) :
    Windows L T B M p q (Sites.bound L r) := by
  have hu0 : 0 ≤ u := (show 0 ≤ (1 - 2 * p) ^ (2 * B) by rw [pow_mul]; positivity).trans hu
  have hv0 : 0 ≤ v := le_trans (by positivity) hv
  have hr : 0 ≤ r := le_trans (by positivity) hsmall
  refine ⟨hT,hp,hp',hq,hq',hfull,Sites.bound_nonneg _ hr,fun o j hj => ?_⟩
  refine (prob_dual_plane_sites hL hp hp' hq hq' hj hu hv o).trans ?_
  unfold Sites.bound
  gcongr

/-- The cut estimate can be preferable when almost all check samples are erased. -/
theorem Windows.of_cut (hL : 2 ≤ L) (hT : 1 ≤ T) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hfull : M * B ≤ T) (hu : (1 - 2 * p) ^ (2 * B) ≤ u)
    (hv : 4 * B * (1 / 2 - q) ^ 2 ≤ v ^ 4) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (hr : u + 2 * v < 1 / 3) :
    Windows L T B M p q (cutWrapBound L (u + 2 * v)) :=
  ⟨hT,hp,hp',hq,hq',hfull,cutWrapBound_nonneg _ (by positivity) hr,fun o _ hj =>
    prob_dual_plane hL hp hp' hq hq' hj hu hv hu0 hv0 hr o⟩

private def character (x : F2) : ℝ := if x = 0 then 1 else -1

private theorem character_add (x y : F2) :
    character (x + y) = character x * character y := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one y with rfl | rfl <;> simp [character,F2.add_self]

private theorem character_sq (x : F2) : character x ^ 2 = 1 := by
  unfold character
  split <;> norm_num

private theorem compatible (hL : 2 ≤ L) (cut : Site L) (c : F2 × F2) :
    Compatible (fun S : Finset (Location L T) => chainBoundary (ofSet S))
      (fun S => character (project (ofSet S) ⬝ᵥ dualLoops cut c)) where
  add := boundary_symmDiff hL
  mul A B := by rw [project_symmDiff, add_dotProduct, character_add]
  unit _ := character_sq _

/-- The mean residual sign is the prediction advantage for a winding parity. -/
noncomputable def bias (cut : Site L) (d : Vote.Recovery L T) (p q : ℝ) (c : F2 × F2) : ℝ :=
  ∑ S : Finset (Location L T), character ((project (ofSet S) + d (record (ofSet S))) ⬝ᵥ
    dualLoops cut c) * faultWeight (iidRate p q) S

/-- **All nonzero logical parities become unpredictable.** The square of
any decoder's advantage is at most the probability that a dual obstruction
persists in every block. -/
theorem Windows.bias_sq_le (h : Windows L T B M p q r) (hL : 2 ≤ L)
    (cut : Site L) (d : Vote.Recovery L T) {c : F2 × F2} (hc : c ≠ 0) :
    bias cut d p q c ^ 2 ≤ r ^ M := by
  classical
  obtain ⟨o,ho⟩ : ∃ o : Bool, (if o then c.1 else c.2) ≠ 0 := by
    by_cases h1 : c.1 = 0
    · exact ⟨false,fun h2 => hc (Prod.ext h1 h2)⟩
    exact ⟨true,h1⟩
  have witness (E : Finset (Location L T)) (he : ¬ obstructed B M o E) :
      ∃ A ⊆ E, chainBoundary (ofSet A) = 0 ∧
        character (project (ofSet A) ⬝ᵥ dualLoops cut c) = -1 := by
    unfold obstructed at he
    push Not at he
    obtain ⟨j,-,hj⟩ := he
    obtain ⟨A,hA,hb,hc'⟩ := logical_of_no_dual hL h.time cut c ho hj
    exact ⟨A,hA,hb, by simp [hc',character]⟩
  have key := (compatible (T := T) hL cut c).advantage_le
    (iidRate_nonneg h.data h.meas) (iidRate_le_one h.data' h.meas')
    (fun E => ¬ obstructed B M o E) witness
    (fun δ => character (d (Fin.partialSum δ) ⬝ᵥ dualLoops cut c)) (fun _ => character_sq _)
  have prob := prob_obstructed_le h.data h.data' h.meas h.meas' h.full
    h.nonneg o (h.single o)
  simp only [integrate_detectors, not_not] at key
  rw [sum_filter_eq_eventProb] at key
  refine le_trans (le_of_eq ?_) (key.trans prob)
  unfold bias
  congr 1
  exact sum_congr rfl fun S _ => by rw [add_comm (project _), add_dotProduct, character_add]

private theorem fourier (cut : Site L) (e : Edge L → F2) :
    1 + character (e ⬝ᵥ dualLoops cut (1,0)) + character (e ⬝ᵥ dualLoops cut (0,1)) +
      character (e ⬝ᵥ dualLoops cut (1,1)) = if winding cut e = 0 then 4 else 0 := by
  obtain ⟨x,y,hxy⟩ : ∃ x y, winding cut e = (x,y) := ⟨_,_,rfl⟩
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
      norm_num [dotProduct_dualLoops,hxy,character,F2.add_self,Prod.ext_iff]

/-- **Independent-noise converse, one CSS sector.** If the obstruction
probability tends to zero the failure probability is at least `3/4 - o(1)`.
It is not necessary for the proposed correction to fit the syndrome. -/
theorem Windows.failure_ge (h : Windows L T B M p q r) (hL : 2 ≤ L) (d : Vote.Recovery L T) :
    3 / 4 * (1 - Real.sqrt (r ^ M)) ≤
      Vote.failure hL d (faultWeight (iidRate p q)) := by
  classical
  have : NeZero L := ⟨by omega⟩
  let cut : Site L := (0,0)
  have upper := fun c hc => Real.le_sqrt_of_sq_le (h.bias_sq_le hL cut d (c := c) hc)
  have lb : 4 * (1 - Vote.failure hL d (faultWeight (iidRate p q))) ≤
      1 + bias cut d p q (1,0) + bias cut d p q (0,1) + bias cut d p q (1,1) := by
    let w : Finset (Location L T) → ℝ := faultWeight (iidRate p q)
    have hw : ∑ S, w S = 1 := sum_faultWeight _
    unfold Vote.failure bias
    rw [sum_filter, ← hw, ← sum_sub_distrib, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    let e := project (ofSet S) + d (record (ofSet S))
    have h0 : 0 ≤ w S := faultWeight_nonneg (iidRate_nonneg h.data h.meas)
      (iidRate_le_one h.data' h.meas') _
    have h1 := congrArg (fun x : ℝ => x * w S) (fourier cut e)
    rw [add_mul, add_mul, add_mul, one_mul] at h1
    change 4 * (w S - (if e ∉ (toricCode L hL).C_Z then w S else 0)) ≤ _
    rw [h1]
    split
    · rw [sub_self, mul_zero]
      split <;> positivity
    · next hgood =>
      have hs := ((correction_iff hL cut _ _).mp (not_not.mp hgood)).2
      have hz : winding cut e = 0 := by
        unfold e
        rw [map_add, hs, CharTwo.add_eq_zero]
      simp [hz]
  linarith [upper (1,0) (by simp [Prod.ext_iff]), upper (0,1) (by simp [Prod.ext_iff]),
    upper (1,1) (by simp [Prod.ext_iff])]

end Toric.Spacetime.Erased
