/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.SiteLoad
import FTQCLean.Machine.Transport.NetworkScore

/-!
# A simultaneous lower bound on expected crossing weights

A CZ is deterministic. For each intervening wire use a single multiple
of its survival probability, independent of the partition. Clipping
the incidence statistic at two is what allows the exponential test to
be converted to a linear one without a tail assumption.
-/

open Finset Real Module AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport.PhaseNoise.SiteLaw

variable {A δ B J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {ν : Conf A → PhaseNoise A} {κ : SiteLaw A} {s k : ℝ}
  {C : StabCode δ} {M : B → Pauli δ} {G : J → Pauli δ} {w d : ℕ}

private theorem unit_price (s : ℝ) {z : ℝ} (h₀ : 0 ≤ z) (h₁ : z ≤ 2) :
    exp (z * s) - 1 ≤ slope s * z := by
  have h := convexOn_exp.2 (Set.mem_univ (2 * s)) (Set.mem_univ 0)
    (by positivity : 0 ≤ z / 2) (by linarith : 0 ≤ 1 - z / 2) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
  rw [show z / 2 * (2 * s) = z * s by ring] at h
  unfold slope
  linarith only [h]

private theorem charged_contacts (E : List Link) (z : Link → ℝ) (s : ℝ)
    (hz : ∀ e, z e.swap = z e) :
    (E.map fun e => exp (z e * s)).prod =
      exp (s * (E.map fun e => ((z e : ℝ) + z e.swap) / 2).sum) := by
  induction E with
  | nil => simp
  | cons e E ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, mul_add, exp_add,
      ih, hz, add_self_div_two, mul_comm s (z e : ℝ)]

/-- A linear upper bound on the logarithmic partition price for
any symmetric statistic worth at most two per link. -/
theorem price (κ : SiteLaw A) (params : Params) (c : Conf A) (σ : List (Op A))
    (hs : 0 ≤ s)
    (z : Link → ℝ) (hz : ∀ e, z e.swap = z e)
    (h₀ : ∀ e, 0 ≤ z e) (hz' : ∀ e, z e ≤ 2) :
    κ.networkProduct params c (fun e => exp (z e * s)) σ ≤
      exp (κ.traffic params c s σ z) := by
  induction σ generalizing c with
  | nil => simp [networkProduct, traffic]
  | cons o r ih =>
    let d : Conf A := (Machine params A).next c o
    let W := fun i => κ.linkFactor params c (fun e => exp (z e * s)) o r i
    have hn (i : A) (_ : i ∈ coupled o) : 0 ≤ W i := by
      exact add_nonneg zero_le_one
        (mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg (h₀ _) hs)))
          (κ.survival_nonneg ..))
    have hw (i : A) (_ : i ∈ coupled o) : W i ≤
        exp (slope s * κ.survival params c o r i * z (segment params c o r i)) := by
      refine le_trans ?_ (add_one_le_exp _)
      change 1 + (exp (z (segment params c o r i) * s) - 1) * _ ≤ _
      linarith only [mul_le_mul_of_nonneg_right
        (unit_price s (h₀ _) (hz' (segment params c o r i)))
        (κ.survival_nonneg params c o r i)]
    have hm := prod_le_prod₀ hn hw
    rw [← exp_sum] at hm
    rw [networkProduct, traffic_cons, charged_contacts _ _ s hz, exp_add, exp_add]
    exact (mul_le_mul_of_nonneg_left (ih d) (mul_nonneg (exp_pos _).le
      (prod_nonneg hn))).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm (exp_pos _).le) (exp_pos _).le)

private theorem symmetric {U : Finset Point} (P : Finpartition U) (e : Link) :
    incidences P e.swap = incidences P e := by
  refine sum_congr rfl fun V _ => ?_
  simp only [crosses, Prod.fst_swap, Prod.snd_swap]
  exact if_congr iff_comm rfl rfl

/-- One and the same deterministic measure meets the demand of every
light partition. It can therefore be used to choose the partition. -/
theorem Split.requires (K : κ.Split ν params)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hs : 0 ≤ s)
    (hs' : blockWidth (Fintype.card δ) d w * s ≤ log 2)
    (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hd' : 0 < d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w)
    {g f : δ ↪ A} {a : A → F2} {r : List F2 → Outside f → B → F2}
    {F : List F2 → Outside f → Pauli δ}
    (hscore : exp k ≤ exp (survivingDemand (Fintype.card δ) C.numLogical d w 0 * s) *
      evolve ν params c σ (wordScore M g f a r F)) (U : Finset Point) :
    LinkMeasure.Requires (Conf.pos tr.finalConf ∘ f) (κ.traffic params c s σ) d U k := by
  intro P hP
  have ht := K.price_test (c := c) (σ := σ) hM g f a r F (incidences P)
    (incidences_same P) s (survivingDemand (Fintype.card δ) C.numLogical d w 0 * s) (by
      intro R ha t ht
      let m := blockWidth (Fintype.card δ) d w
      have he := common_demand hd hd' hG hw inf_le_left ht (network_checks hr ha f C) _ hP
      have hi : ∑ V ∈ P.parts, crossings (wireNetwork params c σ R) V =
          ((wireNetwork params c σ R).map (incidences P)).sum := by
        generalize wireNetwork params c σ R = E
        induction E with
        | nil => simp [crossings]
        | cons e E ih =>
          unfold crossings at ih ⊢
          simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih, incidences]
      rw [hi] at he
      have hv : survivingDemand (Fintype.card δ) C.numLogical d w 0 ≤
          ((wireNetwork params c σ R).map (incidences P)).sum + m * t := by
        simp only [survivingDemand, m, Nat.mul_zero, Nat.sub_zero] at he ⊢
        exact Nat.sub_le_iff_le_add.mp he
      have h' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv : (_ : ℝ) ≤ _) hs
      rw [Nat.cast_add, Nat.cast_mul, add_mul] at h'
      refine h'.trans (add_le_add le_rfl ?_)
      rw [mul_right_comm]
      exact (mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg t)).trans_eq (mul_comm ..))
  exact exp_le_exp.mp (hscore.trans (ht.trans (κ.price params c σ hs
    (fun e => incidences P e) (fun e => congrArg _ (symmetric P e)) (fun _ => by positivity)
    (fun e => by exact_mod_cast incidences_le P e))))

end AtomArray.Transport.PhaseNoise.SiteLaw
