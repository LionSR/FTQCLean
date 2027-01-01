/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Magic.Sim
import FTQCLean.FT.Tower.Coherent.Reduction

/-!
# Magic state distillation without measurement for noise close to the ideal circuit (Section 15.8.3)

Gottesman, Sections 13.5, 15.3.1, 15.8.3: a round of 15-to-1 distillation gives a wrong magic state
only if a location other than the preparations of the 15 magic states is faulty or two of the
preparations are. For noise that is only close to the ideal circuit in norm, this event has a
representation whose cost is a polynomial in the two rates (`MFGad.dStepC`), so the round is a
reduction in the sense of `CohReduces`.

## Main statements

* `MFGad.LvlT.cohReduces_dist`, `MFGad.LvlT.cohReduces_distN`: one round and `k` rounds of
  distillation.
* `MFGad.dStepC_iterate_le`: after `k` rounds the rates are of the order `(1 / 2) ^ (2 ^ k)`, for
  magic states of rate `1 / 250` and other locations of a rate that depends on `k`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.5, 15.3.1, 15.8.3.
-/

open Finset AmplitudeRep

namespace HilbertMB

/-- `(1 + e) ^ n ≤ 1 + 2 n e` for `n e ≤ 1`. -/
theorem one_add_pow_le_one_add_two_mul {e : ℝ} (he : 0 ≤ e) {n : ℕ} (hn : n * e ≤ 1) :
    (1 + e) ^ n ≤ 1 + 2 * (n * e) := by
  have h0 : 0 ≤ n * e := by positivity
  have h1 : (1 + e) ^ n ≤ Real.exp (n * e) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp e]) n
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := n * e)
    (by rwa [abs_of_nonneg h0]))).2
  nlinarith

namespace MFGad

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The two rates after a round of distillation** for noise close to the ideal circuit: those of
the magic states (`true`) and of the other locations (`false`). -/
def dStepC (r : Bool → ℝ) : Bool → ℝ
  | true => (1 + r false) ^ 178 * (1 + 105 * r true ^ 2 * (1 + r true) ^ 13) - 1
  | false => (1 + r false) ^ 193 - 1

/-- The map of the two rates preserves nonnegative rates. -/
theorem dStepC_nonneg {r : Bool → ℝ} (hr : ∀ b, 0 ≤ r b) (b : Bool) : 0 ≤ dStepC r b := by
  have h1 := hr true
  have h0 := hr false
  have h2 : ∀ n : ℕ, 1 ≤ (1 + r false) ^ n := fun n => one_le_pow₀ (by linarith)
  cases b
  · exact sub_nonneg.2 (h2 193)
  · refine sub_nonneg.2 (one_le_mul_of_one_le_of_one_le (h2 178) ?_)
    have : 0 ≤ 105 * r true ^ 2 * (1 + r true) ^ 13 := by positivity
    linarith

/-- The rates stay nonnegative under any number of rounds. -/
theorem dStepC_iterate_nonneg {r : Bool → ℝ} (hr : ∀ b, 0 ≤ r b) :
    ∀ (k : ℕ) (b : Bool), 0 ≤ dStepC^[k] r b
  | 0 => hr
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact dStepC_nonneg (dStepC_iterate_nonneg hr k)

/-- **One round of distillation reduces noise close to the ideal circuit** (Gottesman,
Sections 13.5, 15.8.3). -/
theorem LvlT.cohReduces_dist (X : LvlT Out) {r : Bool → ℝ} (hr : ∀ b, 0 ≤ r b) :
    CohReduces X.dist.Ws.noisy X.Ws.noisy ∅ ∅ (fun x => r (X.dist.isT x))
      fun j => dStepC r (X.isT j) := by
  classical
  set ρ : Fin (slotN X.n facK + 2) → ℝ := fun x => r (X.dist.isT x) with hρdef
  have hρ : ∀ x, 0 ≤ ρ x := fun x => hr _
  have hinj : ∀ j, Function.Injective fun s => slotIx X.n facK (j, s) := fun j s s' h =>
    (Prod.ext_iff.1 ((slotIx X.n facK).injective h)).2
  -- the two parts of the segment of a location
  let A : Fin (X.n + 2) → Finset (Fin (slotN X.n facK + 2)) := fun j =>
    (univ \ X.tol j).image fun s => slotIx X.n facK (j, s)
  let B : Fin (X.n + 2) → Finset (Fin (slotN X.n facK + 2)) := fun j =>
    (X.tol j).biUnion fun s => {slotIx X.n facK (j, s)}
  have hA : ∀ j, ∀ s ∉ X.tol j, ρ (slotIx X.n facK (j, s)) = r false := by
    intro j s hs
    refine congrArg r ((X.isT_dist j s).trans ?_)
    cases hj : X.isT j
    · rfl
    · simp only [LvlT.tol, hj, ↓reduceIte] at hs
      simp [hs]
  have hB : ∀ j, ∀ s ∈ X.tol j, ρ (slotIx X.n facK (j, s)) = r true := by
    intro j s hs
    refine congrArg r ((X.isT_dist j s).trans ?_)
    cases hj : X.isT j
    · simp [LvlT.tol, hj] at hs
    · simp only [LvlT.tol, hj, ↓reduceIte] at hs
      simp [hs]
  have hAB : ∀ j, Disjoint (A j) (B j) := by
    intro j
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    obtain ⟨s', hs', h⟩ := mem_biUnion.1 hx'
    exact (mem_sdiff.1 hs).2 (hinj j (mem_singleton.1 h) ▸ hs')
  have hseg : ∀ j, ∀ x ∈ A j ∪ B j, ∃ s, x = slotIx X.n facK (j, s) := by
    intro j x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨s, -, rfl⟩ := mem_image.1 hx
      exact ⟨s, rfl⟩
    · obtain ⟨s, -, h⟩ := mem_biUnion.1 hx
      exact ⟨s, mem_singleton.1 h⟩
  refine cohReduces_of_disjoint X.distBad (fun r => X.exists_sim_dist r) hρ (fun j => A j ∪ B j)
    (fun j j' hne => disjoint_left.2 fun x hx hx' => ?_) (fun j => ?_) fun _ _ =>
      disjoint_empty_right _
  · obtain ⟨s, rfl⟩ := hseg j x hx
    obtain ⟨s', hs'⟩ := hseg j' _ hx'
    exact hne (congrArg Prod.fst ((slotIx X.n facK).injective hs'))
  -- the failures of the two parts
  have h1 := hasRepW_exists hρ (A j)
  have h2 := hasRepW_two_le (ρ := ρ) (X.tol j) (Cs := fun s => {slotIx X.n facK (j, s)})
    (Gs := fun s Φ => if slotIx X.n facK (j, s) ∈ Φ then 1 else 0) (hr true)
    (fun s hs => hB j s hs ▸ hasRepW_mem ρ _) (fun s _ Φ => by split_ifs <;> simp)
    (fun s _ s' _ hne => disjoint_singleton.2 fun h => hne (hinj j h)) hρ
  have h3 := hasRepW_one_sub_prod (ρ := ρ) (univ : Finset Bool)
    (Cs := fun b => if b then B j else A j)
    (Gs := fun b Φ => if b then
      (if 2 ≤ #{s ∈ X.tol j | (if slotIx X.n facK (j, s) ∈ Φ then (1 : ℝ) else 0) = 1}
        then 1 else 0)
        else if ∃ l ∈ A j, l ∈ Φ then 1 else 0)
    (κs := fun b => if b then (#(X.tol j)).choose 2 * r true ^ 2 * (1 + r true) ^ (#(X.tol j) - 2)
      else ∏ l ∈ A j, (1 + ρ l) - 1)
    (fun b _ => by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        convert h1
      · simpa only [↓reduceIte] using h2)
    (fun b _ b' _ hne => by
      cases b <;> cases b'
      exacts [absurd rfl hne, hAB j, (hAB j).symm, absurd rfl hne]) hρ
  refine (h3.mono ?_ ?_).congr fun Φ => ?_
  · intro x hx
    obtain ⟨b, -, hb⟩ := mem_biUnion.1 hx
    cases b
    exacts [mem_union_left _ hb, mem_union_right _ hb]
  · rw [Fintype.prod_bool]
    have hP : ∏ l ∈ A j, (1 + ρ l) = (1 + r false) ^ #(univ \ X.tol j) := by
      rw [prod_image fun s _ s' _ h => hinj j h,
        prod_congr rfl fun s hs => by rw [hA j s (mem_sdiff.1 hs).2], prod_const]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [hP]
    cases hj : X.isT j
    · have ht : X.tol j = ∅ := by simp [LvlT.tol, hj]
      rw [ht, sdiff_empty, card_univ, Fintype.card_fin, card_empty]
      simp [dStepC, facK]
    · have ht : X.tol j = tSlots := by simp [LvlT.tol, hj]
      rw [ht, card_sdiff_of_subset (subset_univ _), card_tSlots, card_univ, Fintype.card_fin]
      refine le_of_eq ?_
      norm_num [dStepC, facK, Nat.choose]
      ring
  · rw [Fintype.prod_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    have hc : (∃ l ∈ A j, l ∈ Φ) ↔ ∃ s ∉ X.tol j, slotIx X.n facK (j, s) ∈ Φ := by
      constructor
      · rintro ⟨l, hl, hl'⟩
        obtain ⟨s, hs, rfl⟩ := mem_image.1 hl
        exact ⟨s, (mem_sdiff.1 hs).2, hl'⟩
      · rintro ⟨s, hs, h⟩
        exact ⟨_, mem_image.2 ⟨s, mem_sdiff.2 ⟨mem_univ _, hs⟩, rfl⟩, h⟩
    have hd : (X.tol j).filter (fun s => (if slotIx X.n facK (j, s) ∈ Φ then (1 : ℝ) else 0) = 1) =
        (X.tol j).filter fun s => slotIx X.n facK (j, s) ∈ Φ :=
      filter_congr fun s _ => by simp
    have hm : j ∈ X.distBad Φ ↔ (∃ s ∉ X.tol j, slotIx X.n facK (j, s) ∈ Φ) ∨
        2 ≤ #((X.tol j).filter fun s => slotIx X.n facK (j, s) ∈ Φ) :=
      ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, h⟩⟩
    rw [hd]
    simp only [hc, hm]
    by_cases ha : ∃ s ∉ X.tol j, slotIx X.n facK (j, s) ∈ Φ <;>
      by_cases hb : 2 ≤ #((X.tol j).filter fun s => slotIx X.n facK (j, s) ∈ Φ) <;>
        simp [ha, hb]

/-- **`k` rounds of distillation reduce noise close to the ideal circuit** (Gottesman,
Sections 13.5, 15.8.3). -/
theorem LvlT.cohClose_distN (X : LvlT Out) {τ : Out → ℝ} {κ : (Bool → ℝ) → ℝ}
    (h : ∀ r : Bool → ℝ, (∀ b, 0 ≤ r b) → CohClose X.Ws.noisy ∅ τ (fun j => r (X.isT j)) (κ r)) :
    ∀ (k : ℕ) {r : Bool → ℝ}, (∀ b, 0 ≤ r b) →
      CohClose (distN X k).Ws.noisy ∅ τ (fun x => r ((distN X k).isT x)) (κ (dStepC^[k] r))
  | 0, _, hr => h _ hr
  | k + 1, _, hr => ((distN X k).cohReduces_dist hr).cohClose (fun _ => hr _)
      (cohClose_distN X h k (dStepC_nonneg hr))

/-- **The rates after `k` rounds** (Gottesman, Section 13.5): magic states of rate `1 / 250` are
purified to a rate of the order `(1 / 2) ^ (2 ^ k)`, if the rate `e` of the other locations is of
the order `193 ^ (- k) (1 / 2) ^ (2 ^ k)`. -/
theorem dStepC_iterate_le (k : ℕ) {e : ℝ} (he : 0 ≤ e)
    (h : 10 ^ 7 * (193 ^ k * e) ≤ (1 / 2) ^ 2 ^ k) (b : Bool) :
    dStepC^[k] (fun b => if b then 1 / 250 else e) b ≤ (1 / 2) ^ 2 ^ k / 120 := by
  have hr : ∀ b, 0 ≤ (fun b : Bool => if b then (1 / 250 : ℝ) else e) b := fun b => by
    cases b
    exacts [he, by norm_num]
  have hx1 : ∀ j : ℕ, ((1 : ℝ) / 2) ^ 2 ^ j ≤ 1 / 2 := fun j =>
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.one_le_two_pow).trans_eq (pow_one _)
  have hf : ∀ j ≤ k, dStepC^[j] (fun b => if b then 1 / 250 else e) false ≤
      2 / 10 ^ 7 * (1 / 2) ^ 2 ^ k := by
    intro j hj
    have h1 : dStepC^[j] (fun b => if b then 1 / 250 else e) false = (1 + e) ^ 193 ^ j - 1 := by
      clear hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply', dStepC, ih, add_sub_cancel, ← pow_mul, pow_succ]
    have h2 : (193 : ℝ) ^ j * e ≤ 193 ^ k * e :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) he
    have h3 := one_add_pow_le_one_add_two_mul he (n := 193 ^ j) (by
      push_cast
      linarith [hx1 k])
    push_cast at h3
    rw [h1]
    linarith
  have hq : ∀ j ≤ k, 120 * dStepC^[j] (fun b => if b then 1 / 250 else e) true ≤
      (1 / 2) ^ 2 ^ j := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hf j (by omega)
      have h3 := dStepC_iterate_nonneg hr j true
      have h4 := dStepC_iterate_nonneg hr j false
      have h5 := hx1 j
      have h6 : ((1 : ℝ) / 2) ^ 2 ^ k ≤ ((1 / 2) ^ 2 ^ j) ^ 2 := by
        rw [← pow_mul, ← pow_succ]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.pow_le_pow_right two_pos hj)
      rw [Function.iterate_succ_apply', pow_succ, pow_mul]
      set r := dStepC^[j] fun b => if b then (1 / 250 : ℝ) else e
      set y : ℝ := (1 / 2) ^ 2 ^ j
      have h7 : 0 ≤ y := by positivity
      have h8 : y ^ 2 ≤ 1 / 4 := by nlinarith
      have h9 : (1 + r false) ^ 178 ≤ 1 + 1 / 10 ^ 4 * y ^ 2 := by
        have := one_add_pow_le_one_add_two_mul h4 (n := 178) (by push_cast; linarith)
        push_cast at this
        linarith
      have h10 : (1 + r true) ^ 13 ≤ 53 / 50 :=
        (pow_le_pow_left₀ (by linarith) (by linarith : 1 + r true ≤ 1 + 1 / 240) 13).trans
          (by norm_num)
      have h11 : r true ^ 2 ≤ (y / 120) ^ 2 := pow_le_pow_left₀ h3 (by linarith) 2
      have h12 : 105 * r true ^ 2 * (1 + r true) ^ 13 ≤ 1 / 125 * y ^ 2 := by
        calc 105 * r true ^ 2 * (1 + r true) ^ 13 ≤ 105 * (y / 120) ^ 2 * (53 / 50) := by gcongr
          _ = 371 / 48000 * y ^ 2 := by ring
          _ ≤ 1 / 125 * y ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg y)
      have h13 : (1 + r false) ^ 178 * (1 + 105 * r true ^ 2 * (1 + r true) ^ 13) ≤
          (1 + 1 / 10 ^ 4 * y ^ 2) * (1 + 1 / 125 * y ^ 2) :=
        mul_le_mul h9 (add_le_add_right h12 1)
          (add_nonneg zero_le_one (mul_nonneg (by positivity) (pow_nonneg (by linarith) 13)))
          (by positivity)
      rw [dStepC]
      generalize (1 + r false) ^ 178 * (1 + 105 * r true ^ 2 * (1 + r true) ^ 13) = z at h13 ⊢
      clear * - h7 h8 h13
      nlinarith
  cases b
  · linarith [hf k le_rfl, show (0 : ℝ) ≤ (1 / 2) ^ 2 ^ k by positivity]
  · linarith [hq k le_rfl]

end MFGad

end HilbertMB
