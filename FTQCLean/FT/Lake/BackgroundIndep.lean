/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lake.BackgroundProb
import FTQCLean.FT.Lake.InfThreeParts
import FTQCLean.FT.Noise.LocalStochastic

/-!
# Background noise decoded alone: the interface for the Gerrymandered argument

This file states the background part of the argument against Lake's Conjecture 1
(arXiv:2506.03266, eq. (104)) in the form used by `FTQCLean.FT.Lake.InfSlow`
(`LakeInf.slow_with_background`). The noise is the library's independent law `faultWeight`
(`FTQCLean.FT.Noise.LocalStochastic`). The rule is Lake's decoder at infinite speed
(`LakeInf.step`).

## Main results

* `LakeInf.hasPartner_of_decoded`, deterministic: if `E` is decoded at time `T`, every anyon at
  time `t ≤ T` has another anyon within `2 (T - t) + 1`. An anyon without a partner within
  `2u + 1` survives `u` steps: two watched edges on either side of it differ and are not flipped,
  since anyons move one site per step (`LakeInf.anyons_iterate_nonempty`).
* `LakeInf.background_decoded`: every location `l` is faulty independently with probability
  `q l ≤ p` and then carries an error on the edge `f l`, for an embedding `f : Loc ↪ ℤ`. A
  forced-empty set is the case `q = 0` there. Let `Q ≥ 16` and `T = 2 Q^K`. Except with
  probability at most `|Loc| (13 Q p)^(2^(K+1))`, the error set is decoded at time `T`, and at every
  time `t ≤ T` every anyon has a partner within `2 T + 1`. The bound is uniform in the placement
  `f` and in the rates `q ≤ p`.
* `LakeInf.background_decoded_16`: with `Q = 16` and `p ≤ 1/416`, the bound is
  `|Loc| / 2^(2^(K+1))`.

The probability estimate is the Gács-type construction of `FTQCLean.FT.Lake.BackgroundProb`. The
clearing is the multi-scale theorem of `FTQCLean.FT.Lake.Background`.
-/

open Finset

namespace LakeInf

/-! ### Partners from decoding: a light-cone argument -/

theorem exists_anyon_near_of_mem_anyons_step {E : Finset ℤ} {y : ℤ} (hy : y ∈ anyons (step E)) :
    ∃ x ∈ anyons E, |x - y| ≤ 1 := by
  by_contra h
  push Not at h
  have hno : ∀ x, y - 1 ≤ x → x ≤ y + 1 → x ∉ anyons E := fun x h1 h2 hx => by
    have := h x hx
    rw [lt_abs] at this
    omega
  have hf : ∀ e, y - 1 ≤ e → e ≤ y → e ∉ flips E := fun e h1 h2 he => by
    rcases mem_flips.1 he with ⟨hx, -⟩ | ⟨hx, -⟩
    · exact hno e (by omega) (by omega) hx
    · exact hno (e + 1) (by omega) (by omega) hx
  have h1 : (y - 1 ∈ step E ↔ y - 1 ∈ E) := by
    rw [mem_step]; have := hf (y - 1) (by omega) (by omega); tauto
  have h2 : (y ∈ step E ↔ y ∈ E) := by
    rw [mem_step]; have := hf y (by omega) (by omega); tauto
  have hyE : y ∉ anyons E := hno y (by omega) (by omega)
  rw [mem_anyons] at hy hyE
  apply hy
  simp only [decide_eq_decide, h1, h2]
  by_contra h3
  exact hyE (by simpa [decide_eq_decide] using h3)

/-- Without anyons at the sites `a + 1, …, b`, the edges `a` and `b` agree. -/
theorem mem_iff_of_no_anyons {E : Finset ℤ} {a b : ℤ} (hab : a ≤ b)
    (h : ∀ y, a + 1 ≤ y → y ≤ b → y ∉ anyons E) : (a ∈ E ↔ b ∈ E) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (by omega) fun y h1 h2 => h y h1 (by push_cast; omega)
    have h2 := h (a + n + 1) (by omega) (by push_cast; omega)
    rw [mem_anyons] at h2
    push_cast
    rw [h1, ← add_assoc]
    have : a + n + 1 - 1 = a + n := by ring
    rw [this] at h2
    simpa [decide_eq_decide] using h2

/-- **An isolated anyon survives.** If the anyon `x` of `E` has no other anyon within distance
`2 u + 1`, then after `u` steps some anyon remains. -/
theorem anyons_iterate_nonempty {E : Finset ℤ} {x : ℤ} (hx : x ∈ anyons E) (u : ℕ)
    (hiso : ∀ y ∈ anyons E, y ≠ x → 2 * (u : ℤ) + 1 < |x - y|) :
    (anyons (step^[u] E)).Nonempty := by
  set s : ℤ := 2 * u + 1 with hs
  -- the two watched edges
  set pL : ℤ := x - u - 1
  set pR : ℤ := x + u
  have inv : ∀ u' : ℕ, u' ≤ u →
      (∀ y ∈ anyons (step^[u'] E), x - s + u' ≤ y → y ≤ x + s - u' → |y - x| ≤ u') ∧
      (pL ∈ step^[u'] E ↔ pL ∈ E) ∧ (pR ∈ step^[u'] E ↔ pR ∈ E) := by
    intro u' hu'
    induction u' with
    | zero =>
      refine ⟨fun y hy h1 h2 => ?_, Iff.rfl, Iff.rfl⟩
      by_cases hyx : y = x
      · simp [hyx]
      · have := hiso y hy hyx
        rw [abs_sub_comm] at this
        rw [lt_abs] at this
        push_cast at h1 h2
        omega
    | succ u' ih =>
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      have hu'' : (u' : ℤ) < u := by exact_mod_cast hu'
      have hnf : ∀ p, (p = pL ∨ p = pR) → p ∉ flips (step^[u'] E) := by
        intro p hp hf
        rcases mem_flips.1 hf with ⟨hx', -⟩ | ⟨hx', -⟩
        · have := i1 _ hx' (by rcases hp with rfl | rfl <;> omega)
            (by rcases hp with rfl | rfl <;> omega)
          rw [abs_le] at this
          rcases hp with rfl | rfl <;> omega
        · have := i1 _ hx' (by rcases hp with rfl | rfl <;> omega)
            (by rcases hp with rfl | rfl <;> omega)
          rw [abs_le] at this
          rcases hp with rfl | rfl <;> omega
      rw [Function.iterate_succ_apply']
      refine ⟨fun y hy h1 h2 => ?_, ?_, ?_⟩
      · obtain ⟨y', hy', hyy⟩ := exists_anyon_near_of_mem_anyons_step hy
        rw [abs_le] at hyy
        push_cast at h1 h2 ⊢
        have := i1 y' hy' (by omega) (by omega)
        rw [abs_le] at this ⊢
        omega
      · rw [mem_step, ← i2]; have := hnf pL (Or.inl rfl); tauto
      · rw [mem_step, ← i3]; have := hnf pR (Or.inr rfl); tauto
  obtain ⟨-, hL, hR⟩ := inv u le_rfl
  -- in `E` the watched edges differ
  have hnoL : ∀ y, pL + 1 ≤ y → y ≤ x - 1 → y ∉ anyons E := fun y h1 h2 hy => by
    have := hiso y hy (by omega)
    rw [lt_abs] at this
    omega
  have hnoR : ∀ y, x + 1 ≤ y → y ≤ pR → y ∉ anyons E := fun y h1 h2 hy => by
    have := hiso y hy (by omega)
    rw [lt_abs] at this
    omega
  have e1 := mem_iff_of_no_anyons (E := E) (a := pL) (b := x - 1) (by omega) hnoL
  have e2 := mem_iff_of_no_anyons (E := E) (a := x) (b := pR) (by omega) hnoR
  rw [mem_anyons] at hx
  have hdiff : ¬ (pL ∈ E ↔ pR ∈ E) := by
    rw [e1, ← e2]
    intro h
    exact hx (by simp [h])
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  apply hdiff
  rw [← hL, ← hR]
  exact mem_iff_of_no_anyons (by omega) fun y _ _ hy => by rw [hne] at hy; exact notMem_empty y hy

/-- **Partners from decoding.** If `E` is decoded at time `T`, then at every time `t ≤ T` every
anyon has another anyon within distance `2 (T - t) + 1`. -/
theorem hasPartner_of_decoded {E : Finset ℤ} {T : ℕ} (hT : anyons (step^[T] E) = ∅) {t : ℕ}
    (ht : t ≤ T) : ∀ x ∈ anyons (step^[t] E), ∃ y ∈ anyons (step^[t] E), y ≠ x ∧
      |x - y| ≤ 2 * ((T - t : ℕ) : ℤ) + 1 := by
  intro x hx
  by_contra h
  push Not at h
  have := anyons_iterate_nonempty hx (T - t) fun y hy hyx => h y hy hyx
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel ht, hT] at this
  exact not_nonempty_empty this

/-! ### Independent errors on locations placed in `ℤ` -/

section Indep

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc]

/-- **Union bound** for a nonnegative weight. -/
theorem sum_filter_exists_le {α β : Type*} [Fintype β] (w : β → ℝ) (hw : ∀ b, 0 ≤ w b)
    (s : Finset α) (A : α → β → Prop) [∀ a, DecidablePred (A a)]
    [DecidablePred fun b => ∃ a ∈ s, A a b] :
    ∑ b with (∃ a ∈ s, A a b), w b ≤ ∑ a ∈ s, ∑ b with A a b, w b := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  split_ifs with h
  · obtain ⟨a, ha, hA⟩ := h
    calc w b = if A a b then w b else 0 := by rw [ite_eq_left_iff.2 (fun h => absurd hA h)]
      _ ≤ ∑ a ∈ s, if A a b then w b else 0 :=
        single_le_sum (f := fun a => if A a b then w b else 0)
          (fun a _ => by split_ifs <;> simp [hw b]) ha
  · exact sum_nonneg fun a _ => by split_ifs <;> simp [hw b]

/-- A given set `T` of edges carries errors with probability at most `p^|T|`, when every location
`l` is faulty independently with probability `q l ≤ p` and carries the edge `f l`. -/
theorem sum_faultWeight_subset_map_le (f : Loc ↪ ℤ) {q : Loc → ℝ} {p : ℝ}
    (hq0 : ∀ l, 0 ≤ q l) (hqp : ∀ l, q l ≤ p) (hp0 : 0 ≤ p) (T : Finset ℤ) :
    ∑ Φ with T ⊆ Φ.map f, faultWeight q Φ ≤ p ^ T.card := by
  classical
  by_cases hT : ∀ t ∈ T, ∃ l, f l = t
  · set S := univ.filter fun l => f l ∈ T
    have hmap : S.map f = T := by
      ext t
      simp only [mem_map, S, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨l, hl, rfl⟩; exact hl
      · intro ht; obtain ⟨l, rfl⟩ := hT t ht; exact ⟨l, ht, rfl⟩
    have hiff : ∀ Φ : Finset Loc, T ⊆ Φ.map f ↔ S ⊆ Φ := by
      intro Φ
      rw [← hmap, map_subset_map]
    rw [filter_congr (fun Φ _ => hiff Φ), sum_faultWeight_superset]
    calc ∏ l ∈ S, q l ≤ ∏ _l ∈ S, p := Finset.prod_le_prod₀ (fun l _ => hq0 l) (fun l _ => hqp l)
      _ = p ^ T.card := by rw [prod_const, ← hmap, card_map]
  · push Not at hT
    obtain ⟨t, ht, hne⟩ := hT
    have : (univ.filter fun Φ : Finset Loc => T ⊆ Φ.map f) = ∅ := by
      ext Φ
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro h
      obtain ⟨l, -, hl⟩ := mem_map.1 (h ht)
      exact hne l hl
    rw [this, sum_empty]
    positivity

theorem anyons_empty : anyons (∅ : Finset ℤ) = ∅ := by
  ext x
  simp [mem_anyons]

open Classical in
/-- **Background decoded alone.** Let `Q ≥ 16` and `T = 2 Q^K`. Every location `l` is faulty
independently with probability `q l ≤ p`, and a faulty location puts an error on the edge `f l`;
so a forced-empty set of edges is the case `q = 0` there. Except with probability at most
`|Loc| (13 Q p)^(2^(K+1))`, the error set `G` satisfies two properties.

* It is decoded at time `T`: `anyons (step^[T] G) = ∅`.
* At every time `t ≤ T`, every anyon has another anyon within distance `2 T + 1`.

The bound depends neither on the placement `f` nor on the rates beyond `q ≤ p`. -/
theorem background_decoded (f : Loc ↪ ℤ) {Q : ℕ} (hQ : 16 ≤ Q) {q : Loc → ℝ} {p : ℝ}
    (hq0 : ∀ l, 0 ≤ q l) (hqp : ∀ l, q l ≤ p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ) :
    ∑ Φ with ¬ ((∀ t ≤ 2 * Q ^ K, HasPartner (step^[t] (Φ.map f)) (2 * (2 * Q ^ K : ℕ) + 1)) ∧
        anyons (step^[2 * Q ^ K] (Φ.map f)) = ∅), faultWeight q Φ ≤
      Fintype.card Loc * (13 * Q * p) ^ (2 ^ (K + 1)) := by
  classical
  have hQ1 : 1 ≤ Q := by omega
  have hw : ∀ Φ, 0 ≤ faultWeight q Φ :=
    faultWeight_nonneg hq0 fun l => (hqp l).trans hp1
  set T := 2 * Q ^ K
  -- the bad event forces a survivor of the construction, hence a witness set
  have hmono : ∀ Φ : Finset Loc, ¬ ((∀ t ≤ T, HasPartner (step^[t] (Φ.map f)) (2 * (T : ℕ) + 1)) ∧
      anyons (step^[T] (Φ.map f)) = ∅) →
      ∃ l ∈ (univ : Finset Loc), ∃ S ∈ Gacs.Trees Q (K + 1) (f l), S ⊆ Φ.map f := by
    intro Φ hbad
    by_contra hno
    have hR : Gacs.R Q (Φ.map f) (K + 1) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      have hxE : x ∈ Φ.map f := Gacs.R_antitone _ (Nat.zero_le _) hx
      obtain ⟨l, -, rfl⟩ := mem_map.1 hxE
      exact hno ⟨l, mem_univ _, Gacs.exists_tree hQ1 hx⟩
    have hdec : step^[T] (Φ.map f) = ∅ := Gacs.clear (by omega) hR le_rfl
    have hdec' : anyons (step^[T] (Φ.map f)) = ∅ := by rw [hdec, anyons_empty]
    refine hbad ⟨fun t ht x hx => ?_, hdec'⟩
    obtain ⟨y, hy, hyx, hxy⟩ := hasPartner_of_decoded hdec' ht x hx
    refine ⟨y, hy, hyx, hxy.trans ?_⟩
    have : ((T - t : ℕ) : ℤ) ≤ T := by exact_mod_cast Nat.sub_le T t
    omega
  calc ∑ Φ with ¬ ((∀ t ≤ T, HasPartner (step^[t] (Φ.map f)) (2 * (T : ℕ) + 1)) ∧
          anyons (step^[T] (Φ.map f)) = ∅), faultWeight q Φ
      ≤ ∑ Φ with (∃ l ∈ (univ : Finset Loc), ∃ S ∈ Gacs.Trees Q (K + 1) (f l), S ⊆ Φ.map f),
          faultWeight q Φ :=
        sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun Φ _ h => hmono Φ h)
          (fun Φ _ _ => hw Φ)
    _ ≤ ∑ l ∈ (univ : Finset Loc), ∑ Φ with (∃ S ∈ Gacs.Trees Q (K + 1) (f l), S ⊆ Φ.map f),
          faultWeight q Φ := sum_filter_exists_le _ hw _ _
    _ ≤ ∑ l ∈ (univ : Finset Loc), ∑ S ∈ Gacs.Trees Q (K + 1) (f l),
          ∑ Φ with S ⊆ Φ.map f, faultWeight q Φ :=
        sum_le_sum fun l _ => sum_filter_exists_le _ hw _ _
    _ ≤ ∑ l ∈ (univ : Finset Loc), ∑ _S ∈ Gacs.Trees Q (K + 1) (f l), p ^ (2 ^ (K + 1)) := by
        refine sum_le_sum fun l _ => sum_le_sum fun S hS => ?_
        rw [← (Gacs.tree_props hQ hS).2]
        exact sum_faultWeight_subset_map_le f hq0 hqp hp0 S
    _ ≤ ∑ _l ∈ (univ : Finset Loc), ((13 * Q : ℕ) : ℝ) ^ (2 ^ (K + 1)) * p ^ (2 ^ (K + 1)) := by
        refine sum_le_sum fun l _ => ?_
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := (Gacs.card_trees_le hQ1 (K + 1) (f l)).trans (Gacs.NN_le hQ1 (K + 1))
        exact_mod_cast this
    _ = Fintype.card Loc * (13 * Q * p) ^ (2 ^ (K + 1)) := by
        rw [sum_const, nsmul_eq_mul, card_univ, mul_pow]
        push_cast
        ring

open Classical in
/-- **Background decoded alone, explicit rate.** With `Q = 16`, `p ≤ 1/416` and `T = 2 · 16^K`,
the failure probability is at most `|Loc| / 2^(2^(K+1))`. Choosing `2^(K+1) ≥ 2 log₂ |Loc|` makes
it at most `1 / |Loc|`, with `T = O((log |Loc|)^4)` and partner distance `2T + 1`. -/
theorem background_decoded_16 (f : Loc ↪ ℤ) {q : Loc → ℝ} {p : ℝ} (hq0 : ∀ l, 0 ≤ q l)
    (hqp : ∀ l, q l ≤ p) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 416) (K : ℕ) :
    ∑ Φ with ¬ ((∀ t ≤ 2 * 16 ^ K, HasPartner (step^[t] (Φ.map f)) (2 * (2 * 16 ^ K : ℕ) + 1)) ∧
        anyons (step^[2 * 16 ^ K] (Φ.map f)) = ∅), faultWeight q Φ ≤
      Fintype.card Loc / 2 ^ (2 ^ (K + 1)) := by
  have h := background_decoded f (le_refl 16) hq0 hqp hp0 (by linarith) K
  refine h.trans ?_
  rw [div_eq_mul_inv, ← inv_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
  push_cast
  linarith

end Indep

end LakeInf
