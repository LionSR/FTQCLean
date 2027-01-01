/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Async.Cubes
import FTQCLean.FT.LocalDecoder.SweepRule.Async.Independence
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The probability of slow and fast paths

Every face is active in every round with probability `q`, independently.

* `prob_slow_le`: **the probability of a slow path with less than `g` steps is at most
  `κ^g (1 - q'/2)^(b - a)`**, where `q'` is the probability that a face is alone. It depends on the
  rate `q` only through the number `q (b - a)` of actions of one face.
* `prob_fast_le`: the probability of a fast path with `R` steps is at most
  `(d² q)^R (b - a choose R)`.
-/

open Finset

namespace SweepRule.Dim

variable {d L T : ℕ}

/-- The places of the activity: a round, and a face given by its corner and its directions. -/
abbrev Act (T d L : ℕ) := Fin T × Vertex d L × Finset (Fin d)

/-- The active faces for a set `Φ` of places. -/
def active' (Φ : Finset (Act T d L)) (t : ℕ) (v : Vertex d L) (S : Finset (Fin d)) : Prop :=
  ∃ h : t < T, (⟨t, h⟩, v, S) ∈ Φ

/-- The number of faces at a corner. -/
def pairs (d : ℕ) : Finset (Finset (Fin d)) := powersetCard 2 univ

/-- The probability that a face is alone. -/
noncomputable def aloneRate (d : ℕ) (q : ℝ) : ℝ := q * (1 - q) ^ (#(pairs d) - 1)

theorem aloneRate_bounds {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    0 ≤ aloneRate d q ∧ aloneRate d q ≤ 1 := by
  have h2 : 0 ≤ 1 - q := by linarith
  refine ⟨by unfold aloneRate; positivity, ?_⟩
  calc _ ≤ 1 * 1 := mul_le_mul h1 (pow_le_one₀ h2 (by linarith)) (by positivity) zero_le_one
    _ = 1 := one_mul 1

/-! ### On which places the events depend -/

theorem active'_congr {U : Finset (Act T d L)} {Φ Ψ : Finset (Act T d L)} (h : Φ ∩ U = Ψ ∩ U)
    {t : ℕ} {v : Vertex d L} {S : Finset (Fin d)} (hU : ∀ h : t < T, (⟨t, h⟩, v, S) ∈ U) :
    active' Φ t v S ↔ active' Ψ t v S := by
  refine exists_congr fun ht => ?_
  have := Finset.ext_iff.1 h (⟨t, ht⟩, v, S)
  simpa only [mem_inter, hU ht, and_true] using this

theorem alone_congr {A A' : Vertex d L → Finset (Fin d) → Prop} {v : Vertex d L}
    {S : Finset (Fin d)} (h : ∀ S, A v S ↔ A' v S) : Alone A v S ↔ Alone A' v S := by
  unfold Alone
  simp only [h]

theorem Slow.congr {A A' : ℕ → Vertex d L → Finset (Fin d) → Prop} {a g : ℕ} :
    ∀ {x : Fin d → ℤ} {b : ℕ}, (∀ t, a ≤ t → t < b → ∀ (δ : Fin d → ℤ) S,
      (∀ i, 0 ≤ δ i ∧ δ i < g) → (A t (proj L (x - δ)) S ↔ A' t (proj L (x - δ)) S)) →
        Slow A a g x b → Slow A' a g x b := by
  induction g with
  | zero => exact fun _ h => h
  | succ g ih =>
    rintro x b hA ⟨S, hS, h⟩
    have h0 : ∀ t, a ≤ t → t < b → ∀ S, A t (proj L x) S ↔ A' t (proj L x) S := by
      intro t h1 h2 S
      have := hA t h1 h2 0 S fun i => ⟨le_rfl, by simp only [Pi.zero_apply]; push_cast; positivity⟩
      rwa [sub_zero] at this
    have hal : ∀ r, a ≤ r → r < b → (Alone (A r) (proj L x) S ↔ Alone (A' r) (proj L x) S) :=
      fun r h1 h2 => alone_congr (h0 r h1 h2)
    have hid : ∀ {a'}, a ≤ a' → Idle A a' x S b → Idle A' a' x S b := fun ha h r h1 h2 h3 =>
      h r h1 h2 ((hal r (ha.trans h1) h2).2 h3)
    refine ⟨S, hS, h.imp (hid le_rfl) ?_⟩
    rintro ⟨r, h1, h2, h3, h4, I, hI, hne, h5⟩
    refine ⟨r, h1, h2, (hal r h1 h2).1 h3, hid (by omega) h4, I, hI, hne,
      ih (fun t ht ht' δ S' hδ => ?_) h5⟩
    rw [sub_sub]
    refine hA t ht (ht'.trans h2) _ S' fun i => ?_
    have e1 := hδ i
    have e2 := shiftZ_bounds I i
    rw [Pi.add_apply]
    push_cast
    constructor <;> linarith

theorem Fast.congr {A A' : ℕ → Vertex d L → Finset (Fin d) → Prop} {a R : ℕ} :
    ∀ {y : Fin d → ℤ} {b : ℕ}, (∀ t, a ≤ t → t < b → ∀ (δ : Fin d → ℤ) S,
      (∀ i, 0 ≤ δ i ∧ δ i ≤ R) → (A t (proj L (y - δ)) S ↔ A' t (proj L (y - δ)) S)) →
        Fast A a R y b → Fast A' a R y b := by
  induction R with
  | zero => exact fun _ h => h
  | succ R ih =>
    rintro y b hA ⟨r, h1, h2, i, j, hij, h3, h4⟩
    refine ⟨r, h1, h2, i, j, hij, (hA r h1 h2 _ _ fun l => ?_).1 h3,
      ih (fun t ht0 ht δ S hδ => ?_) h4⟩
    · have e2 := shiftZ_bounds {i, j} l
      push_cast
      constructor <;> linarith [Int.natCast_nonneg R]
    · rw [sub_sub]
      refine hA t ht0 (ht.trans h2) _ S fun l => ?_
      have e1 := hδ l
      have e2 := shiftZ_bounds {i} l
      rw [Pi.add_apply]
      push_cast
      constructor <;> linarith

variable [NeZero L]

/-! ### Slow paths -/

section Slow

variable {q : ℝ}

/-- The probability that a face is alone in a given round. -/
theorem prob_alone {t : ℕ} (ht : t < T) (v : Vertex d L) {S : Finset (Fin d)} (hS : #S = 2) :
    prob (fun _ : Act T d L => q) (fun Φ => Alone (active' Φ t) v S) = aloneRate d q := by
  classical
  let Z : Finset (Act T d L) := ((pairs d).erase S).image fun S' => (⟨t, ht⟩, v, S')
  have hZ : ∀ S', (⟨t, ht⟩, v, S') ∈ Z ↔ #S' = 2 ∧ S' ≠ S := fun S' => by
    simp only [Z, mem_image, mem_erase, pairs, mem_powersetCard, subset_univ, true_and,
      Prod.mk.injEq, exists_eq_right]
    exact and_comm
  have hd : Disjoint ({(⟨t, ht⟩, v, S)} : Finset (Act T d L)) Z :=
    disjoint_singleton_left.2 fun h => ((hZ S).1 h).2 rfl
  have h := sum_faultWeight_forced (fun _ : Act T d L => q) hd
  rw [prod_singleton, prod_const, card_image_of_injective _ fun _ _ h => by simpa using h,
    card_erase_of_mem (show S ∈ pairs d from mem_powersetCard.2 ⟨subset_univ _, hS⟩)] at h
  rw [aloneRate, ← h, prob_eq_filter]
  refine sum_congr (filter_congr fun Φ _ => ?_) fun _ _ => rfl
  rw [singleton_subset_iff, disjoint_left]
  refine and_congr ⟨fun ⟨_, h⟩ => h, fun h => ⟨ht, h⟩⟩ ⟨fun h l hl hl' => ?_, fun h S' h1 h2 => ?_⟩
  · obtain ⟨S', hS', rfl⟩ := mem_image.1 hl
    exact h S' ((hZ S').1 hl).1 ((hZ S').1 hl).2 ⟨ht, hl'⟩
  · rintro ⟨_, h3⟩
    exact h ((hZ S').2 ⟨h1, h2⟩) h3

open Classical in
/-- The places at the round `t`. -/
noncomputable def roundPlaces (P : ℕ → Prop) : Finset (Act T d L) := univ.filter fun l => P l.1

theorem mem_roundPlaces {P : ℕ → Prop} {l : Act T d L} : l ∈ roundPlaces P ↔ P l.1 := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

theorem onlyOn_alone (t : ℕ) (v : Vertex d L) (S : Finset (Fin d)) {P : ℕ → Prop} (hP : P t) :
    OnlyOn (roundPlaces (T := T) P) fun Φ => Alone (active' Φ t) v S :=
  fun _ _ h => alone_congr fun _ => active'_congr h fun _ => mem_roundPlaces.2 hP

/-- The probability that a face is never alone. -/
theorem prob_idle {a b : ℕ} (hb : b ≤ T) (x : Fin d → ℤ) {S : Finset (Fin d)} (hS : #S = 2) :
    prob (fun _ : Act T d L => q) (fun Φ => Idle (active' Φ) a x S b) =
      (1 - aloneRate d q) ^ (b - a) := by
  classical
  have h := prob_forall (r := fun _ : Act T d L => q) (Ico a b)
    (U := fun t => roundPlaces (T := T) (· = t))
    (G := fun t Φ => ¬ Alone (active' Φ t) (proj L x) S)
    (fun t _ t' _ htt' => disjoint_left.2 fun l h1 h2 =>
      htt' ((mem_roundPlaces.1 h1).symm.trans (mem_roundPlaces.1 h2)))
    fun t _ Φ Ψ h => not_congr (onlyOn_alone t _ S (P := (· = t)) rfl Φ Ψ h)
  rw [prod_congr rfl fun t ht => by
    rw [prob_not, prob_alone ((mem_Ico.1 ht).2.trans_le hb) _ hS], prod_const, Nat.card_Ico] at h
  rw [← h]
  congr 1
  funext Φ
  simp only [mem_Ico, and_imp, Idle]

/-- The probability that `r` is the last round before `b` in which a face is alone. -/
theorem prob_last {b r : ℕ} (hb : b ≤ T) (hr : r < b) (x : Fin d → ℤ) {S : Finset (Fin d)}
    (hS : #S = 2) : prob (fun _ : Act T d L => q)
      (fun Φ => Alone (active' Φ r) (proj L x) S ∧ Idle (active' Φ) (r + 1) x S b) =
        aloneRate d q * (1 - aloneRate d q) ^ (b - (r + 1)) := by
  classical
  rw [← prob_idle (L := L) hb x hS, ← prob_alone (L := L) (hr.trans_le hb) (proj L x) hS]
  refine prob_and (U := roundPlaces (T := T) (· = r)) (V := roundPlaces (T := T) (r < ·))
    (disjoint_left.2 fun l h1 h2 => ?_) (onlyOn_alone r _ S rfl) fun Φ Ψ h => ?_
  · exact absurd (mem_roundPlaces.1 h1) (mem_roundPlaces.1 h2).ne'
  · refine forall_congr' fun t => forall₂_congr fun h1 _ => not_congr ?_
    exact onlyOn_alone t _ S (P := (r < ·)) h1 Φ Ψ h

/-- The steps back in the descending trace. -/
def backSteps (d : ℕ) : Finset (Finset (Fin d)) := univ.filter fun I => #I ≤ 2 ∧ I ≠ ∅

/-- The number of choices for one step, with a factor `2` for the waiting time. -/
def slowCount (d : ℕ) : ℕ := #(pairs d) * (1 + 2 * #(backSteps d))

/-- The sum over the waiting times. -/
theorem sum_waiting_le {u : ℝ} (hu1 : u ≤ 1) (a n : ℕ) :
    ∑ r ∈ Ico a (a + n), u * (1 - u) ^ (a + n - (r + 1)) * (1 - u / 2) ^ (r - a) ≤
      2 * (1 - u / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, sum_Ico_succ_top (by omega), show a + n + 1 - (a + n + 1) = 0 by omega,
      pow_zero, show a + n - a = n by omega]
    have h1 : ∑ r ∈ Ico a (a + n), u * (1 - u) ^ (a + n + 1 - (r + 1)) * (1 - u / 2) ^ (r - a) =
        (1 - u) * ∑ r ∈ Ico a (a + n), u * (1 - u) ^ (a + n - (r + 1)) * (1 - u / 2) ^ (r - a) := by
      rw [mul_sum]
      refine sum_congr rfl fun r hr => ?_
      have := (mem_Ico.1 hr).2
      rw [show a + n + 1 - (r + 1) = a + n - (r + 1) + 1 by omega, pow_succ]
      ring
    have h2 := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - u by linarith)
    rw [h1, pow_succ]
    linarith

omit [NeZero L] in
/-- Different points near each other have different projections. -/
theorem proj_ne {g : ℕ} (hg : g < L) {x δ : Fin d → ℤ} (hδ : ∀ i, 0 ≤ δ i ∧ δ i ≤ g)
    (hne : δ ≠ 0) : proj L (x - δ) ≠ proj L x := by
  intro h
  refine hne (funext fun i => ?_)
  have h1 : ((x i - δ i : ℤ) : ZMod L) = (x i : ZMod L) := congrFun h i
  have h2 : (L : ℤ) ∣ δ i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at h1
    simpa using h1
  exact Int.eq_zero_of_abs_lt_dvd h2 (by
    rw [abs_of_nonneg (hδ i).1]
    have : (g : ℤ) < L := by exact_mod_cast hg
    linarith [(hδ i).2])

/-- **The probability of a slow path.** -/
theorem prob_slow_le (h0 : 0 ≤ q) (h1 : q ≤ 1) {a g : ℕ} (hg : g ≤ L) : ∀ (x : Fin d → ℤ) (b : ℕ),
    a ≤ b → b ≤ T → prob (fun _ : Act T d L => q) (fun Φ => Slow (active' Φ) a g x b) ≤
      slowCount d ^ g * (1 - aloneRate d q / 2) ^ (b - a) := by
  classical
  obtain ⟨u0, u1⟩ := aloneRate_bounds (d := d) h0 h1
  set u := aloneRate d q with hu
  have hr0 : ∀ _ : Act T d L, 0 ≤ q := fun _ => h0
  have hr1 : ∀ _ : Act T d L, q ≤ 1 := fun _ => h1
  induction g with
  | zero =>
    intro x b _ _
    have : prob (fun _ : Act T d L => q) (fun Φ => Slow (active' Φ) a 0 x b) = 0 := by
      simp [prob, Slow]
    rw [this]
    have : 0 ≤ 1 - u / 2 := by linarith
    positivity
  | succ g ih =>
    intro x b hab hb
    have ih := ih (by omega)
    have hw : 0 ≤ 1 - u / 2 := by linarith
    -- one choice of the face, of the step and of the last round
    have hterm : ∀ S ∈ pairs d, ∀ I ∈ backSteps d, ∀ r ∈ Ico a b, prob (fun _ : Act T d L => q)
        (fun Φ => (Alone (active' Φ r) (proj L x) S ∧ Idle (active' Φ) (r + 1) x S b) ∧
          Slow (active' Φ) a g (x - shiftZ I) r) ≤
        slowCount d ^ g * (u * (1 - u) ^ (b - (r + 1)) * (1 - u / 2) ^ (r - a)) := by
      intro S hS I hI r hr
      obtain ⟨hr1', hr2⟩ := mem_Ico.1 hr
      let V : Finset (Act T d L) := univ.filter fun l => l.2.1 = proj L x
      rw [prob_and (U := V) (V := Vᶜ) disjoint_compl_right, prob_last hb hr2 x
        (mem_powersetCard.1 hS).2]
      · have h2 := ih (x - shiftZ I) r hr1' (hr2.le.trans hb)
        have h3 : 0 ≤ u * (1 - u) ^ (b - (r + 1)) :=
          mul_nonneg u0 (pow_nonneg (by linarith) _)
        calc _ ≤ u * (1 - u) ^ (b - (r + 1)) * (slowCount d ^ g * (1 - u / 2) ^ (r - a)) :=
              mul_le_mul_of_nonneg_left h2 h3
          _ = _ := by ring
      · have key : ∀ Φ Ψ : Finset (Act T d L), Φ ∩ V = Ψ ∩ V → ∀ t,
            Alone (active' Φ t) (proj L x) S ↔ Alone (active' Ψ t) (proj L x) S := fun Φ Ψ h t =>
          alone_congr fun S' => active'_congr h fun _ => mem_filter.2 ⟨mem_univ _, rfl⟩
        exact fun Φ Ψ h => and_congr (key Φ Ψ h r)
          (forall_congr' fun t => forall₂_congr fun _ _ => not_congr (key Φ Ψ h t))
      · have key : ∀ Φ Ψ : Finset (Act T d L), Φ ∩ Vᶜ = Ψ ∩ Vᶜ →
            Slow (active' Φ) a g (x - shiftZ I) r → Slow (active' Ψ) a g (x - shiftZ I) r := by
          refine fun Φ Ψ h => Slow.congr fun t _ _ δ S' hδ => active'_congr h fun _ => ?_
          refine mem_compl.2 fun hm => ?_
          have hm := (mem_filter.1 hm).2
          rw [sub_sub] at hm
          obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.1 (mem_filter.1 hI).2.2
          refine proj_ne (g := g) (by omega) (fun j => ?_) (fun h0 => ?_) hm
          · have e1 := hδ j
            have e2 := shiftZ_bounds I j
            rw [Pi.add_apply]
            constructor <;> linarith
          · have e1 := congrFun h0 i
            have e2 := hδ i
            rw [Pi.add_apply, Pi.zero_apply] at e1
            have e3 : shiftZ I i = 1 := by simp [shiftZ, hi]
            linarith
        exact fun Φ Ψ h => ⟨key Φ Ψ h, key Ψ Φ h.symm⟩
    have hsum : ∑ r ∈ Ico a b, slowCount d ^ g *
        (u * (1 - u) ^ (b - (r + 1)) * (1 - u / 2) ^ (r - a)) ≤
          slowCount d ^ g * (2 * (1 - u / 2) ^ (b - a)) := by
      rw [← mul_sum]
      have := sum_waiting_le u1 a (b - a)
      rw [show a + (b - a) = b by omega] at this
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have hc : (1 : ℝ) ≤ slowCount d ^ g ∨ #(pairs d) = 0 := by
      rcases Nat.eq_zero_or_pos #(pairs d) with h | h
      · exact .inr h
      · refine .inl (one_le_pow₀ ?_)
        exact_mod_cast Nat.mul_pos h (by omega)
    have hS : ∀ S ∈ pairs d, prob (fun _ : Act T d L => q) (fun Φ => Idle (active' Φ) a x S b ∨
        ∃ I ∈ backSteps d, ∃ r ∈ Ico a b, (Alone (active' Φ r) (proj L x) S ∧
          Idle (active' Φ) (r + 1) x S b) ∧ Slow (active' Φ) a g (x - shiftZ I) r) ≤
        slowCount d ^ g * ((1 + 2 * #(backSteps d)) * (1 - u / 2) ^ (b - a)) := by
      intro S hS
      have hc := hc.resolve_right (card_pos.2 ⟨S, hS⟩).ne'
      refine (prob_or_le hr0 hr1).trans ?_
      have h2 : prob (fun _ : Act T d L => q) (fun Φ => Idle (active' Φ) a x S b) ≤
          slowCount d ^ g * (1 - u / 2) ^ (b - a) := by
        rw [prob_idle hb x (mem_powersetCard.1 hS).2]
        have h3 : (1 - u) ^ (b - a) ≤ (1 - u / 2) ^ (b - a) :=
          pow_le_pow_left₀ (by linarith) (by linarith) _
        exact h3.trans (le_mul_of_one_le_left (by positivity) hc)
      have h3 := (prob_exists_le hr0 hr1 (backSteps d) fun I Φ => ∃ r ∈ Ico a b,
        (Alone (active' Φ r) (proj L x) S ∧ Idle (active' Φ) (r + 1) x S b) ∧
          Slow (active' Φ) a g (x - shiftZ I) r).trans (sum_le_card_nsmul _ _
            (slowCount d ^ g * (2 * (1 - u / 2) ^ (b - a))) fun I hI =>
              (prob_exists_le hr0 hr1 (Ico a b) _).trans
                ((sum_le_sum (hterm S hS I hI)).trans hsum))
      rw [nsmul_eq_mul] at h3
      calc _ ≤ _ := add_le_add h2 h3
        _ = _ := by ring
    have h2 := (prob_exists_le hr0 hr1 (pairs d) fun S Φ => Idle (active' Φ) a x S b ∨
      ∃ I ∈ backSteps d, ∃ r ∈ Ico a b, (Alone (active' Φ r) (proj L x) S ∧
        Idle (active' Φ) (r + 1) x S b) ∧ Slow (active' Φ) a g (x - shiftZ I) r).trans
          (sum_le_card_nsmul _ _ _ hS)
    refine (prob_mono hr0 hr1 fun Φ hΦ => ?_).trans (h2.trans (le_of_eq ?_))
    · obtain ⟨S, hS, h | ⟨r, e1, e2, e3, e4, I, hI, hne, h⟩⟩ := hΦ
      · exact ⟨S, mem_powersetCard.2 ⟨subset_univ _, hS⟩, .inl h⟩
      · exact ⟨S, mem_powersetCard.2 ⟨subset_univ _, hS⟩, .inr ⟨I,
          mem_filter.2 ⟨mem_univ _, hI, hne⟩, r, mem_Ico.2 ⟨e1, e2⟩, ⟨e3, e4⟩, h⟩⟩
    · rw [nsmul_eq_mul, slowCount]
      push_cast
      ring

/-! ### Fast paths -/

/-- **The probability of a fast path.** -/
theorem prob_fast_le (h0 : 0 ≤ q) (h1 : q ≤ 1) {a R : ℕ} : ∀ (y : Fin d → ℤ) (n : ℕ),
    a + n ≤ T → prob (fun _ : Act T d L => q) (fun Φ => Fast (active' Φ) a R y (a + n)) ≤
      (d ^ 2 * q) ^ R * n.choose R := by
  classical
  have hr0 : ∀ _ : Act T d L, 0 ≤ q := fun _ => h0
  have hr1 : ∀ _ : Act T d L, q ≤ 1 := fun _ => h1
  induction R with
  | zero =>
    intro y n _
    simp only [Fast, prob_true, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, le_refl]
  | succ R ihR =>
    intro y n
    induction n with
    | zero =>
      intro _
      have : prob (fun _ : Act T d L => q) (fun Φ => Fast (active' Φ) a (R + 1) y (a + 0)) = 0 := by
        refine sum_eq_zero fun Φ _ => ite_eq_right ?_
        rintro ⟨r, h2, h3, -⟩
        omega
      rw [this]
      positivity
    | succ n ihn =>
      intro hn
      have ihn := ihn (by omega)
      -- the first step is in the last round, or all steps are before it
      have hterm : ∀ p ∈ (univ : Finset (Fin d × Fin d)), prob (fun _ : Act T d L => q)
          (fun Φ => active' Φ (a + n) (proj L (y - shiftZ {p.1, p.2})) {p.1, p.2} ∧
            Fast (active' Φ) a R (y - shiftZ {p.1}) (a + n)) ≤
              q * ((d ^ 2 * q) ^ R * n.choose R) := by
        intro p _
        rw [prob_and (U := roundPlaces (T := T) (· = a + n)) (V := roundPlaces (T := T) (· < a + n))
          (disjoint_left.2 fun l h2 h3 => absurd (mem_roundPlaces.1 h2)
            (mem_roundPlaces.1 h3).ne)]
        · refine mul_le_mul (le_of_eq ?_) (ihR _ n (by omega)) (prob_nonneg hr0 hr1) h0
          have h2 := sum_faultWeight_superset (fun _ : Act T d L => q)
            {(⟨a + n, by omega⟩, proj L (y - shiftZ {p.1, p.2}), {p.1, p.2})}
          rw [prod_singleton] at h2
          refine Eq.trans ?_ h2
          rw [prob_eq_filter]
          refine sum_congr (filter_congr fun Φ _ => ?_) fun _ _ => rfl
          rw [singleton_subset_iff]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
        · exact fun Φ Ψ h => active'_congr h fun _ => mem_roundPlaces.2 rfl
        · have key : ∀ Φ Ψ : Finset (Act T d L), Φ ∩ roundPlaces (· < a + n) =
              Ψ ∩ roundPlaces (· < a + n) → Fast (active' Φ) a R (y - shiftZ {p.1}) (a + n) →
                Fast (active' Ψ) a R (y - shiftZ {p.1}) (a + n) := fun Φ Ψ h =>
            Fast.congr fun t _ ht δ S _ => active'_congr h fun _ => mem_roundPlaces.2 ht
          exact fun Φ Ψ h => ⟨key Φ Ψ h, key Ψ Φ h.symm⟩
      have h2 := (prob_exists_le hr0 hr1 (univ : Finset (Fin d × Fin d)) _).trans
        (sum_le_card_nsmul _ _ _ hterm)
      rw [card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at h2
      refine (prob_mono hr0 hr1 fun Φ hΦ => ?_).trans ((prob_or_le hr0 hr1).trans
        ((add_le_add ihn h2).trans (le_of_eq ?_)))
      · obtain ⟨r, e1, e2, i, j, hij, e3, e4⟩ := hΦ
        rcases Nat.lt_succ_iff_lt_or_eq.1 (show r < a + n + 1 from e2) with h | rfl
        · exact .inl ⟨r, e1, h, i, j, hij, e3, e4⟩
        · exact .inr ⟨(i, j), mem_univ _, e3, e4⟩
      · rw [Nat.choose_succ_succ]
        push_cast
        ring

end Slow

end SweepRule.Dim
