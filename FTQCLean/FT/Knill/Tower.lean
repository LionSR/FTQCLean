/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Knill.LocatedTeleport
import FTQCLean.ForMathlib.Probability.RateRecursion

/-!
# Knill's recursive post-selected tower

Knill's scheme (Gottesman, Section 16.1, ancilla factories, titled only; mentioned at book lines
L8921, L13867, L15313) prepares ancillas with concatenated error-detecting codes and
post-selection: a gadget whose error detection fires is discarded.
`FT/Knill/LocatedTeleport.lean` proves the one-level statement (a single error-detecting
teleportation through a verified Bell pair, `c4_verified_threshold`). This file builds the
**recursive tower**: every location of a level-`(l + 1)` gadget, including the locations of its
Bell-pair preparation, is itself implemented by a level-`l` tower, and a rejection anywhere below
rejects the whole tower.

## Model

* `KnillTower.Rule L d`: a post-selection rule on the locations `L` of one gadget, giving the
  outcome (`none` rejected, `some true` accepted and correct, `some false` accepted with an error)
  as a function of the faulty locations. A rejection needs a faulty location; an accepted error
  needs `d` of them.
* `KnillTower.Rules L d l`: the rules of every gadget of a level-`l` tower. The rule of a gadget
  may depend on the whole set of physical faults below it (an adversary picks it).
* The physical locations of a level-`l` tower are the paths `Fin l → L`.
  `KnillTower.outcome l R Φ` is the outcome on the physical fault set `Φ`: a physical location is
  bad iff faulty; a level-`(l + 1)` gadget is rejected if one of its sub-towers is, and otherwise
  sees as faulty exactly its locations whose sub-tower was accepted with an error. This is the
  post-selected level reduction: an accepted and correct level-`l` tower behaves as a fault-free
  location of the gadget above it.

## Main results

* `KnillTower.outcome_one`: a level-`1` tower is a single gadget deciding by its rule.
* `KnillTower.exists_mal_of_bad`: an accepted error at level `l` contains a malignant set
  (`KnillTower.mal`: `d` locations, a malignant set below each).
* `KnillTower.sum_mal_le`, `KnillTower.prob_bad_le`: under local stochastic noise with rates at
  most `q`, the tower is accepted with an error with probability at most `B_l`, where `B_0 = q`
  and `B_{l+1} = (N.choose d) B_l ^ d` (`N` locations per gadget).
* `KnillTower.prob_ne_good_le`: the tower is accepted and correct except with probability
  `N ^ l q`.
* `KnillTower.isFactory`: the level-`l` tower is an `AncillaFactory.IsFactory` with acceptance
  `1 - N ^ l q` and conditional error `B_l / (1 - N ^ l q)`.
* `KnillTower.bound_two`, `KnillTower.tendsto_bound_two`: for error-detecting codes (`d = 2`),
  `B_l = q (C q) ^ (2 ^ l - 1)`, which tends to `0` doubly exponentially when `C q < 1`.
* `KnillTower.edRule`: the rule of error-detecting teleportation (Hilbert-free, Pauli frames)
  from a realization of its fault paths, with `d = t + 1` for a code of distance `t + 1`.
  `KnillTower.c4Rule` specializes it to `C4` through the verified Bell pair.
* `KnillTower.c4_prob_bad_le`, `KnillTower.c4_isFactory`: the multi-level `C4` tower, with
  `N = 4 (|L₁| + |L₂|) + 72` locations per gadget.
* `KnillTower.c4Ideal_threshold`, `KnillTower.c4Ideal_bound_le_and_tendsto`: with ideal encoders
  (`N = 104`), below `p_th = 1 / 5356` the accepted logical error of the level-`l` tower is at most
  `q (5356 q) ^ (2 ^ l - 1)`, at most `q` and tending to `0` with `l`.
* `KnillTower.c4Ideal_threshold_instance`: the hypotheses hold for independent noise.

## Restrictions

* The level reduction (an accepted and correct level-`l` tower simulates a fault-free location,
  an accepted erroneous one a faulty location) is built into `KnillTower.outcome`; it is not
  derived here. `FTQCLean.FT.Knill.ConcatSemantics` derives it in phase space (`semED_eq_outcome`)
  for concatenated error-detecting teleportation.
* The tower is homogeneous: every gadget has the same location type `L`, with one sub-tower per
  `C4` qubit. This does not match Knill's pair packing: a level-`l` `C4` block encodes a pair, and
  `C4` cannot detect pair errors (`XXII` is a logical `X`). `FTQCLean.FT.Knill.HTower` and
  `FTQCLean.FT.Knill.ConcatTeleport` treat the actual `C4/C6` scheme (`C6` on pairs above level 1)
  and its flagged decoding.
* The acceptance probability `1 - N ^ l q` decays with the level: the bound is of the
  post-selected (ancilla-factory) kind, not an unconditional threshold for a computation.
* The Hilbert acceptance test tied to the branch record of the Bell-pair preparation remains
  open, as in `FT/Knill/LocatedTeleport.lean`.
-/

open Finset

universe u

namespace KnillTower

/-! ### Post-selection rules and towers of rules -/

/-- **A post-selection rule** on the locations `L` of a gadget: the outcome of an attempt
(`none` rejected, `some true` accepted and correct, `some false` accepted with an error) as a
function of its set of faulty locations. A run is rejected only when some location is faulty, and
accepted with an error only when at least `d` locations are faulty. -/
structure Rule (L : Type*) (d : ℕ) where
  /-- The outcome as a function of the faulty locations. -/
  decide : Finset L → AncillaFactory.Outcome
  /-- Rejection needs a faulty location. -/
  rej : ∀ S, decide S = none → S.Nonempty
  /-- An accepted error needs `d` faulty locations. -/
  bad : ∀ S, decide S = some false → d ≤ #S

/-- The rule rejecting every faulty run: a rule for every `d`. -/
def Rule.strict (L : Type*) (d : ℕ) : Rule L d where
  decide S := if S.Nonempty then none else some true
  rej S h := by
    by_contra hS
    simp [hS] at h
  bad S h := by
    by_cases hS : S.Nonempty <;> simp [hS] at h

/-- **The rules of a tower of level `l`**: at level `l + 1`, the rule of the top gadget, which may
depend on the whole set of physical faults below it (an adversary chooses it), and, for each of
its locations `x`, the rules of the level-`l` tower implementing `x`. -/
def Rules (L : Type u) (d : ℕ) : ℕ → Type u
  | 0 => PUnit
  | l + 1 => (Finset (Fin (l + 1) → L) → Rule L d) × (L → Rules L d l)

/-- The same rule at every node of the tower. -/
def Rules.const {L : Type u} {d : ℕ} (r : Rule L d) : (l : ℕ) → Rules L d l
  | 0 => PUnit.unit
  | l + 1 => (fun _ => r, fun _ => Rules.const r l)

variable {L : Type u} [Fintype L] [DecidableEq L] {d : ℕ}

/-- The physical fault set of the level-`l` tower implementing the location `x` of the top
gadget: the paths below `x`. The physical locations of a level-`l` tower are the paths
`Fin l → L` (a location of the top gadget, then a location of its sub-gadget, and so on). -/
def sub {l : ℕ} (x : L) (Φ : Finset (Fin (l + 1) → L)) : Finset (Fin l → L) :=
  univ.filter fun π => (Fin.cons x π : Fin (l + 1) → L) ∈ Φ

theorem mem_sub {l : ℕ} {x : L} {Φ : Finset (Fin (l + 1) → L)} {π : Fin l → L} :
    π ∈ sub x Φ ↔ (Fin.cons x π : Fin (l + 1) → L) ∈ Φ := by
  simp [sub]

/-- **The outcome of the level-`l` tower** on the physical fault set `Φ`. A level-`0` gadget is a
physical location: bad when faulty, never rejected. At level `l + 1`, the run is rejected when one
of the sub-towers is rejected; otherwise the top gadget sees its locations whose sub-tower was
accepted with an error as faulty, and decides by its rule. -/
def outcome : (l : ℕ) → Rules L d l → Finset (Fin l → L) → AncillaFactory.Outcome
  | 0, _, Φ => if Φ.Nonempty then some false else some true
  | l + 1, R, Φ =>
    if ∃ x, outcome l (R.2 x) (sub x Φ) = none then none
    else (R.1 Φ).decide (univ.filter fun x => outcome l (R.2 x) (sub x Φ) = some false)

/-- **Level `1` is a single gadget**: the outcome of a level-`1` tower is the outcome of its rule on
the faulty physical locations (the paths `fun _ => x`). -/
theorem outcome_one (R : Rules L d 1) (Φ : Finset (Fin 1 → L)) :
    outcome 1 R Φ = (R.1 Φ).decide (univ.filter fun x => (fun _ => x) ∈ Φ) := by
  have hcons : ∀ (x : L) (π : Fin 0 → L), (Fin.cons x π : Fin 1 → L) = fun _ => x := by
    intro x π
    funext i
    rw [Fin.fin_one_eq_zero i, Fin.cons_zero]
  have hsub : ∀ x : L, (sub x Φ).Nonempty ↔ (fun _ => x) ∈ Φ := by
    intro x
    constructor
    · rintro ⟨π, hπ⟩
      rwa [mem_sub, hcons] at hπ
    · intro hx
      exact ⟨default, by rwa [mem_sub, hcons]⟩
  have hnone : ¬ ∃ x, outcome 0 (R.2 x) (sub x Φ) = none := by
    rintro ⟨x, hx⟩
    by_cases h : (sub x Φ).Nonempty <;> simp [outcome, h] at hx
  rw [outcome, ite_eq_right_of_eq_false _ _ (eq_false hnone)]
  congr 1
  ext x
  by_cases h : (sub x Φ).Nonempty
  · simp [outcome, (hsub x).1 h, h]
  · simp [outcome, mt (hsub x).2 h, not_nonempty_iff_eq_empty.1 h]

/-- The embedding of the paths below `x`. -/
def consEmb {l : ℕ} (x : L) : (Fin l → L) ↪ (Fin (l + 1) → L) :=
  ⟨fun π => Fin.cons x π, Fin.cons_right_injective (α := fun _ => L) x⟩

/-- **The malignant sets of a level-`l` tower**: at level `0` the single location; at level
`l + 1`, a choice of `d` locations of the top gadget and of a malignant set below each of them. -/
def mal (L : Type u) [Fintype L] [DecidableEq L] (d : ℕ) : (l : ℕ) → Finset (Finset (Fin l → L))
  | 0 => {univ}
  | l + 1 => (univ.powersetCard d).biUnion fun S =>
      (S.pi fun _ => mal L d l).image fun f => S.attach.biUnion fun x => (f x.val x.property).map
        (consEmb x.val)

/-- **An accepted error of the level-`l` tower contains a malignant set of faults**: an accepted
error needs `d` sub-towers accepted with an error, each of which needs a malignant set below
it. -/
theorem exists_mal_of_bad : ∀ (l : ℕ) (R : Rules L d l) (Φ : Finset (Fin l → L)),
    outcome l R Φ = some false → ∃ W ∈ mal L d l, W ⊆ Φ
  | 0, _, Φ, h => by
    refine ⟨univ, by simp [mal], fun π _ => ?_⟩
    by_cases hΦ : Φ.Nonempty
    · obtain ⟨π', hπ'⟩ := hΦ
      rwa [Subsingleton.elim π π']
    · simp [outcome, hΦ] at h
  | l + 1, R, Φ, h => by
    simp only [outcome] at h
    split_ifs at h with hrej
    set B := univ.filter fun x => outcome l (R.2 x) (sub x Φ) = some false with hB
    obtain ⟨S, hSB, hS⟩ := exists_subset_card_eq ((R.1 Φ).bad B h)
    have hx : ∀ x ∈ S, ∃ W ∈ mal L d l, W ⊆ sub x Φ := fun x hx =>
      exists_mal_of_bad l (R.2 x) (sub x Φ) (by simpa [hB] using hSB hx)
    choose f hf hfΦ using hx
    refine ⟨S.attach.biUnion fun x => (f x.val x.property).map (consEmb x.val), ?_, ?_⟩
    · simp only [mal, mem_biUnion, mem_powersetCard, mem_image]
      exact ⟨S, ⟨subset_univ _, hS⟩, f, mem_pi.2 fun x hx => hf x hx, rfl⟩
    · intro π hπ
      simp only [mem_biUnion, mem_attach, true_and, mem_map] at hπ
      obtain ⟨⟨x, hx⟩, π', hπ', rfl⟩ := hπ
      exact mem_sub.1 (hfΦ x hx hπ')

/-- **A run of the tower that is not accepted and correct has a faulty physical location.** -/
theorem nonempty_of_ne_good (hd : 0 < d) : ∀ (l : ℕ) (R : Rules L d l) (Φ : Finset (Fin l → L)),
    outcome l R Φ ≠ some true → Φ.Nonempty
  | 0, _, Φ, h => by
    by_contra hΦ
    simp [outcome, hΦ] at h
  | l + 1, R, Φ, h => by
    have hsub : ∀ x, outcome l (R.2 x) (sub x Φ) ≠ some true → Φ.Nonempty := by
      intro x hx
      obtain ⟨π, hπ⟩ := nonempty_of_ne_good hd l (R.2 x) (sub x Φ) hx
      exact ⟨_, mem_sub.1 hπ⟩
    simp only [outcome] at h
    split_ifs at h with hrej
    · obtain ⟨x, hx⟩ := hrej
      exact hsub x (by rw [hx]; simp)
    · set B := univ.filter fun x => outcome l (R.2 x) (sub x Φ) = some false
      have hBne : B.Nonempty := by
        cases hdec : (R.1 Φ).decide B with
        | none => exact (R.1 Φ).rej B hdec
        | some b =>
          cases b with
          | false =>
            have := (R.1 Φ).bad B hdec
            exact card_pos.1 (by omega)
          | true => exact absurd hdec h
      obtain ⟨x, hx⟩ := hBne
      exact hsub x (by rw [(mem_filter.1 hx).2]; simp)

/-! ### The probability bounds -/

/-- The bound `B_l` on the probability of an accepted error at level `l`: `B_0 = q` and
`B_{l+1} = C B_l ^ d`, with `C` the number of choices of `d` locations of a gadget. -/
def bound (C q : ℝ) (d : ℕ) (l : ℕ) : ℝ := (fun b : ℝ => C * b ^ d)^[l] q

theorem bound_succ (C q : ℝ) (d l : ℕ) : bound C q d (l + 1) = C * bound C q d l ^ d := by
  simp only [bound, Function.iterate_succ_apply']

theorem bound_nonneg {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) (d : ℕ) : ∀ l, 0 ≤ bound C q d l
  | 0 => by simpa [bound] using hq
  | l + 1 => by
    rw [bound_succ]
    exact mul_nonneg hC (pow_nonneg (bound_nonneg hC hq d l) d)

/-- **The weight of the malignant sets**: with rates between `0` and `q`, the malignant sets of a
level-`l` tower have total weight at most `B_l`. -/
theorem sum_mal_le {q : ℝ} (hq : 0 ≤ q) : ∀ (l : ℕ) (p : (Fin l → L) → ℝ), (∀ π, 0 ≤ p π) →
    (∀ π, p π ≤ q) →
    ∑ W ∈ mal L d l, ∏ π ∈ W, p π ≤ bound ((Fintype.card L).choose d) q d l
  | 0, p, _, hpq => by
    simp only [mal, sum_singleton, bound, Function.iterate_zero, id]
    rw [Fintype.prod_eq_single (default : Fin 0 → L) (fun π hπ => absurd (Subsingleton.elim _ _)
      hπ)]
    exact hpq _
  | l + 1, p, hp0, hpq => by
    have hC : (0 : ℝ) ≤ (Fintype.card L).choose d := Nat.cast_nonneg _
    have hinner : ∀ x : L, ∑ W ∈ mal L d l, ∏ π ∈ W, p (Fin.cons x π) ≤
        bound ((Fintype.card L).choose d) q d l := fun x =>
      sum_mal_le hq l (fun π => p (Fin.cons x π)) (fun π => hp0 _) (fun π => hpq _)
    have hdisj : ∀ (S : Finset L) (f : (x : L) → x ∈ S → Finset (Fin l → L)),
        (S.attach : Set {x // x ∈ S}).PairwiseDisjoint
          fun x => (f x.val x.property).map (consEmb x.val) := by
      intro S f x _ y _ hxy
      refine disjoint_left.2 fun π hπx hπy => hxy ?_
      obtain ⟨π₁, -, rfl⟩ := mem_map.1 hπx
      obtain ⟨π₂, -, h⟩ := mem_map.1 hπy
      have := congrFun h 0
      simp only [consEmb, Function.Embedding.coeFn_mk, Fin.cons_zero] at this
      exact Subtype.ext this.symm
    have hS : ∀ S ∈ univ.powersetCard d, ∑ W ∈ (S.pi fun _ => mal L d l).image
        (fun f => S.attach.biUnion fun x => (f x.val x.property).map (consEmb x.val)),
          ∏ π ∈ W, p π ≤
          bound ((Fintype.card L).choose d) q d l ^ d := by
      intro S hS
      rw [mem_powersetCard] at hS
      refine (sum_image_le_sum_of_nonneg _ _ _ fun W => prod_nonneg fun π _ => hp0 π).trans ?_
      simp_rw [prod_biUnion (hdisj S _), prod_map]
      rw [← prod_sum (s := S) (t := fun _ => mal L d l)
        (f := fun x W => ∏ π ∈ W, p (consEmb x π))]
      calc ∏ x ∈ S, ∑ W ∈ mal L d l, ∏ π ∈ W, p (consEmb x π)
          ≤ ∏ _x ∈ S, bound ((Fintype.card L).choose d) q d l :=
            prod_le_prod₀ (fun x _ => sum_nonneg fun W _ => prod_nonneg fun π _ => hp0 _)
              fun x _ => hinner x
        _ = _ := by rw [prod_const, hS.2]
    calc ∑ W ∈ mal L d (l + 1), ∏ π ∈ W, p π
        ≤ ∑ S ∈ univ.powersetCard d, ∑ W ∈ (S.pi fun _ => mal L d l).image
            (fun f => S.attach.biUnion fun x => (f x.val x.property).map (consEmb x.val)),
              ∏ π ∈ W, p π :=
          sum_biUnion_le_sum_of_nonneg _ _ _ fun W => prod_nonneg fun π _ => hp0 π
      _ ≤ ∑ _S ∈ univ.powersetCard d, bound ((Fintype.card L).choose d) q d l ^ d :=
          sum_le_sum hS
      _ = bound ((Fintype.card L).choose d) q d (l + 1) := by
          rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul, bound_succ]

section Prob

variable {l : ℕ} {w : Finset (Fin l → L) → ℝ} {p : (Fin l → L) → ℝ} {q : ℝ}

/-- **The accepted error of a post-selected tower is of order `B_l`**: under local stochastic
noise with rates at most `q` on the `N ^ l` physical locations, the probability that the level-`l`
tower is accepted with an error is at most `B_l` (`B_0 = q`, `B_{l+1} = N.choose d * B_l ^ d`). -/
theorem prob_bad_le (h : IsLocalStochastic w p) (hq : ∀ π, p π ≤ q) (hq0 : 0 ≤ q)
    (R : Rules L d l) :
    ∑ Φ with outcome l R Φ = some false, w Φ ≤ bound ((Fintype.card L).choose d) q d l :=
  (h.sum_le_sum_of_exists_subset _ (mal L d l) fun Φ hΦ =>
    exists_mal_of_bad l R Φ hΦ).trans (sum_mal_le hq0 l p h.rate_nonneg hq)

/-- **A level-`l` tower is accepted and correct except with probability `N ^ l q`.** -/
theorem prob_ne_good_le (hd : 0 < d) (h : IsLocalStochastic w p) (hq : ∀ π, p π ≤ q)
    (R : Rules L d l) :
    ∑ Φ with outcome l R Φ ≠ some true, w Φ ≤ (Fintype.card L : ℝ) ^ l * q := by
  calc ∑ Φ with outcome l R Φ ≠ some true, w Φ ≤ ∑ Φ with Φ.Nonempty, w Φ :=
        sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => mem_filter.2 ⟨mem_univ _,
          nonempty_of_ne_good hd l R Φ (mem_filter.1 hΦ).2⟩) fun Φ _ _ => h.nonneg Φ
    _ ≤ ∑ π, p π := h.sum_nonempty_le
    _ ≤ ∑ _π : Fin l → L, q := sum_le_sum fun π _ => hq π
    _ = (Fintype.card L : ℝ) ^ l * q := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- The law of the outcome of the level-`l` tower. -/
def law (l : ℕ) (R : Rules L d l) (w : Finset (Fin l → L) → ℝ) (o : AncillaFactory.Outcome) :
    ℝ :=
  ∑ Φ with outcome l R Φ = o, w Φ

/-- **The level-`l` post-selected tower is an ancilla factory**: it is accepted with probability
at least `1 - N ^ l q`, and an accepted run carries an error with conditional probability at most
`B_l / (1 - N ^ l q)`. -/
theorem isFactory (hd : 0 < d) (h : IsLocalStochastic w p) (hq : ∀ π, p π ≤ q) (hq0 : 0 ≤ q)
    (R : Rules L d l) (hNq : (Fintype.card L : ℝ) ^ l * q < 1) :
    AncillaFactory.IsFactory (law l R w) (1 - (Fintype.card L : ℝ) ^ l * q)
      (bound ((Fintype.card L).choose d) q d l / (1 - (Fintype.card L : ℝ) ^ l * q)) := by
  set N := (Fintype.card L : ℝ) ^ l * q with hN
  set B := bound ((Fintype.card L).choose d) q d l with hB
  have hsum : ∑ o, law l R w o = 1 := by
    unfold law
    rw [sum_fiberwise univ (fun Φ => outcome l R Φ) w, h.sum_eq_one]
  have hnone : law l R w none ≤ N := by
    refine le_trans ?_ (prob_ne_good_le hd h hq R)
    exact sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => mem_filter.2 ⟨mem_univ _, by
      rw [(mem_filter.1 hΦ).2]; simp⟩) fun Φ _ _ => h.nonneg Φ
  have hbad : law l R w (some false) ≤ B := prob_bad_le h hq hq0 R
  have hacc : law l R w (some true) + law l R w (some false) = 1 - law l R w none := by
    rw [← hsum, Fintype.sum_option, Fintype.sum_bool]
    ring
  have ha : 0 < 1 - N := by linarith
  have hB0 : 0 ≤ B := bound_nonneg (Nat.cast_nonneg _) hq0 d l
  refine ⟨fun o => sum_nonneg fun Φ _ => h.nonneg Φ, hsum, by linarith, ?_⟩
  rw [hacc]
  calc law l R w (some false) ≤ B := hbad
    _ = B / (1 - N) * (1 - N) := by field_simp
    _ ≤ B / (1 - N) * (1 - law l R w none) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hB0 ha.le)

end Prob

/-! ### Error-detecting codes: `d = 2` and the doubly exponential decay -/

/-- **The closed form of the bound for `d = 2`**: `B_l = q (C q) ^ (2 ^ l - 1)` (Gottesman,
eq. (14.57), with the post-selected count `C`). -/
theorem bound_two (C q : ℝ) (l : ℕ) : bound C q 2 l = q * (C * q) ^ (2 ^ l - 1) := by
  have h := iterate_mul_pow C 1 q l
  have hG := mul_sum_range_pow_add_one 1 l
  simp only [one_mul, pow_one, Nat.reduceAdd] at h hG
  rw [bound, h, show ∑ j ∈ range l, 2 ^ j = 2 ^ l - 1 by omega]

/-- `C B_l = (C q) ^ (2 ^ l)` for `d = 2`: below the threshold `C q < 1` the accepted error decays
doubly exponentially in the level. -/
theorem mul_bound_two (C q : ℝ) (l : ℕ) : C * bound C q 2 l = (C * q) ^ (2 ^ l) := by
  rw [bound_two, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_two_pow)]

/-- Below the threshold the bound decreases with the level and stays below `q`. -/
theorem bound_two_le {C q : ℝ} (hq : 0 ≤ q) (hC : 0 ≤ C) (hCq : C * q ≤ 1) (l : ℕ) :
    bound C q 2 l ≤ q := by
  rw [bound_two]
  exact mul_le_of_le_one_right hq (pow_le_one₀ (mul_nonneg hC hq) hCq)

/-- **The accepted error vanishes with the level below the threshold** `C q < 1`. -/
theorem tendsto_bound_two {C q : ℝ} (hq : 0 ≤ q) (hC : 0 ≤ C) (hCq : C * q < 1) :
    Filter.Tendsto (fun l => bound C q 2 l) Filter.atTop (nhds 0) := by
  simp_rw [bound_two]
  have h1 : Filter.Tendsto (fun l : ℕ => 2 ^ l - 1) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.2 fun b => ⟨b + 1, fun l hl => ?_⟩
    have := Nat.lt_two_pow_self (n := l)
    omega
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hC hq) hCq).comp h1
  simpa using h2.const_mul q

/-! ### The rules of error-detecting teleportation -/

section ED

open PauliFrame

variable {ι Φb LocB : Type*} [Fintype ι] [DecidableEq ι] {V : Submodule F2 (Symp ι F2)}

/-- **The post-selection rule of error-detecting teleportation.** A realization `real` of the
fault paths of the located teleportation (input errors, Bell-pair preparation, Bell measurement,
correction; `PauliFrame.EDLoc`) on the input `l + f` decides the outcome of each fault path:
rejected, accepted and correct, or accepted with a logical error. With a code of distance
`t + 1`, a Bell pair Bell-bounded up to `t` whose faults are bounded by its faulty locations, a
rejection needs a faulty location (`PauliFrame.edSupp_nonempty_of_not_accepts`) and an accepted
logical error `t + 1` of them (`PauliFrame.le_card_edSupp_of_logicalError`). -/
def edRule (hV : V ≤ Symp.dual V) {t : ℕ} (hd : DistGE V (t + 1)) {Gb : TwoPrepGadget ι Φb}
    (hGb : Gb.IsBellBounded V t) {suppB : Φb → Finset LocB} (hB : ∀ φ, Gb.faults φ ≤ #(suppB φ))
    {l : Symp ι F2} (hl : l ∈ Symp.dual V)
    (real : Finset (EDLoc ι LocB) → Symp ι F2 × KnillECFaults V Φb)
    (hreal : PostSelected.IsRealization (edSupp suppB) real)
    [DecidablePred (EDRejected V Gb l)] [DecidablePred (EDCorrect V Gb l)] :
    Rule (EDLoc ι LocB) (t + 1) where
  decide Ψ := PostSelected.outcome (EDRejected V Gb l) (EDCorrect V Gb l) (real Ψ)
  rej Ψ h := by
    by_cases hr : EDRejected V Gb l (real Ψ)
    · exact (edSupp_nonempty_of_not_accepts hGb hB hl hr).mono (hreal Ψ)
    · simp [PostSelected.outcome, hr] at h
  bad Ψ h := by
    by_cases hr : EDRejected V Gb l (real Ψ)
    · simp [PostSelected.outcome, hr] at h
    · have hg : ¬ EDCorrect V Gb l (real Ψ) := by simpa [PostSelected.outcome, hr] using h
      exact (le_card_edSupp_of_logicalError hV hd hGb hB hl ⟨not_not.1 hr, hg⟩).trans
        (card_le_card (hreal Ψ))

end ED

/-! ### Knill's `C4` tower -/

section C4

open PauliFrame

variable {Φe₁ Φe₂ LocE₁ LocE₂ : Type} [Fintype LocE₁] [DecidableEq LocE₁] [Fintype LocE₂]
  [DecidableEq LocE₂]

/-- **The rule of a level-`1` gadget of Knill's `C4` tower**: error-detecting teleportation with
`C4` through the verified Bell pair (`PauliFrame.verifiedBellPrep`: two-level verification of
the encoded `|++⟩` and `|00⟩` from encoders located on `LocE₁`, `LocE₂`, and a transversal
`CNOT`). An accepted logical error needs two faulty locations. -/
def c4Rule {E₁ : PrepGadget (Fin 4) Φe₁} {E₂ : PrepGadget (Fin 4) Φe₂}
    (hE₁ : ∀ φ, E₁.faults φ = 0 → E₁.out φ ∈ plusHat Code422.css)
    (hE₂ : ∀ φ, E₂.faults φ = 0 → E₂.out φ ∈ zeroHat Code422.css)
    {suppE₁ : Φe₁ → Finset LocE₁} {suppE₂ : Φe₂ → Finset LocE₂}
    (hL₁ : ∀ φ, E₁.faults φ ≤ #(suppE₁ φ)) (hL₂ : ∀ φ, E₂.faults φ ≤ #(suppE₂ φ))
    {lg : Symp (Fin 4) F2} (hl : lg ∈ Symp.dual Code422.code.hat)
    (real : Finset (EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) LocE₁ LocE₂ 1)) →
      Symp (Fin 4) F2 × KnillECFaults Code422.code.hat (CSSBellFaults (Fin 4)
        {φ : TwoLevelFaults (Fin 4) Φe₁ //
          φ.Accepted E₁ Code422.css.C_Z.dual Code422.css.C_Z 1}
        {φ : TwoLevelFaults (Fin 4) Φe₂ //
          φ.Accepted E₂ Code422.css.C_X Code422.css.C_X.dual 1}))
    (hreal : PostSelected.IsRealization (edSupp (verifiedBellSupp suppE₁ suppE₂ 1)) real)
    [DecidablePred (EDRejected Code422.code.hat (verifiedBellPrep Code422.css E₁ E₂ 1) lg)]
    [DecidablePred (EDCorrect Code422.code.hat (verifiedBellPrep Code422.css E₁ E₂ 1) lg)] :
    Rule (EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) LocE₁ LocE₂ 1)) 2 :=
  edRule Code422.code.hat_le_dual c4_distGE (c4_verifiedBellPrep_isBellBounded hE₁ hE₂)
    (verifiedBellPrep_faults_le_card Code422.css hL₁ hL₂ 1) hl real hreal

variable {l : ℕ}

set_option synthInstance.maxSize 1024 in
/-- **Knill's post-selected `C4` tower, accepted logical error.** Let every gadget of the
level-`l` tower be an error-detecting teleportation with `C4` through the verified Bell pair
(each location of the extended rectangle, including the locations of the Bell-pair preparation,
being implemented by a level-`(l - 1)` tower), with arbitrary node rules of `C4` type (`d = 2`,
e.g. `c4Rule`). Under local stochastic noise with rates at most `q` on the `N ^ l` physical
locations, `N = 4 (|L₁| + |L₂|) + 72`, the probability that the tower is accepted with a logical
error is at most `q (C q) ^ (2 ^ l - 1)`, `C = N.choose 2`. -/
theorem c4_prob_bad_le
    {w : Finset (Fin l → EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) LocE₁ LocE₂ 1)) → ℝ}
    {p : (Fin l → EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) LocE₁ LocE₂ 1)) → ℝ} {q : ℝ}
    (h : IsLocalStochastic w p) (hq : ∀ π, p π ≤ q) (hq0 : 0 ≤ q)
    (R : Rules (EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) LocE₁ LocE₂ 1)) 2 l) :
    ∑ Φ with outcome l R Φ = some false, w Φ ≤
      q * (((4 * (Fintype.card LocE₁ + Fintype.card LocE₂) + 72).choose 2 : ℕ) * q) ^
        (2 ^ l - 1) := by
  have := prob_bad_le h hq hq0 R
  rwa [bound_two, card_c4VerifiedLoc] at this

set_option synthInstance.maxSize 1024 in
/-- **Knill's post-selected `C4` tower as a factory**: accepted with probability at least
`1 - N ^ l q`, with conditional logical error at most `q (C q) ^ (2 ^ l - 1) / (1 - N ^ l q)`. -/
theorem c4_isFactory
    {w : Finset (Fin l → EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) LocE₁ LocE₂ 1)) → ℝ}
    {p : (Fin l → EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) LocE₁ LocE₂ 1)) → ℝ} {q : ℝ}
    (h : IsLocalStochastic w p) (hq : ∀ π, p π ≤ q) (hq0 : 0 ≤ q)
    (R : Rules (EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) LocE₁ LocE₂ 1)) 2 l)
    (hNq : ((4 * (Fintype.card LocE₁ + Fintype.card LocE₂) + 72 : ℕ) : ℝ) ^ l * q < 1) :
    AncillaFactory.IsFactory (law l R w)
      (1 - ((4 * (Fintype.card LocE₁ + Fintype.card LocE₂) + 72 : ℕ) : ℝ) ^ l * q)
      (q * (((4 * (Fintype.card LocE₁ + Fintype.card LocE₂) + 72).choose 2 : ℕ) * q) ^
          (2 ^ l - 1) /
        (1 - ((4 * (Fintype.card LocE₁ + Fintype.card LocE₂) + 72 : ℕ) : ℝ) ^ l * q)) := by
  have hcard := card_c4VerifiedLoc (LocE₁ := LocE₁) (LocE₂ := LocE₂)
  have := isFactory (d := 2) (by norm_num) h hq hq0 R (by rwa [hcard])
  rwa [bound_two, hcard] at this

/-- `104.choose 2 = 5356`. -/
theorem choose_104_two : (104 : ℕ).choose 2 = 5356 := by decide

set_option synthInstance.maxSize 1024 in
/-- **The multi-level post-selected threshold for Knill's `C4` tower** with the ideal encoders
followed by arbitrary Pauli errors (`N = 104` locations per gadget). Below `p_th = 1 / 5356`
(`5356 = 104.choose 2`), the probability that the level-`l` tower is accepted with a logical
error is at most `q (5356 q) ^ (2 ^ l - 1)`: at most `q` at every level, and tending to `0`
doubly exponentially in `l`. -/
theorem c4Ideal_threshold
    {w : Finset (Fin l → EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) (Fin 4) (Fin 4) 1)) → ℝ}
    {p : (Fin l → EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) (Fin 4) (Fin 4) 1)) → ℝ} {q : ℝ}
    (h : IsLocalStochastic w p) (hq : ∀ π, p π ≤ q) (hq0 : 0 ≤ q)
    (R : Rules (EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) (Fin 4) (Fin 4) 1)) 2 l) :
    ∑ Φ with outcome l R Φ = some false, w Φ ≤ q * (5356 * q) ^ (2 ^ l - 1) := by
  have := c4_prob_bad_le h hq hq0 R
  simpa [choose_104_two] using this

/-- The bound of `c4Ideal_threshold` below the threshold: at most `q`, and tending to `0` with the
level. -/
theorem c4Ideal_bound_le_and_tendsto {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1 / 5356) :
    (∀ l : ℕ, q * (5356 * q) ^ (2 ^ l - 1) ≤ q) ∧
      Filter.Tendsto (fun l : ℕ => q * (5356 * q) ^ (2 ^ l - 1)) Filter.atTop (nhds 0) := by
  have hCq : 5356 * q < 1 := by
    rw [lt_div_iff₀ (by norm_num)] at hq
    linarith
  refine ⟨fun l => ?_, ?_⟩
  · have := bound_two_le hq0 (by norm_num : (0 : ℝ) ≤ 5356) hCq.le l
    rwa [bound_two] at this
  · have := tendsto_bound_two hq0 (by norm_num : (0 : ℝ) ≤ 5356) hCq
    simpa only [bound_two] using this

set_option synthInstance.maxSize 1024 in
/-- **The hypotheses are satisfiable**: independent noise of rate `q ∈ [0, 1]` on the physical
locations of a level-`l` tower whose gadgets reject every faulty run. -/
theorem c4Ideal_threshold_instance (l : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∑ Φ with outcome l (Rules.const (Rule.strict
        (EDLoc (Fin 4) (VerifiedBellLoc (Fin 4) (Fin 4) (Fin 4) 1)) 2) l) Φ = some false,
      faultWeight (fun _ => q) Φ ≤ q * (5356 * q) ^ (2 ^ l - 1) :=
  c4Ideal_threshold (isLocalStochastic_faultWeight (fun _ => hq0) fun _ => hq1) (fun _ => le_rfl)
    hq0 _

end C4

end KnillTower
