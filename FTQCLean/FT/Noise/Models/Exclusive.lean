/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.LocalStochastic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

/-!
# Exclusive noise: at most one fault mechanism per site

Circuit-level depolarizing noise does not switch fault mechanisms on independently: at a
two-qubit gate exactly one of the fifteen non-identity Paulis occurs, with probability `p / 15`
each, or none occurs. In general, let the fault mechanisms `l` be grouped into sites `σ l`, and
let every site independently either suffer exactly one of its mechanisms `l`, with probability
`q l`, or none. This *exclusive* noise is local stochastic with rates `q`: a set `S` of
mechanisms is all faulty only if it has at most one mechanism per site, which then happens with
probability `∏ l ∈ S, q l`.

The weight is the pushforward of the product distribution on choices `c : Site → Option Loc`
along `choicePath`.

## Main definitions

* `siteProb σ q s`: the distribution of the choice at site `s`.
* `choicePath σ c`: the mechanisms switched on by the choice `c`.
* `exclusiveWeight σ q`: the probability of a fault path under exclusive noise.

## Main statements

* `isLocalStochastic_exclusiveWeight`: exclusive noise is local stochastic with rates `q`.
-/

open Finset

variable {Loc Site : Type*} [Fintype Loc] [DecidableEq Loc] [Fintype Site] [DecidableEq Site]

/-- The distribution of the choice at site `s`: mechanism `l` of the site with probability `q l`,
no fault with the remaining probability. -/
def siteProb (σ : Loc → Site) (q : Loc → ℝ) (s : Site) : Option Loc → ℝ
  | none => 1 - ∑ l with σ l = s, q l
  | some l => if σ l = s then q l else 0

/-- The mechanisms switched on by a choice of at most one mechanism per site. -/
def choicePath (σ : Loc → Site) (c : Site → Option Loc) : Finset Loc :=
  univ.filter fun l => c (σ l) = some l

/-- **Exclusive noise**: the probability of the fault path `Φ` when every site `s` independently
switches on exactly one of its mechanisms `l` with probability `q l`, or none. -/
noncomputable def exclusiveWeight (σ : Loc → Site) (q : Loc → ℝ) (Φ : Finset Loc) : ℝ :=
  ∑ c : Site → Option Loc, if choicePath σ c = Φ then ∏ s, siteProb σ q s (c s) else 0

variable {σ : Loc → Site} {q : Loc → ℝ}

omit [Fintype Site] [DecidableEq Site] in
theorem mem_choicePath {c : Site → Option Loc} {l : Loc} :
    l ∈ choicePath σ c ↔ c (σ l) = some l := by
  simp [choicePath]

omit [DecidableEq Loc] [Fintype Site] in
theorem siteProb_nonneg (hq0 : ∀ l, 0 ≤ q l) (hq1 : ∀ s, ∑ l with σ l = s, q l ≤ 1) (s : Site)
    (o : Option Loc) : 0 ≤ siteProb σ q s o := by
  cases o with
  | none => exact sub_nonneg.2 (hq1 s)
  | some l =>
    simp only [siteProb]
    split_ifs
    · exact hq0 l
    · exact le_rfl

omit [DecidableEq Loc] [Fintype Site] in
theorem sum_siteProb (s : Site) : ∑ o, siteProb σ q s o = 1 := by
  rw [Fintype.sum_option]
  simp only [siteProb]
  rw [← sum_filter]
  ring

/-- Sums of the exclusive weight over a property of fault paths are sums over choices. -/
theorem sum_exclusiveWeight (E : Finset Loc → Prop) [DecidablePred E] :
    ∑ Φ with E Φ, exclusiveWeight σ q Φ =
      ∑ c : Site → Option Loc, if E (choicePath σ c) then ∏ s, siteProb σ q s (c s) else 0 := by
  unfold exclusiveWeight
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_ite_eq]
  simp only [mem_filter, mem_univ, true_and]

omit [Fintype Site] in
/-- The factor of a site in the probability that all of `S` is faulty. -/
theorem sum_siteProb_mul_le (hq0 : ∀ l, 0 ≤ q l) (S : Finset Loc) (s : Site) :
    ∑ o, siteProb σ q s o * (if ∀ l ∈ S, σ l = s → o = some l then (1 : ℝ) else 0) ≤
      ∏ l ∈ S with σ l = s, q l := by
  by_cases hA : ∃ l ∈ S, σ l = s
  · obtain ⟨l, hl, hls⟩ := hA
    by_cases huniq : ∀ l' ∈ S, σ l' = s → l' = l
    · have hfil : (S.filter fun l' => σ l' = s) = {l} := by
        ext l'
        simp only [mem_filter, mem_singleton]
        exact ⟨fun h => huniq l' h.1 h.2, fun h => h ▸ ⟨hl, hls⟩⟩
      rw [hfil, prod_singleton, Fintype.sum_option]
      have h1 : ¬ ∀ l' ∈ S, σ l' = s → (none : Option Loc) = some l' := fun h =>
        Option.some_ne_none l (h l hl hls).symm
      rw [ite_eq_right h1, mul_zero, zero_add, sum_eq_single l (fun b _ hb => by
        rw [ite_eq_right fun h => hb (Option.some_injective _ (h l hl hls)), mul_zero])
        (fun h => absurd (mem_univ _) h)]
      rw [ite_eq_left fun l' hl' hs => by rw [huniq l' hl' hs], mul_one]
      simp only [siteProb, hls, ↓reduceIte, le_refl]
    · push Not at huniq
      obtain ⟨l', hl', hls', hne⟩ := huniq
      have h0 : ∀ o : Option Loc,
          (if ∀ l'' ∈ S, σ l'' = s → o = some l'' then (1 : ℝ) else 0) = 0 := fun o =>
        ite_eq_right fun h =>
          hne (Option.some_injective _ ((h l' hl' hls').symm.trans (h l hl hls)))
      simp only [h0, mul_zero, sum_const_zero]
      exact prod_nonneg fun _ _ => hq0 _
  · push Not at hA
    have hfil : (S.filter fun l => σ l = s) = ∅ := filter_eq_empty_iff.2 fun l hl => hA l hl
    have h1 : ∀ o : Option Loc,
        (if ∀ l ∈ S, σ l = s → o = some l then (1 : ℝ) else 0) = 1 := fun o =>
      ite_eq_left fun l hl h => absurd h (hA l hl)
    rw [hfil, prod_empty]
    simp only [h1, mul_one]
    exact (sum_siteProb s).le

/-- **Exclusive noise is local stochastic** with the rates of its mechanisms. -/
theorem isLocalStochastic_exclusiveWeight (hq0 : ∀ l, 0 ≤ q l)
    (hq1 : ∀ s, ∑ l with σ l = s, q l ≤ 1) :
    IsLocalStochastic (exclusiveWeight σ q) q where
  nonneg Φ := sum_nonneg fun c _ => by
    split_ifs
    · exact prod_nonneg fun s _ => siteProb_nonneg hq0 hq1 s _
    · exact le_rfl
  sum_eq_one := by
    have h := sum_exclusiveWeight (σ := σ) (q := q) (fun _ => True)
    rw [sum_filter] at h
    simp only [↓reduceIte] at h
    rw [h, ← Fintype.prod_sum]
    simp only [sum_siteProb, prod_const_one]
  sum_superset_le S := by
    rw [sum_exclusiveWeight]
    have hc : ∀ c : Site → Option Loc,
        (if S ⊆ choicePath σ c then ∏ s, siteProb σ q s (c s) else 0) =
          ∏ s, siteProb σ q s (c s) *
            (if ∀ l ∈ S, σ l = s → c s = some l then (1 : ℝ) else 0) := fun c => by
      rw [prod_mul_distrib, Fintype.prod_boole]
      have hiff : S ⊆ choicePath σ c ↔ ∀ s, ∀ l ∈ S, σ l = s → c s = some l :=
        ⟨fun h s l hl hs => hs ▸ mem_choicePath.1 (h hl),
          fun h l hl => mem_choicePath.2 (h _ l hl rfl)⟩
      by_cases h : S ⊆ choicePath σ c
      · rw [ite_eq_left h, ite_eq_left (hiff.1 h), mul_one]
      · rw [ite_eq_right h, ite_eq_right (mt hiff.2 h), mul_zero]
    simp only [hc]
    rw [← Fintype.prod_sum (fun s o => siteProb σ q s o *
      (if ∀ l ∈ S, σ l = s → o = some l then (1 : ℝ) else 0)), ← prod_fiberwise S σ q]
    exact prod_le_prod₀ (fun s _ => sum_nonneg fun o _ =>
      mul_nonneg (siteProb_nonneg hq0 hq1 s o) (by split_ifs <;> norm_num))
      fun s _ => sum_siteProb_mul_le hq0 S s
