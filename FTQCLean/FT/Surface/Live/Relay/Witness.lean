/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Tree

/-!
# Correlated retry failures on the original physical draw

A failure at three children of one candidate uses disjoint leaf
addresses. So does failure of every candidate. Internal port
errors are already charged across the full ledger. Keeping the
old nonnegative node allowance gives the same closed-form cost.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

open Sweep.Latency.Concurrent (supplyCost)
open Sweep.Latency.Concurrent.Live (q rate small)

namespace Tree

open Ledger

variable {Ω A B : Type} {K r : ℕ}

noncomputable def region (K : ℕ) (A : Type) (e : Seeds r ↪ B) : Finset (Space K A B) :=
  univ.biUnion fun x => univ.map (seedPort (e x))

theorem apart {e f : Seeds r ↪ B} (sep : ∀ x y, e x ≠ f y) :
    Disjoint (region K A e) (region K A f) := by
  rw [region, region, disjoint_biUnion_left]
  intro i _
  rw [disjoint_biUnion_right]
  intro j _
  apply disjoint_left.mpr
  intro l hl hr
  obtain ⟨x, _, hx⟩ := mem_map.mp hl
  obtain ⟨y, _, hy⟩ := mem_map.mp hr
  exact seed_apart (sep i j) x y (hx.trans hy.symm)

def down (e : Seeds (r + 1) ↪ B) (c : Retry) (i : QRM15Point) : Seeds r ↪ B :=
  (child r c i).trans e

theorem siblings (e : Seeds (r + 1) ↪ B) (c : Retry) (i j : QRM15Point) (ne : i ≠ j) :
    Disjoint (region K A (down e c i)) (region K A (down e c j)) :=
  apart fun _ _ h => ne (separate (e.injective h)).2

theorem candidates (e : Seeds (r + 1) ↪ B) (c d : Retry) (ne : c ≠ d) :
    Disjoint (univ.biUnion fun i => region K A (down e c i))
      (univ.biUnion fun j => region K A (down e d j)) := by
  rw [disjoint_biUnion_left]
  intro i _
  rw [disjoint_biUnion_right]
  intro j _
  exact apart fun _ _ h => ne (separate (e.injective h)).1

theorem inside (e : Seeds (r + 1) ↪ B) :
    (univ.biUnion fun c => univ.biUnion fun i => region K A (down e c i)) ⊆ region K A e := by
  intro l hl
  obtain ⟨c, _, hc⟩ := mem_biUnion.mp hl
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hc
  obtain ⟨x, _, hx⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨child r c i x, mem_univ _, hx⟩

theorem cost_nonneg (K : ℕ) : 0 ≤ cost q (K + 2) := by
  have hq : 0 ≤ q := by unfold q; positivity
  have hs := (below (by norm_num) hq small).1
  unfold cost uniformBound
  have h1 : 0 < 1 - 2 * Real.exp 1 * ((10 : ℕ) : ℝ) * Real.sqrt (effectiveRate q) :=
    sub_pos.2 (by exact_mod_cast rate_lt_one hq hs)
  positivity

variable (path : Ω → Finset (Space K A B)) (L : Labels Ω K A B)
    {ρ : Space K A B → ℝ} (hρ : ∀ l, 0 ≤ ρ l) (hp : ∀ l, ρ l ≤ rate)

include hρ hp in
theorem witnessed (e : Seeds r ↪ B) :
    Witnessed path ρ (region K A e) (fun ω => Bad r (factoryLeaf path L ω ∘ e))
      (supplyCost q K r) := by
  induction r with
  | zero =>
    refine (leaf_bound path L hρ hp (e ())).mono ?_ (fun _ h => h) le_rfl
    intro l hl
    exact mem_biUnion.mpr ⟨(), mem_univ _, hl⟩
  | succ r ih =>
    let w (c : Retry) (i : QRM15Point) := ih (down e c i)
    have W1 := Witnessed.biUnion hρ univ fun c _ =>
      Witnessed.atLeast hρ 3 (siblings e c) (w c)
    have W2 := Witnessed.biInter hρ univ (fun c _ d _ ne => candidates e c d ne)
      fun c _ => Witnessed.biUnion hρ univ fun i _ => w c i
    refine (W1.or hρ W2).mono (union_subset (inside e) (inside e)) (fun ω h => ?_) ?_
    · rw [Bad, Unsafe] at h
      rcases h with ⟨c, hc⟩ | ha
      · exact Or.inl ⟨c, mem_univ _, hc.resolve_left id⟩
      · refine Or.inr fun c _ => ?_
        obtain ⟨i, hi⟩ := (ha c).resolve_left id
        exact ⟨i, mem_univ _, hi⟩
    · have hq : 0 ≤ q := by unfold q; positivity
      have hh := cost_nonneg K
      have hb := Sweep.Latency.Concurrent.supplyCost_nonneg K r hq small
      simp only [sum_const, card_univ, Retry, Fintype.card_fin, nsmul_eq_mul, prod_const,
        QRM15.card]
      unfold supplyCost at hb ⊢
      rw [factoryBound]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (by positivity)) (by positivity))
        (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by positivity)) _)

end Tree

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
