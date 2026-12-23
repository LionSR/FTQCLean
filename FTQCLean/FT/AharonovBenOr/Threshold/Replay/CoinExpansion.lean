/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.SiteLinear
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# A gate-by-gate mixture for arbitrary joint histories

The random choices here are auxiliary coins of the compiler. They
are introduced only after fixing a complete physical path and all of
its noise channels. They do not restrict the adversary.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Hardware

variable [DecidableEq J] (d e k : Hardware G J)

def select (T F : Finset J) : Hardware G J where
  replace i := (if i ∈ T then if i ∈ F then k else e else d).replace i
  complete i := (if i ∈ T then if i ∈ F then k else e else d).complete i

def choose (F : Finset J) : Hardware G J where
  replace i := (if i ∈ F then k else e).replace i
  complete i := (if i ∈ F then k else e).complete i

theorem select_all [Fintype J] (F : Finset J) :
    d.select e k univ F = e.choose k F := by
  unfold select choose
  simp

end Hardware

namespace SiteLinear

variable [DecidableEq J] {l : List J} {f : Hardware G J → Pull Q A B}
    {d e k : Hardware G J}

def cost (p : ℝ) (T F : Finset J) : ℂ :=
  ↑(p ^ F.card * (1 - p) ^ (T \ F).card : ℝ)

theorem expand_step (hf : SiteLinear l f) (hu : ∀ i, i ∈ l)
    (hd : ∀ i g, (d.replace i g).map =
      (↑(1 - δ : ℝ) : ℂ) • (e.replace i g).map + (↑δ : ℂ) • (k.replace i g).map)
    {T : Finset J} {i : J} (hi : i ∉ T) {F : Finset J} (hh : F ⊆ T) :
    cost δ T F • f (d.select e k T F) =
      cost δ (insert i T) F • f (d.select e k (insert i T) F) +
      cost δ (insert i T) (insert i F) • f (d.select e k (insert i T) (insert i F)) := by
  have hF := notMem_mono hh hi
  have he : f (d.select e k T F) =
      (↑(1 - δ : ℝ) : ℂ) • f (d.select e k (insert i T) F) +
      (↑δ : ℂ) • f (d.select e k (insert i T) (insert i F)) := by
    refine hf.blend (hu i) ?_ ?_ ?_
    · intro g
      simpa [Hardware.select, hi, hF] using hd i g
    · intro j h g
      simp [Hardware.select, h]
    intro j h g
    simp [Hardware.select, h]
  have h₁ : insert i T \ F = insert i (T \ F) := by
    ext j
    by_cases h : j = i <;> simp [h, hF]
  have h₂ : insert i T \ insert i F = T \ F := by
    ext j
    by_cases h : j = i <;> simp [h, hi]
  have ht : i ∉ T \ F := fun h => hi (mem_sdiff.mp h).1
  rw [he, smul_add, smul_smul, smul_smul, cost, cost, cost, h₁, h₂,
    card_insert_of_notMem ht, card_insert_of_notMem hF, pow_succ, pow_succ]
  congr 2 <;> push_cast <;> ring

theorem expand [Fintype J] (hf : SiteLinear l f) (hu : ∀ i, i ∈ l)
    (hd : ∀ i g, (d.replace i g).map =
      (↑(1 - δ : ℝ) : ℂ) • (e.replace i g).map + (↑δ : ℂ) • (k.replace i g).map) :
    f d = ∑ F : Finset J, (↑(faultWeight (fun _ => δ) F) : ℂ) • f (e.choose k F) := by
  have he (T : Finset J) :
      f d = ∑ F ∈ T.powerset, cost δ T F • f (d.select e k T F) := by
    induction T using Finset.induction_on with
    | empty =>
      have hz : d.select e k ∅ ∅ = d := by simp [Hardware.select]
      simp [cost, hz]
    | @insert i T hi ih =>
      rw [ih, sum_powerset_insert hi, ← sum_add_distrib]
      exact sum_congr rfl fun F hF => hf.expand_step hu hd hi (mem_powerset.mp hF)
  simpa only [powerset_univ, Hardware.select_all, cost, faultWeight, prod_const,
    compl_eq_univ_sdiff] using he univ

end SiteLinear

end

end FTQCLean.AharonovBenOr.LevelReduction
