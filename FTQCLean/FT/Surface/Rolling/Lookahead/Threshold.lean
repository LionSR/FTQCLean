/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Field
import FTQCLean.FT.Surface.Rolling.Lookahead.Width
import FTQCLean.FT.Surface.Rolling.Lookahead.Necessary

/-!
# Matching logarithmic order for the original preparation rule

Choose any one square distance for the k fresh calls, and a
common lookahead. Accuracy refers to the entire returned word.
For fixed p the least sufficient lookahead grows as log(k/ε)
for ε bounded away from one. The upper bound allows correlated
fault supports. The obstruction uses independent supports.

This classification concerns the specific rolling minimum
and its irrevocable increments. The persistent table of
alternative frames falls outside this class.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Certified

open SurfaceComputation.Window FrameDem

open SurfaceUniversal
open Memory.Extraction (Stamp)

variable {k m b : ℕ} {p ε : ℝ}

def Accurate (p : ℝ) (k : ℕ) (ε : ℝ) (m b : ℕ) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (s : Fin k → Source Ω m) (μ : Ω → ℝ),
    IsProbDist μ → Local s μ p → IsProbDist (law s b μ) ∧
      statDist (law s b μ) (Row.ideal (fun _ : Fin k => m)) ≤ ε

theorem sufficient (hp : 0 ≤ p) (h : p ≤ rate) (hk : 0 < k) (he : 0 < ε)
    (hd : distance k ε ≤ m + 1) : Accurate p k ε m (m + 1) := by
  intro Ω inst s μ dist noise
  exact ⟨law_prob s _ μ dist, (upper s μ dist hp h noise (Nat.succ_pos m)).trans
    (height hk he hd)⟩

theorem larger_distance (hp : 0 ≤ p) (h : p ≤ rate) (hk : 0 < k) (he : 0 < ε)
    (hd : distance k (ε / 2) ≤ m + 1) (hb : horizon m k ε ≤ b) :
    Accurate p k ε m b := by
  intro Ω inst s μ dist noise
  have h₁ : 1 ≤ b := (le_max_left _ _).trans hb
  exact ⟨law_prob s _ μ dist, (upper s μ dist hp h noise h₁).trans
    (separate hk he hd hb)⟩

def Enough (p : ℝ) (k : ℕ) (ε : ℝ) (b : ℕ) : Prop := ∃ m, Accurate p k ε m b

theorem logarithmic (hp : 0 < p) (h : p ≤ rate) :
    ∃ c : ℝ, 0 < c ∧ ∀ {k : ℕ} {ε : ℝ}, 0 < k → 0 < ε → ε < 1 →
      ∃ B : ℕ, IsLeast {b | Enough p k ε b} B ∧
        Real.log ((1 - ε) * k * c / ε) ≤ 2 * (B + 2 : ℝ) * (-Real.log p) ∧
        B ≤ distance k ε := by
  classical
  have ht := (h.trans (min_le_left _ _)).trans Joint.below
  have u : p ≤ 1 := (Row.small hp.le ht).1.trans (by norm_num)
  obtain ⟨c,pos,need⟩ := Row.necessary hp ht
  refine ⟨c,pos,?_⟩
  intro k ε hk hε he
  have hd : 1 ≤ distance k ε := le_max_left _ _
  have ok : Enough p k ε (distance k ε) := by
    refine ⟨distance k ε - 1,?_⟩
    have z : Accurate p k ε (distance k ε - 1) (distance k ε - 1 + 1) :=
      sufficient hp.le h hk hε (m := distance k ε - 1) (by omega)
    rwa [Nat.sub_add_cancel hd] at z
  have a : ∃ b, Enough p k ε b := ⟨_,ok⟩
  let B := Nat.find a
  have t : Enough p k ε B := Nat.find_spec a
  refine ⟨B,⟨t,fun _ hb => Nat.find_min' a hb⟩,?_,Nat.find_min' a ok⟩
  obtain ⟨m,hm⟩ := t
  have g := (hm (selected m B) (iid p) (iid_prob hp.le u m k)
    (eligible hp.le u m B k)).2
  rw [agreement] at g
  exact need _ _ hk hε he (fun _ => le_rfl) g

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Certified
