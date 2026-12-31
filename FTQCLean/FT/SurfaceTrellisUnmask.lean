/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceTrellisParityScore

/-!
# Eliminating the undisclosed quantum seed

On a physical branch each latent one complements its entire
row word. Those signs multiply to the true parity sign. The
conditional success of the rule is therefore known pointwise
without any assumptions on the distribution of the latent seed.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction ()

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed
namespace Readout

open ToggleLaw

variable {w : ℕ} (hw : w ≤ T + 1) {p : ℝ} (hp : 0 < p) (hu : p < 1)
    (z : Tape Unit m T)

theorem one_row {o : Reports m T} (s : Noise.Rows m)
    (h : ∀ i j, (o i).1 (atRow j) = s j + flips z i (atRow j)) (j : Fin (m + 1)) :
    vote p (word hw o j) =
      F2.sign ℝ (s j) * vote p (ToggleLaw.restrict (firstSites j hw) (Marked.support z)) := by
  rcases F2.eq_zero_or_eq_one (s j) with e|e
  · have k : word hw o j = ToggleLaw.restrict (firstSites j hw) (Marked.support z) := by
      ext i
      simp only [word, ToggleLaw.restrict, mem_filter, mem_univ, true_and]
      rw [h, e, zero_add]
      change (if sensor j T (i.castLE hw) ∈ Marked.support z then (1 : F2) else 0) = 1 ↔
        sensor j T (i.castLE hw) ∈ Marked.support z
      split <;> simp [*]
    rw [k, e]
    simp [F2.sign_eq_ite]
  have k : word hw o j = (ToggleLaw.restrict (firstSites j hw) (Marked.support z))ᶜ := by
    ext i
    simp only [word, ToggleLaw.restrict, mem_filter, mem_compl, mem_univ, true_and]
    rw [h, e]
    change (1 + if sensor j T (i.castLE hw) ∈ Marked.support z then (1 : F2) else 0) = 1 ↔
      sensor j T (i.castLE hw) ∉ Marked.support z
    split <;> simp [*]
  rw [k, reversed, e]
  simp [F2.sign_eq_ite]

noncomputable def gain (S : Support m T) := ballot p (fun j => firstSites j hw) univ S

include hp hu in
theorem success_on_tape (b : F2) :
    ∑ o, born (board hp hu z) b o * (rule hw p m).answer o b =
      (1 + gain (p := p) hw (Marked.support z)) / 2 := by
  have e (o) (h : born (board hp hu z) b o ≠ 0) :
      (rule hw p m).answer o b = (1 + gain (p := p) hw (Marked.support z)) / 2 := by
    obtain ⟨s, rfl, k⟩ := visible hp hu z h
    simp only [rule, score, one_row hw z s k, prod_mul_distrib, product_sign]
    have square : F2.sign ℝ (Time.bit s) * F2.sign ℝ (Time.bit s) = 1 := by
      rw [← F2.sign_add, CharTwo.add_self_eq_zero]
      rfl
    rw [← mul_assoc, square, one_mul]
    rfl
  calc
    _ = ∑ o, born (board hp hu z) b o *
        ((1 + gain (p := p) hw (Marked.support z)) / 2) := by
      apply sum_congr rfl
      intro o _
      by_cases u : born (board hp hu z) b o = 0
      · rw [u, zero_mul, zero_mul]
      rw [e o u]
    _ = _ := by rw [← sum_mul, (born_prob _ _).sum_eq_one, one_mul]

end Readout
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
