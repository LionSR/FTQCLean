/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.DataSlices

/-!
# Exact effective bit rates on the disjoint data slices

A flip of a prepared or measured data bit has probability equal to
the operation error rate. A waiting data qubit has three nonidentity
Pauli outcomes, two of which flip the bit in the chosen basis. All
other sites retain their full exclusive distribution.
-/

open Finset IndependentAmbiguity

namespace FowlerCircuit.DataSlices

variable {m T : ℕ} {b : CheckBasis} {p h : ℝ}

private theorem sum_site (s : Site m T) (f : (circuit b m T).Mech → ℝ) :
    ∑ μ with siteOf (b := b) μ = s, f μ = ∑ P : Error, f (s.1,s.2,P) := by
  rcases s with ⟨n,u⟩
  refine sum_bij' (fun μ _ => μ.2.2) (fun P _ => (n,u,P)) ?_ ?_ ?_ ?_ ?_
  · simp
  · exact fun _ _ => mem_filter.mpr ⟨mem_univ _,rfl⟩
  · rintro ⟨n',u',P⟩ hμ
    obtain ⟨rfl,rfl⟩ : n' = n ∧ u' = u := Prod.mk.inj (mem_filter.mp hμ).2
    rfl
  · simp
  · rintro ⟨n',u',P⟩ hμ
    obtain ⟨rfl,rfl⟩ : n' = n ∧ u' = u := Prod.mk.inj (mem_filter.mp hμ).2
    rfl

theorem site_le (hp1 : p ≤ 1) (hh1 : h ≤ 1) (s : Site m T) :
    ∑ μ with siteOf (b := b) μ = s, (circuit b m T).faultRate (strength p h) μ ≤ 1 := by
  rw [sum_site]
  by_cases hop : s.2 ∈ (circuit b m T).ops s.1
  · simp only [TimedCircuit.faultRate,hop,ite_true,← mul_sum,TimedOp.sum_errorProb,mul_one]
    unfold strength
    split <;> assumption
  · simp only [TimedCircuit.faultRate,hop,ite_false,sum_const_zero,zero_le_one]

noncomputable def fraction (r : Slice T) : ℝ :=
  if (step r).val = 0 ∨ (step r).val = 8 * T + 7 then 1 else 2 / 3

noncomputable def flipRate (p h : ℝ) (r : Slice T) : ℝ :=
  strength p h (step r) * fraction r

private theorem flip_fraction (b : CheckBasis) (r : Slice T) (x y : Fin (m + 1)) :
    ∑ P : Error, (if b.flips P.1 = 1 then (op b r x y).errorProb P else 0) = fraction r := by
  have hF : ∀ f : F2 → ℝ, ∑ a, f a = f 0 + f 1 := fun f => Fin.sum_univ_two f
  have h01 : (0 : F2) ≠ 1 := by decide
  have hcard : #{x : F2 × F2 | x = (0, 0)} = 1 := by decide
  unfold op fraction
  split_ifs <;> first | omega |
    (cases b <;> norm_num [Fintype.sum_prod_type,hF,TimedOp.errorProb,CheckBasis.flips,
      CheckBasis.flipError,h01,h01.symm,hcard])

open Classical in
/-- The marginal of one data site in the actual exclusive product
law, collapsed according to the detector label. -/
theorem bit_mass (r : Slice T) (x y : Fin (m + 1)) (b : CheckBasis) (p h : ℝ) (a : Bool) :
    (∑ o with (matchingGraph b m T).bitChoice (siteOf (b := b)) (site b (r,y) x)
        s(vertex (r,y) x, vertex (r,y) (x + 1 : ℕ)) a o,
      siteProb (siteOf (b := b)) ((circuit b m T).faultRate (strength p h)) (site b (r,y) x) o) =
      bernoulliWeight (flipRate p h r) a := by
  rw [MatchingGraph.bitChoice_mass]
  · congr 1
    rw [sum_site,flipRate,← flip_fraction b r x y,mul_sum]
    refine sum_congr rfl fun P _ => ?_
    simp only [site,label,TimedCircuit.faultRate,mem_ops,ite_true]
    split_ifs <;> simp_all
  · rintro ⟨n,u,P⟩ hs
    obtain ⟨rfl,rfl⟩ : n = step r ∧ u = op b r x y := Prod.mk.inj hs
    rw [label]
    split <;> simp

theorem strength_step (p h : ℝ) (r : Slice T) :
    strength p h (step r) = if r.2.2 then h else p := by
  rcases r with ⟨r,x,y⟩
  cases x <;> cases y <;> simp [strength,step]

theorem flipRate_bounds (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (r : Slice T)
    (hs : r.2.2 = true → h = p) :
    2 * p / 3 ≤ flipRate p h r ∧ flipRate p h r ≤ 1 / 2 := by
  rw [flipRate,strength_step,ite_eq_right_iff.mpr hs]
  unfold fraction
  split <;> constructor <;> linarith

end FowlerCircuit.DataSlices
