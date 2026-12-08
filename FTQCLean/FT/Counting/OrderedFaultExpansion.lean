/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Norm bound for an ordered coherent fault expansion

Splitting an ordered product into its good and bad factors does not
produce a probability distribution. In particular, overlapping bad
events cannot be bounded by an ordinary weighted union bound. Instead,
partition by the locations of the first required bad factors; the
remaining factors are kept whole. The proof uses no commutation.
-/

namespace FTQCLean.OrderedFaultExpansion

variable {E : Type}

/-- At each ordered location the actual factor and its bad summand. -/
structure Split (E : Type) where
  full : E
  bad : E

section Algebra

variable [Ring E]

def Split.good (p : Split E) : E := p.full - p.bad

theorem Split.good_add_bad (p : Split E) : p.good + p.bad = p.full :=
  sub_add_cancel _ _

/-- The suffix after enough bad factors have already been selected is
left completely unexpanded. -/
def fullProduct : List (Split E) → E
  | [] => 1
  | p :: ps => p.full * fullProduct ps

/-- Sum of terms containing at least the indicated number of bad
factors. The multiplication order is fixed by the input list. -/
def badSum : List (Split E) → Nat → E
  | ps, 0 => fullProduct ps
  | [], _ + 1 => 0
  | p :: ps, k + 1 => p.good * badSum ps (k + 1) + p.bad * badSum ps k

@[simp] theorem badSum_zero (ps : List (Split E)) : badSum ps 0 = fullProduct ps := by
  cases ps <;> rfl

theorem badSum_eq_zero_of_length_lt (ps : List (Split E)) (k : Nat)
    (h : ps.length < k) : badSum ps k = 0 := by
  induction ps generalizing k with
  | nil =>
      cases k with
      | zero => omega
      | succ k => rfl
  | cons p ps ih =>
      cases k with
      | zero => omega
      | succ k =>
          have h₁ : ps.length < k := by simpa using h
          rw [badSum, ih (k + 1) (h₁.trans (Nat.lt_succ_self k)), ih k h₁]
          simp

/-- The expanded terms with their exact count of bad locations.
The list keeps multiplicities; equal operators from different fault
paths are not collapsed to a single term. -/
def pathTerms : List (Split E) → List (Nat × E)
  | [] => [(0, 1)]
  | p :: ps =>
      (pathTerms ps).map (fun x => (x.1, p.good * x.2)) ++
        (pathTerms ps).map (fun x => (x.1 + 1, p.bad * x.2))

/-- The sum with the prescribed count constraint. -/
def pathMass (ps : List (Split E)) (k : Nat) : E :=
  ((pathTerms ps).map (fun x => if k ≤ x.1 then x.2 else 0)).sum

theorem pathMass_cons_zero (p : Split E) (ps : List (Split E)) :
    pathMass (p :: ps) 0 = p.full * pathMass ps 0 := by
  simp only [pathMass, Nat.zero_le, ite_true, pathTerms, List.map_append,
    List.map_map, Function.comp_def, List.sum_append, List.sum_map_mul_left]
  rw [← add_mul, Split.good_add_bad]

theorem pathMass_cons_succ (p : Split E) (ps : List (Split E)) (k : Nat) :
    pathMass (p :: ps) (k + 1) = p.good * pathMass ps (k + 1) + p.bad * pathMass ps k := by
  simp only [pathMass, pathTerms, List.map_append, List.map_map, Function.comp_def,
    List.sum_append, Nat.succ_le_succ_iff]
  have h (c : E) (n : Nat) :
      ((pathTerms ps).map (fun x => if n ≤ x.1 then c * x.2 else 0)).sum =
        c * ((pathTerms ps).map (fun x => if n ≤ x.1 then x.2 else 0)).sum := by
    rw [← List.sum_map_mul_left]
    simp only [mul_ite, mul_zero]
  rw [h, h]

/-- The recurrence is an equality with the sum of all qualifying
fault paths, including on noncommutative operators. -/
theorem badSum_eq_pathMass (ps : List (Split E)) (k : Nat) :
    badSum ps k = pathMass ps k := by
  induction ps generalizing k with
  | nil =>
      cases k <;> simp [badSum, fullProduct, pathMass, pathTerms]
  | cons p ps ih =>
      cases k with
      | zero => rw [pathMass_cons_zero, badSum_zero, fullProduct, ← badSum_zero ps, ih]
      | succ k => rw [pathMass_cons_succ, badSum, ih (k + 1), ih k]

end Algebra

section Norm

variable [NormedRing E] [NormOneClass E]

theorem norm_fullProduct_le_one (ps : List (Split E))
    (hf : ∀ p ∈ ps, ‖p.full‖ ≤ 1) : ‖fullProduct ps‖ ≤ 1 := by
  induction ps with
  | nil => simp [fullProduct]
  | cons p ps ih =>
      have h := ih (fun q hq => hf q (List.mem_cons_of_mem _ hq))
      rw [fullProduct]
      calc
        _ ≤ ‖p.full‖ * ‖fullProduct ps‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul (hf p List.mem_cons_self) h (norm_nonneg _) zero_le_one
        _ = 1 := one_mul _

/-- Uniform ordered coherent bound, including the correct power of
the good-factor norm. At each step, the cases are disjoint by the
first selected bad factor rather than a union of overlapping events. -/
theorem norm_badSum_le (ps : List (Split E)) (k : Nat) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ p ∈ ps, ‖p.full‖ ≤ 1) (hb : ∀ p ∈ ps, ‖p.bad‖ ≤ ε) :
    ‖badSum ps k‖ ≤ (ps.length.choose k : ℝ) * ε ^ k * (1 + ε) ^ (ps.length - k) := by
  induction ps generalizing k with
  | nil =>
      cases k <;> simp [badSum, fullProduct]
  | cons p ps ih =>
      cases k with
      | zero =>
          simp only [badSum_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
            Nat.sub_zero]
          exact (norm_fullProduct_le_one (p :: ps) hf).trans
            (one_le_pow₀ (le_add_of_nonneg_right hε))
      | succ k =>
          have hf' : ∀ q ∈ ps, ‖q.full‖ ≤ 1 :=
            fun q hq => hf q (List.mem_cons_of_mem _ hq)
          have hb' : ∀ q ∈ ps, ‖q.bad‖ ≤ ε :=
            fun q hq => hb q (List.mem_cons_of_mem _ hq)
          have hp : ‖p.bad‖ ≤ ε := hb p (List.mem_cons_self)
          have hg : ‖p.good‖ ≤ 1 + ε :=
            (norm_sub_le _ _).trans (add_le_add (hf p (List.mem_cons_self)) hp)
          by_cases h : k < ps.length
          · have hsub : ps.length - (k + 1) + 1 = ps.length - k := by omega
            rw [badSum]
            calc
              _ ≤ ‖p.good‖ * ‖badSum ps (k + 1)‖ + ‖p.bad‖ * ‖badSum ps k‖ :=
                (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
              _ ≤ (1 + ε) * ((ps.length.choose (k + 1) : ℝ) * ε ^ (k + 1) *
                    (1 + ε) ^ (ps.length - (k + 1)))
                  + ε * ((ps.length.choose k : ℝ) * ε ^ k * (1 + ε) ^ (ps.length - k)) :=
                add_le_add
                  (mul_le_mul hg (ih (k + 1) hf' hb') (norm_nonneg _) (by positivity))
                  (mul_le_mul hp (ih k hf' hb') (norm_nonneg _) hε)
              _ = _ := by
                simp only [List.length_cons, Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]
                rw [← hsub, pow_succ (1 + ε)]
                ring
          · have hbad : badSum ps (k + 1) = 0 :=
              badSum_eq_zero_of_length_lt ps _ (by omega)
            rw [badSum, hbad, mul_zero, zero_add]
            calc
              _ ≤ ε * ((ps.length.choose k : ℝ) * ε ^ k * (1 + ε) ^ (ps.length - k)) :=
                (norm_mul_le _ _).trans (mul_le_mul hp (ih k hf' hb') (norm_nonneg _) hε)
              _ = _ := by
                rw [List.length_cons, Nat.choose_succ_succ,
                  Nat.choose_eq_zero_of_lt (by omega : ps.length < k + 1), add_zero,
                  Nat.succ_sub_succ]
                ring

end Norm
end FTQCLean.OrderedFaultExpansion
