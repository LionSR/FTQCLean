/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.SmallBlossom

/-!
# Size of the actual graph used for integer-weight decoding

Compare the `SubEdge` and `SubVert` types of the blossom bridge on
the *same* patch. Every old edge is replaced by a path with as many
edges as its cost, so uniform comparisons of the costs give uniform
comparisons of the number of edges and of extra internal vertices.
These counts do not assume that running time is proportional to size.
-/

open Finset MatchingGraph MatchingGraph.BlossomBridge

namespace FowlerCircuit

open FowlerCircuit.Directed

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
  {P : DistProblem Con Obs ι} {G : MatchingGraph P Point} {b : CheckBasis} {m T : ℕ}

/-- The integer weights passed to the subdivision in
`IsPatchGraph.weightedBlossomDecoder`. Only links are subdivided. -/
noncomputable def subdivisionCost (G : MatchingGraph P Point) (b : CheckBasis) (m : ℕ)
    (n : Exponents) (μ : ι) := (G.lab μ).elim 1 (lineWeight b m n)

/-- Both size comparisons in one statement. Base vertices are common
to the two graphs. -/
def Smaller (G : MatchingGraph P Point) (b : CheckBasis) (m : ℕ)
    (a c : ℕ) (n n' : Exponents) : Prop :=
  let w := subdivisionCost G b m n
  let w' := subdivisionCost G b m n'
  a * Fintype.card (SubEdge G w) ≤ c * Fintype.card (SubEdge G w') ∧
  a * (Fintype.card (SubVert G w) - Fintype.card (BaseVert G)) ≤
    c * (Fintype.card (SubVert G w') - Fintype.card (BaseVert G))

private theorem compare_lineWeight {a c : ℕ} {n n' : Exponents}
    (h : ∀ k x, a * n k x ≤ c * n' k x) (e : Sym2 Point) :
    a * lineWeight b m n e ≤ c * lineWeight b m n' e := by
  induction e with
  | _ u v =>
    rw [lineWeight_mk,lineWeight_mk,mul_sum,mul_sum]
    refine sum_le_sum fun k _ => ?_
    split
    · exact h k _
    · simp

theorem smaller_of_costs {a c : ℕ} {n n' : Exponents} (hac : c ≤ a)
    (h : ∀ k x, a * n k x ≤ c * n' k x) : Smaller G b m a c n n' := by
  have cmp (e : BaseEdge G) :
      a * subdivisionCost G b m n e.val ≤ c * subdivisionCost G b m n' e.val := by
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp e.property
    simp only [subdivisionCost,hx,Option.elim_some]
    exact compare_lineWeight h x
  unfold Smaller SubVert SubEdge
  simp only [Fintype.card_sum,Nat.add_sub_cancel_left,Fintype.card_sigma,
    Fintype.card_fin,mul_sum]
  refine ⟨sum_le_sum fun e _ => cmp e,sum_le_sum fun e _ => ?_⟩
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one]
  exact tsub_le_tsub (cmp e) hac

/-- At most four fifteenths as many edges and internal vertices on
Fowler's printed circuit. -/
theorem smaller_eightStep (b : CheckBasis) (m T : ℕ) :
    Smaller (matchingGraph b m T) b m 15 4 shortExp (eightStepExp b) := by
  apply smaller_of_costs (by decide)
  intro k x
  cases b <;> cases k <;> cases x <;> decide

/-- At most two sevenths as many on the six-step circuit. -/
theorem smaller_sixStep (b : CheckBasis) (m T : ℕ) :
    Smaller (matchingGraph b m T) b m 7 2 shortExp (sixStepExp b) := by
  apply smaller_of_costs (by decide)
  intro k x
  cases b <;> cases k <;> cases x <;> decide

/-- At most five twelfths as many for repeated measurements with
noiseless preparations. -/
theorem smaller_standard (b : CheckBasis) (m T : ℕ) :
    Smaller (repeatedGraph b m T ∅) b m 12 5 (repeatedShortExp b false)
      (repeatedStandardExp b) := by
  apply smaller_of_costs (by decide)
  intro k x
  cases b <;> cases k <;> cases x <;> decide

/-- **At most one twelfth** as many on the graph of the region
decoder, which also supports noisy preparations. -/
theorem smaller_region (b : CheckBasis) (m T : ℕ) :
    Smaller (repeatedGraph b m T ∅) b m 12 1 (repeatedShortExp b false)
      (repeatedRegionExp b) := by
  apply smaller_of_costs (by decide)
  intro k x
  cases b <;> cases k <;> cases x <;> decide

/-- The reduction persists with arbitrary wrong-report locations. -/
theorem smaller_report (S : Finset (RepeatedReport b m T)) :
    Smaller (repeatedGraph b m T S) b m 14 5 (repeatedShortExp b true)
      (repeatedMisreportExp b) := by
  apply smaller_of_costs (by decide)
  intro k x
  cases b <;> cases k <;> cases x <;> decide

end FowlerCircuit
