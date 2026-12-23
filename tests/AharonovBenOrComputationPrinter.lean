/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Printer.OpenCompiler

/-!
# The unique printed table and the time and size of each realization
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Seam CircuitCode

variable {a : Adapter R (words Y Q)} {g : Adapter Q (words X T)}
    {K' : Alphabet R} {Z : Alphabet T} {c : Coding Q S} {u : Net K' J A B}
    {M : Printer K' Z} {C : Entrance.Budget} {E : Entrance.Polylog}
    {l : List (Token Z.Symbol)} {p : CircuitCode.Wiring Z} {μ ε : ℝ}

-- A different printed string or parse contradicts the actual machine.
example (h : OpenIssued M C E c a g u k r l p μ ε)
    {l' : List (Token Z.Symbol)} {p' : CircuitCode.Wiring Z}
    (hl : M.Halts (query u k) l') (hp : l'.foldl CircuitCode.Wiring.next [] = [p'])
    (hv : l' ≠ l ∨ p' ≠ p) : False := by
  obtain ⟨hl, hp⟩ := h.unique hl hp
  exact hv.elim (fun q => q hl) (fun q => q hp)

-- The rate and resource statement cover any implementation of the table.
example [DecidableEq I] (h : OpenIssued M C E c a g u k r l p μ ε)
    {v : Rows Z I U V} {x : U → ℕ} {y : V → ℕ} (ht : FitsTable p.table v x y) :
    v.net.events.length = count l ∧ v.net.events.Nodup ∧ v.net.Timed ∧
      C.Holds u v.net u.space ε := by
  obtain ⟨hs, _, hc, _, _, _, _, hv⟩ := h.runs.every I _ _ v x y ht
  exact ⟨hs.trans h.volume.symm, hv.once, hv.timed, hc⟩

#check open_machine
#check internal_depth
#check OpenIssued.bounds
#check Implemented.rewire
#check TwoBlockSumBoundary.PolynomialFrame.Thirteen.theorem14_open_polytime
#check TwoBlockSumBoundary.PolynomialFrame.Thirteen.theorem14_open_file

#check TwoBlockSumBoundary.PolynomialFrame.Thirteen.theorem14_open_universal

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
