/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Locality
import FTQCLean.FT.CircuitMemory.Degree

/-!
# The degree of the time-varying detector error model

For a sub-schedule (`TSched.IsSub`) whose kept detectors compare checks of equal support, the
footprint relation of `memDemTM` is the relation `CSSExtraction.Rel` of the layout, so its degree
is bounded by the same constant `memDelta W cX cZ` as for the fixed-schedule memory, where `cX`,
`cZ` are the slot degrees of the layout.

## Main results

* `TVExtraction.degree_le_memDelta`, `TVExtraction.degree_memDemTM_le`.
-/

open Finset Matrix FlatCircuit CSSExtraction

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]

/-- **The degree bound of a detector error model with the footprint relation of the layout**: every
detector flipped by a mechanism is related to its location by `CSSExtraction.Rel`. -/
theorem degree_le_memDelta {R : Type*} [Fintype R]
    (P : DistProblem (Fin (T + 2) × Fin S.sh.nZ) R (Mech V S.sh.nX S.sh.nZ S.sh.W T)) {cX cZ : ℕ}
    (hX : ∀ q, (univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    (hP : ∀ d μ, P.H d μ ≠ 0 → Rel (S := S.sh) d (mechLoc μ))
    (μ : Mech V S.sh.nX S.sh.nZ S.sh.W T) :
    (P.adjGraph.neighborFinset μ).card ≤ memDelta S.sh.W cX cZ := by
  refine DistProblem.degree_le_of_footprint P mechLoc (Rel (S := S.sh))
    (fun l => card_fiber_mechLoc_le l) (fun d => ?_) (fun l => ?_)
    hP μ
  · obtain ⟨t, b⟩ := d
    calc (univ.filter fun l => Rel (S := S.sh) (t, b) l).card
        ≤ ((univ.filter fun r => RoundOK t r) ×ˢ
            (univ.filter fun g => Nb (S := S.sh) b g)).card := by
          refine card_le_card fun l hl => ?_
          simp only [mem_filter, mem_univ, true_and] at hl
          exact mem_product.2 ⟨by simpa using hl.1, by simpa using hl.2⟩
      _ ≤ 2 * nbR S.sh.W cX cZ := by
          rw [card_product]
          exact Nat.mul_le_mul (card_roundOK_le t) (card_nb_le hX hZ b)
  · obtain ⟨r, g⟩ := l
    calc (univ.filter fun d => Rel (S := S.sh) d (r, g)).card
        ≤ ((univ.filter fun t => RoundOK t r) ×ˢ
            (univ.filter fun b => Nb (S := S.sh) b g)).card := by
          refine card_le_card fun d hd => ?_
          simp only [mem_filter, mem_univ, true_and] at hd
          exact mem_product.2 ⟨by simpa using hd.1, by simpa using hd.2⟩
      _ ≤ 2 * nbC S.sh.W cZ := by
          rw [card_product]
          exact Nat.mul_le_mul (card_roundOK_le' r) (card_nb_right_le hZ g)

/-- **The degree bound** of the time-varying detector error model. -/
theorem degree_memDemTM_le {O : Type} [Fintype O] (hsub : S.IsSub)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (hconst : ∀ d ∉ E, ConstAt S d)
    (W : O → Fin (circT S).numMeas → F2) {cX cZ : ℕ}
    (hX : ∀ q, (univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    (μ : Mech V S.sh.nX S.sh.nZ S.sh.W T) :
    ((memDemTM S E W).adjGraph.neighborFinset μ).card ≤ memDelta S.sh.W cX cZ :=
  degree_le_memDelta (memDemTM S E W) hX hZ (fun _ _ h => H_support hsub E hconst W h) μ

end TVExtraction
