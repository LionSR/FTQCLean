/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Schema.PhaseTeleportChain

/-!
# Reading the blocks in adaptively chosen bases

In gate teleportation the correction applied after the logical Bell measurement depends on its
result (Gottesman arXiv:1310.2984, Section 6, l.441: "A correction is then applied to the logical
state depending on the result of the logical Bell measurement"). For a gate outside the Clifford
group the correction is not a Pauli operator, and one way to carry it out is to choose the basis
of a later block measurement from earlier outcomes. This file gives the law of such a read-out.

The blocks of a register are measured one after another, in the order of a rank `rk`; block `i`
is measured in the `Z` or the `X` basis according to a rule `χ y i` that depends only on the
outcomes of the blocks of strictly smaller rank (`PhaseTeleport.CausalBlocks`). The law of the
outcomes is `y ↦ mixedBorn σ (χ y) y` (`PhaseTeleport.adaptBorn`): the probability of measuring
`y` when every block is measured in the basis that the rule assigns on `y` itself.

* `PhaseTeleport.adaptBorn_eq_ppSum`: it is the total phase-point coefficient of the points whose
  read-out in the bases `χ y` is `y`.
* `PhaseTeleport.existsUnique_readOut_fix`: under a causal rule every phase point has exactly one
  self-consistent read-out.
* `PhaseTeleport.sum_adaptBorn`: hence the law has total mass the trace of `σ`, and on a density
  matrix it is a probability distribution (`PhaseTeleport.isProbDist_adaptBorn`).

## Main definitions

* `PhaseTeleport.CausalBlocks`, `PhaseTeleport.adaptBorn`.

## Main statements

* `PhaseTeleport.adaptBorn_const`, `PhaseTeleport.adaptBorn_eq_ppSum`,
  `PhaseTeleport.adaptBorn_nonneg`, `PhaseTeleport.sum_adaptBorn`,
  `PhaseTeleport.isProbDist_adaptBorn`.
-/

open Matrix Finset CSSTower CSSInput
open scoped ComplexOrder

namespace PhaseTeleport

/-- **A causal basis rule** on a register of `B` blocks with outcomes in `Y`: the basis
`χ y i` of block `i` depends only on the outcomes `y j` of the blocks of strictly smaller rank
`rk j < rk i` (Gottesman arXiv:1310.2984, Section 6, l.441: the correction depends on earlier
measurement results). -/
structure CausalBlocks {B : ℕ} {Y : Type*} (χ : (Fin B → Y) → Fin B → Bool) (rk : Fin B → ℕ) :
    Prop where
  /-- The basis of a block is determined by the outcomes of the blocks of smaller rank. -/
  causal : ∀ y y' i, (∀ j, rk j < rk i → y j = y' j) → χ y i = χ y' i

/-- **A causal map has exactly one fixed point**: if the value `Φ y i` depends only on the values
`y j` at the indices of strictly smaller rank, then `Φ y = y` has exactly one solution. -/
theorem existsUnique_fix_of_rank {ι Y : Type*} [Finite ι] [Nonempty Y] (rk : ι → ℕ)
    (Φ : (ι → Y) → ι → Y) (h : ∀ y y' i, (∀ j, rk j < rk i → y j = y' j) → Φ y i = Φ y' i) :
    ∃! y, Φ y = y := by
  have := Fintype.ofFinite ι
  set y₀ : ι → Y := fun _ => Classical.arbitrary Y
  -- the iterates are fixed on the indices of rank below `n` after `n` steps
  have key : ∀ n : ℕ, ∀ i, rk i < n → Φ (Φ^[n] y₀) i = (Φ^[n] y₀) i := by
    intro n
    induction n with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ n ih =>
      intro i hi
      rw [Function.iterate_succ_apply']
      exact h _ _ i fun j hj => ih j (by omega)
  set s := Φ^[Finset.univ.sup rk + 1] y₀
  have hs : Φ s = s := funext fun i => key _ i
    (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))
  refine ⟨s, hs, fun y hy => ?_⟩
  -- two fixed points agree, by strong induction on the rank
  have : ∀ n, ∀ i, rk i = n → y i = s i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      rw [← hy, ← hs]
      exact h _ _ i fun j hj => ih (rk j) (hi ▸ hj) j rfl
  exact funext fun i => this _ i rfl

variable {B : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- **The law of an adaptive read-out**: the blocks are measured one after another in the order
of a rank, block `i` in the `Z` basis (`χ y i = false`) or the `X` basis (`χ y i = true`) chosen
from the outcomes of the blocks measured before it. The outcome `y` has the probability of
measuring `y` with every block in the basis that the rule assigns on `y`, the Born probability
`PhaseTeleport.mixedBorn σ (χ y) y` (Gottesman arXiv:1310.2984, Section 6, l.441). -/
noncomputable def adaptBorn (σ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ)
    (χ : (Fin B → (K → F2) × (K → F2)) → Fin B → Bool) (y : Fin B → (K → F2) × (K → F2)) : ℝ :=
  mixedBorn σ (χ y) y

/-- **A constant rule is a fixed read-out**: with the same bases on every outcome, the adaptive
law is the Born law of reading the blocks in those bases. -/
theorem adaptBorn_const (σ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) (bas : Fin B → Bool) :
    adaptBorn σ (fun _ => bas) = mixedBorn σ bas :=
  rfl

/-- **The adaptive law as weighted coefficients**: the probability of `y` is the real part of the
total phase-point coefficient of the points whose read-out in the bases `χ y` is `y`. -/
theorem adaptBorn_eq_ppSum (σ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ)
    (χ : (Fin B → (K → F2) × (K → F2)) → Fin B → Bool) (y : Fin B → (K → F2) × (K → F2)) :
    adaptBorn σ χ y = (∑ x, ∑ z, ppCoef σ x z *
      (if readOut (χ y) (blkOf (bpt x z)) = y then 1 else 0)).re := by
  rw [adaptBorn, ← ppPush_readOut]
  unfold ppPush
  simp only [mul_ite, mul_one, mul_zero]

/-- **The adaptive law of a positive semidefinite matrix is nonnegative.** -/
theorem adaptBorn_nonneg {σ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ} (hσ : σ.PosSemidef)
    (χ : (Fin B → (K → F2) × (K → F2)) → Fin B → Bool) (y : Fin B → (K → F2) × (K → F2)) :
    0 ≤ adaptBorn σ χ y := by
  unfold adaptBorn mixedBorn
  split_ifs
  · exact (Complex.nonneg_iff.mp (hσ.dotProduct_mulVec_nonneg _)).1
  · exact le_rfl

omit [Fintype K] [DecidableEq K] in
/-- **Every phase point has exactly one self-consistent read-out** under a causal rule: there is
exactly one outcome `y` that the point reads when every block is read in the basis `χ y i`. -/
theorem existsUnique_readOut_fix {χ : (Fin B → (K → F2) × (K → F2)) → Fin B → Bool}
    {rk : Fin B → ℕ} (hχ : CausalBlocks χ rk) (x z : Fin B × K → Bool) :
    ∃! y, readOut (χ y) (blkOf (bpt x z)) = y :=
  existsUnique_fix_of_rank rk (fun y => readOut (χ y) (blkOf (bpt x z))) fun y y' i h => by
    simp only [readOut, hχ.causal y y' i h]

/-- **The adaptive law has total mass the trace** (Gottesman arXiv:1310.2984, Section 6, l.441):
for a causal basis rule, the probabilities of all outcomes sum to the trace of `σ`, for every
matrix `σ` on the blocks. Outcomes with a component that their bases do not read have
probability `0`. -/
theorem sum_adaptBorn {χ : (Fin B → (K → F2) × (K → F2)) → Fin B → Bool} {rk : Fin B → ℕ}
    (hχ : CausalBlocks χ rk) (σ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) :
    ∑ y, adaptBorn σ χ y = (trace σ).re := by
  simp only [adaptBorn_eq_ppSum]
  rw [← Complex.re_sum, trace_eq_sum_ppCoef]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.mul_sum]
  obtain ⟨y, hy, hu⟩ := existsUnique_readOut_fix hχ x z
  rw [Finset.sum_eq_single y (fun b _ hb => ite_eq_right_iff.mpr fun h => absurd (hu b h) hb)
    (fun h => absurd (Finset.mem_univ y) h), ite_eq_left hy, mul_one]

/-- **On a density matrix the adaptive law is a probability distribution**, for a causal basis
rule (Gottesman arXiv:1310.2984, Section 6, l.441). -/
theorem isProbDist_adaptBorn {σ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ}
    (hσ : MTower.IsDensity σ) {χ : (Fin B → (K → F2) × (K → F2)) → Fin B → Bool}
    {rk : Fin B → ℕ} (hχ : CausalBlocks χ rk) : IsProbDist (adaptBorn σ χ) where
  nonneg y := adaptBorn_nonneg hσ.psd χ y
  sum_eq_one := by rw [sum_adaptBorn hχ, hσ.trace_eq, Complex.one_re]

end PhaseTeleport
