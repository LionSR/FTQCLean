/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.TimeVarying.ErrorBounds
import FTQCLean.FT.CircuitMemory.TimeVarying.RowCut
import FTQCLean.FT.Gadget.FrameGadgets

/-!
# The merge of two rotated patches, read out at the end

Two rotated surface-code patches of distance `d` lie above each other, with a seam row of `d` fresh
qubits between them. The merged `(2 d + 1) × d` patch is measured for `T + 1` rounds, and then all
data qubits are read out. The observable is the product of the logical operators of the two patches,
taken from the final readout.

The first outcomes of the checks that touch the seam are random, so these comparisons are not used.
The observable still has `d` disjoint representatives, the rows `i` and `2 d - i` for `i < d`: both
rows are moved to the seam only through checks of their own patch. So the circuit distance is `d`
for every number of rounds, also for `T + 1 < d`. (If the outcome of the merge is taken from the
seam checks of one round, as in `FT/CircuitMemory/TimeVarying/ChainError.lean`, at least `d` rounds
are needed.)

## Main results

* `TVMerge.distGE_merge`: the circuit distance is at least `d`, for every `T`.
* `TVMerge.merge_le_clusterBound`: **the threshold bound**, on every input of the two patches and in
  both bases. For `b = X` the circuit is the Hadamard dual, the `X ⊗ X` merge.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect
  TVRowCut

namespace TVMerge

variable {d T : ℕ}

/-- The checks that touch the seam row `d`. -/
def seamChecks (d : ℕ) : Finset (Fin (rectSched (2 * d + 1) d).nZ) :=
  univ.filter fun b => (coordR b).1.val = d ∨ (coordR b).1.val = d + 1

/-- The comparisons not used: the first outcomes of the checks that touch the seam. -/
def mergeE (d T : ℕ) : Finset (Fin (T + 2) × Fin (rectSched (2 * d + 1) d).nZ) :=
  {0} ×ˢ seamChecks d

/-- The span of the checks of the two patches. -/
def patches (d : ℕ) : LinearCode F2 (RQ (2 * d + 1) d) :=
  Submodule.span F2 ((rectSched (2 * d + 1) d).hZ '' {b | b ∉ seamChecks d})

/-- The representatives of the product of the logical operators: a row of each patch, at the same
distance from the seam. The rows next to the seam are `i = d - 1`. -/
def rep (d i : ℕ) : RQ (2 * d + 1) d → F2 :=
  zrow (2 * d + 1) d i + zrow (2 * d + 1) d (2 * d - i)

theorem hX_dotProduct_rep (i : ℕ) (a : Fin (rectSched (2 * d + 1) d).nX) :
    (rectSched (2 * d + 1) d).hX a ⬝ᵥ rep d i = 0 := by
  rw [rep, dotProduct_add, hX_dotProduct_zrow, hX_dotProduct_zrow, add_zero]

/-- **The circuit distance of the merge is at least `d`, for every number of rounds.** -/
theorem distGE_merge (hd : 1 ≤ d) (T : ℕ) :
    (memDemTM (TSched.ofSched (rectSched (2 * d + 1) d) T) (mergeE d T)
      fun _ : Unit => obsRow (rep d (d - 1))).DistGE d := by
  refine distGE_memDemTM _ _ fun _ => distGE_memDemT_readout
    (S := TSched.ofSched (rectSched (2 * d + 1) d) T) (mergeE d T) _ (fun i : Fin d => rep d i.val)
    (fun i b => lamR (2 * d + 1) d i.val b + lamR (2 * d + 1) d (2 * d - i.val) b +
      (lamR (2 * d + 1) d (d - 1) b + lamR (2 * d + 1) d (2 * d - (d - 1)) b))
    (fun i => ?_) (fun i c hc => ?_) (fun q i j hi hj => ?_) (fun _ a k u v i j hi hj => ?_)
    fun i _ a => hX_dotProduct_rep i.val a
  · have h := i.isLt
    simp only [rep, add_smul, sum_add_distrib]
    rw [zrow_eq i.val (by omega), zrow_eq (2 * d - i.val) (by omega), zrow_eq (d - 1) (by omega),
      zrow_eq (2 * d - (d - 1)) (by omega)]
    change _ = _ + (∑ b, _ • (rectSched (2 * d + 1) d).hZ b + ∑ b, _ • (rectSched _ d).hZ b +
      (∑ b, _ • (rectSched _ d).hZ b + ∑ b, _ • (rectSched _ d).hZ b))
    f2_abel
  · have h := i.isLt
    have hc := (mem_filter.1 (mem_product.1 hc).2).2
    simp only [lamR]
    split_ifs <;> first | omega | decide
  · have := i.isLt
    have := j.isLt
    simp only [rep, zrow, Pi.add_apply] at hi hj
    apply Fin.ext
    split_ifs at hi hj <;> first | omega | exact absurd rfl hi | exact absurd rfl hj
  · obtain ⟨ρ, hρ⟩ := exists_hook_row a k
    have key : ∀ m : Fin d, hookFlip (rectSched (2 * d + 1) d) (rep d m.val) a k u v ≠ 0 →
        m.val = ρ ∨ 2 * d - m.val = ρ := fun m hm => by
      by_contra! h
      refine hm ((hookFlipT_add (TSched.ofSched (rectSched (2 * d + 1) d) T)
        0 _ _ a k u v).trans ?_)
      have h1 := not_not.1 (mt (hρ u v m.val) h.1)
      have h2 := not_not.1 (mt (hρ u v (2 * d - m.val)) h.2)
      exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)
    have := key i hi
    have := key j hj
    exact Fin.ext (by omega)

/-- The merge is a logical experiment on the two patches. -/
theorem isExperiment (d T : ℕ) :
    IsExperiment (TSched.ofSched (rectSched (2 * d + 1) d) T) (patches d) (mergeE d T)
      (fun _ : Unit => obsRow (rep d (d - 1))) 4 4 where
  isSub := ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩
  const _ _ _ _ := rfl
  det c hc := detCond_ofSched _ horth c fun h0 => Submodule.subset_span
    ⟨c.2, fun hs => hc (mem_product.2 ⟨mem_singleton.2 h0, hs⟩), rfl⟩
  obs _ := ⟨zSupp_obsRow _, LinearCode.mem_dual.2 fun y hy => by
      rw [(Submodule.mem_bot F2).1 hy, zero_dotProduct],
    fun _ a => by
      rw [dReg_obsRow]
      exact hX_dotProduct_rep _ a⟩
  card_sX_le := card_sX_le
  card_sZ_le := card_sZ_le

/-- **The threshold bound for the merge of two rotated patches**, for every number of rounds: the
decoded outcome of the product of the two logical operators has its Born law on the input, up to the
cluster bound with the exponent `⌈d/2⌉`. It holds in both bases, on every state of the two patches
and of the seam, and for every local-stochastic noise of strength `p` below threshold. -/
theorem merge_le_clusterBound (b : CheckBasis) (hd : 1 ≤ d)
    {dec : Decoder (memDemTM (TSched.ofSched (rectSched (2 * d + 1) d) T) (mergeE d T)
      fun _ : Unit => obsRow (rep d (d - 1)))} (hdec : dec.IsClusterHalving)
    {ψ : (Qb (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d) T → F2) → ℂ}
    (hψ : ψ ∈ (inputCode (rectSched (2 * d + 1) d) T b (patches d)).codeSpace)
    (hnorm : star ψ ⬝ᵥ ψ = 1)
    {wt : Finset (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
      (rectSched (2 * d + 1) d).nZ 4 T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic wt fun _ => p) (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) :
    bornErr (TSched.ofSched (rectSched (2 * d + 1) d) T) b (mergeE d T)
        (fun _ : Unit => obsRow (rep d (d - 1))) dec ψ wt ≤
      clusterBound (Fintype.card (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
        (rectSched (2 * d + 1) d).nZ 4 T)) (memDelta 4 4 4) d p :=
  (isExperiment d T).bornErr_le_clusterBound b hd (distGE_merge hd T) hdec hψ hnorm hw hp0 hp

end TVMerge
