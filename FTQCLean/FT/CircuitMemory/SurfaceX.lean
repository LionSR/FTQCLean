/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Surface
import FTQCLean.FT.CircuitMemory.XMemory

/-!
# The circuit-level threshold for the `X`-memory of the unrotated surface code

We instantiate the Hadamard-dual memory threshold of `FT/CircuitMemory/XMemory.lean` on the
swapped surface-code schedule `(surfSched m).swap`: the `Z`-checks of the surface code are measured
into `|0⟩` ancillas with data-controlled `CNOT`s and `Z`-readout, the `X`-checks from `|+⟩` ancillas
with `X`-readout, the data start in `|+⟩` and are read out in the `X` basis.

* The logical `X` is a row `xrow r` of vertical edges; the `m + 1` rows are pairwise disjoint
  representatives, and every `Z`-check meets only one row, so hook errors never decrease the
  distance: the circuit-level distance of the `X`-memory is again `m + 1`.

## Main results

* `SurfaceMemory.hZ_dotProduct_xrow`, `SurfaceMemory.xrow_eq`: the rows are logical `X`
  representatives.
* `SurfaceMemory.surface_memoryX_decoded_tv_le`: **the circuit-level threshold theorem for the
  surface-code `X`-memory**, and `SurfaceMemory.surface_memoryX_minWeight_tv_le` for
  minimum-weight decoding.
-/

open Matrix FlatCircuit ComposableFT CSSExtraction

namespace SurfaceMemory

variable {m : ℕ}

/-- The vertical-edge row `r`, a logical `X` of the surface code. -/
def xrow (m r : ℕ) : SQ m → F2 := Sum.elim (fun p => if p.1.val = r then 1 else 0) 0

theorem hZ_dot_eq (r : Fin (m + 1)) (j : Fin m) (v : SQ m → F2) :
    (surfSched m).hZ (finProdFinEquiv (r, j)) ⬝ᵥ v = ∑ k : Fin 4, zAt v (surfZ m r j k) := by
  refine (Sched.hX_dotProduct (surfSched m).swap (finProdFinEquiv (r, j)) v).trans ?_
  change ∑ k : Fin 4, zAt v ((surfSched m).sZ (finProdFinEquiv (r, j)) k) = _
  rw [surfSched_sZ]

/-- Every `Z`-check meets every row evenly. -/
theorem hZ_dotProduct_xrow (b : Fin (surfSched m).nZ) (r' : ℕ) :
    (surfSched m).hZ b ⬝ᵥ xrow m r' = 0 := by
  obtain ⟨⟨r, j⟩, rfl⟩ := finProdFinEquiv.surjective b
  rw [hZ_dot_eq, Fin.sum_univ_four]
  by_cases h1 : r.val < m <;> by_cases h2 : 0 < r.val <;>
    simp only [xrow, surfZ, h1, ↓reduceDIte, h2, Fin.isValue, cons_val_zero, zAt_some,
      Sum.elim_inl, cons_val_one, cons_val, Sum.elim_inr, Pi.zero_apply, add_zero, zAt_none] <;>
    exact F2.add_self _

/-- The coordinates `(i, c)` of an `X`-check. -/
def coordX (a : Fin (surfSched m).nX) : Fin m × Fin (m + 1) := finProdFinEquiv.symm a

@[simp] theorem coordX_apply (i : Fin m) (c : Fin (m + 1)) :
    coordX (finProdFinEquiv (i, c) : Fin (surfSched m).nX) = (i, c) :=
  finProdFinEquiv.symm_apply_apply _

/-- Sums over the `X`-checks as double sums over their coordinates. -/
theorem sum_nX {M : Type*} [AddCommMonoid M] (f : Fin (surfSched m).nX → M) :
    ∑ a, f a = ∑ i : Fin m, ∑ c : Fin (m + 1), f (finProdFinEquiv (i, c)) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv f).symm

/-- The `X`-checks of row `r` of plaquettes add up to the rows `r` and `r + 1`. -/
theorem sum_row_hX (r : ℕ) (hr : r < m) :
    ∑ a : Fin (surfSched m).nX, (if (coordX a).1.val = r then (1 : F2) else 0) •
      (surfSched m).hX a =
      xrow m r + xrow m (r + 1) := by
  funext q
  rw [Finset.sum_apply, sum_nX, Finset.sum_comm]
  simp only [coordX_apply, Pi.smul_apply, smul_eq_mul]
  have hi : ∀ c : Fin (m + 1), ∑ i : Fin m, (if i.val = r then (1 : F2) else 0) *
      (surfSched m).hX (finProdFinEquiv (i, c)) q =
      (surfSched m).hX (finProdFinEquiv (⟨r, hr⟩, c)) q := by
    intro c
    rw [Finset.sum_eq_single ⟨r, hr⟩ (fun i _ hi => by
      rw [ite_eq_right fun h => hi (Fin.ext h), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [ite_eq_left rfl, one_mul]
  simp only [hi]
  rcases q with ⟨x, y⟩ | ⟨x, y⟩
  · simp only [hX_inl, xrow, Pi.add_apply, Sum.elim_inl]
    rw [Finset.sum_eq_single y (fun c _ hc => ite_eq_right fun h => hc (Fin.ext h.1.symm))
      (fun h => absurd (Finset.mem_univ _) h), f2_ite_add (by omega)]
    exact if_congr (by omega) rfl rfl
  · simp only [hX_inr, xrow, Pi.add_apply, Sum.elim_inr, Pi.zero_apply, add_zero]
    rw [Finset.sum_congr rfl fun c _ =>
      ((f2_ite_add (P := x.val = r ∧ c.val = y.val) (Q := x.val = r ∧ c.val = y.val + 1)
        (by omega)).trans (if_congr (by omega) rfl rfl)).symm, Finset.sum_add_distrib,
      Finset.sum_eq_single y.castSucc (fun c _ hc => ite_eq_right fun h => hc (Fin.ext (by
        rw [Fin.val_castSucc]; omega))) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single y.succ (fun c _ hc => ite_eq_right fun h => hc (Fin.ext (by
        rw [Fin.val_succ]; omega))) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | omega | decide

/-- The coefficients of the row `r` in terms of row `0` and the `X`-checks: the plaquette rows
above `r`. -/
def lamX (m r : ℕ) (a : Fin (surfSched m).nX) : F2 :=
  if (coordX a).1.val < r then 1 else 0

/-- **Every row is a representative of the logical `X`.** -/
theorem xrow_eq (r : ℕ) (hr : r ≤ m) :
    xrow m r = xrow m 0 + ∑ a, lamX m r a • (surfSched m).hX a := by
  induction r with
  | zero => simp [lamX]
  | succ r ih =>
    have hlam : ∀ a, lamX m (r + 1) a =
        lamX m r a + if (coordX a).1.val = r then 1 else 0 := fun a => by
      simp only [lamX]
      rw [f2_ite_add (by omega)]
      exact if_congr (by omega) rfl rfl
    simp only [hlam, add_smul, Finset.sum_add_distrib]
    rw [sum_row_hX r (by omega), ← add_assoc, ← ih (by omega), ← add_assoc, F2.vec_add_self,
      zero_add]

/-- The rows are pairwise disjoint. -/
theorem xrow_disj (q : SQ m) (i j : Fin (m + 1)) (hi : xrow m i.val q ≠ 0)
    (hj : xrow m j.val q ≠ 0) : i = j := by
  rcases q with ⟨x, y⟩ | q
  · have key : ∀ r : ℕ, xrow m r (Sum.inl (x, y)) ≠ 0 → x.val = r := fun r h => by
      by_contra hne
      apply h
      simp only [xrow, Sum.elim_inl]
      exact ite_eq_right hne
    exact Fin.ext ((key _ hi).symm.trans (key _ hj))
  · exact absurd rfl hi

/-- A `Z`-check meets only the row of its own vertical edges. -/
theorem zAt_xrow_surfZ {r' : ℕ} {r : Fin (m + 1)} {j : Fin m} {k : Fin 4}
    (h : zAt (xrow m r') (surfZ m r j k) ≠ 0) : r.val = r' := by
  by_contra hne
  apply h
  by_cases h1 : r.val < m <;> by_cases h2 : 0 < r.val <;> fin_cases k <;>
    simp only [xrow, surfZ, h1, ↓reduceDIte, h2, Fin.zero_eta, Fin.isValue, cons_val_zero,
      zAt_some, Sum.elim_inl, hne, ↓reduceIte, Fin.mk_one, cons_val_one, Fin.reduceFinMk, cons_val,
      Sum.elim_inr, Pi.zero_apply, zAt_none]

/-- **Hook safety**: no `Z`-check meets two of the rows. -/
theorem xrow_hook (b : Fin (surfSched m).swap.nX) (k k' : Fin (surfSched m).swap.W)
    (i j : Fin (m + 1))
    (hi : zAt (xrow m i.val) ((surfSched m).swap.sX b k) ≠ 0)
    (hj : zAt (xrow m j.val) ((surfSched m).swap.sX b k') ≠ 0) : i = j := by
  obtain ⟨⟨r, j₀⟩, rfl⟩ := finProdFinEquiv.surjective b
  change zAt _ ((surfSched m).sZ (finProdFinEquiv (r, j₀)) k) ≠ 0 at hi
  change zAt _ ((surfSched m).sZ (finProdFinEquiv (r, j₀)) k') ≠ 0 at hj
  rw [surfSched_sZ] at hi hj
  exact Fin.ext ((zAt_xrow_surfZ hi).symm.trans (zAt_xrow_surfZ hj))

/-- **The circuit-level threshold theorem for the surface-code `X`-memory.** For every distance
`m + 1` and every number `T + 1` of rounds, the standard `X`-memory experiment on the unrotated
surface code (data in `|+⟩`, `T + 1` rounds of ancilla-based syndrome extraction with four `CNOT`s
per check, transversal `X`-readout) under local stochastic circuit noise of strength
`p < (2 e Δ)⁻²`, `Δ = memDelta 4 4 4`, decoded by any cluster-halving decoder of its circuit-level
detector error model, outputs the ideal logical outcome up to total-variation error
`|Mech| / (e Δ) · (2 e Δ √p)^(m + 1) / (1 - 2 e Δ √p)`. -/
theorem surface_memoryX_decoded_tv_le (m T : ℕ)
    {dec : Decoder (dem (circH (surfSched m).swap T) (detectorsH (surfSched m).swap T (xrow m 0))
      (faultModelH (surfSched m).swap T))} (hdec : dec.IsClusterHalving) :
    ∃ (d₀ : Fin (T + 2) × Fin (surfSched m).swap.nZ → F2) (o₀ : Unit → F2),
      ∀ {w : Finset (Mech (SQ m) (surfSched m).swap.nX (surfSched m).swap.nZ 4 T) → ℝ} {p : ℝ},
        IsLocalStochastic w (fun _ => p) →
        0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
        statDist (mixedDecodedOutLaw (circH (surfSched m).swap T)
            (detectorsH (surfSched m).swap T (xrow m 0)) (faultModelH (surfSched m).swap T) dec d₀
            (Matrix.vecMulVec (cssZeroState (inputHCSS (S := (surfSched m).swap) (T := T) ⊥))
              (star (cssZeroState (inputHCSS (S := (surfSched m).swap) (T := T) ⊥)))) w)
            (liftIdeal (PostSelect.dirac o₀)) ≤
          (Fintype.card (Mech (SQ m) (surfSched m).swap.nX (surfSched m).swap.nZ 4 T) : ℝ) /
              (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
            (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ (m + 1) /
            (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) :=
  memoryH_plus_decoded_tv_le (S := (surfSched m).swap) (xrow m 0)
    (fun a b => (dotProduct_comm _ _).trans (horth b a)) (fun b => hZ_dotProduct_xrow b 0)
    card_sZ_le card_sX_le (Nat.le_add_left 1 m) (fun i => xrow m i.val) (fun i => lamX m i.val)
    (fun i => xrow_eq i.val (Nat.lt_succ_iff.1 i.isLt)) xrow_disj xrow_hook hdec

/-- **The surface-code `X`-memory threshold with minimum-weight decoding** of the circuit-level
detector error model. -/
theorem surface_memoryX_minWeight_tv_le (m T : ℕ) :
    ∃ (d₀ : Fin (T + 2) × Fin (surfSched m).swap.nZ → F2) (o₀ : Unit → F2),
      ∀ {w : Finset (Mech (SQ m) (surfSched m).swap.nX (surfSched m).swap.nZ 4 T) → ℝ} {p : ℝ},
        IsLocalStochastic w (fun _ => p) →
        0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
        statDist (mixedDecodedOutLaw (circH (surfSched m).swap T)
            (detectorsH (surfSched m).swap T (xrow m 0)) (faultModelH (surfSched m).swap T)
            (dem (circH (surfSched m).swap T) (detectorsH (surfSched m).swap T (xrow m 0))
              (faultModelH (surfSched m).swap T)).minWeightDecoder d₀
            (Matrix.vecMulVec (cssZeroState (inputHCSS (S := (surfSched m).swap) (T := T) ⊥))
              (star (cssZeroState (inputHCSS (S := (surfSched m).swap) (T := T) ⊥)))) w)
            (liftIdeal (PostSelect.dirac o₀)) ≤
          (Fintype.card (Mech (SQ m) (surfSched m).swap.nX (surfSched m).swap.nZ 4 T) : ℝ) /
              (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
            (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ (m + 1) /
            (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) :=
  surface_memoryX_decoded_tv_le m T (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving

end SurfaceMemory
