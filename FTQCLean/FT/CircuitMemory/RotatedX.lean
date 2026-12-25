/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Rotated
import FTQCLean.FT.CircuitMemory.XMemory

/-!
# The circuit-level threshold for the `X`-memory of the rotated surface code

We instantiate the Hadamard-dual memory threshold of `FT/CircuitMemory/XMemory.lean` on the
swapped rotated schedule `(rotSched d).swap`: data in `|+⟩`, `Z`-checks measured into `|0⟩`
ancillas with data-controlled `CNOT`s, `X`-checks from `|+⟩` ancillas, transversal `X`-readout.

The logical `X` is a column `xcol j` of data qubits; the `d` columns are disjoint representatives.
Every `Z`-check meets two columns, but its `CNOT`s are ordered column by column, so every hook
meets one column an even number of times (`xcol_hook`), and the circuit-level distance of the
`X`-memory is the full `d`.

## Main results

* `RotatedMemory.hZ_dotProduct_xcol`, `RotatedMemory.xcol_eq`, `RotatedMemory.xcol_hook`.
* `RotatedMemory.rotated_memoryX_decoded_tv_le`: **the circuit-level threshold theorem for the
  rotated surface-code `X`-memory**; `RotatedMemory.rotated_memoryX_minWeight_tv_le`.
* `RotatedMemory.rotated_memoryX_threshold`: below threshold, the logical failure of the
  `d`-round `X`-memory vanishes as `d → ∞`.
-/

open Matrix FlatCircuit ComposableFT CSSExtraction SurfaceMemory

namespace RotatedMemory

variable {d : ℕ}

theorem hZ_dot_eq (r c : Fin (d + 1)) (v : RQ d → F2) :
    (rotSched d).hZ (finProdFinEquiv (r, c)) ⬝ᵥ v = ∑ k : Fin 4, zAt v (rotZ d r c k) := by
  refine (Sched.hX_dotProduct (rotSched d).swap (finProdFinEquiv (r, c)) v).trans ?_
  change ∑ k : Fin 4, zAt v ((rotSched d).sZ (finProdFinEquiv (r, c)) k) = _
  rw [rotSched_sZ]

/-- The column `j` of data qubits, a logical `X` of the rotated surface code. -/
def xcol (d j : ℕ) : RQ d → F2 := fun q => if q.2.val = j then 1 else 0

/-- Every `Z`-check meets every column evenly. -/
theorem hZ_dotProduct_xcol (b : Fin (rotSched d).nZ) (j : ℕ) :
    (rotSched d).hZ b ⬝ᵥ xcol d j = 0 := by
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective b
  rw [hZ_dot_eq, Fin.sum_univ_four]
  simp only [rotZ, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Order.lt_two_iff, zero_le,
    ↓reduceIte, Nat.one_mod, Std.le_refl, Nat.mod_succ, one_ne_zero, Nat.reduceMod,
    lt_self_iff_false, Nat.mod_self, Nat.not_ofNat_le_one, zAt_ite_none, zAt_qAt, xcol]
  split_ifs <;> first | rfl | omega

/-- The coordinates `(r, c)` of an `X`-plaquette. -/
def coordC (a : Fin (rotSched d).nX) : Fin (d + 1) × Fin (d + 1) := finProdFinEquiv.symm a

@[simp] theorem coordC_apply (r c : Fin (d + 1)) :
    coordC (finProdFinEquiv (r, c) : Fin (rotSched d).nX) = (r, c) :=
  finProdFinEquiv.symm_apply_apply _

/-- Sums over the `X`-plaquettes as double sums over their coordinates. -/
theorem rsum_nX {M : Type*} [AddCommMonoid M] (f : Fin (rotSched d).nX → M) :
    ∑ a, f a = ∑ r : Fin (d + 1), ∑ c : Fin (d + 1), f (finProdFinEquiv (r, c)) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv f).symm

/-- The `X`-plaquettes of column `j + 1` add up to the data columns `j` and `j + 1`. -/
theorem sum_col_hX (j : ℕ) (hj : j + 1 < d) :
    ∑ a : Fin (rotSched d).nX, (if (coordC a).2.val = j + 1 then (1 : F2) else 0) •
      (rotSched d).hX a = xcol d j + xcol d (j + 1) := by
  funext q
  rw [Finset.sum_apply, rsum_nX, Finset.sum_comm]
  simp only [coordC_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (⟨j + 1, by omega⟩ : Fin (d + 1))
    (fun c _ hc => Finset.sum_eq_zero fun r _ => by
      rw [ite_eq_right fun h => hc (Fin.ext h), zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  obtain ⟨x, y⟩ := q
  simp only [ite_true, one_mul, hX_apply, xcol, Pi.add_apply]
  rw [Finset.sum_congr rfl fun r _ =>
    ((f2_ite_add (P := (r.val + (j + 1)) % 2 = 0 ∧ (y.val = j ∨ y.val = j + 1) ∧
        r.val = x.val + 1)
      (Q := (r.val + (j + 1)) % 2 = 0 ∧ (y.val = j ∨ y.val = j + 1) ∧ r.val = x.val)
      (by omega)).trans (if_congr (by omega) rfl rfl)).symm, Finset.sum_add_distrib,
    Finset.sum_eq_single (⟨x.val + 1, by omega⟩ : Fin (d + 1))
      (fun r _ hr => ite_eq_right fun h => hr (Fin.ext h.2.2))
      (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single (⟨x.val, by omega⟩ : Fin (d + 1))
      (fun r _ hr => ite_eq_right fun h => hr (Fin.ext h.2.2))
      (fun h => absurd (Finset.mem_univ _) h)]
  have e1 : ((⟨x.val + 1, by omega⟩ : Fin (d + 1)) : ℕ) = x.val + 1 := rfl
  have e2 : ((⟨x.val, by omega⟩ : Fin (d + 1)) : ℕ) = x.val := rfl
  split_ifs <;> first | rfl | omega

/-- The coefficients of the column `j` in terms of column `0` and the `X`-plaquettes: the
plaquette columns `1, …, j`. -/
def lamC (d j : ℕ) (a : Fin (rotSched d).nX) : F2 :=
  if 0 < (coordC a).2.val ∧ (coordC a).2.val ≤ j then 1 else 0

/-- **Every column is a representative of the logical `X`.** -/
theorem xcol_eq (j : ℕ) (hj : j < d) :
    xcol d j = xcol d 0 + ∑ a, lamC d j a • (rotSched d).hX a := by
  induction j with
  | zero =>
    have h0 : ∀ a, lamC d 0 a = 0 := fun a => ite_eq_right (by omega)
    simp [h0]
  | succ j ih =>
    have hlam : ∀ a, lamC d (j + 1) a =
        lamC d j a + if (coordC a).2.val = j + 1 then 1 else 0 := fun a => by
      simp only [lamC]
      rw [f2_ite_add (by omega)]
      exact if_congr (by omega) rfl rfl
    simp only [hlam, add_smul, Finset.sum_add_distrib]
    rw [sum_col_hX j hj, ← add_assoc, ← ih (by omega), ← add_assoc, F2.vec_add_self, zero_add]

/-- The columns are pairwise disjoint. -/
theorem xcol_disj (q : RQ d) (i j : Fin d) (hi : xcol d i.val q ≠ 0)
    (hj : xcol d j.val q ≠ 0) : i = j := by
  have key : ∀ n : ℕ, xcol d n q ≠ 0 → q.2.val = n := fun n h => by
    by_contra hne
    exact h (ite_eq_right hne)
  exact Fin.ext ((key _ hi).symm.trans (key _ hj))

theorem hookFlip_swap_eq (r c : Fin (d + 1)) (k : Fin 4) (z : RQ d → F2) (u v : F2) :
    hookFlip (rotSched d).swap z (finProdFinEquiv (r, c)) k u v =
      u * (∑ k' : Fin 4, if k < k' then zAt z (rotZ d r c k') else 0) +
        v * zAt z (rotZ d r c k) := by
  change u * (∑ k' : Fin 4, if k < k' then zAt z ((rotSched d).sZ (finProdFinEquiv (r, c)) k')
      else 0) + v * zAt z ((rotSched d).sZ (finProdFinEquiv (r, c)) k) = _
  rw [rotSched_sZ]

/-- **The hook of the column-by-column order flips only one column**: a fault on the `CNOT` in
slot `k` of a `Z`-check flips the parity of column `j` only if `j` is the column of slot `k`. -/
theorem hook_col (r c : Fin (d + 1)) (k : Fin 4) (u v : F2) (j : ℕ)
    (h : hookFlip (rotSched d).swap (xcol d j) (finProdFinEquiv (r, c)) k u v ≠ 0) :
    j = if k.val < 2 then c.val - 1 else c.val := by
  rw [hookFlip_swap_eq] at h
  by_contra hne
  apply h
  fin_cases k <;>
    simp only [Order.lt_two_iff, zero_le, ↓reduceIte, Fin.zero_eta, Fin.isValue, rotZ, zAt_ite_none,
      zAt_qAt, xcol, Fin.sum_univ_four, lt_self_iff_false, zero_lt_one, Fin.coe_ofNat_eq_mod,
      Nat.one_mod, Std.le_refl, Nat.mod_succ, one_ne_zero, dite_eq_ite, zero_add, Fin.reduceLT,
      Nat.reduceMod, Nat.not_ofNat_le_one, Nat.mod_self, Nat.zero_mod, mul_ite, mul_dite, mul_one,
      mul_zero, Fin.mk_one, not_lt_zero, add_zero, Fin.reduceFinMk, Fin.lt_one_iff, Nat.reduceAdd,
      Fin.reduceEq] at hne ⊢ <;>
    split_ifs <;> first | omega | simp only [mul_zero, add_zero, zero_add, F2.add_self]

/-- **Hook safety of the column-by-column order**: every hook of a `Z`-check meets at most one
column oddly. -/
theorem xcol_hook (b : Fin (rotSched d).swap.nX) (k : Fin (rotSched d).swap.W) (u v : F2)
    (i j : Fin d)
    (hi : hookFlip (rotSched d).swap (xcol d i.val) b k u v ≠ 0)
    (hj : hookFlip (rotSched d).swap (xcol d j.val) b k u v ≠ 0) : i = j := by
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective b
  exact Fin.ext ((hook_col r c k u v _ hi).trans (hook_col r c k u v _ hj).symm)

/-- **The circuit-level threshold theorem for the rotated surface-code `X`-memory.** For every
distance `d ≥ 1` and every number `T + 1` of rounds, the standard `X`-memory experiment on the
rotated surface code (data in `|+⟩`, `T + 1` rounds of ancilla-based syndrome extraction with the
`CNOT`s of every `Z`-check ordered column by column, transversal `X`-readout) under local
stochastic circuit noise of strength `p < (2 e Δ)⁻²`, `Δ = memDelta 4 4 4`, decoded by any
cluster-halving decoder of its circuit-level detector error model, outputs the ideal logical
outcome up to total-variation error `|Mech| / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`. -/
theorem rotated_memoryX_decoded_tv_le (d T : ℕ) (hd : 1 ≤ d)
    {dec : Decoder (dem (circH (rotSched d).swap T) (detectorsH (rotSched d).swap T (xcol d 0))
      (faultModelH (rotSched d).swap T))} (hdec : dec.IsClusterHalving) :
    ∃ (d₀ : Fin (T + 2) × Fin (rotSched d).swap.nZ → F2) (o₀ : Unit → F2),
      ∀ {w : Finset (Mech (RQ d) (rotSched d).swap.nX (rotSched d).swap.nZ 4 T) → ℝ} {p : ℝ},
        IsLocalStochastic w (fun _ => p) →
        0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
        statDist (mixedDecodedOutLaw (circH (rotSched d).swap T)
            (detectorsH (rotSched d).swap T (xcol d 0)) (faultModelH (rotSched d).swap T) dec d₀
            (Matrix.vecMulVec (cssZeroState (inputHCSS (S := (rotSched d).swap) (T := T) ⊥))
              (star (cssZeroState (inputHCSS (S := (rotSched d).swap) (T := T) ⊥)))) w)
            (liftIdeal (PostSelect.dirac o₀)) ≤
          (Fintype.card (Mech (RQ d) (rotSched d).swap.nX (rotSched d).swap.nZ 4 T) : ℝ) /
              (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
            (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
            (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) :=
  memoryH_plus_decoded_tv_le_hook (S := (rotSched d).swap) (xcol d 0)
    (fun a b => (dotProduct_comm _ _).trans (horth b a)) (fun b => hZ_dotProduct_xcol b 0)
    card_sZ_le card_sX_le hd (fun i => xcol d i.val) (fun i => lamC d i.val)
    (fun i => xcol_eq i.val i.isLt) xcol_disj xcol_hook hdec

/-- **The rotated surface-code `X`-memory threshold with minimum-weight decoding** of the
circuit-level detector error model. -/
theorem rotated_memoryX_minWeight_tv_le (d T : ℕ) (hd : 1 ≤ d) :
    ∃ (d₀ : Fin (T + 2) × Fin (rotSched d).swap.nZ → F2) (o₀ : Unit → F2),
      ∀ {w : Finset (Mech (RQ d) (rotSched d).swap.nX (rotSched d).swap.nZ 4 T) → ℝ} {p : ℝ},
        IsLocalStochastic w (fun _ => p) →
        0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
        statDist (mixedDecodedOutLaw (circH (rotSched d).swap T)
            (detectorsH (rotSched d).swap T (xcol d 0)) (faultModelH (rotSched d).swap T)
            (dem (circH (rotSched d).swap T) (detectorsH (rotSched d).swap T (xcol d 0))
              (faultModelH (rotSched d).swap T)).minWeightDecoder d₀
            (Matrix.vecMulVec (cssZeroState (inputHCSS (S := (rotSched d).swap) (T := T) ⊥))
              (star (cssZeroState (inputHCSS (S := (rotSched d).swap) (T := T) ⊥)))) w)
            (liftIdeal (PostSelect.dirac o₀)) ≤
          (Fintype.card (Mech (RQ d) (rotSched d).swap.nX (rotSched d).swap.nZ 4 T) : ℝ) /
              (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
            (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
            (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) :=
  rotated_memoryX_decoded_tv_le d T hd
    (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving

/-- **The threshold theorem for the rotated surface-code `X`-memory.** For every physical error
rate `p` below the threshold `(2 e Δ)⁻²` and every `ε > 0`, there is a distance beyond which the
`d`-round circuit-level `X`-memory experiment on the rotated surface code of distance `d`, decoded
by minimum-weight decoding, outputs the ideal logical outcome up to total-variation error `ε`,
under every local stochastic circuit noise of strength `p`. -/
theorem rotated_memoryX_threshold {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ (d₀ : Fin (d + 2) × Fin (rotSched d).swap.nZ → F2) (o₀ : Unit → F2),
      ∀ {w : Finset (Mech (RQ d) (rotSched d).swap.nX (rotSched d).swap.nZ 4 d) → ℝ},
        IsLocalStochastic w (fun _ => p) →
        statDist (mixedDecodedOutLaw (circH (rotSched d).swap d)
            (detectorsH (rotSched d).swap d (xcol d 0)) (faultModelH (rotSched d).swap d)
            (dem (circH (rotSched d).swap d) (detectorsH (rotSched d).swap d (xcol d 0))
              (faultModelH (rotSched d).swap d)).minWeightDecoder d₀
            (Matrix.vecMulVec (cssZeroState (inputHCSS (S := (rotSched d).swap) (T := d) ⊥))
              (star (cssZeroState (inputHCSS (S := (rotSched d).swap) (T := d) ⊥)))) w)
            (liftIdeal (PostSelect.dirac o₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := eventually_cubic_bound_le hp0 hp hε
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨hd1, hN⟩ := hD d hd
  obtain ⟨d₀, o₀, h⟩ := rotated_memoryX_minWeight_tv_le d d hd1
  exact ⟨d₀, o₀, fun hw => (h hw hp0 hp).trans (hN _ (card_mech_rot_le d))⟩

end RotatedMemory
