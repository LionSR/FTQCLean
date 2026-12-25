/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.RotatedBadOrder

/-!
# The `CNOT` order of the rotated surface code decides its circuit distance

The rotated surface code of distance `d` with its `X`-checks measured row by row
(`RotatedMemory.rotSched`) has, as a fixed schedule of the time-varying extraction circuit,
circuit distance exactly `d`. Every upper interval of the slots of an `X`-check lies in one row up
to the check, so the column criterion (`distGE_col`, with the rows as columns) gives distance `d`,
and the idle faults on a column form a logical fault of weight `d`. The same code with its
`X`-checks measured column by column (`TVRotatedBad.badSched`) has circuit distance exactly
`⌈d/2⌉` (`TVRotatedBad.rotated_bad_distance`).

## Main results

* `TVRotatedGood.hhook`: the hook structure of the row-by-row order.
* `TVRotatedGood.rotated_good_distance`: the circuit distance is exactly `d`.
* `TVRotatedGood.rotated_good_theta`: the decoded error is `Θ((T + 1) p^⌈d/2⌉)`.
* `TVRotatedGood.rotated_order_distance`: **row by row `d`, column by column `⌈d/2⌉`.**
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction SurfaceMemory
open RotatedMemory TVRotatedBad

namespace TVRotatedGood

/-! ### Slot intervals in one column -/

section General

variable {V : Type} [DecidableEq V]

/-- A slot interval whose qubits all lie in column `c` meets one column. -/
theorem oneCol_sSlotVec (sh : Sched V) (col : V → ℕ) (D : ℕ) (a : Fin sh.nX)
    (P : Finset (Fin sh.W)) (c : ℕ) (h : ∀ k ∈ P, ∀ q, sh.sX a k = some q → col q = c) :
    OneCol col D (sSlotVec sh a P) := by
  refine ⟨c, fun q hq _ => ?_⟩
  obtain ⟨k, hk, hk'⟩ := exists_ne_zero_of_sum_ne_zero hq
  exact h k hk q (by
    by_contra hne
    exact hk' (ite_eq_right hne))

/-- A slot interval plus its check is the complementary interval. -/
theorem sSlotVec_add_hX (sh : Sched V) (a : Fin sh.nX) (P : Finset (Fin sh.W)) :
    sSlotVec sh a P + sh.hX a = sSlotVec sh a Pᶜ := by
  funext q
  simp only [Pi.add_apply, sSlotVec, Sched.hX]
  rw [← Finset.sum_add_sum_compl P, ← add_assoc, F2.add_self, zero_add]

end General

variable {d : ℕ}

/-! ### The row-by-row order -/

/-- The row of a data qubit. -/
def row (d : ℕ) : RQ d → ℕ := fun q => q.1.val

/-- **Every logical bit flip meets every row.** -/
theorem rows_meet (x : RQ d → F2) (hx : ∀ b, (rotSched d).hZ b ⬝ᵥ x = 0)
    (hz : zrow d 0 ⬝ᵥ x ≠ 0) : ∀ c < d, ∃ q, row d q = c ∧ x q ≠ 0 := by
  intro c hc
  have hdot : zrow d c ⬝ᵥ x ≠ 0 := by
    rw [zrow, RotRect.zrow_eq c hc, add_dotProduct, sum_dotProduct,
      sum_eq_zero fun b _ => by rw [smul_dotProduct, hx b, smul_zero], add_zero]
    exact hz
  obtain ⟨q, _, hq⟩ := exists_ne_zero_of_sum_ne_zero hdot
  refine ⟨q, ?_, right_ne_zero_of_mul hq⟩
  have hq1 := left_ne_zero_of_mul hq
  by_contra hne
  exact hq1 (ite_eq_right hne)

/-- **The hooks of the row-by-row order meet one row**: the slots from the third on lie in row
`r`, and the first slot, the complement of the slots from the second on, lies in row `r - 1`. -/
theorem hhook (a : Fin (rotSched d).nX) (j : ℕ) :
    OneCol (row d) d (sSlotVec (rotSched d) a (upSlots (rotSched d).W j)) ∨
      OneCol (row d) d (sSlotVec (rotSched d) a (upSlots (rotSched d).W j) +
        (rotSched d).hX a) := by
  by_cases hj : 2 ≤ j
  · left
    obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective a
    refine oneCol_sSlotVec _ _ _ _ _ r.val fun k hk q hq => ?_
    have hk2 : 2 ≤ k.val := by
      simp only [upSlots, mem_filter, mem_univ, true_and] at hk
      omega
    rw [RotRect.rectSched_sX] at hq
    simp only [RotRect.rotX, Option.ite_none_right_eq_some, qAt_eq_some] at hq
    simp only [row]
    split_ifs at hq <;> omega
  · right
    rw [sSlotVec_add_hX]
    obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective a
    refine oneCol_sSlotVec _ _ _ _ _ (r.val - 1) fun k hk q hq => ?_
    have hk1 : k.val < 2 := by
      simp only [upSlots, mem_compl, mem_filter, mem_univ, true_and] at hk
      omega
    rw [RotRect.rectSched_sX] at hq
    simp only [RotRect.rotX, Option.ite_none_right_eq_some, qAt_eq_some] at hq
    simp only [row]
    split_ifs at hq <;> omega

/-- A column of data qubits. -/
def colSet (d : ℕ) (hd : 1 ≤ d) : Finset (RQ d) :=
  (univ : Finset (Fin d)).image fun x => (x, ⟨0, hd⟩)

theorem card_colSet (hd : 1 ≤ d) : (colSet d hd).card = d := by
  rw [colSet, card_image_of_injective _ (fun x x' h => (Prod.mk.inj h).1), card_univ,
    Fintype.card_fin]

theorem indicator_colSet (hd : 1 ≤ d) : F2.indicator (colSet d hd) = xcol d 0 := by
  funext ⟨x, y⟩
  rw [F2.indicator_apply]
  simp only [colSet, mem_image, mem_univ, true_and, Prod.mk.injEq, exists_eq_left, xcol,
    RotRect.xcol]
  by_cases hy : y.val = 0
  · have h : (⟨0, hd⟩ : Fin d) = y := (Fin.ext hy).symm
    simp [h, hy]
  · have h : (⟨0, hd⟩ : Fin d) ≠ y := fun h => hy (by rw [← h])
    simp [h, hy]

theorem zrow_dotProduct_xcol {i j : ℕ} (hi : i < d) (hj : j < d) :
    zrow d i ⬝ᵥ xcol d j = 1 := by
  rw [dotProduct, Finset.sum_eq_single ((⟨i, hi⟩, ⟨j, hj⟩) : RQ d)]
  · simp [zrow, xcol, RotRect.zrow, RotRect.xcol]
  · rintro ⟨x, y⟩ _ hq
    simp only [zrow, xcol, RotRect.zrow, RotRect.xcol, mul_ite, mul_one, mul_zero]
    split_ifs with h1 h2 <;> first | rfl | exact absurd (Prod.ext (Fin.ext h2) (Fin.ext h1)) hq
  · intro h; exact absurd (mem_univ _) h

/-- **The circuit distance of the row-by-row order is exactly `d`.** -/
theorem rotated_good_distance (d T : ℕ) (hd : 1 ≤ d) :
    (memDemTM (TSched.ofSched (rotSched d) T) ∅ fun _ : Unit => obsRow (zrow d 0)).DistGE d ∧
      ¬ (memDemTM (TSched.ofSched (rotSched d) T) ∅ fun _ : Unit => obsRow (zrow d 0)).DistGE
        (d + 1) := by
  refine ⟨distGE_col ∅ _ univ (fun _ _ _ => Finset.notMem_empty _) (row d)
      (fun _ => ⟨zrow d 0, rfl, fun _ a => by rw [dotProduct_comm]; exact hX_dotProduct_zrow a 0,
        fun x hx hz => rows_meet x (fun b => by
          have h := hx b (mem_univ _)
          erw [ofSched_hZ] at h
          exact h) hz⟩) (fun _ a b _ => by rw [dotProduct_comm]; exact horth a b)
      (fun _ a j => hhook a j), ?_⟩
  have e : sHookVec (rotSched d) ∅ + F2.indicator (colSet d hd) = xcol d 0 := by
    rw [indicator_colSet, sHookVec, sum_empty, zero_add]
  have h := ofSched_not_distGE (rotSched d) T (zrow d 0) ∅ (colSet d hd)
    (fun b => by rw [e]; exact hZ_dotProduct_xcol b 0)
    (by rw [e, zrow_dotProduct_xcol (by omega) (by omega)]; exact one_ne_zero)
  rwa [card_empty, card_colSet, zero_add] at h

/-- **The decoded error of the rotated surface code with the row-by-row order is
`Θ((T + 1) p^⌈d/2⌉)`.** Under depolarizing noise of strength `p` below the threshold `(2 e Δ)^-2`
with `Δ = memDelta 4 4 4`, there is one reference syndrome `d₀` for which, on the logical `|0⟩`
input, no decoder is closer to the Born law than `(T + 1) a / (2 (1 + (T + 1) a))` with
`a = C(d, k) (p/16)^k (1 - p)^k` and `d ≤ 2k ≤ 2d`, while minimum-weight decoding is within
`|faults| / (e Δ) · (2 e Δ)^d p^⌈d/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`. -/
theorem rotated_good_theta (d T : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (T + 2) × Fin (rotSched d).nZ → F2,
      (∀ dec : Decoder (memDemTM (TSched.ofSched (rotSched d) T) ∅
          fun _ : Unit => obsRow (zrow d 0)),
        ∀ {k : ℕ}, d ≤ 2 * k → k ≤ d →
        ((T + 1 : ℕ) : ℝ) * ((d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) /
            (2 * (1 + ((T + 1 : ℕ) : ℝ) * ((d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)))) ≤
          tvDist (mixedDecodedOutLaw (circT (TSched.ofSched (rotSched d) T))
              (detectorsTM (TSched.ofSched (rotSched d) T) ∅
                fun _ : Unit => obsRow (zrow d 0))
              (faultModelT (TSched.ofSched (rotSched d) T)) dec d₀
              (vecMulVec (zeroInput (S := rotSched d) (T := T) (zSpan (rotSched d))
                  (zSpan_le_dual_bot (rotSched d)))
                (star (zeroInput (S := rotSched d) (T := T) (zSpan (rotSched d))
                  (zSpan_le_dual_bot (rotSched d)))))
              (depolWeight (rotSched d) T p))
            (liftIdeal (zBornLaw
              (fun _ : Unit => dataZ (S := rotSched d) (T := T) (zrow d 0))
              (zeroInput (S := rotSched d) (T := T) (zSpan (rotSched d))
                (zSpan_le_dual_bot (rotSched d)))))) ∧
      tvDist (mixedDecodedOutLaw (circT (TSched.ofSched (rotSched d) T))
          (detectorsTM (TSched.ofSched (rotSched d) T) ∅ fun _ : Unit => obsRow (zrow d 0))
          (faultModelT (TSched.ofSched (rotSched d) T))
          (memDemTM (TSched.ofSched (rotSched d) T) ∅
            fun _ : Unit => obsRow (zrow d 0)).minWeightDecoder d₀
          (vecMulVec (zeroInput (S := rotSched d) (T := T) (zSpan (rotSched d))
              (zSpan_le_dual_bot (rotSched d)))
            (star (zeroInput (S := rotSched d) (T := T) (zSpan (rotSched d))
              (zSpan_le_dual_bot (rotSched d)))))
          (depolWeight (rotSched d) T p))
        (liftIdeal (zBornLaw (fun _ : Unit => dataZ (S := rotSched d) (T := T) (zrow d 0))
          (zeroInput (S := rotSched d) (T := T) (zSpan (rotSched d))
            (zSpan_le_dual_bot (rotSched d))))) ≤
        (Fintype.card (Mech (RQ d) (rotSched d).nX (rotSched d).nZ (rotSched d).W T) : ℝ) /
            (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
          (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ ((d + 1) / 2) *
            (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
          (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  have hp1 : p ≤ 1 := hp.le.trans (threshold_le_one_memDelta _ _ _)
  obtain ⟨d₀, hup, hlow⟩ := ofSched_rounds_col (rotSched d) T (zrow d 0) horth
    (fun a => hX_dotProduct_zrow a 0) hd (row d) rows_meet hhook card_sX_le card_sZ_le
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun dec k hk hkD => ?_, hup (zeroInput_mem (S := rotSched d) (T := T) _ _)
    (zeroInput_norm _ _) (isLocalStochastic_depolWeight (S := rotSched d) (T := T) hp0 hp1)
    hp0 hp⟩
  have hXo : zrow d 0 ⬝ᵥ F2.indicator (colSet d hd) ≠ 0 := by
    rw [indicator_colSet, zrow_dotProduct_xcol (by omega) (by omega)]; exact one_ne_zero
  have h := hlow dec (fun b => by rw [indicator_colSet]; exact hZ_dotProduct_xcol b 0) hXo
    (k := k) (by rw [card_colSet]; omega) (by rw [card_colSet]; omega) hp0 hp1
  rw [card_colSet] at h
  exact (frac_le_rounds_lower hk hp0 hp1 (T + 1)).trans h

/-- **The `CNOT` order decides the circuit distance of the rotated surface code.** With the
`X`-checks measured row by row the circuit distance is exactly `d`; with the same checks measured
column by column it is exactly `⌈d/2⌉`. -/
theorem rotated_order_distance (d T : ℕ) (hd : 2 ≤ d) :
    ((memDemTM (TSched.ofSched (rotSched d) T) ∅ fun _ : Unit => obsRow (zrow d 0)).DistGE d ∧
      ¬ (memDemTM (TSched.ofSched (rotSched d) T) ∅ fun _ : Unit => obsRow (zrow d 0)).DistGE
        (d + 1)) ∧
    ((memDemTM (TSched.ofSched (badSched d) T) ∅ fun _ : Unit => obsRow (zrow d 0)).DistGE
        ((d + 1) / 2) ∧
      ¬ (memDemTM (TSched.ofSched (badSched d) T) ∅ fun _ : Unit => obsRow (zrow d 0)).DistGE
        ((d + 1) / 2 + 1)) :=
  ⟨rotated_good_distance d T (by omega), rotated_bad_distance d T hd⟩

end TVRotatedGood
