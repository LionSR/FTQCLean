/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.GenericColumns
import FTQCLean.FT.CircuitTV.GenericTheta

/-!
# The unrotated surface code from the column criterion

The unrotated surface code of distance `m + 1` with its four-slot schedule `surfSched m`
(`SurfaceMemory`), now as a fixed schedule of the time-varying extraction circuit. Its vertical
edges `(r, c)` lie in column `c`; horizontal edges lie in no column. Every column is a
representative of the logical `Z` (`zcol_eq`), so every logical bit-flip pattern meets all
`m + 1` columns, and every `X`-check meets only the column of its own vertical edges
(`zAt_zcol_surfX`). The column criterion (`ofSched_rounds_col`) then gives the sharp threshold with
the exponent `⌈(m + 1)/2⌉` of the full distance, and idle faults on a row of vertical edges give
the matching lower bound.

## Main results

* `TVUnrotated.hD_col`, `TVUnrotated.hhook`: the column structure.
* `TVUnrotated.unrotated_theta`: the decoded error is `Θ((T + 1) p^⌈d/2⌉)`.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction SurfaceMemory

namespace TVUnrotated

variable {m : ℕ}

/-- The column of a data qubit: `c` for the vertical edge `(r, c)`, and `m + 1` (no column) for a
horizontal edge. -/
def col (m : ℕ) : SQ m → ℕ := Sum.elim (fun p => p.2.val) (fun _ => m + 1)

/-- **Every logical bit-flip pattern meets every column.** -/
theorem hD_col : ∀ x : SQ m → F2, (∀ b, (surfSched m).hZ b ⬝ᵥ x = 0) → zcol m 0 ⬝ᵥ x ≠ 0 →
    ∀ c < m + 1, ∃ q, col m q = c ∧ x q ≠ 0 := by
  intro x hx hz c hc
  have hdot : zcol m c ⬝ᵥ x ≠ 0 := by
    rw [zcol_eq c (by omega), add_dotProduct, sum_dotProduct,
      sum_eq_zero fun b _ => by rw [smul_dotProduct, hx b, smul_zero], add_zero]
    exact hz
  obtain ⟨q, _, hq⟩ := exists_ne_zero_of_sum_ne_zero hdot
  refine ⟨q, ?_, right_ne_zero_of_mul hq⟩
  have hq1 := left_ne_zero_of_mul hq
  rcases q with ⟨x', y⟩ | q
  · simp only [zcol, Sum.elim_inl] at hq1
    simp only [col, Sum.elim_inl]
    by_contra hne
    exact hq1 (ite_eq_right hne)
  · exact absurd rfl hq1

/-- **Every slot interval of an `X`-check meets at most one column.** -/
theorem hhook (a : Fin (surfSched m).nX) (j : ℕ) :
    OneCol (col m) (m + 1) (sSlotVec (surfSched m) a (upSlots (surfSched m).W j)) ∨
      OneCol (col m) (m + 1) (sSlotVec (surfSched m) a (upSlots (surfSched m).W j) +
        (surfSched m).hX a) := by
  left
  obtain ⟨⟨i, c⟩, rfl⟩ := finProdFinEquiv.surjective a
  refine ⟨c.val, fun q hq hqD => ?_⟩
  obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero hq
  have hk' : (surfSched m).sX (finProdFinEquiv (i, c)) k = some q := by
    by_contra h
    exact hk (ite_eq_right h)
  rw [surfSched_sX] at hk'
  rcases q with ⟨x', y⟩ | q
  · have h : zAt (zcol m y.val) (surfX m i c k) ≠ 0 := by
      rw [hk', zAt_some]
      simp [zcol]
    exact (zAt_zcol_surfX h).symm
  · simp only [col, Sum.elim_inr] at hqD
    omega

/-- The `Z`-check dot product as a sum over its slots. -/
theorem hZ_dotProduct (b : Fin (surfSched m).nZ) (v : SQ m → F2) :
    (surfSched m).hZ b ⬝ᵥ v = ∑ k, zAt v ((surfSched m).sZ b k) := by
  simp only [dotProduct, Sched.hZ, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases (surfSched m).sZ b k with
  | none => simp
  | some q => simp

/-- The row `0` of vertical edges: a logical bit-flip pattern of weight `m + 1`. -/
def xrow (m : ℕ) : Finset (SQ m) :=
  (univ : Finset (Fin (m + 1))).map ⟨fun y => Sum.inl (0, y), fun _ _ h => by
    simpa using h⟩

theorem card_xrow : (xrow m).card = m + 1 := by
  simp [xrow]

theorem ind_xrow_inl (x y : Fin (m + 1)) :
    F2.indicator (xrow m) (Sum.inl (x, y)) = if x.val = 0 then 1 else 0 := by
  rw [F2.indicator_apply]
  by_cases hx : x.val = 0
  · have hx' : x = 0 := Fin.ext hx
    subst hx'
    have hmem : (Sum.inl (0, y) : SQ m) ∈ xrow m := mem_map.2 ⟨y, mem_univ _, rfl⟩
    simp [hmem]
  · have hmem : (Sum.inl (x, y) : SQ m) ∉ xrow m := by
      intro h
      obtain ⟨y', _, he⟩ := mem_map.1 h
      exact hx (by rw [← (Prod.mk.inj (Sum.inl.inj he)).1]; rfl)
    simp [hmem, hx]

theorem ind_xrow_inr (q : Fin m × Fin m) : F2.indicator (xrow m) (Sum.inr q) = 0 := by
  simp [xrow]

theorem hZ_dot_eq (r : Fin (m + 1)) (j : Fin m) (v : SQ m → F2) :
    (surfSched m).hZ (finProdFinEquiv (r, j)) ⬝ᵥ v = ∑ k : Fin 4, zAt v (surfZ m r j k) := by
  refine (hZ_dotProduct (finProdFinEquiv (r, j)) v).trans ?_
  simp only [surfSched_sZ]
  rfl

/-- The row of vertical edges commutes with every `Z`-check. -/
theorem hXZ (b : Fin (surfSched m).nZ) : (surfSched m).hZ b ⬝ᵥ F2.indicator (xrow m) = 0 := by
  obtain ⟨⟨r, j⟩, rfl⟩ := finProdFinEquiv.surjective b
  rw [hZ_dot_eq, Fin.sum_univ_four]
  by_cases h1 : r.val < m <;> by_cases h2 : 0 < r.val <;>
    simp only [surfZ, h1, ↓reduceDIte, h2, Fin.isValue, cons_val_zero, zAt_some, ind_xrow_inl,
      cons_val_one, Matrix.cons_val, ind_xrow_inr, zAt_none, add_zero] <;>
    exact F2.add_self _

/-- The row of vertical edges has odd overlap with the logical `Z`. -/
theorem hXo : zcol m 0 ⬝ᵥ F2.indicator (xrow m) ≠ 0 := by
  rw [dotProduct, Finset.sum_eq_single (Sum.inl (0, 0))]
  · rw [ind_xrow_inl]
    simp [zcol]
  · intro q _ hq
    rcases q with ⟨x, y⟩ | q
    · simp only [zcol, Sum.elim_inl, ind_xrow_inl]
      by_cases hy : y.val = 0
      · by_cases hx : x.val = 0
        · have hx' : x = 0 := Fin.ext hx
          have hy' : y = 0 := Fin.ext hy
          exact absurd (by rw [hx', hy']) hq
        · simp [hx]
      · simp [hy]
    · simp [zcol]
  · intro h
    exact absurd (mem_univ _) h

/-- **The decoded error of the unrotated surface-code memory is `Θ((T + 1) p^⌈d/2⌉)`.** For the
unrotated surface code of distance `d = m + 1` with its four-slot schedule under location-wise
depolarizing noise of strength `p` below the threshold `(2 e Δ)^-2` with `Δ = memDelta 4 4 4`,
there is one reference syndrome `d₀` for which, on the logical `|0⟩` input, no decoder is closer
to the Born law than `(T + 1) a / (2 (1 + (T + 1) a))` with `a = C(d, k) (p/16)^k (1 - p)^k` and
`d ≤ 2k ≤ 2d`, while minimum-weight decoding is within
`|faults| / (e Δ) · (2 e Δ)^d p^⌈d/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`. The schedule has checks of
weight four, so the generic bound `ofSched_theta` does not apply; the columns do the work. -/
theorem unrotated_theta (m T : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (T + 2) × Fin (surfSched m).nZ → F2,
      (∀ dec : Decoder (memDemTM (TSched.ofSched (surfSched m) T) ∅
          fun _ : Unit => obsRow (zcol m 0)),
        ∀ {k : ℕ}, m + 1 ≤ 2 * k → k ≤ m + 1 →
        ((T + 1 : ℕ) : ℝ) * (((m + 1).choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) /
            (2 * (1 + ((T + 1 : ℕ) : ℝ) *
              (((m + 1).choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)))) ≤
          tvDist (mixedDecodedOutLaw (circT (TSched.ofSched (surfSched m) T))
              (detectorsTM (TSched.ofSched (surfSched m) T) ∅
                fun _ : Unit => obsRow (zcol m 0))
              (faultModelT (TSched.ofSched (surfSched m) T)) dec d₀
              (vecMulVec (zeroInput (S := surfSched m) (T := T) (zSpan (surfSched m))
                  (zSpan_le_dual_bot (surfSched m)))
                (star (zeroInput (S := surfSched m) (T := T) (zSpan (surfSched m))
                  (zSpan_le_dual_bot (surfSched m)))))
              (depolWeight (surfSched m) T p))
            (liftIdeal (zBornLaw (fun _ : Unit => dataZ (S := surfSched m) (T := T) (zcol m 0))
              (zeroInput (S := surfSched m) (T := T) (zSpan (surfSched m))
                (zSpan_le_dual_bot (surfSched m)))))) ∧
      tvDist (mixedDecodedOutLaw (circT (TSched.ofSched (surfSched m) T))
          (detectorsTM (TSched.ofSched (surfSched m) T) ∅ fun _ : Unit => obsRow (zcol m 0))
          (faultModelT (TSched.ofSched (surfSched m) T))
          (memDemTM (TSched.ofSched (surfSched m) T) ∅
            fun _ : Unit => obsRow (zcol m 0)).minWeightDecoder d₀
          (vecMulVec (zeroInput (S := surfSched m) (T := T) (zSpan (surfSched m))
              (zSpan_le_dual_bot (surfSched m)))
            (star (zeroInput (S := surfSched m) (T := T) (zSpan (surfSched m))
              (zSpan_le_dual_bot (surfSched m)))))
          (depolWeight (surfSched m) T p))
        (liftIdeal (zBornLaw (fun _ : Unit => dataZ (S := surfSched m) (T := T) (zcol m 0))
          (zeroInput (S := surfSched m) (T := T) (zSpan (surfSched m))
            (zSpan_le_dual_bot (surfSched m))))) ≤
        (Fintype.card (Mech (SQ m) (surfSched m).nX (surfSched m).nZ (surfSched m).W T) : ℝ) /
            (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
          (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ (m + 1) * p ^ ((m + 1 + 1) / 2) *
            (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
          (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  have hp1 : p ≤ 1 := hp.le.trans (threshold_le_one_memDelta _ _ _)
  obtain ⟨d₀, hup, hlow⟩ := ofSched_rounds_col (surfSched m) T (zcol m 0) horth
    (fun a => hX_dotProduct_zcol a 0) (D := m + 1) (by omega) (col m) hD_col hhook
    card_sX_le card_sZ_le (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun dec k hk hkD => ?_, hup (zeroInput_mem (S := surfSched m) (T := T) _ _)
    (zeroInput_norm _ _) (isLocalStochastic_depolWeight (S := surfSched m) (T := T) hp0 hp1)
    hp0 hp⟩
  have h := hlow dec hXZ hXo (k := k) (by rw [card_xrow]; omega) (by rw [card_xrow]; omega) hp0
    hp1
  rw [card_xrow] at h
  exact (frac_le_rounds_lower hk hp0 hp1 (T + 1)).trans h

end TVUnrotated
