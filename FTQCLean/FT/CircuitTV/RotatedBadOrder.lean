/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.HookLower
import FTQCLean.FT.CircuitTV.GenericTheta
import FTQCLean.FT.CircuitMemory.RotatedX

/-!
# The wrong `CNOT` order halves the distance of the rotated surface code

The rotated surface code of distance `d` (`RotatedMemory.rotSched`) measures its `X`-checks row by
row: `(r - 1, c - 1)`, `(r - 1, c)`, `(r, c - 1)`, `(r, c)`. Then every hook meets each row, the
logical `Z`, an even number of times, and the circuit distance is the full `d`. Here the `X`-checks
are measured column by column instead, `(r - 1, c - 1)`, `(r, c - 1)`, `(r - 1, c)`, `(r, c)`
(`badSched`): the same code and checks in another order. Now the hook after the second slot of the
`X`-plaquette `(r, 1)` puts `X` on `(r - 1, 1)` and `(r, 1)`, two qubits of column `1`, and the
`⌈d/2⌉` hooks on the odd plaquette rows build the whole column, a logical bit flip
(`sHookVec_hooks`). Hence, for every decoder, the decoded error is at least of order
`(T + 1) p^⌈⌈d/2⌉/2⌉`, about `p^(d/4)`, against `p^⌈d/2⌉` for the row-by-row order
(Tomita–Svore `1404.3747`).

## Main results

* `TVRotatedBad.badSched`: the column-by-column schedule.
* `TVRotatedBad.sHookVec_hooks`: `⌈d/2⌉` hooks make a logical bit flip.
* `TVRotatedBad.rotated_bad_order`: the lower bound for every decoder.
* `TVRotatedBad.rotated_bad_distance`: the circuit distance is exactly `⌈d/2⌉`.
* `TVRotatedBad.rotated_bad_theta`: the decoded error is `Θ((T + 1) p^⌈⌈d/2⌉/2⌉)`; the generic
  hook bound `D / ⌊W/2⌋` of `ofSched_rounds` is attained.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction SurfaceMemory
open RotatedMemory

namespace TVRotatedBad

variable {d : ℕ}

/-- The four slots of the `X`-check on plaquette `(r, c)`, column by column. -/
def rotXc (d : ℕ) (r c : Fin (d + 1)) (k : Fin 4) : Option (RQ d) :=
  if (r.val + c.val) % 2 = 0 ∧ 0 < c.val ∧ c.val < d ∧
      (if k.val % 2 = 0 then 0 < r.val else r.val < d) then
    qAt d (if k.val % 2 = 0 then r.val - 1 else r.val) (if k.val < 2 then c.val - 1 else c.val)
  else none

/-- **The rotated surface code with column-by-column `X`-checks.** -/
def badSched (d : ℕ) : Sched (RQ d) where
  nX := (d + 1) * (d + 1)
  nZ := (d + 1) * (d + 1)
  W := 4
  sX a := rotXc d (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
  sZ b := rotZ d (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2

theorem badSched_sX (r c : Fin (d + 1)) :
    (badSched d).sX (finProdFinEquiv (r, c)) = rotXc d r c := by
  simp [badSched]

theorem hZ_bad (b : Fin (badSched d).nZ) : (badSched d).hZ b = (rotSched d).hZ b := rfl

theorem hX_bad_eq (r c : Fin (d + 1)) (q : RQ d) :
    (badSched d).hX (finProdFinEquiv (r, c)) q =
      ∑ k : Fin 4, if rotXc d r c k = some q then 1 else 0 := by
  simp only [Sched.hX, badSched_sX]
  rfl

/-- The column-by-column `X`-check on plaquette `(r, c)` is the row-by-row one. -/
theorem hX_bad_apply (r c : Fin (d + 1)) (x y : Fin d) :
    (badSched d).hX (finProdFinEquiv (r, c)) (x, y) =
      (rotSched d).hX (finProdFinEquiv (r, c)) (x, y) := by
  have := x.isLt
  have := y.isLt
  rw [hX_bad_eq, hX_apply, Fin.sum_univ_four]
  simp only [rotXc, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Order.lt_two_iff, zero_le,
    ↓reduceIte, Option.ite_none_right_eq_some, qAt_eq_some, Nat.one_mod, Std.le_refl, Nat.mod_succ,
    one_ne_zero, Nat.reduceMod, lt_self_iff_false, Nat.mod_self, Nat.not_ofNat_le_one]
  split_ifs <;> first | rfl | omega

theorem hX_bad (a : Fin (badSched d).nX) : (badSched d).hX a = (rotSched d).hX a := by
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective a
  funext q
  exact hX_bad_apply r c q.1 q.2

theorem horth_bad (a : Fin (badSched d).nX) (b : Fin (badSched d).nZ) :
    (badSched d).hX a ⬝ᵥ (badSched d).hZ b = 0 := by
  rw [hX_bad, hZ_bad]
  exact horth a b

theorem hzL_bad (a : Fin (badSched d).nX) : (badSched d).hX a ⬝ᵥ zrow d 0 = 0 := by
  rw [hX_bad]
  exact hX_dotProduct_zrow a 0

/-! ### The hooks on column `1` -/

/-- The odd plaquette rows. -/
def oddRows (d : ℕ) : Finset (Fin (d + 1)) := univ.filter fun r => r.val % 2 = 1

/-- The `j`-th odd row `2 j + 1`. -/
def oddEmb (d : ℕ) : Fin ((d + 1) / 2) ↪ Fin (d + 1) where
  toFun j := ⟨2 * j.val + 1, by omega⟩
  inj' i j h := by
    have h' : 2 * i.val + 1 = 2 * j.val + 1 := congrArg Fin.val h
    exact Fin.ext (by omega)

theorem card_oddRows : (oddRows d).card = (d + 1) / 2 := by
  have e : oddRows d = (univ : Finset (Fin ((d + 1) / 2))).map (oddEmb d) := by
    ext r
    simp only [oddRows, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro h
      have hr := r.isLt
      refine ⟨⟨r.val / 2, by omega⟩, Fin.ext ?_⟩
      change 2 * (r.val / 2) + 1 = r.val
      omega
    · rintro ⟨j, rfl⟩
      change (2 * j.val + 1) % 2 = 1
      omega
  rw [e, card_map, card_univ, Fintype.card_fin]

/-- The hooks after the second slot of the `X`-plaquettes `(r, 1)` with `r` odd. -/
def hooks (d : ℕ) (hd : 2 ≤ d) : Finset (Fin (badSched d).nX × Fin (badSched d).W) :=
  (oddRows d).image fun r => (finProdFinEquiv (r, ⟨1, by omega⟩), ⟨1, by change 1 < 4; norm_num⟩)

theorem card_hooks (hd : 2 ≤ d) : (hooks d hd).card = (d + 1) / 2 := by
  rw [hooks, card_image_of_injective, card_oddRows]
  intro r r' h
  have h1 := congrArg (fun p => (finProdFinEquiv.symm p.1).1) h
  simpa using h1

theorem sum_upSlots_two (g : Fin 4 → F2) : ∑ k ∈ upSlots 4 2, g k = g 2 + g 3 := by
  simp [upSlots, Finset.sum_filter, Fin.sum_univ_four]

/-- **`⌈d/2⌉` hooks make a logical bit flip**: the hooks on the odd plaquette rows of column `1`
put `X` on the whole column `1`. -/
theorem sHookVec_hooks (hd : 2 ≤ d) : sHookVec (badSched d) (hooks d hd) = xcol d 1 := by
  rw [sHookVec, hooks, sum_image fun r _ r' _ h => by
    have h1 := congrArg (fun p => (finProdFinEquiv.symm p.1).1) h
    simpa using h1]
  funext ⟨x, y⟩
  rw [Finset.sum_apply, oddRows, Finset.sum_filter]
  have hterm : ∀ r : Fin (d + 1), sSlotVec (badSched d) (finProdFinEquiv (r, ⟨1, by omega⟩))
      (upSlots (badSched d).W ((⟨1, by change 1 < 4; norm_num⟩ : Fin (badSched d).W).val + 1))
        (x, y) =
      (if (r.val + 1) % 2 = 0 ∧ 0 < r.val ∧ x.val = r.val - 1 ∧ y.val = 1 then 1 else 0) +
        (if (r.val + 1) % 2 = 0 ∧ r.val < d ∧ x.val = r.val ∧ y.val = 1 then 1 else 0) := by
    intro r
    simp only [sSlotVec, badSched_sX]
    erw [sum_upSlots_two (fun k => if rotXc d r ⟨1, by omega⟩ k = some (x, y) then 1 else 0)]
    simp only [rotXc, Option.ite_none_right_eq_some, qAt_eq_some]
    have := x.isLt
    have := y.isLt
    split_ifs <;> first | rfl | omega
  simp_rw [hterm]
  simp only [xcol]
  by_cases hy : y.val = 1
  · have hx := x.isLt
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin (d + 1), r₀.val = if x.val % 2 = 1 then x.val else x.val + 1 :=
      ⟨⟨if x.val % 2 = 1 then x.val else x.val + 1, by split_ifs <;> omega⟩, rfl⟩
    rw [Finset.sum_eq_single r₀]
    · simp only [hy, and_true]
      split_ifs at hr₀ ⊢ <;> first | rfl | omega
    · intro r _ hr
      have hr' : r.val ≠ r₀.val := fun h => hr (Fin.ext h)
      split_ifs at hr₀ ⊢ <;> first | rfl | omega
    · intro h; exact absurd (mem_univ _) h
  · rw [ite_eq_right hy]
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs <;> first | rfl | omega

theorem hx_hooks (hd : 2 ≤ d) :
    sHookVec (badSched d) (hooks d hd) + F2.indicator ∅ = xcol d 1 := by
  have e0 : F2.indicator (∅ : Finset (RQ d)) = 0 := funext fun i => by simp
  rw [e0, add_zero, sHookVec_hooks]

theorem hxZ_hooks (hd : 2 ≤ d) (b : Fin (badSched d).nZ) :
    (badSched d).hZ b ⬝ᵥ (sHookVec (badSched d) (hooks d hd) + F2.indicator ∅) = 0 := by
  rw [hx_hooks, hZ_bad]
  exact hZ_dotProduct_xcol b 1

theorem hxo_hooks (hd : 2 ≤ d) :
    zrow d 0 ⬝ᵥ (sHookVec (badSched d) (hooks d hd) + F2.indicator ∅) ≠ 0 := by
  rw [hx_hooks, dotProduct, Finset.sum_eq_single ((⟨0, by omega⟩, ⟨1, by omega⟩) : RQ d)]
  · simp [zrow, xcol]
  · rintro ⟨x, y⟩ _ hq
    simp only [zrow, xcol, mul_ite, mul_one, mul_zero]
    split_ifs with h1 h2 <;> first | rfl | exact absurd (Prod.ext (Fin.ext h2) (Fin.ext h1)) hq
  · intro h; exact absurd (mem_univ _) h

theorem card_hooks_empty (hd : 2 ≤ d) :
    (hooks d hd).card + (∅ : Finset (RQ d)).card = (d + 1) / 2 := by
  rw [card_hooks, card_empty, add_zero]

/-- **The wrong `CNOT` order of the rotated surface code.** For the rotated surface code of
distance `d ≥ 2` with its `X`-checks measured column by column, there is one reference syndrome
`d₀` of the logical `|0⟩` input for which, under depolarizing noise of strength `p ∈ [0, 1]`, no
decoder is closer to the Born law than `(T + 1) a / (2 (1 + (T + 1) a))` with
`a = C(⌈d/2⌉, k) (p/16)^k (1 - p)^k` and `⌈d/2⌉ ≤ 2k ≤ 2⌈d/2⌉`: the decoded error is at least of
order `(T + 1) p^⌈⌈d/2⌉/2⌉` instead of `p^⌈d/2⌉`. -/
theorem rotated_bad_order (d T : ℕ) (hd : 2 ≤ d) :
    ∃ d₀ : Fin (T + 2) × Fin (badSched d).nZ → F2,
      ∀ (dec : Decoder (memDemTM (TSched.ofSched (badSched d) T) ∅
          fun _ : Unit => obsRow (zrow d 0))) {k : ℕ},
        (d + 1) / 2 ≤ 2 * k → k ≤ (d + 1) / 2 → ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          ((T + 1 : ℕ) : ℝ) * ((((d + 1) / 2).choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) /
              (2 * (1 + ((T + 1 : ℕ) : ℝ) *
                ((((d + 1) / 2).choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)))) ≤
            tvDist (mixedDecodedOutLaw (circT (TSched.ofSched (badSched d) T))
                (detectorsTM (TSched.ofSched (badSched d) T) ∅
                  fun _ : Unit => obsRow (zrow d 0))
                (faultModelT (TSched.ofSched (badSched d) T)) dec d₀
                (vecMulVec (zeroInput (S := badSched d) (T := T) (zSpan (badSched d))
                    (zSpan_le_dual_bot (badSched d)))
                  (star (zeroInput (S := badSched d) (T := T) (zSpan (badSched d))
                    (zSpan_le_dual_bot (badSched d)))))
                (depolWeight (badSched d) T p))
              (liftIdeal (zBornLaw
                (fun _ : Unit => dataZ (S := badSched d) (T := T) (zrow d 0))
                (zeroInput (S := badSched d) (T := T) (zSpan (badSched d))
                  (zSpan_le_dual_bot (badSched d))))) := by
  obtain ⟨d₀, h⟩ := ofSched_hook_lower (badSched d) T (zrow d 0) horth_bad hzL_bad (hooks d hd) ∅
    (hxZ_hooks hd) (hxo_hooks hd)
  refine ⟨d₀, fun dec k hk hkN p hp0 hp1 => ?_⟩
  have hN := card_hooks_empty hd
  have h' := h dec (k := k) (by rw [hN]; exact hk) (by rw [hN]; exact hkN) hp0 hp1
  rw [hN] at h'
  exact (frac_le_rounds_lower_of_le hk hp0 hp1 (T + 1)).trans h'

/-! ### The matching upper bound -/

theorem rotXc_inj {r r' c c' : Fin (d + 1)} {k : Fin 4} {q : RQ d}
    (h : rotXc d r c k = some q) (h' : rotXc d r' c' k = some q) : r = r' ∧ c = c' := by
  suffices r.val = r'.val ∧ c.val = c'.val from ⟨Fin.ext this.1, Fin.ext this.2⟩
  simp only [rotXc, Option.ite_none_right_eq_some, qAt_eq_some] at h h'
  split_ifs at h h' <;> omega

/-- Every data qubit lies in at most `4` `X`-check slots. -/
theorem card_sX_bad (q : RQ d) :
    (Finset.univ.filter fun p : Fin (badSched d).nX × Fin (badSched d).W =>
      (badSched d).sX p.1 p.2 = some q).card ≤ 4 := by
  refine Sched.card_sX_le _ (fun k a a' q h h' => ?_) q
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨r', c'⟩, rfl⟩ := finProdFinEquiv.surjective a'
  rw [badSched_sX] at h h'
  obtain ⟨rfl, rfl⟩ := rotXc_inj h h'
  rfl

/-- Every data qubit lies in at most `4` `Z`-check slots. -/
theorem card_sZ_bad (q : RQ d) :
    (Finset.univ.filter fun p : Fin (badSched d).nZ × Fin (badSched d).W =>
      (badSched d).sZ p.1 p.2 = some q).card ≤ 4 :=
  card_sZ_le q

/-- A vector meeting each of `D` columns has weight at least `D`. -/
theorem le_hammingNorm_of_cols {V : Type} [Fintype V] (col : V → ℕ) {D : ℕ} {x : V → F2}
    (h : ∀ c < D, ∃ q, col q = c ∧ x q ≠ 0) : D ≤ hammingNorm x := by
  classical
  have hsub : range D ⊆ (univ.filter fun q => x q ≠ 0).image col := by
    intro c hc
    obtain ⟨q, hq, hx⟩ := h c (mem_range.1 hc)
    exact mem_image.2 ⟨q, mem_filter.2 ⟨mem_univ _, hx⟩, hq⟩
  calc D = (range D).card := (card_range D).symm
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le
    _ = hammingNorm x := rfl

/-- **The code distance**: every logical bit flip meets all `d` rows. -/
theorem hD_bad (x : RQ d → F2) (hx : ∀ b, (badSched d).hZ b ⬝ᵥ x = 0)
    (hz : zrow d 0 ⬝ᵥ x ≠ 0) : d ≤ hammingNorm x := by
  refine le_hammingNorm_of_cols (fun q : RQ d => q.1.val) fun c hc => ?_
  have hdot : zrow d c ⬝ᵥ x ≠ 0 := by
    rw [zrow_eq c hc, add_dotProduct, sum_dotProduct,
      sum_eq_zero fun b _ => by rw [smul_dotProduct, show (rotSched d).hZ b ⬝ᵥ x = 0 from hx b,
        smul_zero], add_zero]
    exact hz
  obtain ⟨q, _, hq⟩ := exists_ne_zero_of_sum_ne_zero hdot
  refine ⟨q, ?_, right_ne_zero_of_mul hq⟩
  have hq1 := left_ne_zero_of_mul hq
  by_contra hne
  exact hq1 (ite_eq_right hne)

/-- **The decoded error of the rotated surface code with the wrong `CNOT` order is
`Θ((T + 1) p^⌈⌈d/2⌉/2⌉)`.** For distance `d ≥ 2` and the column-by-column `X`-checks, under
depolarizing noise of strength `p` below the threshold `(2 e Δ)^-2` with `Δ = memDelta 4 4 4`, there
is one reference syndrome `d₀` for which, on the logical `|0⟩` input, no decoder is closer to the
Born law than `(T + 1) a / (2 (1 + (T + 1) a))` with `a = C(N, k) (p/16)^k (1 - p)^k`,
`N = ⌈d/2⌉` and `N ≤ 2k ≤ 2N`, while minimum-weight decoding is within
`|faults| / (e Δ) · (2 e Δ)^N p^⌈N/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`. The generic hook bound
`D / ⌊W/2⌋` of `ofSched_rounds` is attained. -/
theorem rotated_bad_theta (d T : ℕ) (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (T + 2) × Fin (badSched d).nZ → F2,
      (∀ dec : Decoder (memDemTM (TSched.ofSched (badSched d) T) ∅
          fun _ : Unit => obsRow (zrow d 0)),
        ∀ {k : ℕ}, (d + 1) / 2 ≤ 2 * k → k ≤ (d + 1) / 2 →
        ((T + 1 : ℕ) : ℝ) * ((((d + 1) / 2).choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) /
            (2 * (1 + ((T + 1 : ℕ) : ℝ) *
              ((((d + 1) / 2).choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)))) ≤
          tvDist (mixedDecodedOutLaw (circT (TSched.ofSched (badSched d) T))
              (detectorsTM (TSched.ofSched (badSched d) T) ∅
                fun _ : Unit => obsRow (zrow d 0))
              (faultModelT (TSched.ofSched (badSched d) T)) dec d₀
              (vecMulVec (zeroInput (S := badSched d) (T := T) (zSpan (badSched d))
                  (zSpan_le_dual_bot (badSched d)))
                (star (zeroInput (S := badSched d) (T := T) (zSpan (badSched d))
                  (zSpan_le_dual_bot (badSched d)))))
              (depolWeight (badSched d) T p))
            (liftIdeal (zBornLaw
              (fun _ : Unit => dataZ (S := badSched d) (T := T) (zrow d 0))
              (zeroInput (S := badSched d) (T := T) (zSpan (badSched d))
                (zSpan_le_dual_bot (badSched d)))))) ∧
      tvDist (mixedDecodedOutLaw (circT (TSched.ofSched (badSched d) T))
          (detectorsTM (TSched.ofSched (badSched d) T) ∅ fun _ : Unit => obsRow (zrow d 0))
          (faultModelT (TSched.ofSched (badSched d) T))
          (memDemTM (TSched.ofSched (badSched d) T) ∅
            fun _ : Unit => obsRow (zrow d 0)).minWeightDecoder d₀
          (vecMulVec (zeroInput (S := badSched d) (T := T) (zSpan (badSched d))
              (zSpan_le_dual_bot (badSched d)))
            (star (zeroInput (S := badSched d) (T := T) (zSpan (badSched d))
              (zSpan_le_dual_bot (badSched d)))))
          (depolWeight (badSched d) T p))
        (liftIdeal (zBornLaw (fun _ : Unit => dataZ (S := badSched d) (T := T) (zrow d 0))
          (zeroInput (S := badSched d) (T := T) (zSpan (badSched d))
            (zSpan_le_dual_bot (badSched d))))) ≤
        (Fintype.card (Mech (RQ d) (badSched d).nX (badSched d).nZ (badSched d).W T) : ℝ) /
            (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
          (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ ((d + 1) / 2) *
            p ^ (((d + 1) / 2 + 1) / 2) * (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
          (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  have hp1 : p ≤ 1 := hp.le.trans (threshold_le_one_memDelta _ _ _)
  have hN : ((d + 1) / 2 - 1) * max 1 ((badSched d).W / 2) < d := by
    change ((d + 1) / 2 - 1) * max 1 (4 / 2) < d
    rw [show max 1 (4 / 2) = 2 from rfl]
    omega
  obtain ⟨d₀, hup, hlow⟩ := ofSched_hook_rounds (badSched d) T (zrow d 0) horth_bad hzL_bad
    hD_bad card_sX_bad card_sZ_bad (N := (d + 1) / 2) (by omega) hN (hooks d hd) ∅
    (hxZ_hooks hd) (hxo_hooks hd) (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun dec k hk hkN => ?_, hup (zeroInput_mem (S := badSched d) (T := T) _ _)
    (zeroInput_norm _ _) (isLocalStochastic_depolWeight (S := badSched d) (T := T) hp0 hp1)
    hp0 hp⟩
  have hc := card_hooks_empty hd
  have h := hlow dec (k := k) (by rw [hc]; exact hk) (by rw [hc]; exact hkN) hp0 hp1
  rw [hc] at h
  exact (frac_le_rounds_lower_of_le hk hp0 hp1 (T + 1)).trans h

/-- **The circuit distance of the rotated surface code with the wrong `CNOT` order is exactly
`⌈d/2⌉`**: every logical fault of the detector error model has weight at least `⌈d/2⌉`, and the
`⌈d/2⌉` hooks on column `1` form one. -/
theorem rotated_bad_distance (d T : ℕ) (hd : 2 ≤ d) :
    (memDemTM (TSched.ofSched (badSched d) T) ∅ fun _ : Unit => obsRow (zrow d 0)).DistGE
        ((d + 1) / 2) ∧
      ¬ (memDemTM (TSched.ofSched (badSched d) T) ∅ fun _ : Unit => obsRow (zrow d 0)).DistGE
        ((d + 1) / 2 + 1) := by
  have hN : ((d + 1) / 2 - 1) * max 1 ((badSched d).W / 2) < d := by
    change ((d + 1) / 2 - 1) * max 1 (4 / 2) < d
    rw [show max 1 (4 / 2) = 2 from rfl]
    omega
  refine ⟨distGE_hook ∅ _ univ (fun _ _ _ => Finset.notMem_empty _)
      (fun _ => ⟨zrow d 0, rfl, fun _ a => by rw [dotProduct_comm]; exact hzL_bad a,
        fun x hx hz => hD_bad x (fun b => by
          have h := hx b (mem_univ _)
          erw [ofSched_hZ] at h
          exact h) hz⟩) (fun _ a b _ => by rw [dotProduct_comm]; exact horth_bad a b) hN, ?_⟩
  have h := ofSched_not_distGE (badSched d) T (zrow d 0) (hooks d hd) ∅ (hxZ_hooks hd)
    (hxo_hooks hd)
  rwa [card_hooks_empty hd] at h

end TVRotatedBad
