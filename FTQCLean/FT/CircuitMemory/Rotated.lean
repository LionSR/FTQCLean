/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.RotRect

/-!
# The circuit-level threshold for the rotated surface code

The rotated surface code of distance `d` has `d × d` data qubits `(x, y)`. Its checks sit on the
plaquettes `(r, c)` (`r, c ≤ d`) of the dual lattice: plaquette `(r, c)` acts on the data qubits
`(r - 1, c - 1)`, `(r - 1, c)`, `(r, c - 1)`, `(r, c)` that exist. Plaquettes with `r + c` even
are `X`-checks, kept when `0 < c < d` (weight-two `X`-checks on the top and bottom boundaries);
plaquettes with `r + c` odd are `Z`-checks, kept when `0 < r < d` (weight-two `Z`-checks on the
left and right boundaries). The plaquettes not kept are scheduled with empty slots.

The logical `Z` is a row `zrow i` of data qubits, and the `d` rows are disjoint representatives.
Unlike in the unrotated code, an `X`-check meets *two* rows, so a hook error could flip two cuts:
the `CNOT`s of every `X`-check are ordered row by row (`(r - 1, c - 1)`, `(r - 1, c)`, `(r, c - 1)`,
`(r, c)`), so that every hook meets one row an even number of times
(`zrow_hook`, the ordered hook condition `hookFlip` of `FT/CircuitMemory/Distance.lean`), and the
circuit-level distance is the full `d` (Tomita–Svore `1404.3747`). The `CNOT`s of every `Z`-check
are ordered column by column (`(r - 1, c - 1)`, `(r, c - 1)`, `(r - 1, c)`, `(r, c)`), which is the
hook-safe order for the `X`-memory (`FT/CircuitMemory/RotatedX.lean`).

## Main results

* `RotatedMemory.rotSched`: the schedule.
* `RotatedMemory.horth`, `RotatedMemory.zrow_eq`, `RotatedMemory.zrow_hook`: the code algebra and
  the hook safety of the row-by-row order.
* `RotatedMemory.rotated_memory_decoded_tv_le`: **the circuit-level threshold theorem for the
  rotated surface-code memory**; `RotatedMemory.rotated_memory_minWeight_tv_le` for minimum-weight
  decoding.
* `RotatedMemory.rotated_memory_threshold`: **the threshold theorem**: below threshold, the
  logical failure of the `d`-round memory vanishes as `d → ∞`.
-/

open Matrix FlatCircuit ComposableFT CSSExtraction SurfaceMemory

namespace RotatedMemory

/-- The data qubits of the rotated surface code of distance `d`. -/
abbrev RQ (d : ℕ) : Type := RotRect.RQ d d

/-- **The rotated surface-code schedule** on the `(d + 1)^2` plaquettes: the square case of
`RotRect.rectSched`. -/
abbrev rotSched (d : ℕ) : Sched (RQ d) := RotRect.rectSched d d

/-- The row `i` of data qubits, a logical `Z` of the rotated surface code. -/
abbrev zrow (d i : ℕ) : RQ d → F2 := RotRect.zrow d d i

/-- The column `j` of data qubits, a logical `X` of the rotated surface code. -/
abbrev xcol (d j : ℕ) : RQ d → F2 := RotRect.xcol d d j

export RotRect (qAt_eq_some zAt_qAt hX_apply hZ_apply hX_dot_eq hZ_dot_eq horth hX_dotProduct_zrow
  hZ_dotProduct_xcol sum_row_hZ sum_col_hX zrow_eq xcol_eq hook_row hook_col card_sX_le card_sZ_le)

variable {d : ℕ}

/-- The rows are pairwise disjoint. -/
theorem zrow_disj (q : RQ d) (i j : Fin d) (hi : zrow d i.val q ≠ 0)
    (hj : zrow d j.val q ≠ 0) : i = j := by
  have key : ∀ n : ℕ, zrow d n q ≠ 0 → q.1.val = n := fun n h => by
    by_contra hne
    exact h (ite_eq_right hne)
  exact Fin.ext ((key _ hi).symm.trans (key _ hj))

/-- **Hook safety of the row-by-row order**: every hook of an `X`-check meets at most one row
oddly. -/
theorem zrow_hook (a : Fin (rotSched d).nX) (k : Fin (rotSched d).W) (u v : F2) (i j : Fin d)
    (hi : hookFlip (rotSched d) (zrow d i.val) a k u v ≠ 0)
    (hj : hookFlip (rotSched d) (zrow d j.val) a k u v ≠ 0) : i = j := by
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective a
  exact Fin.ext ((hook_row r c k u v _ hi).trans (hook_row r c k u v _ hj).symm)

/-- **The circuit-level threshold theorem for the rotated surface-code memory.** For every
distance `d ≥ 1` and every number `T + 1` of rounds, the standard `Z`-memory experiment on the
rotated surface code (data in `|0⟩`, `T + 1` rounds of ancilla-based syndrome extraction with the
`CNOT`s of every `X`-check ordered row by row, transversal readout) under local stochastic circuit
noise of strength `p < (2 e Δ)⁻²`, `Δ = memDelta 4 4 4`, decoded by any cluster-halving decoder of
its circuit-level detector error model, outputs the ideal logical outcome up to total-variation
error `|Mech| / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`: the hook errors of the weight-four checks
do not reduce the exponent below the full distance `d`. -/
theorem rotated_memory_decoded_tv_le (d T : ℕ) (hd : 1 ≤ d)
    {dec : Decoder (memDem (rotSched d) T (zrow d 0))} (hdec : dec.IsClusterHalving) :
    ∃ (d₀ : Fin (T + 2) × Fin (rotSched d).nZ → F2) (o₀ : Unit → F2),
      ∀ {w : Finset (Mech (RQ d) (rotSched d).nX (rotSched d).nZ 4 T) → ℝ} {p : ℝ},
        IsLocalStochastic w (fun _ => p) →
        0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
        tvDist (mixedDecodedOutLaw (circ (rotSched d) T) (detectors (rotSched d) T (zrow d 0))
            (faultModel (rotSched d) T) dec d₀
            (Matrix.vecMulVec (cssZeroState (inputCSS (S := rotSched d) (T := T) ⊥))
              (star (cssZeroState (inputCSS (S := rotSched d) (T := T) ⊥)))) w)
            (liftIdeal (delta o₀)) ≤
          (Fintype.card (Mech (RQ d) (rotSched d).nX (rotSched d).nZ 4 T) : ℝ) /
              (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
            (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
            (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) :=
  memory_zero_decoded_tv_le_hook (zrow d 0) horth (fun a => hX_dotProduct_zrow a 0) card_sX_le
    card_sZ_le hd (fun i => zrow d i.val) (fun i => RotRect.lamR d d i.val)
    (fun i => zrow_eq i.val i.isLt) zrow_disj zrow_hook hdec

/-- **The rotated surface-code memory threshold with minimum-weight decoding** of the
circuit-level detector error model. -/
theorem rotated_memory_minWeight_tv_le (d T : ℕ) (hd : 1 ≤ d) :
    ∃ (d₀ : Fin (T + 2) × Fin (rotSched d).nZ → F2) (o₀ : Unit → F2),
      ∀ {w : Finset (Mech (RQ d) (rotSched d).nX (rotSched d).nZ 4 T) → ℝ} {p : ℝ},
        IsLocalStochastic w (fun _ => p) →
        0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
        tvDist (mixedDecodedOutLaw (circ (rotSched d) T) (detectors (rotSched d) T (zrow d 0))
            (faultModel (rotSched d) T) (memDem (rotSched d) T (zrow d 0)).minWeightDecoder d₀
            (Matrix.vecMulVec (cssZeroState (inputCSS (S := rotSched d) (T := T) ⊥))
              (star (cssZeroState (inputCSS (S := rotSched d) (T := T) ⊥)))) w)
            (liftIdeal (delta o₀)) ≤
          (Fintype.card (Mech (RQ d) (rotSched d).nX (rotSched d).nZ 4 T) : ℝ) /
              (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
            (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
            (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) :=
  rotated_memory_decoded_tv_le d T hd (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving

/-- The number of fault mechanisms of the `d`-round rotated memory circuit is cubic in `d`. -/
theorem card_mech_rot_le (d : ℕ) :
    (Fintype.card (Mech (RQ d) (rotSched d).nX (rotSched d).nZ 4 d) : ℝ) ≤
      140 * ((d : ℝ) + 1) ^ 3 := by
  have h : Fintype.card (Mech (RQ d) (rotSched d).nX (rotSched d).nZ 4 d) =
      (d + 1) * (3 * (d * d) + 16 * 4 * ((d + 1) * (d + 1)) + 16 * 4 * ((d + 1) * (d + 1)) +
        3 * ((d + 1) * (d + 1)) + 4 * ((d + 1) * (d + 1))) + d * d := by
    refine (card_mech (S := rotSched d) (T := d)).trans ?_
    simp only [RotRect.rectSched, Fintype.card_prod, Fintype.card_fin]
  have hn : Fintype.card (Mech (RQ d) (rotSched d).nX (rotSched d).nZ 4 d) ≤
      140 * (d + 1) ^ 3 := by
    rw [h]
    have : d * d ≤ (d + 1) * (d + 1) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  exact_mod_cast hn

/-- **The asymptotic tail bound**: below threshold, the cluster bound with at most `K (d + 1)^3`
fault mechanisms tends to zero with the distance. -/
theorem eventually_cubic_bound_le' {K : ℝ} (hK : 0 ≤ K) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, 1 ≤ d ∧ ∀ N : ℝ, N ≤ K * ((d : ℝ) + 1) ^ 3 →
      N / (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
          (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
          (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ≤ ε := by
  have hΔ : (0 : ℝ) < memDelta 4 4 4 := by rw [memDelta_four]; norm_num
  have hA : 0 < 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) := by positivity
  have hE : 0 < Real.exp 1 * (memDelta 4 4 4 : ℝ) := by positivity
  set r := 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p with hr
  have hr0 : 0 ≤ r := by positivity
  have hs : Real.sqrt p < (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ))⁻¹ := by
    have := Real.sqrt_lt_sqrt hp0 hp
    rwa [Real.sqrt_inv, Real.sqrt_sq hA.le] at this
  have hr1 : r < 1 := by
    calc r < 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ))⁻¹ :=
          mul_lt_mul_of_pos_left hs hA
      _ = 1 := mul_inv_cancel₀ hA.ne'
  have h1r : 0 < 1 - r := by linarith
  have hlim := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3
    (by rw [abs_of_nonneg hr0]; exact hr1)
  set δ := ε * (1 - r) * (Real.exp 1 * (memDelta 4 4 4 : ℝ)) / (8 * K + 1) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨D, hD⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hlim).2 δ hδ)
  refine ⟨max D 1, fun d hd => ⟨by omega, fun N hc => ?_⟩⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd3 : ((d : ℝ) + 1) ^ 3 ≤ 8 * (d : ℝ) ^ 3 :=
    calc ((d : ℝ) + 1) ^ 3 ≤ (2 * (d : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = 8 * (d : ℝ) ^ 3 := by ring
  have hf : (d : ℝ) ^ 3 * r ^ d < δ := hD d (le_of_max_le_left hd)
  rw [div_le_iff₀ h1r, div_mul_eq_mul_div, div_le_iff₀ hE]
  have hd0 : 0 ≤ (d : ℝ) ^ 3 * r ^ d := by positivity
  calc N * r ^ d
      ≤ (8 * K + 1) * (d : ℝ) ^ 3 * r ^ d :=
        mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hr0 d)
    _ = (8 * K + 1) * ((d : ℝ) ^ 3 * r ^ d) := by ring
    _ ≤ (8 * K + 1) * δ := mul_le_mul_of_nonneg_left hf.le (by positivity)
    _ = ε * (1 - r) * (Real.exp 1 * (memDelta 4 4 4 : ℝ)) := by
        rw [hδdef]; field_simp

/-- **The asymptotic tail bound** with `140` mechanisms per cubic unit. -/
theorem eventually_cubic_bound_le {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, 1 ≤ d ∧ ∀ N : ℝ, N ≤ 140 * ((d : ℝ) + 1) ^ 3 →
      N / (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
          (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
          (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ≤ ε :=
  eventually_cubic_bound_le' (by norm_num) hp0 hp hε

/-- **The threshold theorem for the rotated surface-code memory.** For every physical error rate
`p` below the threshold `(2 e Δ)⁻²` (`Δ = memDelta 4 4 4`) and every `ε > 0`, there is a distance
beyond which the `d`-round circuit-level memory experiment on the rotated surface code of distance
`d`, decoded by minimum-weight decoding, outputs the ideal logical outcome up to total-variation
error `ε`, under every local stochastic circuit noise of strength `p`. -/
theorem rotated_memory_threshold {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ (d₀ : Fin (d + 2) × Fin (rotSched d).nZ → F2) (o₀ : Unit → F2),
      ∀ {w : Finset (Mech (RQ d) (rotSched d).nX (rotSched d).nZ 4 d) → ℝ},
        IsLocalStochastic w (fun _ => p) →
        tvDist (mixedDecodedOutLaw (circ (rotSched d) d) (detectors (rotSched d) d (zrow d 0))
            (faultModel (rotSched d) d) (memDem (rotSched d) d (zrow d 0)).minWeightDecoder d₀
            (Matrix.vecMulVec (cssZeroState (inputCSS (S := rotSched d) (T := d) ⊥))
              (star (cssZeroState (inputCSS (S := rotSched d) (T := d) ⊥)))) w)
            (liftIdeal (delta o₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := eventually_cubic_bound_le hp0 hp hε
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨hd1, hN⟩ := hD d hd
  obtain ⟨d₀, o₀, h⟩ := rotated_memory_minWeight_tv_le d d hd1
  exact ⟨d₀, o₀, fun hw => (h hw hp0 hp).trans (hN _ (card_mech_rot_le d))⟩

end RotatedMemory
