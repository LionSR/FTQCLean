/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.RandomStart
import FTQCLean.FT.CircuitMemory.RotRect

/-!
# Circuit-level lattice surgery: the `Z ⊗ Z` merge of two rotated surface-code patches

Two distance-`d` rotated surface-code patches, on the data rows `0, …, d - 1` and
`d + 1, …, 2d` of a `(2d + 1) × d` grid, are merged across the *seam* row `d` into the rectangular
rotated surface code `rectSched (2d + 1) d` (`FT/CircuitMemory/RotRect.lean`). The seam qubits
start in `|+⟩`, so the `Z`-checks on the two plaquette rows `d` and `d + 1` touching the seam
(`mergeB`) start with random outcomes; their product is the logical `Z ⊗ Z` of the two patches,
`zZZ = zrow (d - 1) + zrow (d + 1)`, which is what the merge measures.

We run `T + 1` rounds of syndrome extraction on the merged patch and read out all data qubits in
the `Z` basis. The detectors are the changes of the `Z`-check outcomes, without the first outcomes
of the random checks (`CSSExtraction.detectorsR`), and the observable is the readout of `zZZ`.
Whenever the `Z`-checks off the seam and `zZZ` have deterministic values on the input state (for
instance: the two patches in any `Z ⊗ Z` eigenstate of their codes, the seam in `|+⟩`), the
decoded outcome is the ideal one up to the cluster bound with the **full distance `d`**: the
logical representatives `zrow i + zrow (2d - i)` (`i < d`) are disjoint, avoid the random checks
and are hook-safe for the row-by-row order of the `X`-checks.

## Main results

* `CircuitSurgery.surgery_decoded_tv_le`: **the circuit-level bound for the `Z ⊗ Z` merge** from
  every input on which the old checks and `Z ⊗ Z` are deterministic.
* `CircuitSurgery.surgery_seam_minWeight_tv_le`: the merge of the two patches in `|0…0⟩` with the
  seam in `|+⟩`, decoded by minimum weight.
* `CircuitSurgery.surgery_threshold`: **the threshold theorem for the `Z ⊗ Z` merge**: below
  threshold, `d` rounds of the merge succeed up to any `ε > 0` for large `d`.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction RotRect

namespace CSSExtraction

variable {V : Type} {S : Sched V}

theorem zAt_add (z z' : V → F2) (o : Option V) : zAt (z + z') o = zAt z o + zAt z' o := by
  cases o <;> simp [zAt]

/-- The flip of a logical operator by a hook fault is additive in the operator. -/
theorem hookFlip_add (z z' : V → F2) (a : Fin S.nX) (k : Fin S.W) (u v : F2) :
    hookFlip S (z + z') a k u v = hookFlip S z a k u v + hookFlip S z' a k u v := by
  simp only [hookFlip, zAt_add, ite_add_zero, Finset.sum_add_distrib]
  ring

end CSSExtraction

namespace CircuitSurgery

variable {d : ℕ}

/-- The `Z`-checks of the merged patch touching the seam row `d`: they start random. -/
def mergeB (d : ℕ) : Finset (Fin (rectSched (2 * d + 1) d).nZ) :=
  univ.filter fun b => (coordR b).1.val = d ∨ (coordR b).1.val = d + 1

/-- The `X`-stabilizer space of the input of `surgery_seam_minWeight_tv_le`: the vectors on the
seam. The input state has the seam qubits in `|+⟩` and all other data qubits in `|0⟩`. -/
def seamCode (d : ℕ) : LinearCode F2 (RQ (2 * d + 1) d) where
  carrier := {x | ∀ q : RQ (2 * d + 1) d, q.1.val ≠ d → x q = 0}
  add_mem' := by
    intro x y hx hy q hq
    simp [hx q hq, hy q hq]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro c x hx q hq
    simp [hx q hq]

/-- The logical `Z ⊗ Z` of the two patches, measured by the merge. -/
def zZZ (d : ℕ) : RQ (2 * d + 1) d → F2 :=
  zrow (2 * d + 1) d (d - 1) + zrow (2 * d + 1) d (d + 1)

/-- The `i`-th representative of `Z ⊗ Z`. -/
def zS (d : ℕ) (i : Fin d) : RQ (2 * d + 1) d → F2 :=
  zrow (2 * d + 1) d i.val + zrow (2 * d + 1) d (2 * d - i.val)

/-- The coefficients of `zS i` in terms of `zZZ` and the `Z`-checks. -/
def lamS (d : ℕ) (i : Fin d) (b : Fin (rectSched (2 * d + 1) d).nZ) : F2 :=
  lamR (2 * d + 1) d i.val b + lamR (2 * d + 1) d (d - 1) b + lamR (2 * d + 1) d (2 * d - i.val) b +
    lamR (2 * d + 1) d (d + 1) b

/-- Vectors vanishing on the seam are orthogonal to the seam code. -/
theorem mem_dual_seamCode {v : RQ (2 * d + 1) d → F2}
    (hv : ∀ q : RQ (2 * d + 1) d, q.1.val = d → v q = 0) : v ∈ (seamCode d).dual := by
  refine LinearCode.mem_dual.2 fun x hx => ?_
  rw [dotProduct]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases h : q.1.val = d
  · rw [hv q h, mul_zero]
  · rw [hx q h, zero_mul]

/-- The `Z`-checks off the seam vanish on the seam. -/
theorem hZ_seam {b : Fin (rectSched (2 * d + 1) d).nZ} (hb : b ∉ mergeB d)
    (q : RQ (2 * d + 1) d) (hq : q.1.val = d) : (rectSched (2 * d + 1) d).hZ b q = 0 := by
  simp only [mergeB, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  obtain ⟨x, y⟩ := q
  have hx : x.val = d := hq
  have hb' : b = finProdFinEquiv (coordR b) := (finProdFinEquiv.apply_symm_apply b).symm
  rw [hb', hZ_apply]
  exact ite_eq_right (fun h => by omega)

theorem zZZ_seam (hd : 1 ≤ d) (q : RQ (2 * d + 1) d) (hq : q.1.val = d) : zZZ d q = 0 := by
  simp only [zZZ, zrow, Pi.add_apply]
  rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega), add_zero]

theorem hX_dotProduct_zZZ (a : Fin (rectSched (2 * d + 1) d).nX) :
    (rectSched (2 * d + 1) d).hX a ⬝ᵥ zZZ d = 0 := by
  rw [zZZ, dotProduct_add, hX_dotProduct_zrow, hX_dotProduct_zrow, add_zero]

theorem zrow_add_zrow {R C : ℕ} (i k : ℕ) (hi : i < R) (hk : k < R) :
    zrow R C i + zrow R C k = ∑ b, (lamR R C i b + lamR R C k b) • (rectSched R C).hZ b := by
  rw [zrow_eq i hi, zrow_eq k hk, add_add_add_comm, F2.vec_add_self, zero_add, ← sum_add_distrib]
  simp only [add_smul]

/-- **The representatives of `Z ⊗ Z`.** -/
theorem zS_eq (hd : 1 ≤ d) (i : Fin d) :
    zS d i = zZZ d + ∑ b, lamS d i b • (rectSched (2 * d + 1) d).hZ b := by
  have := i.isLt
  have key : ∀ a b c e : F2, a + c = b + e + (a + b + c + e) := by decide
  rw [zS, zZZ, zrow_add_zrow _ _ (by omega) (by omega), zrow_add_zrow _ _ (by omega) (by omega),
    ← sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← add_smul, lamS, key]

/-- The representatives avoid the random checks. -/
theorem lamS_mergeB (i : Fin d) {b : Fin (rectSched (2 * d + 1) d).nZ} (hb : b ∈ mergeB d) :
    lamS d i b = 0 := by
  simp only [mergeB, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  have := i.isLt
  simp only [lamS, lamR]
  split_ifs <;> first | omega | rfl

/-- The representatives are disjoint. -/
theorem zS_disj (q : RQ (2 * d + 1) d) (i j : Fin d) (hi : zS d i q ≠ 0) (hj : zS d j q ≠ 0) :
    i = j := by
  have := i.isLt
  have := j.isLt
  simp only [zS, zrow, Pi.add_apply] at hi hj
  apply Fin.ext
  split_ifs at hi hj <;> first | omega | exact absurd rfl hi | exact absurd rfl hj

/-- The representatives are hook-safe. -/
theorem zS_hook (a : Fin (rectSched (2 * d + 1) d).nX) (k : Fin (rectSched (2 * d + 1) d).W)
    (u v : F2) (i j : Fin d) (hi : hookFlip (rectSched (2 * d + 1) d) (zS d i) a k u v ≠ 0)
    (hj : hookFlip (rectSched (2 * d + 1) d) (zS d j) a k u v ≠ 0) : i = j := by
  obtain ⟨ρ, hρ⟩ := exists_hook_row a k
  have key : ∀ m : Fin d, hookFlip (rectSched (2 * d + 1) d) (zS d m) a k u v ≠ 0 →
      m.val = ρ ∨ 2 * d - m.val = ρ := by
    intro m hm
    rw [zS, hookFlip_add] at hm
    by_cases h1 : hookFlip (rectSched (2 * d + 1) d) (zrow (2 * d + 1) d m.val) a k u v = 0
    · rw [h1, zero_add] at hm
      exact Or.inr (hρ u v _ hm)
    · exact Or.inl (hρ u v _ h1)
  have := i.isLt
  have := j.isLt
  have := key i hi
  have := key j hj
  apply Fin.ext
  omega

/-- **The circuit-level threshold bound for the lattice-surgery `Z ⊗ Z` merge.** Two
distance-`d` rotated surface-code patches are merged across a seam row of `d` fresh qubits into
the `(2d + 1) × d` rotated surface code, which is measured for `T + 1` rounds (the `CNOT`s of
every `X`-check ordered row by row) and read out transversally; the observable is the logical
`Z ⊗ Z` of the patches. From every input state on which the old `Z`-checks and `Z ⊗ Z` are
deterministic, under local stochastic circuit noise of strength `p < (2 e Δ)⁻²`,
`Δ = memDelta 4 4 4`, every cluster-halving decoder of the circuit-level detector error model
outputs the ideal outcome up to total-variation error
`|Mech| / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`. -/
theorem surgery_decoded_tv_le (d T : ℕ) (hd : 1 ≤ d) (A : LinearCode F2 (RQ (2 * d + 1) d))
    (hZA : ∀ b ∉ mergeB d, (rectSched (2 * d + 1) d).hZ b ∈ A.dual) (hzLA : zZZ d ∈ A.dual)
    {dec : Decoder (memDemR (rectSched (2 * d + 1) d) T (zZZ d) (mergeB d))}
    (hdec : dec.IsClusterHalving) :
    ∃ (d₀ : Fin (T + 2) × Fin (rectSched (2 * d + 1) d).nZ → F2) (o₀ : Unit → F2),
      ∀ {ψ : (Qb (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d) T → F2) → ℂ},
        ψ ∈ (stateCode (S := rectSched (2 * d + 1) d) (T := T) A).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
            (rectSched (2 * d + 1) d).nZ 4 T) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circ (rectSched (2 * d + 1) d) T)
              (detectorsR (rectSched (2 * d + 1) d) T (zZZ d) (mergeB d))
              (faultModel (rectSched (2 * d + 1) d) T) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) w) (liftIdeal (PostSelect.dirac o₀)) ≤
            (Fintype.card (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
                (rectSched (2 * d + 1) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) :=
  memoryR_decoded_tv_le_hook A (zZZ d) (mergeB d) horth hZA hX_dotProduct_zZZ hzLA card_sX_le
    card_sZ_le hd (zS d) (lamS d) (zS_eq hd) (fun i _ hb => lamS_mergeB i hb) zS_disj zS_hook hdec

/-- The seam input: the patches in `|0…0⟩`, the seam in `|+⟩`. -/
noncomputable abbrev seamState (d T : ℕ) :
    (Qb (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d) T → F2) → ℂ :=
  cssZeroState (inputCSS (S := rectSched (2 * d + 1) d) (T := T) (seamCode d))

/-- **The lattice-surgery merge from the seam input with minimum-weight decoding**: the two
patches start in `|0…0⟩` (both encode `|0⟩` after the first round), the seam in `|+⟩`. -/
theorem surgery_seam_minWeight_tv_le (d T : ℕ) (hd : 1 ≤ d) :
    ∃ (d₀ : Fin (T + 2) × Fin (rectSched (2 * d + 1) d).nZ → F2) (o₀ : Unit → F2),
      ∀ {w : Finset (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
          (rectSched (2 * d + 1) d).nZ 4 T) → ℝ} {p : ℝ},
        IsLocalStochastic w (fun _ => p) →
        0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
        statDist (mixedDecodedOutLaw (circ (rectSched (2 * d + 1) d) T)
            (detectorsR (rectSched (2 * d + 1) d) T (zZZ d) (mergeB d))
            (faultModel (rectSched (2 * d + 1) d) T)
            (memDemR (rectSched (2 * d + 1) d) T (zZZ d) (mergeB d)).minWeightDecoder d₀
            (Matrix.vecMulVec (seamState d T) (star (seamState d T))) w)
            (liftIdeal (PostSelect.dirac o₀)) ≤
          (Fintype.card (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
              (rectSched (2 * d + 1) d).nZ 4 T) : ℝ) /
              (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
            (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
            (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  obtain ⟨d₀, o₀, h⟩ := surgery_decoded_tv_le d T hd (seamCode d)
    (fun b hb => mem_dual_seamCode (hZ_seam hb)) (mem_dual_seamCode (zZZ_seam hd))
    (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving
  exact ⟨d₀, o₀, fun hw hp hpt =>
    h (cssZeroState_mem_zeroCodeSpace _) (cssZeroState_norm _) hw hp hpt⟩

/-- The number of fault mechanisms of `d + 1` rounds of the merged patch is cubic in `d`. -/
theorem card_mech_surgery_le (d : ℕ) :
    (Fintype.card (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
      (rectSched (2 * d + 1) d).nZ 4 d) : ℝ) ≤ 280 * ((d : ℝ) + 1) ^ 3 := by
  have h : Fintype.card (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
      (rectSched (2 * d + 1) d).nZ 4 d) =
      (d + 1) * (3 * ((2 * d + 1) * d) + 16 * 4 * ((2 * d + 1 + 1) * (d + 1)) +
        16 * 4 * ((2 * d + 1 + 1) * (d + 1)) + 3 * ((2 * d + 1 + 1) * (d + 1)) +
        4 * ((2 * d + 1 + 1) * (d + 1))) + (2 * d + 1) * d := by
    refine (card_mech (S := rectSched (2 * d + 1) d) (T := d)).trans ?_
    simp only [rectSched, Fintype.card_prod, Fintype.card_fin]
  have hn : Fintype.card (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
      (rectSched (2 * d + 1) d).nZ 4 d) ≤ 280 * (d + 1) ^ 3 := by
    rw [h]
    have h1 : (2 * d + 1) * d ≤ 2 * ((d + 1) * (d + 1)) := by nlinarith
    have h2 : (2 * d + 1) * d ≤ 2 * ((d + 1) * (d + 1) * (d + 1)) := by nlinarith
    nlinarith
  exact_mod_cast hn

/-- **The threshold theorem for the lattice-surgery `Z ⊗ Z` merge.** For every physical error
rate `p` below the threshold `(2 e Δ)⁻²` and every `ε > 0`, there is a distance beyond which the
`Z ⊗ Z` merge of two distance-`d` rotated surface-code patches (from the seam input) with `d + 1`
rounds of syndrome extraction, decoded by minimum weight, outputs the ideal outcome up to
total-variation error `ε` under every local stochastic circuit noise of strength `p`. -/
theorem surgery_threshold {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ (d₀ : Fin (d + 2) × Fin (rectSched (2 * d + 1) d).nZ → F2) (o₀ : Unit → F2),
        ∀ {w : Finset (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
            (rectSched (2 * d + 1) d).nZ 4 d) → ℝ},
          IsLocalStochastic w (fun _ => p) →
          statDist (mixedDecodedOutLaw (circ (rectSched (2 * d + 1) d) d)
              (detectorsR (rectSched (2 * d + 1) d) d (zZZ d) (mergeB d))
              (faultModel (rectSched (2 * d + 1) d) d)
              (memDemR (rectSched (2 * d + 1) d) d (zZZ d) (mergeB d)).minWeightDecoder d₀
              (Matrix.vecMulVec (seamState d d) (star (seamState d d))) w)
              (liftIdeal (PostSelect.dirac o₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := RotatedMemory.eventually_cubic_bound_le' (K := 280) (by norm_num) hp0 hp hε
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨hd1, hN⟩ := hD d hd
  obtain ⟨d₀, o₀, h⟩ := surgery_seam_minWeight_tv_le d d hd1
  exact ⟨d₀, o₀, fun hw => (h hw hp0 hp).trans (hN _ (card_mech_surgery_le d))⟩

end CircuitSurgery
