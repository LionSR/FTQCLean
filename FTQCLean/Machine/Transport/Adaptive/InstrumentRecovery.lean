/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Adaptive.InstrumentTime
import FTQCLean.Machine.Transport.CodeTests.ScoreFrame

/-!
# Early recovery, including coherent errors and wrong checks

The output is tested after any Pauli correction selected from the
record. The projector is tensored with identity on the reference.
For physical errors either a global Pauli volume or a local cost
per error can be used. For errors in the reported checks no geometric
information about the checks is needed.
-/

open Matrix Real Pauli
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise.InstrumentTree

variable {A Ω δ I J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  [Fintype I] {params : Params} {c : Conf A} {κ : JointLaw A}
  {r β d u v e L : ℕ} {p : InstrumentTree A Ω} {X : Matrix (A → F2) I ℂ}
  {C : StabCode δ} {G : J → Pauli δ} {b η Z T₂ : ℝ}

/-- A reference-blind projector test after classical frame correction. -/
noncomputable def projection (f : Ω → δ ↪ A)
    (F : ∀ ω, Outside (f ω) → Pauli δ) (Q : ∀ ω, Outside (f ω) → QCode (δ → F2))
    (y : Result f I) : ℝ :=
  ‖(Q y.out y.bits).projMatrix * (toMatrix (F y.out y.bits) * y.amplitude)‖ ^ 2

/-- Lifting any pointwise estimate to joint mass on the complete
adaptive experiment, including reference and unobserved outcomes. -/
theorem Valid.projection_le (hv : Valid params r u (fun t => v * t ^ e) c p)
    (hτ : 0 < T₂) (hκ : κ.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hX : Seed β X) (hx : X ≠ 0) (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d)
    (hη : 0 ≤ η) (hZ : Z * (r * log 2) ≤ C.numLogical * η) (hZ' : 0 < Z)
    (f : Ω → δ ↪ A) (F : ∀ ω, Outside (f ω) → Pauli δ)
    (Q : ∀ ω, Outside (f ω) → QCode (δ → F2)) (hb : 0 < b)
    (hQ : ∀ ω a z, RankScore C z η (b⁻¹ * projectionScore (Q ω a) z))
    (hcap : 2304 * (Feedback.transportRange params (coherentLength u v e T₂)) ^ 2 *
      L ^ 2 * Fintype.card A * Fintype.card δ ≤ Z ^ 2 * d) :
    let n : ℝ := Fintype.card δ
    exp (Z * d / (16 * n) * log 2) * byPulse κ params f (projection f F Q) L p c X ≤
      2 ^ β * b * (1 + Fintype.card A * Z * d / (12 * n)) := by
  intro n
  rw [← div_inv_eq_mul ((2 : ℝ) ^ β)]
  refine hv.byPulse_le hτ hκ hu he hp hsep hX hx hr hd hd' hη hZ hZ'
    (by positivity) ?_ hcap
  intro ω a
  exact (MatrixScore.project (I := I) (by positivity) (hQ ω a)).pauli (F ω a)

/-- The full rate exponent, paying the four-letter Hamming ball.
For `a = 0` the factor equals one. -/
theorem Valid.repair_volume (hv : Valid params r u (fun t => v * t ^ e) c p)
    (hτ : 0 < T₂) (hκ : κ.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hX : Seed β X) (hx : X ≠ 0) (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d)
    (hk : 0 < C.numLogical) (hG : C.IsGeneratedBy G)
    (f : Ω → δ ↪ A) (F : ∀ ω, Outside (f ω) → Pauli δ)
    (hcap : 2304 * (Feedback.transportRange params (coherentLength u v e T₂)) ^ 2 *
      L ^ 2 * Fintype.card A * Fintype.card δ ≤ (C.numLogical / (r : ℝ)) ^ 2 * d) :
    let n : ℝ := Fintype.card δ
    let Z := C.numLogical / (r : ℝ)
    ∀ a : ℕ, exp (Z * d / (16 * n) * log 2) *
      byPulse κ params f (projection f F (fun _ _ => C.errorSpace a)) L p c X ≤
      2 ^ β * hammingBallCard 4 (Fintype.card δ) a *
        (1 + Fintype.card A * Z * d / (12 * n)) := by
  intro n Z a
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hZ : Z * (r * log 2) ≤ C.numLogical * log 2 := by
    unfold Z
    field_simp
    exact le_rfl
  exact hv.projection_le hτ hκ hu he hp hsep hX hx hr hd hd' (log_nonneg (by norm_num))
    hZ (by unfold Z; positivity) f F _ (Nat.cast_pos.mpr (hammingBallCard_pos ..))
    (fun _ _ z => RankScore.volume hG z a) hcap

/-- **Two discounts for early recovery.** Allow any coherent linear
combination of physical errors of weight at most `a`, or any coherent
combination of syndrome eigenspaces with at most `b` disagreements.
Only the first estimate needs a check-weight bound. -/
theorem Valid.tolerant [Fintype J] [DecidableEq J]
    (hv : Valid params r u (fun t => v * t ^ e) c p)
    (hτ : 0 < T₂) (hκ : κ.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hX : Seed β X) (hx : X ≠ 0) (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d)
    (hk : 0 < C.numLogical) (hG : C.IsGeneratedBy G)
    (f : Ω → δ ↪ A) (F : ∀ ω, Outside (f ω) → Pauli δ)
    (hcap : 2304 * (Feedback.transportRange params (coherentLength u v e T₂)) ^ 2 *
      L ^ 2 * Fintype.card A * Fintype.card δ ≤ (C.numLogical / (2 * (r : ℝ))) ^ 2 * d) :
    let n : ℝ := Fintype.card δ
    let Z := C.numLogical / (2 * (r : ℝ))
    let m := exp (Z * d / (16 * n) * log 2)
    let B := 1 + Fintype.card A * Z * d / (12 * n)
    (∀ w : ℕ, (∀ j, (G j).support.card ≤ w) → 0 < w → ∀ a : ℕ,
      m * byPulse κ params f (projection f F (fun _ _ => C.errorSpace a)) L p c X ≤
        2 ^ β * (24 * (w : ℝ)) ^ a * B) ∧
    ∀ (s : ∀ ω, Outside (f ω) → J → F2) (b : ℕ),
      m * byPulse κ params f (projection f F
        (fun ω a => syndromeBand G (energyWindow (s ω a) b))) L p c X ≤
          2 ^ β * 8 ^ b * B := by
  intro n Z m B
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hl : 0 ≤ log 2 / 2 := by linarith [log_two_gt_d9]
  have hZ : Z * (r * log 2) ≤ C.numLogical * (log 2 / 2) := Trial.half_demand hr _
  have hZ' : 0 < Z := by unfold Z; positivity
  constructor
  · intro w hw hw' a
    exact hv.projection_le hτ hκ hu he hp hsep hX hx hr hd hd' hl hZ hZ' f F _
      (by positivity) (fun _ _ z => RankScore.sparse hG hw hw' z a) hcap
  intro s b
  exact hv.projection_le hτ hκ hu he hp hsep hX hx hr hd hd' hl hZ hZ' f F _
    (by positivity) (fun ω a z => RankScore.checks hG z (s ω a) b) hcap

end AtomArray.Transport.PhaseNoise.InstrumentTree
