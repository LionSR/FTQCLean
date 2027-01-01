/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Timing.SparseReadout
import FTQCLean.Machine.Transport.Adaptive.InstrumentRecovery
import FTQCLean.Machine.Transport.Adaptive.ProtocolLaw

/-!
# Recovery under joint data and syndrome faults

One projector accepts all coherent combinations of the allowed
faults. The classical report and the Pauli correction can depend on
every observed outcome. The two fault budgets may both be extensive.
-/

open Matrix Real Pauli
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise

open InstrumentTree

variable {A Ω δ I J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  [Fintype I] [Fintype J] [DecidableEq J]
  {params : Params} {c : Conf A} {κ : JointLaw A} {r β d u v e L w : ℕ}
  {p : InstrumentTree A Ω} {X : Matrix (A → F2) I ℂ}
  {C : StabCode δ} {G : J → Pauli δ} {q x y T₂ : ℝ}

/-- **Two independent discounts on one coherent test.** The full
logical demand `q = k` applies at zero error. To accept both types,
one may choose `q = k/2`, `x = 1/(36(w+1))`, `y = 1/12`, or tune
the discounts to an asymmetric noise model. -/
theorem InstrumentTree.Valid.faults (hv : Valid params r u (fun t => v * t ^ e) c p)
    (hτ : 0 < T₂) (hκ : κ.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hX : Seed β X) (hx : X ≠ 0)
    (f : Ω → δ ↪ A) (F : ∀ ω, Outside (f ω) → Pauli δ)
    (s : ∀ ω, Outside (f ω) → J → F2) (a b : ℕ)
    (hdx : 0 ≤ x) (hdy : 0 ≤ y) (hq : 0 < q)
    (hprice : q * log 2 ≤ C.numLogical * (log 2 - 6 * (w + 1 : ℕ) * x - 2 * y))
    (hcap : 2304 * checkRange params (coherentLength u v e T₂) r w ^ 2 *
      Fintype.card A * L ^ 2 * ((Fintype.card δ / d : ℕ) : ℝ) ≤ q ^ 2) :
    exp (q / (16 * (max r w : ℕ)) * log 2) *
      byPulse κ params f (projection f F
        (fun ω i => syndromeBand G (faultWindow G (s ω i) a b))) L p c X *
        (x ^ a * y ^ b) ≤ 2 ^ β := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  let η := log 2 - 6 * (w + 1 : ℕ) * x - 2 * y
  have hη : 0 < η :=
    pos_of_mul_pos_right ((mul_pos hq hlog).trans_le hprice) (by positivity)
  have hx' : x ≤ 1 ∧ y ≤ 1 := by
    have hl := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    unfold η at hη
    push_cast at hη
    constructor <;> linarith only [hη, hl, hdx, hdy, mul_nonneg (Nat.cast_nonneg (α := ℝ) w) hdx]
  by_cases h : 0 < x ^ a * y ^ b
  · rw [← le_div_iff₀ h]
    refine hv.rate hτ hκ hu he hp hsep hr hd hd' hG hw hw' hX hx hη.le hq hprice h
      (fun ω i => ?_) hcap
    exact (MatrixScore.project (I := I) h (fun z =>
      RankScore.faults hG hw z (s ω i) a b hdx hx'.1 hdy hx'.2
        (by unfold η; linarith))).pauli (F ω i)
  rw [le_antisymm (not_lt.mp h) (by positivity), mul_zero]
  positivity

/-- **Early recovery for an ordinary dephasing experiment.** Neither
noise flags nor a hidden Kraus index are available to the controller.
There is one factor of `12` per wrong check and `36(w+1)` per data
error. No bound on the column weight of the checks is required. -/
theorem Protocol.joint_recovery (p : Protocol params Ω r u (fun t => v * t ^ e) c)
    (hτ : 0 < T₂) (hκ : κ.OnMovers T₂) (hu : 0 < u) (he' : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hX : Seed β X) (hx : X ≠ 0)
    (f : Ω → δ ↪ A) (F : ∀ ω, Outside (f ω) → Pauli δ)
    (s : ∀ ω, Outside (f ω) → J → F2) (a b : ℕ)
    (hk : 0 < C.numLogical)
    (hcap : 9216 * checkRange params (coherentLength u v e T₂) r w ^ 2 *
      Fintype.card A * L ^ 2 * ((Fintype.card δ / d : ℕ) : ℝ) ≤ (C.numLogical : ℝ) ^ 2) :
    exp (C.numLogical / (32 * (max r w : ℕ) : ℝ) * log 2) *
      p.byPulse κ f (projection f F
        (fun ω i => syndromeBand G (faultWindow G (s ω i) a b))) L X ≤
      2 ^ β * ((36 * (w + 1 : ℕ) : ℝ) ^ a * 12 ^ b) := by
  let x := (36 * (w + 1 : ℕ) : ℝ)⁻¹
  have hx₀ : 0 < x := by unfold x; positivity
  have he : 6 * (w + 1 : ℕ) * x = 1 / 6 := by
    unfold x
    field_simp
    norm_num
  have hs : (C.numLogical : ℝ) / 2 * log 2 ≤
      C.numLogical * (log 2 - 6 * (w + 1 : ℕ) * x - 2 * (12 : ℝ)⁻¹) := by
    rw [he, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (by positivity)
  rw [p.byPulse_eq κ (fun ω i =>
    (Matrix.BornTest.frobenius.pre (syndromeBand G (faultWindow G (s ω i) a b)).projMatrix).pre
      (toMatrix (F ω i)))]
  have hh := p.valid.faults (L := L) hτ hκ hu he' hp hsep hr hd hd' hG hw hw'
    hX hx f F s a b hx₀.le (by positivity) (by positivity) hs (by linarith only [hcap])
  unfold x at hh
  rw [inv_pow, inv_pow, ← mul_inv, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
    show (C.numLogical : ℝ) / 2 / (16 * (max r w : ℕ) : ℝ) =
      C.numLogical / (32 * (max r w : ℕ) : ℝ) by ring] at hh
  exact hh

end AtomArray.Transport.PhaseNoise
