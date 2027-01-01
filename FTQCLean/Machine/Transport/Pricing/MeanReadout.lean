/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Pricing.MeanJoint
import FTQCLean.Machine.Transport.Timing.SparseReadout

/-!
# Mean gate and pulse cost of framed syndrome extraction

The two resources are measured on the same set of successful runs.
One term is independent of the workspace size. The other exploits
both actual matching sizes and pulse parallelism. Neither assumes a
fixed final placement, a deadline, or a lower bound on the score.
-/

open Matrix Real
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise

open Feedback InstrumentTree

variable {A Ω δ I J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ] [Fintype I]
  {params : Params} {c : Conf A} {κ : JointLaw A} {r β d u v e w : ℕ}
  {f : Ω → δ ↪ A} {X : Matrix (A → F2) I ℂ} {T : Result f I → ℝ}
  {C : StabCode δ} {G : J → Pauli δ} {η Z x m T₂ : ℝ} {g : List (Op A) → ℝ}
  {B L : List (Op A) → ℝ} {q : ℝ}

/-- Count every endpoint and every charged matching pulse. -/
theorem Resources.active (params : Params) (c : Conf A) :
    Resources params c (fun σ => 2 * ((σ.map czCount).sum : ℝ))
      (fun σ => ((σ.map pulsing).sum : ℝ)) :=
  fun _ _ _ => ⟨le_rfl, le_rfl⟩

/-- If only pulse counts are available, charge all atoms once per
pulse, including idle sites. -/
theorem Resources.capacity (params : Params) (c : Conf A) :
    Resources params c (fun σ => Fintype.card A * ((σ.map pulsing).sum : ℝ))
      (fun σ => ((σ.map pulsing).sum : ℝ)) := by
  intro σ tr h
  dsimp only
  exact ⟨by exact_mod_cast gate_count_le_pulses h, le_rfl⟩

/-- Logical demand payable by mean endpoint count `B` and mean pulse
count `L`. The first estimate uses a uniform mesh and the second
charges the adaptive choice of locations. -/
noncomputable def meanDemand (params : Params) (D : ℝ) (r w n d : ℕ) (B L : ℝ) : ℝ :=
  min (4 * r * transportRange params D * B / Nat.sqrt (d - 1))
    (√(576 * checkRange params D r w ^ 2 * B * L * ((n / d : ℕ) : ℝ)))

/-- **One success exponent for both costs.** The term in the minimum
can be chosen after taking the two conditional means. -/
theorem Protocol.mean_rate (p : Protocol params Ω r u (fun t => v * t ^ e) c)
    (hτ : 0 < T₂) (hκ : κ.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hX : Seed β X) (hx : X ≠ 0) (hη : 0 ≤ η)
    (hebit : q * log 2 ≤ C.numLogical * η) (hdisc : 0 < x)
    (hT : ∀ ω i, MatrixScore C η x (fun Y => T ⟨ω, i, Y⟩))
    (ht : ∀ ω i, BornTest (fun Y => T ⟨ω, i, Y⟩)) (hres : Resources params c B L) :
    let D := coherentLength u v e T₂
    let z := meanDemand params D r w (Fintype.card δ) d
      (p.givenPass κ f T X B) (p.givenPass κ f T X L)
    exp ((q - z) / (8 * (max r w : ℕ)) * log 2) * p.score κ f T X ≤ 2 ^ β / x := by
  intro D
  let m := (4 : ℝ) * (max r w : ℕ) / r
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hw₂ : 0 < ((max r w : ℕ) : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hr (le_max_left _ _))
  obtain ⟨hm, hm', hj, hs⟩ := check_calibration params D w hr hebit
  let l := Nat.sqrt (d - 1)
  let n := Fintype.card δ
  let M := p.givenPass κ f T X B
  let P := p.givenPass κ f T X L
  let y := √(576 * checkRange params D r w ^ 2 * M * P * ((n / d : ℕ) : ℝ))
  let J₀ := transportRange params D
  have hJ : 0 ≤ J₀ := range_nonneg params (by unfold D coherentLength; positivity)
  have hl : 0 < l := Nat.sqrt_pos.mpr (by omega)
  have hl' : l ^ 2 < d := lt_of_le_of_lt (Nat.le_sqrt'.mp le_rfl) (by omega)
  change exp ((q - min (4 * r * J₀ * M / l) y) / (8 * (max r w : ℕ)) * log 2) * _ ≤ _
  rcases le_total (4 * r * J₀ * M / l) y with h | h
  · let a := 2 * J₀ / l
    have hh : CoherentPrice params c D n d m (fun σ => a * B σ) := by
      refine Or.inl ⟨l, hl, hl', ?_⟩
      intro σ tr hσ
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hres σ tr hσ).1
        (by unfold a; positivity : 0 ≤ a))
      unfold a J₀
      ring
    have hh' := p.mean_coherent hτ hκ hu he hp hsep hX hx hr hd hG hw hw'
      hη hs hd' (by linarith : 2 ≤ m) hm' hdisc hT ht hh
    rw [p.givenPass_mul] at hh'
    rw [min_eq_left h, show (q - 4 * r * J₀ * M / l) / (8 * (max r w : ℕ)) =
      (q / (2 * r) - a * M) / m by unfold a m; field_simp; ring]
    exact hh'
  rw [min_eq_right h, show (q - y) / (8 * (max r w : ℕ)) =
    (q / (2 * r) - y / (2 * r)) / m by unfold m; field_simp; ring]
  have hy : 0 ≤ y := sqrt_nonneg _
  refine p.mean_joint hτ hκ hu he hp hsep hX hx hr hd hG hw hw'
    hη hs hd' hm hm' hdisc hT ht hres (by positivity) ?_
  have hy' : 576 * checkRange params D r w ^ 2 * M * P * ((n / d : ℕ) : ℝ) ≤ y ^ 2 :=
    (sqrt_le_iff.mp (le_rfl : y ≤ y)).2
  rw [← hj] at hy'
  rw [div_pow, le_div_iff₀ (by positivity)]
  unfold D n M P at hy'
  linarith only [hy']

/-- **Conditional mean resource law for syndrome extraction.** Use
`Resources.active` with mean matching sizes, or `Resources.capacity`
when the only information is the number of pulses and physical atoms.
The test includes the syndrome report, Pauli frame and Bell reference. -/
theorem Protocol.extraction_mean {I : Type} {M : I → Pauli δ}
    (p : Protocol params Ω r u (fun t => v * t ^ e) c)
    (hτ : 0 < T₂) (hκ : κ.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hM : C.IsGeneratedBy M) (g : δ ↪ A) (a : A → F2) (f : Ω → δ ↪ A)
    (s : ∀ ω, Outside (f ω) → I → F2) (F : ∀ ω, Outside (f ω) → Pauli δ)
    (hres : Resources params c B L) :
    let T := extraction M f s F
    let X := initAncilla g a
    let D := coherentLength u v e T₂
    let z := meanDemand params D r w (Fintype.card δ) d
      (p.givenPass κ f T X B) (p.givenPass κ f T X L)
    exp ((C.numLogical - z) / (8 * (max r w : ℕ)) * log 2) * p.score κ f T X ≤ 1 := by
  simpa only [pow_zero, div_one] using p.mean_rate hτ hκ hu he hp hsep hr hd hd' hG hw hw'
    (Seed.bell g a) (bell_ne_zero g a) (log_nonneg (by norm_num)) le_rfl zero_lt_one
    (T := extraction M f s F) (fun ω i => MatrixScore.frame hM (s ω i) (F ω i))
    (fun ω i => BornTest.line (Pauli.frameLine M (s ω i) (F ω i))) hres

end AtomArray.Transport.PhaseNoise
