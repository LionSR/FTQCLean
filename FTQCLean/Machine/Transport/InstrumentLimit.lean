/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.InstrumentLaw
import FTQCLean.Machine.Transport.MatrixScore
import FTQCLean.Machine.Transport.TrialReadout

/-!
# A pulse converse for adaptive quantum instruments

The tested quantity is the sum of the unnormalized test across the
whole instrument, divided by the squared input norm. A successful
branch may choose different data carriers and a different test.
No conditional probability appears in the final bound.
-/

open Finset Matrix Real ManyBody
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise.InstrumentTree

variable {A Ω δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {κ : SiteLaw A} {ν : Conf A → PhaseNoise A}
  {K : κ.Split ν params} {r β d u v e L : ℕ} {H : ℕ → ℕ} {f : Ω → δ ↪ A}
  {p : InstrumentTree A Ω} {X : Matrix (A → F2) I ℂ} {T : Result f I → ℝ}
  {C : StabCode δ} {η Z x T₂ : ℝ}

/-- The allowed seed can contain reference entanglement at no cost.
We charge only for entanglement within individual columns. -/
def Seed (β : ℕ) (X : Matrix (A → F2) I ℂ) : Prop :=
  ∀ i (q : A → Point) U, cutRank (sites q U) (X.col i) ≤ 2 ^ β

theorem Branch.delivered {y : Result f I} {σ : List (Op A)} {R : List (MaskedLayer A)}
    (h : Branch K f p c X y σ R) (hv : Valid params r u H c p) (hx : Seed β X) (i : I) :
    Delivered r β σ R (f y.out) (y.amplitude.col i) := by
  obtain ⟨φ, ht, he⟩ := h.column hv i
  exact ⟨_, φ, _, hx i, ht, by rw [he]; exact .refl _⟩

variable [Fintype I]

/-- Convert a pointwise rule for packing cut ebits into a score bound
on every positive-probability trajectory of the instrument. -/
theorem Valid.charge {m : ℝ} (hv : Valid params r u H c p) (K : κ.Split ν params)
    (hX : Seed β X) (hr : 1 ≤ r)
    (hT : ∀ ω a, MatrixScore C η x (fun Y => T ⟨ω, a, Y⟩))
    (hpack : ∀ (pos : δ → Point) E z,
      (∀ U, exp (C.cutEbits (sites pos U) * η) * z ≤ 2 ^ (β + r * crossings E U)) →
        ScoreDemand pos E d Z m (2 ^ β) z) :
    Trial.Demands params c (Branch K f p c X) (conditional T) (fun y => f y.out)
      d Z (2 ^ β / x) m := by
  intro y σ R h _ ha tr ht
  have hm := hT y.out y.bits
  have hc : ScoreDemand (Conf.pos tr.finalConf ∘ f y.out) (wireNetwork params c σ R) d Z
      m (2 ^ β) (x * conditional T y) := by
    apply hpack
    intro U
    have he := hm.cut y.amplitude (sites (Conf.pos tr.finalConf ∘ f y.out) U)
      (β + r * crossings (wireNetwork params c σ R) U)
      (fun i => (h.delivered hv hX i).rank_le hr ht ha U)
    by_cases hz : y.amplitude = 0
    · simp only [conditional, hz, norm_zero, zero_pow (by decide : 2 ≠ 0), div_zero, mul_zero]
      positivity
    rw [conditional, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    exact he
  obtain ⟨k, hk, hb⟩ := hc
  refine ⟨k, hk, ?_⟩
  rw [le_div_iff₀ hm.positive, mul_assoc, mul_comm _ x]
  exact hb

/-- One simultaneous rank cap on the entire set of reference
columns gives a spatial demand for the normalized test. -/
theorem Valid.demands (hv : Valid params r u H c p) (K : κ.Split ν params)
    (hX : Seed β X) (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 0 < d)
    (hη : 0 ≤ η) (hZ : Z * (r * log 2) ≤ C.numLogical * η)
    (hT : ∀ ω a, MatrixScore C η x (fun Y => T ⟨ω, a, Y⟩)) :
    Trial.Demands params c (Branch K f p c X) (conditional T) (fun y => f y.out)
      d Z (2 ^ β / x) := by
  refine hv.charge K hX hr hT fun _ _ _ => ?_
  exact ScoreDemand.of_cut hη hr hd hd' hZ (by positivity) (Trial.width_charge hd' hr)

/-- **Adaptive pulse bound** for every physically valid instrument.
A demanding test can be restricted arbitrarily on a classical event.
The pulse cap need only hold on histories with a positive score. -/
theorem Valid.pulses (hv : Valid params r u (fun t => v * t ^ e) c p)
    (hτ : 0 < T₂) (hκ : κ.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hX : Seed β X) (hx : X ≠ 0) (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d)
    (hη : 0 ≤ η) (hZ : Z * (r * log 2) ≤ C.numLogical * η) (hZ' : 0 < Z)
    (hdisc : 0 < x) (hT : ∀ ω a, MatrixScore C η x (fun Y => T ⟨ω, a, Y⟩))
    (hL : ∀ y σ R, Branch (κ.independentSplit params) f p c X y σ R →
      0 < T y → (σ.map pulsing).sum ≤ L)
    (hcap : 2304 * (Feedback.transportRange params (coherentLength u v e T₂)) ^ 2 *
      L ^ 2 * Fintype.card A * Fintype.card δ ≤ Z ^ 2 * d) :
    let n : ℝ := Fintype.card δ
    exp (Z * d / (16 * n) * log 2) * (integrate κ params f T p c X / ‖X‖ ^ 2) ≤
      2 ^ β / x * (1 + Fintype.card A * Z * d / (12 * n)) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hk : 0 < C.numLogical := Nat.cast_pos.mp
    (pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hZ) hη)
  have hdn : d ≤ Fintype.card δ := Nat.cast_le.mp
    ((StabCode.le_distance_iff.mpr hd).trans (StabCode.distance_le_card hk.ne'))
  have hz : ∀ y, y.amplitude = 0 → T y = 0 := by
    rintro ⟨ω, a, Y⟩ rfl
    exact (hT ω a).zero
  have ht := hv.trial (κ.independentSplit params) hz hx
  refine ht.pulses (fun y => div_nonneg ((hT y.out y.bits).nonneg _) (sq_nonneg _))
    hκ hu (travel_power_add v he) (power_envelope hu he hτ)
    (by unfold coherentLength; positivity) hp hsep hd' hdn ?_ hZ' hcap (by positivity)
    (hv.demands _ hX hr hd (by omega) hη hZ hT)
  intro y σ R hy hpos
  refine hL y σ R hy (lt_of_not_ge fun h => ?_)
  exact hpos.not_ge (div_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))

end AtomArray.Transport.PhaseNoise.InstrumentTree
