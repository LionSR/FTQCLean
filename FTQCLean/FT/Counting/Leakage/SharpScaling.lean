/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Leakage.Optimum
import FTQCLean.FT.Noise.Reports.BinaryRate

/-!
# Sharp wire cost of a toric memory with independent leakage

Set `m = min ℓ T ≥ 2`, `r = log₂(1/(mp))` and
`N = k + ⌈log₂⌈T/m⌉⌉`. As `mp → 0` with `r = o(N)` the exact optimal
wire cost is asymptotic to `64 (N/r)²` for a record-only decoder, and to
`16 (N/r)²` even allowing a decoder that learns all leak starts.
The upper bounds require only the record and, in the second case, a
single coarse bit for each block. These are new results under the
finite label model of `LeakageIndependent`.
-/

open Filter Topology

namespace Toric.Extraction.Leakage

noncomputable section

variable {T ℓ m k L : ℕ} {p : ℝ} {f : Bool}

/-- Use the whole bits in the per-wire rate bound. The circuit
parameters in `sized` are integers. -/
def recommended (f : Bool) (T m k : ℕ) (p : ℝ) : ℕ :=
  sized f T m k ⌊BinaryRate.bits (m * p)⌋₊

private theorem rounding (f : Bool) (L : ℕ) :
    stride f * exponent f L ≤ L + stride f := by
  cases f <;> simp [stride, exponent] <;> omega

private theorem band (f : Bool) (hr : 22 ≤ BinaryRate.bits (m * p)) :
    loss f < ⌊BinaryRate.bits (m * p)⌋₊ := by
  apply Nat.le_floor
  cases f <;> simp [loss] <;> linarith

theorem recommended_works (hm : m = min ℓ T) (hm' : 2 ≤ m)
    (hp : 0 < p) (hp' : p ≤ 1) (hr : 22 ≤ BinaryRate.bits (m * p)) (f : Bool) (k : ℕ) :
    Feasible T ℓ f p k (recommended f T m k p) :=
  sized_works hm (by omega) hp.le hp' (band f hr)
    (BinaryRate.floor_band (by positivity) (by linarith)).2 k

private theorem width_bounds (hm : m = min ℓ T) (hm' : 2 ≤ m)
    (hp : 0 < p) (hp' : p ≤ 1) (hk : 2 ≤ k) (hr : 22 ≤ BinaryRate.bits (m * p))
    (hmin : optimum T ℓ f p k ≤ L) (hmax : L ≤ recommended f T m k p) :
    let r := BinaryRate.bits (m * p)
    let n := demand T m k
    let s := (stride f : ℝ)
    s * (n - 2 : ℝ) ≤ (r + 3) * (L + s) ∧
    (r - 21) * L ≤ s * (n + (Nat.clog 2 (n + 1) : ℝ) + r) := by
  let r := BinaryRate.bits (m * p)
  let b := ⌊r⌋₊
  let n := demand T m k
  let s : ℝ := stride f
  let O := optimum T ℓ f p k
  have hb : loss f < b := band f hr
  obtain ⟨lo,hi⟩ := BinaryRate.floor_band (p := m * p) (by positivity) (by linarith)
  obtain ⟨_,_,hl,hu⟩ := optimum_bounds hm hm' hp.le hp' hk hb lo hi
  have hb' : (b : ℝ) ≤ r := Nat.floor_le (by unfold r; linarith)
  have hb'' : r ≤ (b - loss f : ℕ) + (21 : ℝ) := by
    have he : (loss f : ℝ) ≤ 20 := by cases f <;> norm_num [loss]
    rw [Nat.cast_sub hb.le]
    have : r < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hl' : (n : ℝ) ≤ ((b : ℝ) + 3) * exponent f O + 2 := by exact_mod_cast hl
  have he : s * exponent f O ≤ (L : ℝ) + s := by
    unfold s
    exact_mod_cast (rounding f O).trans (Nat.add_le_add_right hmin _)
  have hu' : ((b - loss f : ℕ) : ℝ) * L ≤ s *
      (n + (Nat.clog 2 (n + 1) : ℝ) + (b - loss f : ℕ)) := by
    unfold s
    exact_mod_cast (Nat.mul_le_mul_left (b - loss f) hmax).trans hu
  constructor
  · calc
      _ ≤ s * (((b : ℝ) + 3) * exponent f O) := by gcongr; linarith
      _ = ((b : ℝ) + 3) * (s * exponent f O) := by ring
      _ ≤ _ := mul_le_mul (add_le_add_left hb' _) he (by positivity) (by positivity)
  · have he' : ((b - loss f : ℕ) : ℝ) ≤ r := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hb'
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith : r - 21 ≤ ((b - loss f : ℕ) : ℝ))
      (Nat.cast_nonneg L)) (hu'.trans (mul_le_mul_of_nonneg_left (by gcongr) hs))

private theorem ratio_bounds {n r s d j : ℝ} (hr : 22 ≤ r) (hn : 0 < n)
    (hl : s * (n - 2) ≤ (r + 4) * (d + 4))
    (hu : (r - 21) * d ≤ s * (n + j + r)) :
    s * (1 - 2 / n) / (1 + 4 / r) - 4 * (r / n) ≤ r * d / n ∧
    r * d / n ≤ s * (1 + j / n + r / n) / (1 - 21 / r) := by
  have hr' : 0 < r := by linarith
  have hx : 0 < 1 - 21 / r := sub_pos.mpr ((div_lt_one hr').mpr (by linarith))
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity), le_div_iff₀ hx]
  constructor <;> field_simp <;> linarith

variable {ι : Type*} {l : Filter ι} {P : ι → ℝ} {R H M K D : ι → ℕ}

/-- Normalized side and wire cost for any effective bits and demand. -/
def Normalized (l : Filter ι) (s : ℝ) (r : ι → ℝ) (n D : ι → ℕ) : Prop :=
  Tendsto (fun i => r i * D i / n i) l (𝓝 s) ∧
    Tendsto (fun i => (r i / n i) ^ 2 * Fintype.card (Wire (D i))) l (𝓝 (4 * s ^ 2))

/-- A common squeeze for both complete and incomplete reports. -/
theorem cost_of_bounds {s : ℝ} {r : ι → ℝ} {n : ι → ℕ} (hr : Tendsto r l atTop)
    (hs : Tendsto (fun i => r i / n i) l (𝓝 0))
    (hn : ∀ᶠ i in l, 0 < (n i : ℝ))
    (hd : ∀ᶠ i in l, 22 ≤ r i →
      s * (n i - 2 : ℝ) ≤ (r i + 4) * (D i + 4 : ℝ) ∧
      (r i - 21) * D i ≤ s * (n i + (Nat.clog 2 (n i + 1) : ℝ) + r i)) :
    Normalized l s r n D := by
  have hn' : Tendsto (fun i => (n i : ℝ)) l atTop := by
    refine tendsto_atTop_mono' l ?_ hr
    filter_upwards [hn, hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with i h1 h2
    exact le_of_lt ((div_lt_one h1).mp h2)
  have hc : Tendsto (fun i => (Nat.clog 2 (n i + 1) : ℝ) / n i) l (𝓝 0) :=
    BinaryRate.clog_negligible.comp (tendsto_natCast_atTop_iff.mp hn')
  have hl : Tendsto (fun i => s * (1 - 2 / n i) / (1 + 4 / r i) - 4 * (r i / n i))
      l (𝓝 s) := by
    simpa [Pi.div_def] using ((((hn'.const_div_atTop 2).const_sub 1).const_mul s).div
      ((hr.const_div_atTop 4).const_add 1) (by norm_num)).sub (hs.const_mul 4)
  have hu : Tendsto (fun i => s * (1 + (Nat.clog 2 (n i + 1) : ℝ) / n i + r i / n i) /
      (1 - 21 / r i)) l (𝓝 s) := by
    simpa [Pi.div_def] using (((hc.const_add 1).add hs).const_mul s).div
      ((hr.const_div_atTop 21).const_sub 1) (by norm_num)
  have hb : ∀ᶠ i in l, s * (1 - 2 / n i) / (1 + 4 / r i) - 4 * (r i / n i) ≤
      r i * D i / n i ∧ r i * D i / n i ≤
        s * (1 + (Nat.clog 2 (n i + 1) : ℝ) / n i + r i / n i) / (1 - 21 / r i) := by
    filter_upwards [hn, hd, hr.eventually (eventually_ge_atTop 22)] with i nh side rh
    exact ratio_bounds rh nh (side rh).1 (side rh).2
  have ht : Tendsto (fun i => r i * D i / n i) l (𝓝 s) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (hb.mono fun _ hi => hi.1)
      (hb.mono fun _ hi => hi.2)
  refine ⟨ht, ?_⟩
  apply ((ht.pow 2).const_mul 4).congr
  intro i
  rw [card_wire]
  push_cast
  change 4 * (r i * D i / n i) ^ 2 = (r i / n i) ^ 2 * (4 * (D i : ℝ) ^ 2)
  ring

/-- Normalized side and wire cost for a family of memory designs.
The wire cost counts data and ancillas in the original circuit. -/
def SharpCost (l : Filter ι) (f : Bool) (R M K D : ι → ℕ) (P : ι → ℝ) : Prop :=
  Normalized l (stride f) (fun i => BinaryRate.bits (M i * P i))
    (fun i => demand (R i) (M i) (K i)) D

/-- Regime in which the number of exponent steps grows. Lifetimes,
precision, number of rounds and rates may all vary jointly. -/
structure LowNoise (l : Filter ι) (R H M K : ι → ℕ) (P : ι → ℝ) : Prop where
  valid : ∀ᶠ i in l, M i = min (H i) (R i) ∧ 2 ≤ M i ∧ 0 < P i ∧ P i ≤ 1 ∧ 2 ≤ K i
  small : Tendsto (fun i => (M i : ℝ) * P i) l (𝓝[>] 0)
  large : Tendsto (fun i => BinaryRate.bits (M i * P i) / demand (R i) (M i) (K i)) l (𝓝 0)

theorem LowNoise.sized_cost (h : LowNoise l R H M K P)
    (hd : ∀ᶠ i in l, optimum (R i) (H i) f (P i) (K i) ≤ D i ∧
      D i ≤ recommended f (R i) (M i) (K i) (P i)) :
    SharpCost l f R M K D P := by
  refine cost_of_bounds (BinaryRate.tendsto_bits h.small) h.large ?_ ?_
  · filter_upwards [h.valid] with i hi
    have := hi.2.2.2.2
    exact_mod_cast (by unfold demand; omega : 0 < demand (R i) (M i) (K i))
  filter_upwards [h.valid, hd] with i valid side rh
  obtain ⟨hm, hm', hp, hp', hk⟩ := valid
  obtain ⟨hl,hu⟩ := width_bounds hm hm' hp hp' hk rh side.1 side.2
  refine ⟨hl.trans ?_,hu⟩
  have : (stride f : ℝ) ≤ 4 := by cases f <;> norm_num [stride]
  gcongr
  linarith

/-- **Sharp cost, for the optimum and the computable design.**
The two leading side constants are `4` and `2`. The two leading wire
constants are `64` and `16`. -/
theorem LowNoise.optimal_and_recommended (h : LowNoise l R H M K P) (f : Bool) :
    SharpCost l f R M K (fun i => optimum (R i) (H i) f (P i) (K i)) P ∧
    SharpCost l f R M K (fun i => recommended f (R i) (M i) (K i) (P i)) P := by
  have he : ∀ᶠ i in l, optimum (R i) (H i) f (P i) (K i) ≤
      recommended f (R i) (M i) (K i) (P i) := by
    filter_upwards [h.valid, (BinaryRate.tendsto_bits h.small).eventually (eventually_ge_atTop 22)]
      with i hv hr
    obtain ⟨hm,hm',hp,hp',hk⟩ := hv
    exact (recommended_works hm hm' hp hp' hr f (K i)).optimal.2
  exact ⟨h.sized_cost (he.mono fun _ hi => ⟨le_rfl,hi⟩),
    h.sized_cost (he.mono fun _ hi => ⟨hi,le_rfl⟩)⟩

/-- The ratio is taken on the actual integer number of wires. -/
theorem SharpCost.quarter {A B : ι → ℕ} (ha : SharpCost l true R M K A P)
    (hb : SharpCost l false R M K B P) :
    Tendsto (fun i => (Fintype.card (Wire (A i)) : ℝ) / Fintype.card (Wire (B i))) l
      (𝓝 (1 / 4)) := by
  have hn : (4 : ℝ) * (stride false : ℝ) ^ 2 ≠ 0 := by norm_num [stride]
  have h := ha.2.div hb.2 hn
  rw [show 4 * (stride true : ℝ) ^ 2 / (4 * (stride false : ℝ) ^ 2) = 1 / 4 by
    norm_num [stride]] at h
  refine h.congr' ?_
  filter_upwards [hb.2.eventually_ne hn] with i hi
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hi)

/-- **Sharp saving against the best record-only strategy.** A flag per
spatial block and time window suffices for an asymptotic factor of four
in wires. Even revealing all leak starts gives the same limiting cost. -/
theorem LowNoise.quarter_wires (h : LowNoise l R H M K P) :
    let blind i := Fintype.card (Wire (optimum (R i) (H i) false (P i) (K i)))
    let flagged i := Fintype.card (Wire (optimum (R i) (H i) true (P i) (K i)))
    let coarse i := Fintype.card (Wire (recommended true (R i) (M i) (K i) (P i)))
    Tendsto (fun i => (coarse i : ℝ) / blind i) l (𝓝 (1 / 4)) ∧
    Tendsto (fun i => (flagged i : ℝ) / blind i) l (𝓝 (1 / 4)) := by
  obtain ⟨hf, hc⟩ := h.optimal_and_recommended true
  have hb := (h.optimal_and_recommended false).1
  exact ⟨hc.quarter hb, hf.quarter hb⟩

end

end Toric.Extraction.Leakage
