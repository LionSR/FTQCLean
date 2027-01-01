/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Recovery.CriticalLoss
import FTQCLean.FT.Noise.Models.LocalStochastic

/-!
# Independent faults and the critical coefficient

The point mass at weight `t` is a lower bound for every individual
lighter pattern when `p ≤ 1/2`. The whole tail is at most
`n.choose (t+1) * p^(t+1)`. This gives matching bounds to order `t`
for all recoveries and a single rate-independent decoder.
-/

open Finset Matrix Pauli KrausFamily IndependentNoise Capacity Filter
open scoped Topology

namespace StabCode

variable {ι κ B : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype κ] [DecidableEq κ] {S : StabCode ι} {t d c : ℕ} {U : Finset κ → Pauli ι}
  {V : Encoder S.codeSpace B} {D : KrausFamily (ι → F2) B}
variable {p : ℝ}

/-- Probability of one specified weight-`t` error on `n` sites. -/
def patternMass (n t : ℕ) (p : ℝ) := p ^ t * (1 - p) ^ (n - t)

namespace CriticalLoss

private theorem antitone_mass (n : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) :
    Antitone (fun t => patternMass n t p) := by
  have hq : 0 ≤ 1 - p := by linarith
  intro j k hj
  unfold patternMass
  calc
    _ = p ^ j * (p ^ (k - j) * (1 - p) ^ (n - k)) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
    _ ≤ p ^ j * ((1 - p) ^ (k - j) * (1 - p) ^ (n - k)) := by
      gcongr
      linarith
    _ ≤ _ := by
      rw [← pow_add]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hq (by linarith) (by omega)) (pow_nonneg hp _)

private theorem mass_nonneg (n t : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) :
    0 ≤ patternMass n t p :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (by linarith : 0 ≤ 1 - p) _)

/-- One recovery attains the sharp coefficient, with a finite tail estimate.
The lower bound is against every trace-preserving recovery. -/
theorem iid_bounds (h : S.CriticalLoss U t c) (hd : S.DistGE d) (ht : t < d)
    (V : Encoder S.codeSpace B) :
    ∃ D : KrausFamily (ι → F2) B, D.IsTP ∧ ∀ p : ℝ, 0 ≤ p → p ≤ 1 / 2 →
      let μ := faultWeight (fun _ : κ => p)
      let n := Fintype.card κ
      Forces V U μ (patternMass n t p * c) ∧
      diamondNorm (LinearMap.id -
        (D.comp (mixture μ fun X => toMatrix (U X) * V.toMatrix)).map) / 2 ≤
          patternMass n t p * c + n.choose (t + 1) * p ^ (t + 1) := by
  obtain ⟨D, hD, hu⟩ := h.decoder V
  refine ⟨D, hD, fun p hp hp' => ?_⟩
  intro μ n
  have hp₁ : p ≤ 1 := by linarith
  have hw : ∀ X, 0 ≤ μ X := faultWeight_nonneg (fun _ => hp) (fun _ => hp₁)
  have hs : ∑ X, μ X = 1 := sum_faultWeight _
  have ha := mass_nonneg n t hp hp'
  constructor
  · refine h.forces hd ht V hw hs ha ?_
    intro X hX
    dsimp only [μ]
    rw [faultWeight_eq_pow]
    exact antitone_mass n hp hp' hX
  · refine (hu μ _ hw hs ha ?_).trans (add_le_add_right ?_ _)
    · intro X hx
      simp [μ, patternMass, n, faultWeight_eq_pow, hx]
    · have ht' := (isLocalStochastic_faultWeight (fun _ : κ => hp)
        (fun _ => hp₁)).sum_card_inter_le univ t (q := p) (fun _ _ => le_rfl)
      simpa [μ, n] using ht'

end CriticalLoss

/-- Optimum over arbitrary trace-preserving quantum decoders, which
may depend on the physical rate. -/
noncomputable def iidOptimum (V : Encoder S.codeSpace B) (U : Finset κ → Pauli ι)
    (loss : KrausFamily B B → ℝ) (p : ℝ) : ℝ :=
  lawOptimum V U loss (faultWeight (fun _ => p))

/-- **The optimal leading coefficient is independent of the error
criterion** between entanglement infidelity and half diamond distance. -/
theorem CriticalLoss.tendsto_iidOptimum (h : S.CriticalLoss U t c)
    (hd : S.DistGE d) (ht : t < d) (V : Encoder S.codeSpace B)
    (loss : KrausFamily B B → ℝ)
    (hl : ∀ K : KrausFamily B B, K.IsTP → 1 - entFidelity K.map ≤ loss K)
    (hu : ∀ K : KrausFamily B B, K.IsTP → loss K ≤ diamondNorm (LinearMap.id - K.map) / 2) :
    Tendsto (fun p => iidOptimum V U loss p / p ^ t) (𝓝[>] 0) (𝓝 (c : ℝ)) := by
  obtain ⟨D, hD, hb⟩ := h.iid_bounds hd ht V
  let n := Fintype.card κ
  let f (p : ℝ) := (1 - p) ^ (n - t) * c
  let g (p : ℝ) := f p + (n.choose (t + 1) : ℝ) * p
  have hi : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (c : ℝ)) := by
    simpa [f] using ((hi.const_sub 1).pow (n - t)).mul_const (c : ℝ)
  have hg : Tendsto g (𝓝[>] 0) (𝓝 (c : ℝ)) := by
    simpa [g] using hf.add (hi.const_mul (n.choose (t + 1) : ℝ))
  have hs : ∀ᶠ p in 𝓝[>] (0 : ℝ), f p ≤ iidOptimum V U loss p / p ^ t ∧
      iidOptimum V U loss p / p ^ t ≤ g p := by
    filter_upwards [self_mem_nhdsWithin, hi.eventually (gt_mem_nhds
      (show (0 : ℝ) < 1 / 2 by norm_num))] with p hp hp'
    have h₀ : 0 < p := hp
    have h₁ : p ≤ 1 / 2 := le_of_lt hp'
    have h₂ : p ≤ 1 := by linarith
    obtain ⟨hlo, hhi⟩ := hb p h₀.le h₁
    obtain ⟨hb₁, hb₂⟩ := lawOptimum_bounds V U loss hl hu
      (faultWeight_nonneg (fun _ => h₀.le) (fun _ => h₂)) (sum_faultWeight _) hlo hD hhi
    rw [le_div_iff₀ (pow_pos h₀ _), div_le_iff₀ (pow_pos h₀ _)]
    constructor
    · refine le_trans ?_ hb₁
      unfold f patternMass n
      exact le_of_eq (by ring)
    · refine hb₂.trans ?_
      change patternMass n t p * c + n.choose (t + 1) * p ^ (t + 1) ≤ g p * p ^ t
      unfold g f patternMass
      rw [pow_succ]
      exact le_of_eq (by ring)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hg
    (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2)

/-- Low-noise comparison against arbitrary local stochastic faults. The
scale factor converts the independent location rate to the local rate. -/
theorem CriticalLoss.tendsto_risk_ratio (h : S.CriticalLoss U t c)
    (hd : S.DistGE d) (ht : 2 * t ≤ d + 1) (ht' : t < d) (hp : 0 < (c : ℝ))
    (V : Encoder S.codeSpace B)
    (loss : KrausFamily B B → ℝ)
    (hl : ∀ L : KrausFamily B B, L.IsTP → 1 - entFidelity L.map ≤ loss L)
    (hu : ∀ L : KrausFamily B B, L.IsTP → loss L ≤ diamondNorm (LinearMap.id - L.map) / 2)
    {ρ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hρ : Tendsto ρ (𝓝[>] 0) (𝓝 r)) :
    Tendsto (fun p => S.localRisk (p * ρ p) / iidOptimum V U loss p)
      (𝓝[>] 0) (𝓝 (S.leadingRisk t * r ^ t / c)) := by
  have hu' := h.tendsto_iidOptimum hd ht' V loss hl hu
  have hi : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpos := hρ.eventually (lt_mem_nhds hr)
  have hscale : Tendsto (fun p => p * ρ p) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.mul hρ, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hpos] with p h₀ h₁
    exact mul_pos h₀ h₁
  have hg := (((tendsto_localRisk hd ht).comp hscale).mul (hρ.pow t)).div hu' hp.ne'
  refine hg.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hpos] with p h₀ h₁
  have hp' : 0 < p := h₀
  have hρ' : 0 < ρ p := h₁
  have he (x : ℝ) : x / (p * ρ p) ^ t * ρ p ^ t = x / p ^ t := by
    rw [mul_pow]
    field_simp
  exact (congrArg (· / (iidOptimum V U loss p / p ^ t)) (he _)).trans
    (div_div_div_cancel_right₀ (pow_ne_zero t hp'.ne') _ _)

end StabCode
