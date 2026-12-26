/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.FaultWeightMarginal
import FTQCLean.FT.SweepRule.Async.Threshold
import FTQCLean.FT.SweepRule.Dim.Dual

/-!
# Both sectors of the four-dimensional toric code with asynchronous updates

Qubits are on the faces of `(ℤ/L)^4`. Every face has two clocks, one for each sector. All clocks
are independent. The second sector is the first sector of the dual lattice (`dualCell`).

* `errors₁`, `errors₂`: the processes of the two sectors.
* `async_threshold_both`: **the code with Toom's rule and independent rare updates is a quantum
  memory**, uniformly in the rate `q` of the updates.

## Sources and comparison

* F. Pastawski, L. Clemente and J. I. Cirac, arXiv:1010.2901, equations (36)–(38), propose this rule
  in continuous time, with a rate for every face and every sector, and study it by simulation.
* N. Drechsler, Y. Oreg and D. Aharonov, arXiv:2610.05589, Section 1.5.3, on Toom's rule for this
  code: "Proving memory in the asynchronous setting for this model is an open problem". The rule is
  their Definition 6.2. The memories proved there have synchronous updates or a generator that is
  periodic in time.
* L. Gray (1999) proved, according to P. Gács, arXiv:2306.13226, Section 5, that Toom's classical
  rule is stable in continuous time. We did not have access to this work. His theorem is for
  monotone systems. The rule here is not monotone on syndromes.

## Limits

* Small steps with a rate `q > 0`. The bound does not depend on `q`, but **the limit `q → 0`, a
  master equation in continuous time, is not formalized**.
* Times are multiples of the length of a block. The final decoder is global, with exact syndromes.
* The errors are independent of the clocks, and the updates read the exact syndrome.
* The constants exist, and are extremely small. They are not given explicitly.
-/

open Finset hiding restrict
open ConstantOverheadTeleport

namespace SweepRule.Dim

variable {T L : ℕ}

variable [NeZero L]

open Classical in
/-- The errors of the first sector, for the set `Φ` of rings and the set `Ψ` of errors. -/
noncomputable def errors₁ (Φ Ψ : Finset (Loc₂ T L)) (t : ℕ) : Cell 4 L → F2 :=
  asyncErrors (active' (restrict first Φ)) (faults false 2 Ψ) t

open Classical in
/-- The errors of the second sector. The rule is applied on the dual lattice. -/
noncomputable def errors₂ (Φ Ψ : Finset (Loc₂ T L)) (t : ℕ) : Cell 4 L → F2 :=
  coerrors (fun t => asyncRule (active' (restrict second Φ) t)) (faults true 2 Ψ) 0 t

/-- After the correction the errors of the first sector are a boundary of 3-cells. -/
def Decoded₁ (Φ Ψ : Finset (Loc₂ T L)) (t : ℕ) : Prop := ∃ C, IsChain 3 C ∧
  boundary C = errors₁ Φ Ψ t + decoder (L / 5) (boundary (errors₁ Φ Ψ t))

/-- After the correction the errors of the second sector are a coboundary of edges. The decoder is
the one of the first sector on the dual lattice. -/
def Decoded₂ (Φ Ψ : Finset (Loc₂ T L)) (t : ℕ) : Prop := ∃ C, IsChain 1 C ∧
  coboundary C = errors₂ Φ Ψ t + dual (decoder (L / 5) (dual (coboundary (errors₂ Φ Ψ t))))

open Classical in
/-- The event of `async_threshold`. -/
def Decoded (Φ Ψ : Finset (Loc T 4 L)) (t : ℕ) : Prop := ∃ C, IsChain 3 C ∧
  boundary C = asyncErrors (active' Φ) (newErrors Ψ) t +
    decoder (L / 5) (boundary (asyncErrors (active' Φ) (newErrors Ψ) t))

theorem decoded₁_of {Φ Ψ : Finset (Loc₂ T L)} {t : ℕ}
    (h : Decoded (restrict first Φ) (restrict first Ψ) t) : Decoded₁ Φ Ψ t := by
  unfold Decoded at h
  rwa [newErrors_restrict_first] at h

/-- The second sector is the first sector of the dual lattice. -/
theorem decoded₂_of {Φ Ψ : Finset (Loc₂ T L)} {t : ℕ}
    (h : Decoded (restrict second Φ) (restrict second Ψ) t) : Decoded₂ Φ Ψ t := by
  classical
  obtain ⟨C, hC, h⟩ := h
  have h1 : asyncErrors (active' (restrict second Φ)) (newErrors (restrict second Ψ)) t =
      dual (errors₂ Φ Ψ t) := by
    rw [newErrors_restrict_second]
    exact (dual_coerrors (fun t => asyncRule (active' (restrict second Φ) t)) _ 0 t).symm
  refine ⟨dual C, fun c hc => (card_dualCell c (k := 3) rfl).1 (hC _ hc), ?_⟩
  rw [← dual_boundary, h, h1, dual_add, dual_dual, boundary_dual]

/-- The expectation for the law of `F x`. -/
theorem sum_mapLaw_mul {X : Type} [Fintype X] (F : X → Finset (Loc T 4 L)) (Q : X → ℝ)
    (H : Finset (Loc T 4 L) → ℝ) : ∑ Ψ, mapLaw F Q Ψ * H Ψ = ∑ x, Q x * H (F x) := by
  simp only [mapLaw, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [sum_ite_eq, ite_eq_left (mem_univ _)]

open Classical in
/-- One sector of the joint law. -/
theorem sum_sector_eq {P : Finset (Loc₂ T L) → ℝ} (q : ℝ) (f : Loc T 4 L ↪ Loc₂ T L)
    (G : Finset (Loc T 4 L) → Finset (Loc T 4 L) → Prop) :
    ∑ ω : Finset (Loc₂ T L) × Finset (Loc₂ T L) with ¬ G (restrict f ω.1) (restrict f ω.2),
      faultWeight (fun _ => q) ω.1 * P ω.2 =
    ∑ ω : Finset (Act T 4 L) × Finset (Loc T 4 L) with ¬ G ω.1 ω.2,
      faultWeight (fun _ => q) ω.1 * mapLaw (restrict f) P ω.2 := by
  let H : Finset (Loc T 4 L) → ℝ := fun Ψ =>
    ∑ Φ, faultWeight (fun _ : Act T 4 L => q) Φ * if G Φ Ψ then 0 else 1
  have h1 : ∀ x y : ℝ, ∀ c : Prop, (if ¬ c then x * y else 0) = y * (x * if c then 0 else 1) :=
    fun x y c => by by_cases h : c <;> simp [h, mul_comm]
  rw [sum_filter, sum_filter, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  simp only [h1, ← mul_sum]
  refine Eq.trans (sum_congr rfl fun Ψ _ => ?_) (sum_mapLaw_mul (restrict f) P H).symm
  exact congrArg (P Ψ * ·)
    (sum_faultWeight_comp f (fun _ => q) fun Φ => if G Φ (restrict f Ψ) then 0 else 1)

open Classical in
/-- **The four-dimensional toric code with Toom's rule and asynchronous updates is a quantum
memory, uniformly in the rate `q` of the updates.**

In every small step there are first new errors. Then Toom's rule of a sector is applied to every
face whose clock for this sector rings. All clocks ring independently with probability `q ≤ 1/2`.
The set `Ψ` of all errors has any joint distribution `P`, independent of the clocks, such that
**each sector alone** is local stochastic with the rate `p ≤ p₀ q`. The two sectors may be
correlated in any way. So `Y` errors with the rate `p` are included, and not only with `p²`.
After `T = M ⌈Δ / q⌉` small steps one fixed decoder for each sector removes all errors up to
stabilizers, except with a probability of at most `2 M L^4 2^(-⌊L / b⌋)`. **The constants `p₀`, `Δ`,
`b`, `L₀` do not depend on `q`.** -/
theorem async_threshold_both : ∃ p₀ > (0 : ℝ), ∃ Δ b L₀ : ℕ, 0 < b ∧ ∀ (L : ℕ) [NeZero L],
    L₀ ≤ L → ∀ q > (0 : ℝ), q ≤ 1 / 2 → ∀ p ≥ (0 : ℝ), p ≤ p₀ * q → ∀ (M T : ℕ),
      T = M * ⌈Δ / q⌉₊ → ∀ P : Finset (Loc₂ T L) → ℝ, (∀ Ψ, 0 ≤ P Ψ) →
        IsLocalStochastic (mapLaw (restrict first) P) (fun _ => p) →
        IsLocalStochastic (mapLaw (restrict second) P) (fun _ => p) →
        ∑ ω : Finset (Loc₂ T L) × Finset (Loc₂ T L) with
          ¬ (Decoded₁ ω.1 ω.2 T ∧ Decoded₂ ω.1 ω.2 T), faultWeight (fun _ => q) ω.1 * P ω.2 ≤
            2 * (M * L ^ 4 * (1 / 2) ^ (L / b)) := by
  obtain ⟨p₀, hp₀, Δ, b, L₀, -, hb, h⟩ := async_threshold (d := 4) (by norm_num)
  refine ⟨p₀, hp₀, Δ, b, L₀, hb, fun L _ hL q hq hq1 p hp hpq M T hT P hP hP₁ hP₂ => ?_⟩
  have hsec : ∀ f : Loc T 4 L ↪ Loc₂ T L, IsLocalStochastic (mapLaw (restrict f) P) (fun _ => p) →
      ∑ ω : Finset (Loc₂ T L) × Finset (Loc₂ T L) with
        ¬ Decoded (restrict f ω.1) (restrict f ω.2) T, faultWeight (fun _ => q) ω.1 * P ω.2 ≤
          M * L ^ 4 * (1 / 2) ^ (L / b) := fun f hf => by
    rw [sum_sector_eq q f fun Φ Ψ => Decoded Φ Ψ T]
    refine le_trans (le_of_eq ?_) (h L hL q hq hq1 p hp hpq M T hT _ hf)
    rw [sum_filter, sum_filter]
    exact sum_congr rfl fun ω _ => if_congr Iff.rfl rfl rfl
  rw [two_mul]
  refine le_trans ?_ (add_le_add (hsec ⟨first, first_injective⟩ hP₁)
    (hsec ⟨second, second_injective⟩ hP₂))
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have hW : 0 ≤ faultWeight (fun _ => q) ω.1 * P ω.2 :=
    mul_nonneg (faultWeight_nonneg (fun _ => hq.le) (fun _ => by linarith) _) (hP _)
  split_ifs with h0
  any_goals linarith
  rename_i h1 h2
  exact absurd ⟨decoded₁_of h1, decoded₂_of h2⟩ h0

end SweepRule.Dim
