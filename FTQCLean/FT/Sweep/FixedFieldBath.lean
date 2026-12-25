/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Sweep.TwoSidedBath

/-!
# The memory with the vacuum kernel at a fixed classical field

At a fixed classical field, the noise of the system is a `ForcedPeriodNoise` with the forced slots
of the field, and the state of the data qubits is the state of pairs of histories of the circuit
with the vacuum kernel of the couplings `f` (`vacState`). Its two-sided expansion
(`TwoSidedBath.lean`) satisfies the hypotheses of `traceDistance_twoSided_le` with the rate
`P = (1 + q_v e^{q_v²}) (1 + p)² − 1` (`docs/research/noncommuting_bath_proof.md`, Lemmas 4–9).

* `trace_vacState`: the state has trace `1`.
* `traceDistance_vacState_le`: **the trace distance at a fixed field**, with the weights of
  `traceDistance_forced_le` at the rate `P`.
-/

open Finset Matrix Complex HistoryState SignedNoise SignedNoise.Declared PeriodAmplitudes
  BathFamilies BathAmplitudes Peeling UnionFind
open scoped InnerProductSpace

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant WeylDephasing
open Toric.Extraction (Anc Bits Slot)

variable {L T : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NeZero L]

/-- **The state of the data qubits with the vacuum kernel** of the couplings `f`, for the noise
`N` of the system. -/
noncomputable def vacState {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {p : ℝ}
    {F G : Fin T → Finset (Slot L)} (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t))
    (f : Fin T × Slot L → H) (ψ : (Toric.Edge L → F2) → ℂ) :
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  red (pairHist (vacKernel (letterCoupling f))
    (fun rs => symKraus M ℓ (histU fun t => (N t).U) (fun t => (N t).D.map (algebraMap ℂ _)) rs)
    (fun rs => symKraus M ℓ (histU fun t => (N t).U) (fun t => (N t).D.map (algebraMap ℂ _)) rs)
    (withBath ψ fun _ => 1))

theorem corrPaths_empty {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {p : ℝ}
    {F G : Fin T → Finset (Slot L)} (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t)) :
    corrPaths M ℓ N ∅ = fun rs =>
      symKraus M ℓ (histU fun t => (N t).U) (fun t => (N t).D.map (algebraMap ℂ _)) rs := by
  funext rs
  rw [corrPaths, symKraus, filter_true_of_mem fun _ _ => empty_subset _,
    (histPaths_total N rs).2]

theorem star_dotProduct_self_eq {n : Type*} [Fintype n] (x : n → ℂ) :
    star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, ofReal_sum, ofReal_pow]
  exact sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.conj_mul']

/-- **The state with the vacuum kernel is a state of pairs of vectors of total squared norm
`1`** (by the realization of the vacuum on the words of the circuit). -/
theorem vacState_pairs {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {p : ℝ}
    {F G : Fin T → Finset (Slot L)} (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t))
    (f : Fin T × Slot L → H) (ψ : (Toric.Edge L → F2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ (d : ℕ) (u : (Fin (T + 1) → Anc L → F2) × Fin d → (Toric.Edge L → F2) → ℂ),
      vacState M ℓ N f ψ = ∑ q, vecMulVec (u q) (star (u q)) ∧ nsq u = 1 := by
  obtain ⟨d, ρ, Ω, hρ, hΩ, hreal⟩ := exists_realization (letterCoupling f)
  refine ⟨d, fun q y => realVec (letterEv ρ) Ω (corrPaths M ℓ N ∅) (withBath ψ fun _ => 1) q
    (y, ()), ?_, ?_⟩
  · rw [vacState, ← corrPaths_empty, pairHist_congr (fun rs => msupp_corrPaths M ℓ N ∅ rs)
      (fun rs => msupp_corrPaths M ℓ N ∅ rs) fun w w' hw hw' => hreal w w' hw hw',
      pairHist_realized₂]
    ext y y'
    simp only [red, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
  · have hb := insPaths_amplitudes fun t => ((N t).lift (E := Fin d)).dress
      (fun k => dressing k fun τ => ρ (t, k, τ)) (fun k _ => dressing_mem k _)
      (fun k _ => dressing_preserves k fun _ => hρ _)
    simp only [realVec_eq]
    rw [nsq_slice (fun rs => flat ((corrPaths M ℓ N ∅ rs).map (letterEv ρ)) *ᵥ withBath ψ Ω)]
    simp only [flat_corrPaths M ℓ N ρ hρ ∅, filter_true_of_mem fun _ _ => empty_subset _]
    rw [nsq_correction]
    simp only [hb.total]
    rw [hb.preserves, withBath_dotProduct hψ hΩ, one_re]

/-- **The state with the vacuum kernel has trace `1`.** -/
theorem trace_vacState {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {p : ℝ}
    {F G : Fin T → Finset (Slot L)} (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t))
    (f : Fin T × Slot L → H) (ψ : (Toric.Edge L → F2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (vacState M ℓ N f ψ).trace = 1 := by
  obtain ⟨d, u, hu, hn⟩ := vacState_pairs M ℓ N f ψ hψ
  rw [hu, trace_sum]
  simp only [trace_vecMulVec]
  have h1 : ∀ q, u q ⬝ᵥ star (u q) = ((∑ y, ‖u q y‖ ^ 2 : ℝ) : ℂ) := fun q => by
    rw [dotProduct_comm, star_dotProduct_self_eq]
  simp only [h1, ← ofReal_sum]
  rw [← nsq_eq, hn, ofReal_one]

theorem twoSpan_mono {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) (ψ : (Toric.Edge L → F2) → ℂ)
    {E : Type} [Fintype E] [DecidableEq E] (e : E → ℂ) {Φ Φ' : Finset (Fin T × Slot L)}
    (h : Φ ⊆ Φ') : twoSpan M ℓ ψ e Φ ≤ twoSpan M ℓ ψ e Φ' := by
  refine Submodule.span_mono ?_
  rintro X ⟨K, K', hK, hK', rfl⟩
  exact ⟨K, K', fun rs => faultSpan_mono h (hK rs), fun rs => faultSpan_mono h (hK' rs), rfl⟩

omit [NeZero L] in
theorem coverKernel_empty (f : Fin T × Slot L → H) (w w' : FreeMonoid (Letter L T)) :
    coverKernel f ∅ w w' = 1 := by
  have h : touchEdges (L := L) (T := T) ∅ = ∅ := by
    ext e
    simp [touchEdges]
  simp [coverKernel, h]

omit [InnerProductSpace ℂ H] [NeZero L] in
theorem restrictTo_empty (f : Fin T × Slot L → H) : restrictTo f ∅ = f := by
  funext l
  simp [restrictTo]

/-- The sum of all the terms of the two-sided expansion is the state with the vacuum kernel. -/
theorem sum_Yterm_all {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ) {p : ℝ}
    {F G : Fin T → Finset (Slot L)} (N : (t : Fin T) → InsPeriodNoise L Unit p (F t) (G t))
    (f : Fin T × Slot L → H) (ψ : (Toric.Edge L → F2) → ℂ) :
    ∑ i, Yterm M ℓ N f ψ i = vacState M ℓ N f ψ := by
  have h := sum_Yterm M ℓ N f ψ ∅ ∅ ∅
  simp only [empty_subset, and_self, coverKernel_empty, one_mul, restrictTo_empty] at h
  rw [filter_true_of_mem fun _ _ => trivial] at h
  rw [h, corrPaths_empty, vacState]

open Classical in
/-- **The memory with the vacuum kernel at a fixed classical field.** For the noise `N` of the
system with the forced slots `F` inside declared boxes and the rate `p`, and couplings with
`160 ∑_m |⟨f_l, f_m⟩| ≤ q_v²`, the trace distance is at most the weights of
`traceDistance_forced_le` at the rate `(1 + q_v e^{q_v²}) (1 + p)² − 1`
(`docs/research/noncommuting_bath_proof.md`, Lemmas 4–9). -/
theorem traceDistance_vacState_le (h2 : 2 ≤ L) {K m : ℕ} (hm : m + 1 = 20 * K)
    (hL : 5000 * 128 ^ m ≤ L) (hK : boxRatio ^ K ≤ L) {p : ℝ} (hp : 0 ≤ p)
    {F : Fin T → Finset (Slot L)} (D : ℕ → ℕ × ℕ × ℕ → Prop)
    (hF : ∀ l ∈ forcedLocs F, ∃ j ≤ K, D j (locBox j l))
    (N : (t : Fin T) → ForcedPeriodNoise L Unit p (F t))
    (f : Fin T × Slot L → H) {qv : ℝ} (hqv0 : 0 ≤ qv) (hqv1 : qv ≤ 1)
    (hf : ∀ x, 160 * ∑ m, ‖⟪f x, f m⟫_ℂ‖ ≤ qv ^ 2)
    {ψ : (Toric.Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L h2).toStabCode.codeSpace)
    (hψ1 : star ψ ⬝ᵥ ψ = 1) :
    traceDistance (vecMulVec ψ (star ψ))
        (vacState (planeSweeper m) (2000 * 128 ^ m + 30) (fun t => (N t).toIns) f ψ) ≤
      ∑ U ∈ (topBoxes L T).powerset with U.Nonempty, 2 ^ #U * ∏ b ∈ U,
        weight kidsOf (boxAdj (L := L)) D ((1 + qv * Real.exp (qv ^ 2)) * (1 + p) * (1 + p) - 1)
          (boxRatio ^ 3) K b := by
  classical
  set M := planeSweeper m
  set ℓ := 2000 * 128 ^ m + 30
  set A := univ \ forcedLocs F
  set g := fun i : Finset (Finset (Fin T × Slot L)) × Finset (Fin T × Slot L) ×
    Finset (Fin T × Slot L) => univ.biUnion (locs i) ∩ A
  set X : Finset (Fin T × Slot L) → Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
    fun Ψ => ∑ i ∈ univ.filter fun i => g i = Ψ, Yterm M ℓ (fun t => (N t).toIns) f ψ i
  have hsum : ∑ Ψ, X Ψ = vacState M ℓ (fun t => (N t).toIns) f ψ := by
    rw [← sum_Yterm_all]
    exact sum_fiberwise _ _ _
  have hP : 0 ≤ (1 + qv * Real.exp (qv ^ 2)) * (1 + p) * (1 + p) - 1 := by
    have h1 : 0 ≤ qv * Real.exp (qv ^ 2) := mul_nonneg hqv0 (Real.exp_pos _).le
    have h2 : 1 ≤ (1 + qv * Real.exp (qv ^ 2)) * (1 + p) := by nlinarith
    nlinarith
  rw [← hsum]
  refine traceDistance_twoSided_le h2 hm hL hK hP D hF hψ hψ1 (fun _ : Unit => 1) X ?_ ?_ ?_ ?_
  · intro Ψ hΨ
    refine sum_eq_zero fun i hi => absurd ?_ hΨ
    rw [← (mem_filter.1 hi).2]
    exact inter_subset_right
  · intro Ψ
    refine Submodule.sum_mem _ fun i hi => ?_
    refine twoSpan_mono M ℓ ψ _ ?_ (Yterm_mem M ℓ _ f ψ i)
    intro x hx
    rcases mem_union.1 hx with h | h
    · by_cases hA : x ∈ A
      · exact mem_union_left _ ((mem_filter.1 hi).2 ▸ mem_inter.2 ⟨h, hA⟩)
      · exact mem_union_right _ (by simpa [A] using hA)
    · exact mem_union_right _ h
  · intro S hS
    have e1 : ∑ Ψ with S ⊆ Ψ, X Ψ = ∑ i ∈ univ.filter fun i => S ⊆ univ.biUnion (locs i),
        Yterm M ℓ (fun t => (N t).toIns) f ψ i := by
      rw [sum_fiberwise_eq_sum_filter]
      refine sum_congr (filter_congr fun i _ => ?_) fun _ _ => rfl
      simp only [mem_filter, mem_univ, true_and, g, subset_inter_iff, and_iff_left_iff_imp]
      exact fun _ => hS
    rw [e1]
    exact traceNorm_cover_le M ℓ _ f hqv0 hqv1 hf ψ hψ1 hS
  · rw [hsum]
    exact trace_vacState M ℓ _ f ψ hψ1

end LocalDecoder.Sweep.Circuit
