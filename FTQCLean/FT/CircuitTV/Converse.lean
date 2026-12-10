/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Born
import FTQCLean.FT.MinWeightConverse

/-!
# The converse of the circuit-level threshold bound

For the syndrome-extraction circuits of `FT/CircuitTV/`, the threshold theorems bound the decoded
error by fault paths of weight at least half the distance. Here we show that minimum-weight
decoding really does fail on such fault paths. Take a set `X` of data qubits whose indicator
commutes with the `Z`-stabilizers and anticommutes with an observable, i.e. a logical `X` operator.
The idle `X` faults on `X` at the start of the experiment form a logical fault path of the
detector error model. On the logical `|0⟩` input (all data in `|0⟩`), every fault path of idle
`X` faults on a subset `Y ⊆ X` with `2 |X \ Y| < N` (`N` the distance) is decoded into a logical
error. So the decoded law is at least the total noise weight of these paths away from the Born
law.

## Main definitions

* `TVExtraction.idleSet`: the idle `X` faults at the start on a set of data qubits.

## Main results

* `TVExtraction.isLogical_idleSet`: idle `X` faults on a logical `X` form a logical fault path.
* `TVExtraction.zBornLaw_zeroInput`: the Born law of `Z`-type data operators on the logical
  `|0⟩` input is the point mass at `0`.
* `TVExtraction.tvR_born_ge`: **the converse bound**: on the logical `|0⟩` input, the decoded law
  is at least the noise weight of the idle fault paths covering more than half of a logical `X`
  away from the Born law.
* `TVExtraction.tvR_born_two_sided`: the upper and the lower bound with one reference syndrome.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction MinWeightConverse
open FTQCLean.Semantics

theorem F2.mulVec_indicator_apply {D ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix D ι F2) (F : Finset ι) (d : D) :
    (M *ᵥ F2.indicator F) d = ∑ μ ∈ F, M d μ := by
  simp only [mulVec, dotProduct, F2.indicator_apply, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  congr 1
  ext
  simp

theorem F2.sum_eq_dotProduct_indicator {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → F2)
    (X : Finset ι) : ∑ q ∈ X, v q = v ⬝ᵥ F2.indicator X := by
  simp only [dotProduct, F2.indicator_apply, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  congr 1
  ext
  simp

theorem F2.indicator_add_indicator {ι : Type*} [DecidableEq ι] {A B : Finset ι}
    (h : Disjoint A B) : F2.indicator A + F2.indicator B = F2.indicator (A ∪ B) := by
  funext i
  simp only [Pi.add_apply, F2.indicator_apply, mem_union]
  by_cases hA : i ∈ A
  · have hB : i ∉ B := Finset.disjoint_left.1 h hA
    simp [hA, hB]
  · simp [hA]

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ} [DecidableEq V] [Fintype V]

/-- The logical `|0⟩` input of the patch code with no data `X`-stabilizers: all data qubits and
`Z`-check ancillas in `|0⟩`, every `X`-check ancilla in `|+⟩`. -/
noncomputable def zeroInput (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual) :
    (Qb V S T → F2) → ℂ :=
  cssZeroState (inputCSSB (S := S) (T := T) ⊥ B hB)

theorem zeroInput_mem (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual) :
    zeroInput (S := S) (T := T) B hB ∈ (stateCodeB (S := S) (T := T) ⊥ B hB).codeSpace :=
  StabCode.codeSpace_anti (Gadget.toStabCode_le_steaneZeroCSS _)
    (cssZeroState_mem_zeroCodeSpace _)

theorem zeroInput_norm (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual) :
    star (zeroInput (S := S) (T := T) B hB) ⬝ᵥ zeroInput (S := S) (T := T) B hB = 1 :=
  cssZeroState_norm _

/-- The logical `|0⟩` input vanishes off the all-zero data configurations. -/
theorem zeroInput_data {B : LinearCode F2 V} {hB : B ≤ (⊥ : LinearCode F2 V).dual}
    {x : Qb V S T → F2} (hx : zeroInput (S := S) (T := T) B hB x ≠ 0) (q : V) :
    x (dq q) = 0 := by
  by_contra hq
  apply hx
  have hmem : x ∉ (inputCSSB (S := S) (T := T) ⊥ B hB).C_X := fun h => by
    have h1 : (fun q => x (dq q)) ∈ (⊥ : LinearCode F2 V) := h.1
    rw [Submodule.mem_bot] at h1
    exact hq (congrFun h1 q)
  simp [zeroInput, cssZeroState, Gadget.steaneZeroState, CSSCode.cosetState, hmem]

theorem sum_normSq_eq_one {ι : Type*} [Fintype ι] {ψ : ι → ℂ} (h : star ψ ⬝ᵥ ψ = 1) :
    ∑ x, Complex.normSq (ψ x) = 1 := by
  have h' := congrArg Complex.re h
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at h'
  rw [← h']
  refine sum_congr rfl fun x _ => ?_
  simp [Complex.normSq_apply, Complex.mul_re]

/-- **The Born law of `Z`-type data operators on the logical `|0⟩` input** is the point mass at
the all-zero outcome. -/
theorem zBornLaw_zeroInput {O : Type} [Fintype O] [DecidableEq O] (B : LinearCode F2 V)
    (hB : B ≤ (⊥ : LinearCode F2 V).dual) (z : O → V → F2) :
    zBornLaw (fun o => dataZ (S := S) (T := T) (z o)) (zeroInput (S := S) (T := T) B hB) =
      delta 0 := by
  funext o
  rw [zBornLaw_eq_sum]
  have hterm : ∀ x : Qb V S T → F2,
      (if (fun i => dataZ (S := S) (T := T) (z i) ⬝ᵥ x) = o then
        Complex.normSq (zeroInput (S := S) (T := T) B hB x) else 0) =
      if (0 : O → F2) = o then Complex.normSq (zeroInput (S := S) (T := T) B hB x) else 0 := by
    intro x
    by_cases hx : zeroInput (S := S) (T := T) B hB x = 0
    · simp [hx]
    · have h0 : (fun i => dataZ (S := S) (T := T) (z i) ⬝ᵥ x) = 0 := by
        funext i
        simp [dotProduct_qb, dataZ, zeroInput_data hx]
      rw [h0]
  simp_rw [hterm]
  by_cases ho : o = 0
  · subst ho
    simp [delta, sum_normSq_eq_one (zeroInput_norm (S := S) (T := T) B hB)]
  · simp [delta, ho, Ne.symm ho]

end CSSExtraction

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]

variable (S) in
/-- The idle `X` faults at the start of the experiment on the data qubits of `X`. -/
def idleSet (X : Finset V) : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) :=
  X.image fun q => .idle 0 q .X

omit [DecidableEq V] [Fintype V] in
theorem idle_injective :
    Function.Injective fun q : V => (Mech.idle 0 q .X : Mech V S.sh.nX S.sh.nZ S.sh.W T) :=
  fun _ _ h => (Mech.idle.inj h).2.1

omit [Fintype V] in
theorem idleSet_injective : Function.Injective (idleSet S) :=
  Finset.image_injective idle_injective

omit [Fintype V] in
theorem card_idleSet (X : Finset V) : (idleSet S X).card = X.card :=
  card_image_of_injective _ idle_injective

/-- The flips of a `Z`-supported parity by the idle `X` faults on `X`. -/
theorem sum_flip_idleSet {w : Fin (circT S).numMeas → F2} (hw : ZSupp w) (X : Finset V) :
    ∑ μ ∈ idleSet S X, w ⬝ᵥ (faultModelT S).flipVec μ = ∑ q ∈ X, dReg w 0 q := by
  rw [idleSet, sum_image fun a _ b _ h => idle_injective h]
  refine sum_congr rfl fun q _ => ?_
  rw [flip_idle hw]
  simp [xBit, region_zero_dq]

theorem dReg_zero_mask (r : ℕ) : dReg (S := S) 0 r = 0 := by
  funext q
  simp [dReg, finPart]

variable {O : Type} [Fintype O]

/-- **Idle `X` faults on a logical `X` form a logical fault path**: if the indicator of `X` is
orthogonal to `B` and has odd overlap with the data region of an observable, then the idle `X`
faults on `X` trigger no detector and flip that observable. -/
theorem isLogical_idleSet (B : LinearCode F2 V) (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o)) {X : Finset V}
    (hXB : F2.indicator X ∈ B.dual) {o₁ : O} (ho : dReg (W o₁) 0 ⬝ᵥ F2.indicator X ≠ 0) :
    (memDemTM S E W).IsLogical (F2.indicator (idleSet S X)) := by
  refine ⟨funext fun d => ?_, fun h => ho ?_⟩
  · rw [F2.mulVec_indicator_apply]
    change ∑ μ ∈ idleSet S X, detRowE E d ⬝ᵥ (faultModelT S).flipVec μ = 0
    rw [sum_flip_idleSet (zSupp_detRowE E d), F2.sum_eq_dotProduct_indicator]
    by_cases hd : d ∈ E
    · simp only [detRowE, hd, ↓reduceIte, dReg_zero_mask, zero_dotProduct]
    · simp only [detRowE, hd, ↓reduceIte]
      exact LinearCode.mem_dual.1 hXB _ (hdet d hd).mem_B
  · have h1 := congrFun h o₁
    rw [F2.mulVec_indicator_apply] at h1
    change ∑ μ ∈ idleSet S X, W o₁ ⬝ᵥ (faultModelT S).flipVec μ = 0 at h1
    rwa [sum_flip_idleSet (hWz o₁), F2.sum_eq_dotProduct_indicator] at h1

variable [DecidableEq O]

/-- **The converse of the threshold bound on the logical `|0⟩` input.** Let `X` be a logical `X`
operator (orthogonal to the `Z`-stabilizers `B`, odd overlap with an observable) and let the
detector error model have distance at least `N`. Then for every reference syndrome `d₀` of the
logical `|0⟩` input and every noise distribution `w`, the decoded law of the minimum-weight
decoder is, away from its Born law, at least the total noise weight of the idle `X` fault paths
on the subsets `Y ⊆ X` with `2 |X \ Y| < N`. -/
theorem tvR_born_ge (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) {N : ℕ}
    (hd : (memDemTM S E W).DistGE N) {dec : Decoder (memDemTM S E W)}
    (hmin : dec.IsMinWeight) (d₀ : Fin (T + 2) × Fin S.sh.nZ → F2)
    (hz : ∀ d o, d ≠ d₀ → cleanDetObsProb (circT S) (detectorsTM S E W)
      (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
        (star (zeroInput (S := S.sh) (T := T) B hB))) (d, o) = 0)
    {X : Finset V} (hXB : F2.indicator X ∈ B.dual) {o₁ : O}
    (ho : dReg (W o₁) 0 ⬝ᵥ F2.indicator X ≠ 0)
    {w : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {q : Mech V S.sh.nX S.sh.nZ S.sh.W T → ℝ}
    (hw : IsLocalStochastic w q) :
    ∑ Y ∈ X.powerset with 2 * (X \ Y).card < N, w (idleSet S Y) ≤
      tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
          (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
            (star (zeroInput (S := S.sh) (T := T) B hB))) w)
        (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
          (zeroInput (S := S.sh) (T := T) B hB))) := by
  rw [zBornLaw_zeroInput]
  have hdet' : ∀ x, cleanDetObsProb (circT S) (detectorsTM S E W)
      (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
        (star (zeroInput (S := S.sh) (T := T) B hB))) x = if x = (d₀, 0) then 1 else 0 := by
    rintro ⟨d, o⟩
    by_cases hdd : d = d₀
    · subst hdd
      have hsum := sum_cleanDetObsProb_circT ⊥ B hB (zeroInput_mem (S := S.sh) (T := T) B hB) E
        W hWz hWX o
      rw [Finset.sum_eq_single d (fun d' _ hd' => hz d' o hd')
        (fun h => absurd (mem_univ _) h), zBornLaw_zeroInput] at hsum
      rw [hsum]
      simp [delta, Prod.ext_iff]
    · rw [hz d o hdd]
      simp [Prod.ext_iff, hdd]
  rw [← sum_image (s := X.powerset.filter fun Y => 2 * (X \ Y).card < N)
    (g := idleSet S) fun a _ b _ h => idleSet_injective h]
  refine le_tvDist_mixedDecodedOutLaw_of_half _ _ _ hmin hd _ d₀ 0 hdet' hw.nonneg
    hw.sum_eq_one _ fun F hF => ?_
  obtain ⟨Y, hY, rfl⟩ := mem_image.1 hF
  obtain ⟨hYX, hcard⟩ := mem_filter.1 hY
  rw [mem_powerset] at hYX
  refine ⟨F2.indicator (idleSet S (X \ Y)), ?_, ?_⟩
  · have key : (F2.indicator (idleSet S Y) + F2.indicator (idleSet S (X \ Y)) :
        Mech V S.sh.nX S.sh.nZ S.sh.W T → F2) = F2.indicator (idleSet S X) := by
      rw [F2.indicator_add_indicator, idleSet, idleSet, ← image_union,
        union_sdiff_of_subset hYX]
      · rfl
      · exact (disjoint_image (idle_injective (S := S))).2 disjoint_sdiff
    have h := isLogical_idleSet B E hdet W hWz hXB ho
    rw [← key] at h
    exact h
  · have h1 := F2.hammingNorm_indicator (idleSet S (X \ Y))
    rw [card_idleSet] at h1
    refine lt_of_eq_of_lt ?_ hcard
    congr 1

/-- **The two-sided threshold bound.** For the minimum-weight decoder there is one reference
syndrome `d₀` for which both of the following hold.
* Upper bound: on every input of the patch code, the decoded law is the Born law up to the
  cluster bound of order `p^{N/2}`.
* Lower bound: on the logical `|0⟩` input, the decoded law is, away from the Born law, at least
  the noise weight of the idle `X` fault paths covering more than half of any logical `X`. -/
theorem tvR_born_two_sided (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (hsub : S.IsSub) (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {N : ℕ} (hN1 : 1 ≤ N) (hd : (memDemTM S E W).DistGE N)
    {dec : Decoder (memDemTM S E W)} (hmin : dec.IsMinWeight) :
    ∃ d₀ : Fin (T + 2) × Fin S.sh.nZ → F2,
      (∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateCodeB (S := S.sh) (T := T) ⊥ B hB).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) ^ N /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p)) ∧
      ∀ {X : Finset V}, F2.indicator X ∈ B.dual → ∀ {o₁ : O},
        dReg (W o₁) 0 ⬝ᵥ F2.indicator X ≠ 0 →
        ∀ {w : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ}
          {q : Mech V S.sh.nX S.sh.nZ S.sh.W T → ℝ}, IsLocalStochastic w q →
          ∑ Y ∈ X.powerset with 2 * (X \ Y).card < N, w (idleSet S Y) ≤
            tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
                (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
                  (star (zeroInput (S := S.sh) (T := T) B hB))) w)
              (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (zeroInput (S := S.sh) (T := T) B hB))) := by
  obtain ⟨d₀, hz⟩ := FlatCircuit.cleanDetObsProb_eq_zero_of_isDeterministic (O := O)
    (circT S) measHermitian_circT (detectorsTM S E W) (stateCodeB (S := S.sh) (T := T) ⊥ B hB)
    (detectorsTM_isDeterministic_B ⊥ B hB E W hdet)
    (fun d => isCommutingCheck_of_zSupp (zSupp_detRowE E d))
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_, fun hXB _ ho _ _ hw =>
    tvR_born_ge B hB E hdet W hWz hWX hd hmin d₀
      (hz (zeroInput_mem (S := S.sh) (T := T) B hB)) hXB ho hw⟩
  have hlaw : cleanObsLaw (circT S) (detectorsTM S E W) (vecMulVec ψ (star ψ)) d₀ =
      zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ := by
    funext o
    rw [← sum_cleanDetObsProb_circT ⊥ B hB hψ E W hWz hWX o, cleanObsLaw,
      Finset.sum_eq_single d₀ (fun d _ hd => hz hψ d o hd) (fun h => absurd (mem_univ _) h)]
  rw [← hlaw]
  exact qicCircuit_decoded_tv_le_random_of_ldpc (circT S) (detectorsTM S E W) (faultModelT S)
    hmin.isClusterHalving (degree_memDemTM_le hsub E hconst W hX hZ) (one_le_memDelta _ _ _) hd
    hN1 _ d₀ (hz hψ) (isProbDist_cleanObsLaw (circT S) measHermitian_circT _ hnorm d₀ (hz hψ))
    hw hp0 hp

end TVExtraction
