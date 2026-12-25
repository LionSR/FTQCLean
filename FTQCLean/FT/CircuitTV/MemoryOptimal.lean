/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.DepolOptimal
import FTQCLean.FT.DecoderLower
import FTQCLean.FT.MinWeightUnion

/-!
# Minimum-weight decoding of surface-code memory is order-optimal

For odd distance `d`, minimum-weight decoding of the rotated surface-code memory fails with
probability of exact order `p^((d+1)/2)` as `p → 0`, and no decoder does better.
* On every input, the decoded law is the Born law of logical `Z` up to
  `C(|faults|, (d+1)/2) p^((d+1)/2)`, for every local stochastic noise of rate `p`, with no
  threshold condition (the union bound, `FT/MinWeightUnion.lean`).
* On the logical `|0⟩` input under depolarizing noise, every decoder is at least of this order away
  from the Born law. Split the weight-`d` logical `X` of the first column into `Y` and its
  complement: idle faults on `Y` and on the complement have the same syndrome but flip the logical
  differently, so every decoder gets one of them wrong.

## Main results

* `TVExtraction.tvR_born_union_two_sided`: the union upper bound and the converse lower bound
  with one reference syndrome, for the time-varying extraction circuits.
* `TVExtraction.tvR_any_ge`: for every decoder, on the logical `|0⟩` input, the decoded law is at
  least `∑_Y min (w(idle Y), w(idle (X \ Y)))` away from the Born law.
* `TVExtraction.tvR_born_optimal`, `TVExtraction.tvR_threshold_optimal`: the union bound and the
  cluster bound for minimum-weight decoding, with the lower bound for every decoder.
* `TVChain.memoryR_optimal_depol`: **minimum-weight decoding of surface-code memory is
  order-optimal**: for odd `d`, it reaches `C(|faults|, (d+1)/2) p^((d+1)/2)` on every input,
  and no decoder does better than `C(d, (d+1)/2) (p/16)^((d+1)/2) (1 - p)^L` on the logical
  `|0⟩` input.
* `TVChain.memoryR_order_depol`: the exact order `p^((d+1)/2)` of the decoded error.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open MinWeightConverse FTQCLean.Semantics

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]
variable {O : Type} [Fintype O] [DecidableEq O]

/-- **The union bound at the reference syndrome** (`exists_refSyndrome`): the minimum-weight
decoded law is the Born law up to `C(|faults|, ⌈N/2⌉) p^⌈N/2⌉`, for every noise rate `p`. -/
theorem tvR_born_le_union (A B : LinearCode F2 V) (hAB : B ≤ A.dual)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (W : O → Fin (circT S).numMeas → F2)
    (hWz : ∀ o, ZSupp (W o)) (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0)
    {N : ℕ} (hN1 : 1 ≤ N) (hd : (memDemTM S E W).DistGE N)
    {dec : Decoder (memDemTM S E W)} (hmin : dec.IsMinWeight)
    {d₀ : Fin (T + 2) × Fin S.sh.nZ → F2} {ψ : (Qb V S.sh T → F2) → ℂ}
    (hψ : ψ ∈ (stateCodeB (S := S.sh) (T := T) A B hAB).codeSpace) (hz : ∀ d o, d ≠ d₀ →
      cleanDetObsProb (circT S) (detectorsTM S E W) (vecMulVec ψ (star ψ)) (d, o) = 0)
    (hnorm : star ψ ⬝ᵥ ψ = 1) {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic wt (fun _ => p)) (hp0 : 0 ≤ p) :
    statDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
        (vecMulVec ψ (star ψ)) wt)
      (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
      ((Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T)).choose ((N + 1) / 2) : ℝ) *
        p ^ ((N + 1) / 2) := by
  rw [← cleanObsLaw_circT A B hAB hψ E W hWz hWX hz]
  exact qicCircuit_decoded_tv_le_minWeight_union (circT S) (detectorsTM S E W) (faultModelT S)
    hmin hd hN1 _ d₀ hz (isProbDist_cleanObsLaw (circT S) measHermitian_circT _ hnorm d₀ hz)
    hw hp0

/-- **The two-sided union bound.** For the minimum-weight decoder there is one reference
syndrome `d₀` for which both of the following hold.
* Upper bound: on every input of the patch code, for every local stochastic noise of rate `p`,
  the decoded law is the Born law up to `C(|faults|, ⌈N/2⌉) p^⌈N/2⌉`.
* Lower bound: on the logical `|0⟩` input, the decoded law is, away from the Born law, at least
  the noise weight of the idle `X` fault paths covering more than half of any logical `X`. -/
theorem tvR_born_union_two_sided (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0)
    {N : ℕ} (hN1 : 1 ≤ N) (hd : (memDemTM S E W).DistGE N)
    {dec : Decoder (memDemTM S E W)} (hmin : dec.IsMinWeight) :
    ∃ d₀ : Fin (T + 2) × Fin S.sh.nZ → F2,
      (∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateCodeB (S := S.sh) (T := T) ⊥ B hB).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p →
          statDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
            ((Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T)).choose ((N + 1) / 2) : ℝ) *
              p ^ ((N + 1) / 2)) ∧
      ∀ {X : Finset V}, F2.indicator X ∈ B.dual → ∀ {o₁ : O},
        dReg (W o₁) 0 ⬝ᵥ F2.indicator X ≠ 0 →
        ∀ {w : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ}
          {q : Mech V S.sh.nX S.sh.nZ S.sh.W T → ℝ}, IsLocalStochastic w q →
          ∑ Y ∈ X.powerset with 2 * (X \ Y).card < N, w (idleSet S Y) ≤
            statDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
                (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
                  (star (zeroInput (S := S.sh) (T := T) B hB))) w)
              (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (zeroInput (S := S.sh) (T := T) B hB))) := by
  obtain ⟨d₀, hz⟩ := exists_refSyndrome ⊥ B hB E hdet W
  exact ⟨d₀, fun hψ hnorm _ _ hw hp0 =>
    tvR_born_le_union ⊥ B hB E W hWz hWX hN1 hd hmin hψ (hz hψ) hnorm hw hp0,
    fun hXB _ ho _ _ hw => tvR_born_ge B hB E hdet W hWz hWX hd hmin d₀
      (hz (zeroInput_mem (S := S.sh) (T := T) B hB)) hXB ho hw⟩

omit [Fintype V] in
/-- Splitting a set of data qubits is splitting its set of idle faults. -/
theorem sum_powersetCard_idleSet (X : Finset V) (k : ℕ)
    (f : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ) :
    ∑ Y ∈ X.powersetCard k, f (idleSet S Y) (idleSet S (X \ Y)) =
      ∑ F ∈ (idleSet S X).powersetCard k, f F (idleSet S X \ F) := by
  have h := powersetCard_map ⟨_, idle_injective (S := S)⟩ k X
  rw [map_eq_image, Function.Embedding.coeFn_mk] at h
  rw [idleSet, h, sum_map]
  refine sum_congr rfl fun Y hY => ?_
  rw [idleSet, idleSet, image_sdiff_of_injOn idle_injective.injOn (mem_powersetCard.1 hY).1]
  simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, map_eq_image,
    Function.Embedding.coeFn_mk]

/-- **The lower bound for every decoder on the logical `|0⟩` input.** Let `X` be a logical `X`
operator (orthogonal to `B`, odd overlap with an observable) and `|X| < 2k`. For every decoder,
every reference syndrome `d₀` of the logical `|0⟩` input and every noise distribution `w`, the
decoded law is, away from the Born law, at least the sum over the `k`-subsets `Y ⊆ X` of
`min (w (idle faults on Y)) (w (idle faults on X \ Y))`. -/
theorem tvR_any_ge (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) (dec : Decoder (memDemTM S E W))
    (d₀ : Fin (T + 2) × Fin S.sh.nZ → F2)
    (hz : ∀ d o, d ≠ d₀ → cleanDetObsProb (circT S) (detectorsTM S E W)
      (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
        (star (zeroInput (S := S.sh) (T := T) B hB))) (d, o) = 0)
    {X : Finset V} (hXB : F2.indicator X ∈ B.dual) {o₁ : O}
    (ho : dReg (W o₁) 0 ⬝ᵥ F2.indicator X ≠ 0) {k : ℕ} (hk : X.card < 2 * k)
    {w : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {q : Mech V S.sh.nX S.sh.nZ S.sh.W T → ℝ}
    (hw : IsLocalStochastic w q) :
    ∑ Y ∈ X.powersetCard k, min (w (idleSet S Y)) (w (idleSet S (X \ Y))) ≤
      statDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
          (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
            (star (zeroInput (S := S.sh) (T := T) B hB))) w)
        (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
          (zeroInput (S := S.sh) (T := T) B hB))) := by
  rw [zBornLaw_zeroInput, sum_powersetCard_idleSet X k fun F F' => min (w F) (w F')]
  exact le_tvDist_mixedDecodedOutLaw_powersetCard _ _ _ dec _ d₀ 0
    (cleanDetObsProb_zeroInput B hB E W hWz hWX hz) hw.nonneg hw.sum_eq_one
    (isLogical_idleSet B E hdet W hWz hXB ho) ((card_idleSet (S := S) X).trans_lt hk)

/-- **Order-optimality of minimum-weight decoding.** There is one reference syndrome `d₀` for
which both of the following hold.
* Upper bound: on every input of the patch code, for every local stochastic noise of rate `p`,
  the decoded law is the Born law up to `C(|faults|, ⌈N/2⌉) p^⌈N/2⌉`.
* Lower bound for every decoder: on the logical `|0⟩` input, the decoded law is, away from the
  Born law, at least `∑_Y min (w(idle Y), w(idle (X \ Y)))` over the `k`-subsets of any logical
  `X` with `|X| < 2k`. -/
theorem tvR_born_optimal (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0)
    {N : ℕ} (hN1 : 1 ≤ N) (hd : (memDemTM S E W).DistGE N)
    {dec : Decoder (memDemTM S E W)} (hmin : dec.IsMinWeight) :
    ∃ d₀ : Fin (T + 2) × Fin S.sh.nZ → F2,
      (∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateCodeB (S := S.sh) (T := T) ⊥ B hB).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p →
          statDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
            ((Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T)).choose ((N + 1) / 2) : ℝ) *
              p ^ ((N + 1) / 2)) ∧
      ∀ (dec' : Decoder (memDemTM S E W)) {X : Finset V}, F2.indicator X ∈ B.dual →
        ∀ {o₁ : O}, dReg (W o₁) 0 ⬝ᵥ F2.indicator X ≠ 0 → ∀ {k : ℕ}, X.card < 2 * k →
        ∀ {w : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ}
          {q : Mech V S.sh.nX S.sh.nZ S.sh.W T → ℝ}, IsLocalStochastic w q →
          ∑ Y ∈ X.powersetCard k, min (w (idleSet S Y)) (w (idleSet S (X \ Y))) ≤
            statDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec' d₀
                (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
                  (star (zeroInput (S := S.sh) (T := T) B hB))) w)
              (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (zeroInput (S := S.sh) (T := T) B hB))) := by
  obtain ⟨d₀, hz⟩ := exists_refSyndrome ⊥ B hB E hdet W
  exact ⟨d₀, fun hψ hnorm _ _ hw hp0 =>
    tvR_born_le_union ⊥ B hB E W hWz hWX hN1 hd hmin hψ (hz hψ) hnorm hw hp0,
    fun dec' _ hXB _ ho _ hk _ _ hw => tvR_any_ge B hB E hdet W hWz hWX dec' d₀
      (hz (zeroInput_mem (S := S.sh) (T := T) B hB)) hXB ho hk hw⟩

/-- **Threshold and optimality.** There is one reference syndrome `d₀` for which both of the
following hold.
* Upper bound for minimum-weight decoding: on every input `ψ` of the code, below threshold, the
  decoded law is the Born law of the observables up to the cluster bound
  `|faults| / (e Δ) · (2 e Δ √p)^N / (1 - 2 e Δ √p)`.
* Lower bound for every decoder: on the logical `|0⟩` input, the decoded law is, away from the
  Born law, at least `∑_Y min (w(idle Y), w(idle (X \ Y)))` over the `k`-subsets of any logical
  `X` with `|X| < 2k`. -/
theorem tvR_threshold_optimal (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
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
          statDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) ^ N /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p)) ∧
      ∀ (dec' : Decoder (memDemTM S E W)) {X : Finset V}, F2.indicator X ∈ B.dual →
        ∀ {o₁ : O}, dReg (W o₁) 0 ⬝ᵥ F2.indicator X ≠ 0 → ∀ {k : ℕ}, X.card < 2 * k →
        ∀ {w : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ}
          {q : Mech V S.sh.nX S.sh.nZ S.sh.W T → ℝ}, IsLocalStochastic w q →
          ∑ Y ∈ X.powersetCard k, min (w (idleSet S Y)) (w (idleSet S (X \ Y))) ≤
            statDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec' d₀
                (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
                  (star (zeroInput (S := S.sh) (T := T) B hB))) w)
              (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (zeroInput (S := S.sh) (T := T) B hB))) := by
  obtain ⟨d₀, hz⟩ := exists_refSyndrome ⊥ B hB E hdet W
  exact ⟨d₀, fun hψ hnorm _ _ hw hp0 hp =>
    tvR_born_le ⊥ B hB hsub E hconst W hWz hWX hX hZ hN1 hd
      hmin.isClusterHalving hψ (hz hψ) hnorm hw hp0 hp,
    fun dec' _ hXB _ ho _ hk _ _ hw =>
      tvR_any_ge B hB E hdet W hWz hWX dec' d₀ (hz (zeroInput_mem (S := S.sh) (T := T) B hB)) hXB
      ho hk hw⟩

end TVExtraction

namespace TVChain

/-- **Minimum-weight decoding of surface-code memory is order-optimal.** For odd distance `d`,
there is one reference syndrome `d₀` for the `3d`-round memory of the distance-`d` rotated surface
code such that:
* the minimum-weight decoder reaches the Born law of logical `Z` up to
  `C(|faults|, (d+1)/2) p^((d+1)/2)`, on every input and under every local stochastic noise of
  rate `p ≥ 0`;
* **no decoder** does better than `C(d, (d+1)/2) (p/16)^((d+1)/2) (1 - p)^L` on the logical `|0⟩`
  input under depolarizing noise of strength `p ∈ [0, 1]`.

So the decoded error of surface-code memory is of exact order `p^((d+1)/2)`, and the minimum-weight
decoder reaches it. -/
theorem memoryR_optimal_depol (d : ℕ) (hd : 1 ≤ d) (hodd : d % 2 = 1) :
    ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d 0) d) (rectSched (chainR d 0) d) (3 * d) → F2) → ℂ},
        ψ ∈ (patchCode d 0 (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
            (rectSched (chainR d 0) d).nZ 4 (3 * d)) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) → 0 ≤ p →
          statDist (mixedDecodedOutLaw (circT (memS d)) (detectorsTM (memS d) (memE d) (memW d))
              (faultModelT (memS d)) (memDemTM (memS d) (memE d) (memW d)).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) w)
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := 3 * d)
              (chainLog d 0 o)) ψ)) ≤
            ((Fintype.card (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
                (rectSched (chainR d 0) d).nZ 4 (3 * d))).choose ((d + 1) / 2) : ℝ) *
              p ^ ((d + 1) / 2)) ∧
      ∀ (dec : Decoder (memDemTM (memS d) (memE d) (memW d))) {p : ℝ}, 0 ≤ p → p ≤ 1 →
        ((d.choose ((d + 1) / 2) : ℕ) : ℝ) * ((p / 16) ^ ((d + 1) / 2) *
            (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
              Loc (RQ (chainR d 0) d) (rectSched (chainR d 0) d))) ≤
          statDist (mixedDecodedOutLaw (circT (memS d)) (detectorsTM (memS d) (memE d) (memW d))
              (faultModelT (memS d)) dec d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d 0) d) (T := 3 * d) (patchZ d 0)
                  (patchZ_le_dual_bot d 0))
                (star (zeroInput (S := rectSched (chainR d 0) d) (T := 3 * d) (patchZ d 0)
                  (patchZ_le_dual_bot d 0))))
              (depolWeight (rectSched (chainR d 0) d) (3 * d) p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := 3 * d)
              (chainLog d 0 o)) (zeroInput (S := rectSched (chainR d 0) d) (T := 3 * d)
                (patchZ d 0) (patchZ_le_dual_bot d 0)))) := by
  have hM := windows_ghz d 0
  have hW := chainW_detCond_bot hd hM
  have e := dataZ_dReg_chainW hd hM
  obtain ⟨d₀, hz⟩ := exists_refSyndrome (S := memS d) ⊥ (patchZ d 0)
    (patchZ_le_dual_bot d 0) (memE d) detCond_patchZ (memW d)
  obtain ⟨G, hG, hlog, hcard⟩ := exists_spacelike_logical hd hM
  refine ⟨d₀, fun hψ hnorm _ _ hw hp0 => ?_, fun dec p hp0 hp1 => ?_⟩
  · have h := tvR_born_le_union (S := memS d) ⊥ (patchZ d 0) (patchZ_le_dual_bot d 0) (memE d)
      (memW d) (fun o => (hW o).1) (fun o => (hW o).2.2) hd (distGE_chS hd 0)
      (DistProblem.isMinWeight_minWeightDecoder _) hψ (hz hψ) hnorm hw hp0
    rwa [e] at h
  · have h := tvR_depol_logical_ge (S := memS d) (patchZ d 0) (patchZ_le_dual_bot d 0) (memE d)
      (memW d) (fun o => (hW o).1) (fun o => (hW o).2.2) dec d₀ (hz (zeroInput_mem _ _)) hG hlog
      (k := (d + 1) / 2) (by omega) (by omega) hp0 hp1
    rw [e, hcard] at h
    exact (choose_mul_pow_card_le hd 0 (by omega) _ hp0 hp1).trans h

/-- **The exact order of the decoded error of surface-code memory.** For odd distance `d`, there
is one reference syndrome `d₀` for which the minimum-weight decoded `3d`-round memory of the
distance-`d` rotated surface code satisfies:
* on every input `ψ` of the patch and under every local stochastic noise of rate `p ≥ 0`, the
  decoded law is the Born law of logical `Z` up to `C(|faults|, (d+1)/2) p^((d+1)/2)`;
* on the logical `|0⟩` input under depolarizing noise of strength `p ∈ [0, 1]`, it is at least
  `C(d, (d+1)/2) (p/16)^((d+1)/2) (1 - p)^L` away from the Born law (`L` the number of
  locations).
So for fixed `d` the decoded error is of exact order `p^((d+1)/2)` as `p → 0`. -/
theorem memoryR_order_depol (d : ℕ) (hd : 1 ≤ d) (hodd : d % 2 = 1) :
    ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d 0) d) (rectSched (chainR d 0) d) (3 * d) → F2) → ℂ},
        ψ ∈ (patchCode d 0 (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
            (rectSched (chainR d 0) d).nZ 4 (3 * d)) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) → 0 ≤ p →
          statDist (mixedDecodedOutLaw (circT (memS d)) (detectorsTM (memS d) (memE d) (memW d))
              (faultModelT (memS d)) (memDemTM (memS d) (memE d) (memW d)).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) w)
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := 3 * d)
              (chainLog d 0 o)) ψ)) ≤
            ((Fintype.card (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
                (rectSched (chainR d 0) d).nZ 4 (3 * d))).choose ((d + 1) / 2) : ℝ) *
              p ^ ((d + 1) / 2)) ∧
      ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
        ((d.choose ((d + 1) / 2) : ℕ) : ℝ) * ((p / 16) ^ ((d + 1) / 2) *
            (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
              Loc (RQ (chainR d 0) d) (rectSched (chainR d 0) d))) ≤
          statDist (mixedDecodedOutLaw (circT (memS d)) (detectorsTM (memS d) (memE d) (memW d))
              (faultModelT (memS d)) (memDemTM (memS d) (memE d) (memW d)).minWeightDecoder d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d 0) d) (T := 3 * d) (patchZ d 0)
                  (patchZ_le_dual_bot d 0))
                (star (zeroInput (S := rectSched (chainR d 0) d) (T := 3 * d) (patchZ d 0)
                  (patchZ_le_dual_bot d 0))))
              (depolWeight (rectSched (chainR d 0) d) (3 * d) p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := 3 * d)
              (chainLog d 0 o)) (zeroInput (S := rectSched (chainR d 0) d) (T := 3 * d)
                (patchZ d 0) (patchZ_le_dual_bot d 0)))) := by
  obtain ⟨d₀, hup, hlow⟩ := memoryR_optimal_depol d hd hodd
  exact ⟨d₀, hup, hlow _⟩

end TVChain
