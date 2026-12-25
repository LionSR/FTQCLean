/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Threshold

/-!
# Several observables and final-readout cuts for time-varying extraction

A logical gadget is correct when the *joint* law of its logical outcomes is the ideal one: for
lattice surgery, the outcome of the logical measurement together with the logical readouts of the
patches afterwards. The detectors `detectorsTM S E W` carry any family `W : O → masks` of
observables; the check matrix is the same as for a single observable, so locality and degree carry
over, and the distance is the least distance of the single observables (`distGE_memDemTM`).

Final readout parities `obsRow zL` are certified by readout cuts as for the fixed-schedule memory
(`distGE_memDemT_readout`), with representatives `zL + Σ_b λ b · hZ T b` built from the checks of
the last round that are compared in every round.

## Main results

* `TVExtraction.distGE_memDemTM`: the distance with several observables.
* `TVExtraction.tvM_decoded_tv_le`: the threshold bound for the joint law of several observables.
* `TVExtraction.distGE_memDemT_readout`: the distance of a final readout parity from disjoint,
  hook-safe representatives.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]

variable (S) in
/-- The detectors (the comparisons outside `E`) and the observables `W`. -/
noncomputable def detectorsTM {O : Type} [Fintype O] (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) :
    DetectorData (circT S) (Fin (T + 2) × Fin S.sh.nZ) O where
  det := Matrix.of fun d => detRowE E d
  obs := Matrix.of W

variable (S) in
/-- The detector error model with the observables `W`. -/
noncomputable def memDemTM {O : Type} [Fintype O] (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) :
    DistProblem (Fin (T + 2) × Fin S.sh.nZ) O (Mech V S.sh.nX S.sh.nZ S.sh.W T) :=
  dem (circT S) (detectorsTM S E W) (faultModelT S)

variable {O : Type} [Fintype O]

theorem memDemTM_H (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (w : Fin (circT S).numMeas → F2) :
    (memDemTM S E W).H = (memDemT S E w).H := rfl

/-- **The distance with several observables** is at least `D` if it is for each observable. -/
theorem distGE_memDemTM (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) {D : ℕ} (h : ∀ o, (memDemT S E (W o)).DistGE D) :
    (memDemTM S E W).DistGE D := by
  intro f ⟨hH, hL⟩
  obtain ⟨o, ho⟩ : ∃ o, ((memDemTM S E W).L *ᵥ f) o ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hL (funext h')
  refine h o f ⟨hH, fun h0 => ho ?_⟩
  exact congrFun h0 ()

theorem detectorsTM_isStateDeterministic (A : LinearCode F2 V)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (W : O → Fin (circT S).numMeas → F2)
    (hdet : ∀ d ∉ E, DetCond A (detRow d : Fin (circT S).numMeas → F2))
    (hW : ∀ o, DetCond A (W o)) :
    (detectorsTM S E W).IsStateDeterministic (stateCode (S := S.sh) (T := T) A) :=
  ⟨fun d => (detectorsT_isStateDeterministic A E 0 hdet
      ⟨zSupp_zero, by rw [dReg_zero]; exact A.dual.zero_mem,
        fun r a => by rw [dReg_zero]; exact dotProduct_zero _⟩).1 d,
    fun o => deterministicCheck_of_dReg A (hW o).1 (hW o).2.1 (hW o).2.2⟩

theorem degree_memDemTM_le (hsub : S.IsSub) (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (hconst : ∀ d ∉ E, ConstAt S d) (W : O → Fin (circT S).numMeas → F2) {cX cZ : ℕ}
    (hX : ∀ q, (univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    (μ : Mech V S.sh.nX S.sh.nZ S.sh.W T) :
    ((memDemTM S E W).adjGraph.neighborFinset μ).card ≤ memDelta S.sh.W cX cZ := by
  refine DistProblem.degree_le_of_footprint (memDemTM S E W) mechLoc (Rel (S := S.sh))
    (fun l => card_fiber_mechLoc_le l) (fun d => ?_) (fun l => ?_)
    (fun d μ h => H_support hsub E hconst 0 h) μ
  · obtain ⟨t, b⟩ := d
    calc (univ.filter fun l => Rel (S := S.sh) (t, b) l).card
        ≤ ((univ.filter fun r => RoundOK t r) ×ˢ
            (univ.filter fun g => Nb (S := S.sh) b g)).card := by
          refine card_le_card fun l hl => ?_
          simp only [mem_filter, mem_univ, true_and] at hl
          exact mem_product.2 ⟨by simpa using hl.1, by simpa using hl.2⟩
      _ ≤ 2 * nbR S.sh.W cX cZ := by
          rw [card_product]
          exact Nat.mul_le_mul (card_roundOK_le t) (card_nb_le hX hZ b)
  · obtain ⟨r, g⟩ := l
    calc (univ.filter fun d => Rel (S := S.sh) d (r, g)).card
        ≤ ((univ.filter fun t => RoundOK t r) ×ˢ
            (univ.filter fun b => Nb (S := S.sh) b g)).card := by
          refine card_le_card fun d hd => ?_
          simp only [mem_filter, mem_univ, true_and] at hd
          exact mem_product.2 ⟨by simpa using hd.1, by simpa using hd.2⟩
      _ ≤ 2 * nbC S.sh.W cZ := by
          rw [card_product]
          exact Nat.mul_le_mul (card_roundOK_le' r) (card_nb_right_le hZ g)

/-- **Circuit-level threshold for the joint law of several observables.** -/
theorem tvM_decoded_tv_le [DecidableEq O] (A : LinearCode F2 V) (hsub : S.IsSub)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond A (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hW : ∀ o, DetCond A (W o)) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {D : ℕ} (hD1 : 1 ≤ D) (hdist : (memDemTM S E W).DistGE D)
    {dec : Decoder (memDemTM S E W)} (hdec : dec.IsClusterHalving) :
    ∃ (d₀ : Fin (T + 2) × Fin S.sh.nZ → F2) (o₀ : O → F2),
      ∀ {ψ : (Qb V S.sh T → F2) → ℂ}, ψ ∈ (stateCode (S := S.sh) (T := T) A).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) wt) (liftIdeal (PostSelect.dirac o₀)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) ^ D /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) :=
  qicCircuit_decoded_tv_le_of_isStateDeterministic (circT S) measHermitian_circT
    (detectorsTM S E W) (faultModelT S) (stateCode (S := S.sh) (T := T) A)
    (detectorsTM_isStateDeterministic A E W hdet hW)
    (fun d => isCommutingCheck_of_zSupp (zSupp_detRowE E d))
    (fun o => isCommutingCheck_of_zSupp (hW o).1) hdec
    (degree_memDemTM_le hsub E hconst W hX hZ) (one_le_memDelta _ _ _) hdist hD1

/-! ### Final-readout cuts -/

theorem obsRow_add (z z' : V → F2) :
    (obsRow (z + z') : Fin (circT S).numMeas → F2) = obsRow z + obsRow z' := by
  simp only [obsRow, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem obsRow_sum {ι : Type*} (s : Finset ι) (z : ι → V → F2) :
    (obsRow (∑ i ∈ s, z i) : Fin (circT S).numMeas → F2) = ∑ i ∈ s, obsRow (z i) := by
  simp only [obsRow, Finset.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem obsRow_smul (c : F2) (z : V → F2) :
    (obsRow (c • z) : Fin (circT S).numMeas → F2) = c • obsRow z := by
  simp only [obsRow, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

/-- **All comparisons of a check** add up to the final readout parity of its last-round support. -/
theorem sum_detRow_all (b : Fin S.sh.nZ) :
    ∑ t : Fin (T + 2), (detRow (t, b) : Fin (circT S).numMeas → F2) =
      obsRow (S.hZ (Fin.last T) b) := by
  have hsplit : ∀ t : Fin (T + 2), (detRow (t, b) : Fin (circT S).numMeas → F2) =
      (if t.val ≤ T then (1 : F2) else 0) • detRow (t, b) +
        (if t = Fin.last (T + 1) then (1 : F2) else 0) • detRow (t, b) := by
    intro t
    by_cases h : t.val ≤ T
    · have : t ≠ Fin.last (T + 1) := fun h' => by rw [h'] at h; simp at h
      simp [h, this]
    · have : t = Fin.last (T + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
      simp [this]
  rw [Finset.sum_congr rfl fun t _ => hsplit t, Finset.sum_add_distrib, sum_detRow_le b T le_rfl]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hlast : (detRow (Fin.last (T + 1), b) : Fin (circT S).numMeas → F2) =
      obsRow (S.hZ (Fin.last T) b) + mZ (Fin.last T) b := by
    simp [detRow, obsRow]
  rw [hlast, show (⟨T, by omega⟩ : Fin (T + 1)) = Fin.last T from rfl, add_left_comm,
    F2.vec_add_self, add_zero]

/-- The flip of a final readout parity by an `X`-check gate fault is its hook flip. -/
theorem readoutFlip_xg' (z : V → F2) (r : Fin (T + 1)) (a : Fin S.sh.nX) (k : Fin S.sh.W)
    (τa τq : Option SinglePauliType) :
    readoutFlip (S := S) z (.xg r a k τa τq) = hookFlipT S r z a k (oxBit τa) (oxBit τq) :=
  readoutFlip_xg z r a k τa τq

/-- **Disjoint readout cuts** for time-varying extraction. -/
theorem readoutFlip_disjT {D : ℕ} {z : Fin D → V → F2}
    (hdisj : ∀ q i j, z i q ≠ 0 → z j q ≠ 0 → i = j)
    (hhook : ∀ r a k u v i j, hookFlipT S r (z i) a k u v ≠ 0 →
      hookFlipT S r (z j) a k u v ≠ 0 → i = j)
    (hXz : ∀ i r a, S.hX r a ⬝ᵥ z i = 0) (μ : Mech V S.sh.nX S.sh.nZ S.sh.W T) (i j : Fin D)
    (hi : readoutFlip (S := S) (z i) μ ≠ 0) (hj : readoutFlip (S := S) (z j) μ ≠ 0) : i = j := by
  cases μ with
  | idle r q τ =>
      rw [readoutFlip_idle] at hi hj
      exact hdisj q i j (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hj)
  | xg r a k τa τq =>
      rw [readoutFlip_xg'] at hi hj
      exact hhook r a k _ _ i j hi hj
  | zg r b k τq τb =>
      rw [readoutFlip_zg] at hi hj
      exact eq_of_zAt_ne hdisj (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hj)
  | prepX r a τ =>
      rw [readoutFlip_prepX, hXz, mul_zero] at hi
      exact absurd rfl hi
  | prepZ r b τ =>
      rw [readoutFlip_prepZ] at hi
      exact absurd rfl hi
  | roZ r b =>
      rw [readoutFlip_roZ] at hi
      exact absurd rfl hi
  | roF q =>
      rw [readoutFlip_roF] at hi hj
      exact hdisj q i j hi hj

/-- **The distance of a final readout parity.** Let `z i = zL + Σ_b λ i b · hZ T b` (`i < D`) be
representatives built from checks that are compared in every round (`λ i` vanishes on the checks
of the excluded comparisons), with disjoint supports, hook-safe and commuting with all `X`-checks
of all rounds. Then every undetected fault flipping the final readout of `zL` has weight at least
`D`. -/
theorem distGE_memDemT_readout {D : ℕ} (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (zL : V → F2)
    (z : Fin D → V → F2) (lam : Fin D → Fin S.sh.nZ → F2)
    (hz : ∀ i, z i = zL + ∑ b, lam i b • S.hZ (Fin.last T) b)
    (hlam : ∀ i, ∀ c ∈ E, lam i c.2 = 0)
    (hdisj : ∀ q i j, z i q ≠ 0 → z j q ≠ 0 → i = j)
    (hhook : ∀ r a k u v i j, hookFlipT S r (z i) a k u v ≠ 0 →
      hookFlipT S r (z j) a k u v ≠ 0 → i = j)
    (hXz : ∀ i r a, S.hX r a ⬝ᵥ z i = 0) :
    (memDemT S E (obsRow zL)).DistGE D := by
  refine DistProblem.distGE_of_cuts _ (fun i c => lam i c.2)
    (fun i μ => readoutFlip (S := S) (z i) μ) (fun i μ => ?_) (readoutFlip_disjT hdisj hhook hXz)
  have hrow : ∑ c, lam i c.2 • detRowE E c + obsRow zL =
      (obsRow (z i) : Fin (circT S).numMeas → F2) := by
    have h1 : ∀ c, lam i c.2 • detRowE E c =
        lam i c.2 • (detRow c : Fin (circT S).numMeas → F2) := by
      intro c
      unfold detRowE
      split_ifs with hc
      · rw [hlam i c hc, zero_smul, zero_smul]
      · rfl
    simp only [h1]
    rw [Fintype.sum_prod_type_right]
    simp only [← Finset.smul_sum, sum_detRow_all]
    rw [hz, obsRow_add, obsRow_sum, add_comm]
    simp only [obsRow_smul]
  change _ = (obsRow (z i) : Fin (circT S).numMeas → F2) ⬝ᵥ (faultModelT S).flipVec μ
  rw [← hrow, add_dotProduct, sum_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul, memDemT_H_apply, memDemT_L_apply]

end TVExtraction
