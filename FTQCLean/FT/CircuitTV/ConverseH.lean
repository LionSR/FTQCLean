/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Converse
import FTQCLean.FT.CircuitTV.BornH

/-!
# The converse of the threshold bound for the Hadamard-dual circuits

The Hadamard-dual extraction circuits `circHT S` measure `X`-type logical operators and have the
detector error model of `circT S` (`TVExtraction.dem_circHT`). So the converse of
`FT/CircuitTV/Converse.lean` carries over. On the logical `|+⟩` input (all data in `|+⟩`), the
fault paths that cover more than half of a logical of the detector error model defeat
minimum-weight decoding.

## Main definitions

* `CSSExtraction.plusInput`: all data qubits in `|+⟩`, `X`-check ancillas in `|0⟩`, `Z`-check
  ancillas in `|+⟩`.

## Main results

* `CSSExtraction.xBornLaw_plusInput`: the Born law of `X`-type data operators on it is the point
  mass at `0`.
* `TVExtraction.tvRH_born_ge`: the converse bound for the dual circuits.
* `TVExtraction.tvRH_born_two_sided`: the upper and the lower bound with one reference syndrome.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction MinWeightConverse Symp
open FTQCLean.Semantics

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ} [DecidableEq V] [Fintype V]

omit [DecidableEq V] in
theorem top_le_dual_bot : (⊤ : LinearCode F2 V) ≤ (⊥ : LinearCode F2 V).dual :=
  fun _ _ => LinearCode.mem_dual.2 fun y hy => by
    rw [Submodule.mem_bot] at hy
    rw [hy, zero_dotProduct]

variable (S T) in
/-- The logical `|+⟩` input of the dual patch code: every data qubit and every `Z`-check ancilla
in `|+⟩`, every `X`-check ancilla in `|0⟩`. -/
noncomputable def plusInput : (Qb V S T → F2) → ℂ :=
  cssZeroState (inputHCSSB (S := S) (T := T) ⊥ ⊤ top_le_dual_bot)

omit [DecidableEq V] in
theorem stateHCodeB_le_plus (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual) :
    stateHCodeB (S := S) (T := T) ⊥ B hB ≤
      (Gadget.steaneZeroCSS (inputHCSSB (S := S) (T := T) ⊥ ⊤ top_le_dual_bot)).toStabCode := by
  intro P hP
  obtain ⟨hx, hz, hph⟩ := hP
  refine ⟨⟨Submodule.mem_top, hx.2⟩, LinearCode.mem_dual.2 fun y hy => ?_, hph⟩
  have hz1 : (fun q => P.z (dq q)) ∈ (⊥ : LinearCode F2 V) := hz.1
  rw [Submodule.mem_bot] at hz1
  rw [dotProduct_qb]
  simp only [hy.2, hz.2, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  exact Finset.sum_eq_zero fun q _ => by rw [show P.z (dq q) = 0 from congrFun hz1 q, mul_zero]

theorem plusInput_mem (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual) :
    plusInput S T ∈ (stateHCodeB (S := S) (T := T) ⊥ B hB).codeSpace :=
  StabCode.codeSpace_anti (stateHCodeB_le_plus B hB) (cssZeroState_mem_zeroCodeSpace _)

theorem plusInput_norm : star (plusInput S T) ⬝ᵥ plusInput S T = 1 :=
  cssZeroState_norm _

/-- **The Born law of `X`-type data operators on the logical `|+⟩` input** is the point mass at
the all-zero outcome. -/
theorem xBornLaw_plusInput {O : Type} [Fintype O] [DecidableEq O] (z : O → V → F2) :
    xBornLaw (fun o => dataZ (S := S) (T := T) (z o)) (plusInput S T) = delta 0 := by
  funext o
  have hfix : ∀ s : O → F2, Pauli.toMatrix (Pauli.ofX (∑ i, s i • dataZ (S := S) (T := T) (z i)))
      *ᵥ plusInput S T = plusInput S T := by
    intro s
    refine (cssZeroState_mem_zeroCodeSpace _) _ (CSSCode.ofX_mem_toStabCode ?_)
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact ⟨Submodule.mem_top, fun _ _ => rfl⟩
  simp only [xBornLaw, hfix, plusInput_norm, mul_one]
  rw [sum_neg_one_pow_dotProduct_F2]
  by_cases ho : o = 0
  · subst ho
    simp [delta]
  · simp [delta, ho]

end CSSExtraction

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]
variable {O : Type} [Fintype O] [DecidableEq O]

/-- **The converse of the threshold bound on the logical `|+⟩` input.** Let `X` be a logical `X`
operator (orthogonal to the `Z`-stabilizers `B`, odd overlap with an observable) and let the
detector error model have distance at least `N`. Then for every reference syndrome `d₀` of the
logical `|+⟩` input and every noise distribution `w`, the decoded law of the minimum-weight
decoder is, away from its Born law, at least the total noise weight of the idle `X` fault paths
on the subsets `Y ⊆ X` with `2 |X \ Y| < N`. -/
theorem tvRH_born_ge (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) {N : ℕ}
    (hd : (memDemTM S E W).DistGE N) {dec : Decoder (dem (circHT S) (detectorsHTM S E W)
      (faultModelHT S))}
    (hmin : dec.IsMinWeight) (d₀ : Fin (T + 2) × Fin S.sh.nZ → F2)
    (hz : ∀ d o, d ≠ d₀ → cleanDetObsProb (circHT S) (detectorsHTM S E W)
      (vecMulVec (plusInput S.sh T)
        (star (plusInput S.sh T))) (d, o) = 0)
    {X : Finset V} (hXB : F2.indicator X ∈ B.dual) {o₁ : O}
    (ho : dReg (W o₁) 0 ⬝ᵥ F2.indicator X ≠ 0)
    {w : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {q : Mech V S.sh.nX S.sh.nZ S.sh.W T → ℝ}
    (hw : IsLocalStochastic w q) :
    ∑ Y ∈ X.powerset with 2 * (X \ Y).card < N, w (idleSet S Y) ≤
      tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
          (vecMulVec (plusInput S.sh T)
            (star (plusInput S.sh T))) w)
        (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
          (plusInput S.sh T))) := by
  rw [xBornLaw_plusInput]
  have hdet' : ∀ x, cleanDetObsProb (circHT S) (detectorsHTM S E W)
      (vecMulVec (plusInput S.sh T)
        (star (plusInput S.sh T))) x = if x = (d₀, 0) then 1 else 0 := by
    rintro ⟨d, o⟩
    by_cases hdd : d = d₀
    · subst hdd
      have hsum := sum_cleanDetObsProb_circHT ⊥ B hB
        (plusInput_mem (S := S.sh) (T := T) B hB) E W hWz hWX o
      rw [Finset.sum_eq_single d (fun d' _ hd' => hz d' o hd')
        (fun h => absurd (mem_univ _) h), xBornLaw_plusInput] at hsum
      rw [hsum]
      simp [delta, Prod.ext_iff]
    · rw [hz d o hdd]
      simp [Prod.ext_iff, hdd]
  rw [← sum_image (s := X.powerset.filter fun Y => 2 * (X \ Y).card < N)
    (g := idleSet S) fun a _ b _ h => idleSet_injective h]
  have hdem := dem_circHT (S := S) E W
  refine le_tvDist_mixedDecodedOutLaw_of_half _ _ _ hmin (by rw [hdem]; exact hd) _ d₀ 0 hdet'
    hw.nonneg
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
    rw [hdem]
    exact h
  · have h1 := F2.hammingNorm_indicator (idleSet S (X \ Y))
    rw [card_idleSet] at h1
    refine lt_of_eq_of_lt ?_ hcard
    congr 1

/-- **The two-sided threshold bound.** For the minimum-weight decoder there is one reference
syndrome `d₀` for which both of the following hold.
* Upper bound: on every input of the patch code, the decoded law is the Born law up to the
  cluster bound of order `p^{N/2}`.
* Lower bound: on the logical `|+⟩` input, the decoded law is, away from the Born law, at least
  the noise weight of the idle `X` fault paths covering more than half of any logical `X`. -/
theorem tvRH_born_two_sided (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (hsub : S.IsSub) (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {N : ℕ} (hN1 : 1 ≤ N) (hd : (memDemTM S E W).DistGE N)
    {dec : Decoder (dem (circHT S) (detectorsHTM S E W)
      (faultModelHT S))} (hmin : dec.IsMinWeight) :
    ∃ d₀ : Fin (T + 2) × Fin S.sh.nZ → F2,
      (∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateHCodeB (S := S.sh) (T := T) ⊥ B hB).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) ^ N /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p)) ∧
      ∀ {X : Finset V}, F2.indicator X ∈ B.dual → ∀ {o₁ : O},
        dReg (W o₁) 0 ⬝ᵥ F2.indicator X ≠ 0 →
        ∀ {w : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ}
          {q : Mech V S.sh.nX S.sh.nZ S.sh.W T → ℝ}, IsLocalStochastic w q →
          ∑ Y ∈ X.powerset with 2 * (X \ Y).card < N, w (idleSet S Y) ≤
            tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
                (vecMulVec (plusInput S.sh T)
                  (star (plusInput S.sh T))) w)
              (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (plusInput S.sh T))) := by
  have hdem := dem_circHT (S := S) E W
  obtain ⟨d₀, hz⟩ := FlatCircuit.cleanDetObsProb_eq_zero_of_isDeterministic (O := O)
    (circHT S) measHermitian_circHT (detectorsHTM S E W)
    (stateHCodeB (S := S.sh) (T := T) ⊥ B hB)
    (fun k => (deterministicCheck_hc _ isZInstr_circT (mem_stateHCodeB_hat ⊥ B hB) _).2
      (detectorsTM_isDeterministic_B ⊥ B hB E W hdet k))
    (fun k => (isCommutingCheck_hc _ isZInstr_circT _).2
      (isCommutingCheck_of_zSupp (zSupp_detRowE E k)))
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_, fun hXB _ ho _ _ hw =>
    tvRH_born_ge B hB E hdet W hWz hWX hd hmin d₀
      (hz (plusInput_mem (S := S.sh) (T := T) B hB)) hXB ho hw⟩
  have hlaw : cleanObsLaw (circHT S) (detectorsHTM S E W) (vecMulVec ψ (star ψ)) d₀ =
      xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ := by
    funext o
    rw [← sum_cleanDetObsProb_circHT ⊥ B hB hψ E W hWz hWX o, cleanObsLaw,
      Finset.sum_eq_single d₀ (fun d _ hd => hz hψ d o hd) (fun h => absurd (mem_univ _) h)]
  rw [← hlaw]
  refine qicCircuit_decoded_tv_le_random_of_ldpc (circHT S) (detectorsHTM S E W)
    (faultModelHT S) hmin.isClusterHalving ?_ (one_le_memDelta _ _ _) ?_ hN1 _ d₀
    (hz hψ) (isProbDist_cleanObsLaw (circHT S) measHermitian_circHT _ hnorm d₀ (hz hψ)) hw hp0 hp
  · rw [hdem]; exact degree_memDemTM_le hsub E hconst W hX hZ
  · rw [hdem]; exact hd
end TVExtraction
