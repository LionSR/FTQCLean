/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.GenericDistance

/-!
# Many logical qubits

The generic threshold and rounds lower bound for every CSS code and fixed check schedule, with a
finite family `zL o` of `Z`-logicals read out together. For a code with `k` logical qubits this
bounds the joint decoded law of all `k` logical `Z`-observables at once: one reference syndrome,
the sharp cluster bound with exponent `⌈N/2⌉` for every `N` with `(N - 1) max(1, ⌊W/2⌋) < D`,
where `D` is the least weight of a bit-flip pattern commuting with the `Z`-checks and with odd
overlap with some `zL o`, and the linear-in-rounds lower bound from idle faults on any such
pattern.

## Main results

* `TVExtraction.ofSched_rounds_multi`: the `Z`-memory.
* `TVExtraction.ofSchedX_rounds_multi`: the `X`-memory.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction

namespace TVExtraction

variable {V : Type} [DecidableEq V] [Fintype V]

/-- **The threshold and the rounds lower bound for every CSS code with many logical qubits.** For
orthogonal checks of the schedule `sh`, every qubit in at most `cX` `X`-check slots and `cZ`
`Z`-check slots, and `Z`-logicals `zL o` commuting with the `X`-checks such that every `x`
commuting with the `Z`-checks and with odd overlap with some `zL o` has weight at least `D`: for the
`(T + 1)`-round `Z`-memory reading out all `zL o` there is one reference syndrome `d₀` for which
every minimum-weight decoder reaches the joint Born law of the observables up to the sharp cluster
bound for every `N ≥ 1` with `(N - 1) max(1, ⌊W/2⌋) < D`, and for which, if `X` commutes with the
`Z`-checks and has odd overlap with `zL o₁`, no decoder is closer than
`(1 - (1 - C(|X|, k) (p/16)^k (1 - p)^k)^(T + 1)) / 2` on the logical `|0⟩` input under
depolarizing noise, for `|X| ≤ 2k ≤ 2|X|`. -/
theorem ofSched_rounds_multi (sh : Sched V) (T : ℕ) {O : Type} [Fintype O] [DecidableEq O]
    (zL : O → V → F2)
    (horth : ∀ a b, sh.hX a ⬝ᵥ sh.hZ b = 0) (hzL : ∀ o a, sh.hX a ⬝ᵥ zL o = 0) {D : ℕ}
    (hD : ∀ o, ∀ x : V → F2, (∀ b, sh.hZ b ⬝ᵥ x = 0) → zL o ⬝ᵥ x ≠ 0 →
      D ≤ hammingNorm x) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin sh.nX × Fin sh.W =>
      sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin sh.nZ × Fin sh.W =>
      sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {N : ℕ} (hN1 : 1 ≤ N) (hN : (N - 1) * max 1 (sh.W / 2) < D)
    {dec : Decoder (memDemTM (TSched.ofSched sh T) ∅ fun o => obsRow (zL o))}
    (hmin : dec.IsMinWeight) :
    ∃ d₀ : Fin (T + 2) × Fin sh.nZ → F2,
      (∀ {ψ : (Qb V sh T → F2) → ℂ},
        ψ ∈ (stateCodeB (S := sh) (T := T) ⊥ (zSpan sh) (zSpan_le_dual_bot sh)).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V sh.nX sh.nZ sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT (TSched.ofSched sh T))
              (detectorsTM (TSched.ofSched sh T) ∅ fun o => obsRow (zL o))
              (faultModelT (TSched.ofSched sh T)) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (zBornLaw (fun o => dataZ (S := sh) (T := T) (zL o)) ψ)) ≤
            (Fintype.card (Mech V sh.nX sh.nZ sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ N * p ^ ((N + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ) * Real.sqrt p)) ∧
      ∀ (dec' : Decoder (memDemTM (TSched.ofSched sh T) ∅ fun o => obsRow (zL o)))
        {X : Finset V}, (∀ b, sh.hZ b ⬝ᵥ F2.indicator X = 0) →
        ∀ {o₁ : O}, zL o₁ ⬝ᵥ F2.indicator X ≠ 0 → ∀ {k : ℕ}, X.card ≤ 2 * k → k ≤ X.card →
        ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (1 - (1 - (X.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ (T + 1)) / 2 ≤
            tvDist (mixedDecodedOutLaw (circT (TSched.ofSched sh T))
                (detectorsTM (TSched.ofSched sh T) ∅ fun o => obsRow (zL o))
                (faultModelT (TSched.ofSched sh T)) dec' d₀
                (vecMulVec (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh))
                  (star (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh))))
                (depolWeight sh T p))
              (liftIdeal (zBornLaw (fun o => dataZ (S := sh) (T := T) (zL o))
                (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh)))) := by
  have hdist : (memDemTM (TSched.ofSched sh T) ∅ fun o => obsRow (zL o)).DistGE N :=
    distGE_hook ∅ _ univ (fun _ _ _ => Finset.notMem_empty _)
      (fun o => ⟨zL o, rfl, fun _ a => by rw [dotProduct_comm]; exact hzL o a,
        fun x hx hz => hD o x (fun b => by
          have h := hx b (mem_univ _)
          erw [ofSched_hZ] at h
          exact h) hz⟩) (fun _ a b _ => by rw [dotProduct_comm]; exact horth a b) hN
  obtain ⟨d₀, hup, hlow⟩ := tvR_threshold_depol_rounds (S := TSched.ofSched sh T)
    (zSpan sh) (zSpan_le_dual_bot sh) ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩ ∅
    (fun _ _ _ _ => rfl) (fun d _ => detCond_ofSched sh horth d) (fun o => obsRow (zL o))
    (fun o => zSupp_obsRow (zL o))
    (fun o _ a => by rw [dReg_obsRow]; erw [ofSched_hX]; exact hzL o a)
    hX hZ hN1 hdist hmin
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_,
    fun dec' X hXZ o₁ hXo k hk hkX p hp0 hp1 => ?_⟩
  · have h := hup hψ hnorm hw hp0 hp
    simp only [dReg_obsRow] at h
    exact h
  · have h := hlow dec' (X := X) (fun _ b => by erw [ofSched_hZ]; exact hXZ b)
      (fun _ _ => by rw [dReg_obsRow, dReg_obsRow]) (o₁ := o₁) (by rw [dReg_obsRow]; exact hXo)
      hk hkX hp0 hp1
    simp only [dReg_obsRow] at h
    exact h

/-- **The `X`-memory with many logical qubits.** The Hadamard dual of `ofSched_rounds_multi`, on the
logical `|+⟩` input. -/
theorem ofSchedX_rounds_multi (sh : Sched V) (T : ℕ) {O : Type} [Fintype O] [DecidableEq O]
    (zL : O → V → F2)
    (horth : ∀ a b, sh.hX a ⬝ᵥ sh.hZ b = 0) (hzL : ∀ o a, sh.hX a ⬝ᵥ zL o = 0) {D : ℕ}
    (hD : ∀ o, ∀ x : V → F2, (∀ b, sh.hZ b ⬝ᵥ x = 0) → zL o ⬝ᵥ x ≠ 0 →
      D ≤ hammingNorm x) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin sh.nX × Fin sh.W =>
      sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin sh.nZ × Fin sh.W =>
      sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {N : ℕ} (hN1 : 1 ≤ N) (hN : (N - 1) * max 1 (sh.W / 2) < D)
    {dec : Decoder (dem (circHT (TSched.ofSched sh T))
      (detectorsHTM (TSched.ofSched sh T) ∅ fun o => obsRow (zL o))
      (faultModelHT (TSched.ofSched sh T)))}
    (hmin : dec.IsMinWeight) :
    ∃ d₀ : Fin (T + 2) × Fin sh.nZ → F2,
      (∀ {ψ : (Qb V sh T → F2) → ℂ},
        ψ ∈ (stateHCodeB (S := sh) (T := T) ⊥ (zSpan sh) (zSpan_le_dual_bot sh)).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V sh.nX sh.nZ sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circHT (TSched.ofSched sh T))
              (detectorsHTM (TSched.ofSched sh T) ∅ fun o => obsRow (zL o))
              (faultModelHT (TSched.ofSched sh T)) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (xBornLaw (fun o => dataZ (S := sh) (T := T) (zL o)) ψ)) ≤
            (Fintype.card (Mech V sh.nX sh.nZ sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ N * p ^ ((N + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ) * Real.sqrt p)) ∧
      ∀ (dec' : Decoder (dem (circHT (TSched.ofSched sh T))
      (detectorsHTM (TSched.ofSched sh T) ∅ fun o => obsRow (zL o))
      (faultModelHT (TSched.ofSched sh T))))
        {X : Finset V}, (∀ b, sh.hZ b ⬝ᵥ F2.indicator X = 0) →
        ∀ {o₁ : O}, zL o₁ ⬝ᵥ F2.indicator X ≠ 0 → ∀ {k : ℕ}, X.card ≤ 2 * k → k ≤ X.card →
        ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (1 - (1 - (X.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ (T + 1)) / 2 ≤
            tvDist (mixedDecodedOutLaw (circHT (TSched.ofSched sh T))
                (detectorsHTM (TSched.ofSched sh T) ∅ fun o => obsRow (zL o))
                (faultModelHT (TSched.ofSched sh T)) dec' d₀
                (vecMulVec (plusInput sh T)
                  (star (plusInput sh T)))
                (depolWeight sh T p))
              (liftIdeal (xBornLaw (fun o => dataZ (S := sh) (T := T) (zL o))
                (plusInput sh T))) := by
  have hdist : (memDemTM (TSched.ofSched sh T) ∅ fun o => obsRow (zL o)).DistGE N :=
    distGE_hook ∅ _ univ (fun _ _ _ => Finset.notMem_empty _)
      (fun o => ⟨zL o, rfl, fun _ a => by rw [dotProduct_comm]; exact hzL o a,
        fun x hx hz => hD o x (fun b => by
          have h := hx b (mem_univ _)
          erw [ofSched_hZ] at h
          exact h) hz⟩) (fun _ a b _ => by rw [dotProduct_comm]; exact horth a b) hN
  obtain ⟨d₀, hup, hlow⟩ := tvRH_threshold_depol_rounds (S := TSched.ofSched sh T)
    (zSpan sh) (zSpan_le_dual_bot sh) ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩ ∅
    (fun _ _ _ _ => rfl) (fun d _ => detCond_ofSched sh horth d) (fun o => obsRow (zL o))
    (fun o => zSupp_obsRow (zL o))
    (fun o _ a => by rw [dReg_obsRow]; erw [ofSched_hX]; exact hzL o a)
    hX hZ hN1 hdist hmin
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_,
    fun dec' X hXZ o₁ hXo k hk hkX p hp0 hp1 => ?_⟩
  · have h := hup hψ hnorm hw hp0 hp
    simp only [dReg_obsRow] at h
    exact h
  · have h := hlow dec' (X := X) (fun _ b => by erw [ofSched_hZ]; exact hXZ b)
      (fun _ _ => by rw [dReg_obsRow, dReg_obsRow]) (o₁ := o₁) (by rw [dReg_obsRow]; exact hXo)
      hk hkX hp0 hp1
    simp only [dReg_obsRow] at h
    exact h

end TVExtraction
