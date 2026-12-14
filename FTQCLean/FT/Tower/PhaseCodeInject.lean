/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhaseCodeUniversal
import FTQCLean.FT.Tower.BaconShor5InjectCompile

/-!
# Magic states injected into the phase-code tower under biased noise

`FTQCLean.FT.Tower.PhaseCodeUniversal` runs every Clifford + `T` circuit on the phase code below
the `[[25, 1, 5]]` tower, its magic states `|A⟩`, `|Y⟩` a noiseless input encoded once per level.
Gottesman (Section 15.7.2, p. 304; Section 13.4) prepares them by non-fault-tolerant injection
followed by distillation. This file removes the noiseless encodings **up to the last one**:

* **injection at every `[[25, 1, 5]]` level** (`PhaseInject.inj_statDist_le`,
  `PhaseInject.word_inj_statDist_le`): below the tower with magic states injected at every level by
  noisy, non-fault-tolerant encoders (`BS5Inj.jlevel`: the raw states enter at the encoder inputs
  of the top level, the encoders of every lower level are simulated by the levels above), the
  phase code under biased noise. The bound is that of `BS5Inj.jinj_statDist_le` at the rate
  `p_b = C(51, 2) p_Z² + 51 p_X` of the phase-code reduction: the Clifford part is suppressed
  doubly exponentially, every injected state carries an error `100 p_b`.
* **injection into the phase code** (`PhaseInject.enoisy`, `PhaseInject.statDist_enoisy_le`): the
  raw states (and the other inputs) of the bottom are encoded into the phase code by encoders
  whose locations `E` are noisy. The model is the weakest one consistent with any physical
  encoder: when none of its locations is faulty, the input of the phase code is the ideal
  encoding; otherwise it is an arbitrary density matrix, possibly correlated with the faults of
  the circuit. Then the outcome distribution moves by at most the sum of the rates of the encoder
  locations (`PhaseInject.statDist_enoisy_le`), which is `O(|R| (p_Z + p_X))` for encoders of
  `O(1)` locations per qubit, and `PhaseInject.word_inj_enc_statDist_le` bounds every
  Clifford + `T` circuit with **every encoding noisy**.

The phase code does not make injection fault tolerant: a phase fault on the injected qubit is a
logical `Z̄` (`PhaseCodeGates.encode_yAnc_fault_orthogonal`). The resulting error `O(p)` is not
suppressed by the tower; it is what distillation removes.

## Main statements

* `PhaseInject.inj_statDist_le_of_advNoise`, `PhaseInject.inj_statDist_le` (physical form):
  universal circuits with a magic register, on the phase code below the `[[25, 1, 5]]` injection
  tower.
* `PhaseInject.word_inj_statDist_le`: every Clifford + `T` word, every input qubit injected:
  within `(9 k + 2 |ι|) p_th (p_b / p_th) ^ (3 ^ n) + 100 (3 k + |ι|) p_b` of
  `|(g_k ⋯ g_1 ψ)(y)|²`, for `p_b ≤ p_th / 2`.
* `PhaseCausal.PBot.withInp`, `PhaseInject.enoisy`, `PhaseInject.statDist_enoisy_le`: noisy
  encoding into the phase code.
* `PhaseInject.word_inj_enc_statDist_le` (**no noiseless encoding left**): the bound of
  `word_inj_statDist_le` plus the sum of the rates of the phase-code encoder locations.

## Restrictions

* No distillation: the injection error is `O(p_b)` per injected qubit plus the encoder rates.
* The phase-code encoders are modelled by their failure event only (any output when faulty);
  their gates are not composed with the Born rule of the circuit. The bound is useful when `E`
  holds the encoders of the raw register qubits only (`O(|R|)` locations); the blocks of the
  other qubits (`|0⟩` inputs of `BS5Inj.liftM`, reset by the preparation gadgets of `PFT` at
  their first use) are taken in their ideal encoding, and the independence of the outcome from
  their initial state is not proved here.
* Pauli faults, the noise model of `PhaseTower.phaseReduction`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.7.2 (p. 304), Sections 13.2, 13.4 (non-fault-tolerant encoding of magic states),
Section 15.2.2, Lemma 14.5, Theorems 14.6, 14.7, eq. (14.59).
-/

open Matrix Finset

open scoped ComplexOrder

namespace PhaseInject

open CSSTower PhaseCausal BS5Tower BS5Inj PhaseUniv PhaseCodeThreshold
open PhaseTower (pft PSite PQ)

/-! ### The phase code below the `[[25, 1, 5]]` tower with injection -/

section Inj

variable {Out : Type} [Fintype Out] [DecidableEq Out] {A : UCirc Out} (M : MagicU A)
  {I : Type} [Fintype I]

/-- **Universal circuits with injected magic states on the phase code, adversarial form**: for
`p_b = C(51, 2) p_Z² + 51 p_X ≤ p_th / 2`, `p_th = C(5785, 3) ^ (-1/2)`, and every adversarial
local stochastic biased noise of rates `p_Z`, `p_X` on the bottom of the level `n` of the tower
with magic states injected at every level, the outcome distribution is within
`|L| p_th (p_b / p_th) ^ (3 ^ n) + 100 |R| p_b` of the ideal adaptive Born law. -/
theorem inj_statDist_le_of_advNoise {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX)
    (hreg : failBound 51 1 pZ pX ≤ BS5Tower.towerThreshold / 2) (n : ℕ)
    (ν : AdvNoise ((bot (jlevel M n).lv).anoisy A.C.readout
      (bot_good (jgood_level M n).ug)) I)
    (hν : ∀ x, ν.rate x ≤ biasedRate pZ pX x) :
    totalVariationDistance ν.out A.bornLaw ≤ Fintype.card A.C.L * (BS5Tower.towerThreshold *
      (failBound 51 1 pZ pX / BS5Tower.towerThreshold) ^ (3 ^ n)) +
        #M.R * (100 * failBound 51 1 pZ pX) := by
  set R := reduction (jlevel M n).lv (jgood_level M n).ug
  have hf : 0 ≤ failBound 51 1 pZ pX := by unfold failBound; positivity
  have hrate : ∀ j, (R.reduce ν).rate j ≤ failBound 51 1 pZ pX := fun j => by
    rw [LevelReduction.reduce_rate]
    exact le_trans (sum_le_sum fun S _ => prod_le_prod₀ (fun x _ => ν.rate_nonneg x)
      fun x _ => hν x) (rate_reduction_le _ _ hZ hX j)
  rw [← R.reduce_out ν]
  exact jinj_statDist_le_of_advNoise M hf hreg n (R.reduce ν) hrate

/-- **Universal circuits with injected magic states on the phase code, physical form**: the
biased faults fixed in advance, the controller decoding in time order. -/
theorem inj_statDist_le {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX)
    (hreg : failBound 51 1 pZ pX ≤ BS5Tower.towerThreshold / 2) (n : ℕ)
    (ν : AdvNoise ((bot (jlevel M n).lv).pnoisy A.C.readout
      (bot_good (jgood_level M n).ug)) I)
    (hν : ∀ x, ν.rate x ≤ biasedRate pZ pX x) :
    totalVariationDistance ν.out A.bornLaw ≤ Fintype.card A.C.L * (BS5Tower.towerThreshold *
      (failBound 51 1 pZ pX / BS5Tower.towerThreshold) ^ (3 ^ n)) +
        #M.R * (100 * failBound 51 1 pZ pX) := by
  have h := inj_statDist_le_of_advNoise M hZ hX hreg n (PBot.advOf _ _ ν) hν
  rwa [PBot.advOf_out] at h

end Inj

section Word

open BS5Compile PhaseCodeThreshold

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {I : Type} [Fintype I]

/-- The bottom of the level `n` of the injection tower of a compiled word. -/
noncomputable abbrev wbot (g : Fin k → CTGate ι) (ψ : (ι → F2) → ℂ)
    (hψ : ∑ u, ‖ψ u‖ ^ 2 = 1) (n : ℕ) : PBot (ucirc g ψ hψ).withWaits.C.L :=
  bot (jlevel (MagicU.waits (ucirc g ψ hψ)) n).lv

theorem wbot_good (g : Fin k → CTGate ι) (ψ : (ι → F2) → ℂ) (hψ : ∑ u, ‖ψ u‖ ^ 2 = 1)
    (n : ℕ) : (wbot g ψ hψ n).Good (ucirc g ψ hψ).withWaits.rk :=
  bot_good (jgood_level _ n).ug

/-- **Every Clifford + `T` circuit with injected magic states on the phase code under biased
noise** (physical form): a word `g` of `H`, `S`, `T`, `CNOT` on `ψ`, compiled into the universal
class with an input wait on every qubit, every input qubit (magic states included) injected at
every level of the `[[25, 1, 5]]` tower by noisy encoders, the whole run on the phase code under
local stochastic biased noise: for `p_b = C(51, 2) p_Z² + 51 p_X ≤ p_th / 2` the outcome
distribution of the level `n` is within
`(9 k + 2 |ι|) p_th (p_b / p_th) ^ (3 ^ n) + 100 (3 k + |ι|) p_b` of `|(g_k ⋯ g_1 ψ)(y)|²`. -/
theorem word_inj_statDist_le (g : Fin k → CTGate ι) (ψ : (ι → F2) → ℂ)
    (hψ : ∑ u, ‖ψ u‖ ^ 2 = 1) {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX)
    (hreg : failBound 51 1 pZ pX ≤ BS5Tower.towerThreshold / 2) (n : ℕ)
    (ν : AdvNoise ((wbot g ψ hψ n).pnoisy (ucirc g ψ hψ).withWaits.C.readout
      (wbot_good g ψ hψ n)) I)
    (hν : ∀ x, ν.rate x ≤ biasedRate pZ pX x) :
    totalVariationDistance ν.out (fun y => ‖word g ψ y‖ ^ 2) ≤
      (9 * k + 2 * Fintype.card ι) * (BS5Tower.towerThreshold *
        (failBound 51 1 pZ pX / BS5Tower.towerThreshold) ^ (3 ^ n)) +
        (3 * k + Fintype.card ι) * (100 * failBound 51 1 pZ pX) := by
  rw [← bornLaw_ucirc g ψ hψ, ← bornLaw_withWaits]
  have h := inj_statDist_le (MagicU.waits (ucirc g ψ hψ)) hZ hX hreg n ν hν
  have hL : Fintype.card (ucirc g ψ hψ).withWaits.C.L = 9 * k + 2 * Fintype.card ι := by
    change Fintype.card ((Fin k × Fin 6 ⊕ ι) ⊕ (ι ⊕ Fin k × Fin 3)) = _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  have hR : #(MagicU.waits (ucirc g ψ hψ)).R = 3 * k + Fintype.card ι := by
    change #(Finset.univ : Finset (ι ⊕ Fin k × Fin 3)) = _
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hL, hR] at h
  exact_mod_cast h

end Word

/-! ### Noisy encoding into the phase code -/

section Enc

variable {K : Type}

/-- The bottom with another input. -/
abbrev _root_.PhaseCausal.PBot.withInp (b : PBot K)
    (σ : Matrix (PQ b.C.prog → F2) (PQ b.C.prog → F2) ℂ) : PBot K where
  C := b.C
  β := b.β
  Ro := b.Ro
  own := b.own
  inp := σ

theorem _root_.PhaseCausal.PBot.Good.withInp {b : PBot K} {rk : K → ℕ} (hg : b.Good rk)
    {σ : Matrix (PQ b.C.prog → F2) (PQ b.C.prog → F2) ℂ} (hσ : MTower.IsDensity σ) :
    (b.withInp σ).Good rk where
  β := hg.β
  sorted := hg.sorted
  ro := hg.ro
  inp := hσ

variable [Fintype K] [DecidableEq K]

variable {Out : Type} [Fintype Out] [DecidableEq Out] (out : (K → Bool) → Out)
  (b : PBot K) {rk : K → ℕ} (hg : b.Good rk) (E : Type) [Fintype E] [DecidableEq E]

/-- A biased fault pattern confined to the bottom part of a fault path. -/
abbrev BConfL (Φ : Finset ((PSite b.C.prog ⊕ PSite b.C.prog) ⊕ E))
    (F : PSite b.C.prog → Fault) : Prop :=
  PhaseAdaptive.BConf (Φ.preimage Sum.inl Sum.inl_injective.injOn) F

/-- **The bottom with noisy encoders into the phase code** (physical form): the locations are
those of the bottom and the encoder locations `E`. A realization is a biased fault pattern of the
bottom and an input density matrix, which is the ideal encoded input `b.inp` when no encoder
location is on the fault path (and arbitrary otherwise, possibly correlated with the faults). -/
noncomputable def enoisy :
    NoisyCircuit ((PSite b.C.prog ⊕ PSite b.C.prog) ⊕ E) Out where
  Real Φ := {x : (PSite b.C.prog → Fault) ×
      Matrix (PQ b.C.prog → F2) (PQ b.C.prog → F2) ℂ //
    BConfL b E Φ x.1 ∧ MTower.IsDensity x.2 ∧ ((∀ e, Sum.inr e ∉ Φ) → x.2 = b.inp)}
  out x := (b.withInp x.val.2).physLaw out x.val.1
  ideal := b.physLaw out 0
  isProbDist_out x := PBot.isProbDist_physLaw out (hg.withInp x.property.2.1) x.val.1
  isProbDist_ideal := PBot.isProbDist_physLaw out hg 0
  out_empty x := by
    have h2 : x.val.2 = b.inp := x.property.2.2 fun e => Finset.notMem_empty _
    have h1 : x.val.1 = 0 := funext fun l =>
      (x.property.1 l).2 (by simp) (by simp)
    change (b.withInp x.val.2).physLaw out x.val.1 = _
    rw [h1, h2]

variable {I : Type} [Fintype I]

/-- The noise of the bottom alone: the fault paths restricted to the bottom, the faults of the
realizations, the ideal input. -/
noncomputable def bottomOf (ν : AdvNoise (enoisy out b hg E) I) :
    AdvNoise (b.pnoisy out hg) I where
  w := ν.w
  w_nonneg := ν.w_nonneg
  w_sum := ν.w_sum
  path i := (ν.path i).preimage Sum.inl Sum.inl_injective.injOn
  real i := ⟨(ν.real i).val.1, (ν.real i).property.1⟩
  rate x := ν.rate (Sum.inl x)
  sum_superset_le S := by
    have h := ν.sum_superset_le (S.map Function.Embedding.inl)
    rw [Finset.prod_map] at h
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hS y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_preimage.mp (hS hx)
    · intro hS x hx
      exact Finset.mem_preimage.mpr (hS (Finset.mem_map_of_mem _ hx))

omit [DecidableEq K] in
/-- **Noisy encoding moves the outcome distribution by at most the encoder rates**: the outcome
distribution of the bottom with noisy encoders is within `∑_{e ∈ E} rate e` of that of the
bottom with the ideal encoded input under the same faults. -/
theorem statDist_enoisy_le (ν : AdvNoise (enoisy out b hg E) I) :
    totalVariationDistance ν.out (bottomOf out b hg E ν).out ≤ ∑ e, ν.rate (Sum.inr e) := by
  classical
  set bad : I → Prop := fun i => ∃ e, Sum.inr e ∈ ν.path i
  have hgood : ∀ i, ¬ bad i → (enoisy out b hg E).out (ν.real i) =
      (b.pnoisy out hg).out ((bottomOf out b hg E ν).real i) := by
    intro i hi
    have h2 : (ν.real i).val.2 = b.inp := (ν.real i).property.2.2 fun e he => hi ⟨e, he⟩
    change (b.withInp (ν.real i).val.2).physLaw out (ν.real i).val.1 =
      b.physLaw out (ν.real i).val.1
    rw [h2]
  have hpd : ∀ i, IsProbDist ((enoisy out b hg E).out (ν.real i)) := fun i =>
    (enoisy out b hg E).isProbDist_out _
  have hpd' : ∀ i, IsProbDist ((b.pnoisy out hg).out ((bottomOf out b hg E ν).real i)) :=
    fun i => (b.pnoisy out hg).isProbDist_out _
  have step1 : totalVariationDistance ν.out (bottomOf out b hg E ν).out ≤ ∑ i with bad i, ν.w i :=
      by
    simp only [totalVariationDistance_eq_half_mul]; unfold AdvNoise.out
    have e1 : ∀ x, |∑ i, ν.w i * (enoisy out b hg E).out (ν.real i) x -
        ∑ i, ν.w i * (b.pnoisy out hg).out ((bottomOf out b hg E ν).real i) x| ≤
        ∑ i with bad i, ν.w i * |(enoisy out b hg E).out (ν.real i) x -
          (b.pnoisy out hg).out ((bottomOf out b hg E ν).real i) x| := by
      intro x
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hb
      · rw [← mul_sub, abs_mul, abs_of_nonneg (ν.w_nonneg i)]
      · rw [hgood i hb, sub_self, abs_zero]
    calc (1 / 2) * ∑ x, |∑ i, ν.w i * (enoisy out b hg E).out (ν.real i) x -
          ∑ i, ν.w i * (b.pnoisy out hg).out ((bottomOf out b hg E ν).real i) x|
        ≤ (1 / 2) * ∑ x, ∑ i with bad i, ν.w i * |(enoisy out b hg E).out (ν.real i) x -
          (b.pnoisy out hg).out ((bottomOf out b hg E ν).real i) x| := by
          gcongr with x
          exact e1 x
      _ = ∑ i with bad i, ν.w i * totalVariationDistance ((enoisy out b hg E).out (ν.real i))
          ((b.pnoisy out hg).out ((bottomOf out b hg E ν).real i)) := by
          simp only [totalVariationDistance_eq_half_mul]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
      _ ≤ ∑ i with bad i, ν.w i * 1 := by
          gcongr with i hi
          · exact ν.w_nonneg i
          · exact totalVariationDistance_le_one (hpd i) (hpd' i)
      _ = ∑ i with bad i, ν.w i := by simp
  refine step1.trans ?_
  calc ∑ i with bad i, ν.w i ≤ ∑ e, ∑ i with Sum.inr e ∈ ν.path i, ν.w i := by
        rw [Finset.sum_filter]
        calc ∑ i, (if bad i then ν.w i else 0)
            ≤ ∑ i, ∑ e, (if Sum.inr e ∈ ν.path i then ν.w i else 0) := by
              refine Finset.sum_le_sum fun i _ => ?_
              split_ifs with hb
              · obtain ⟨e, he⟩ := hb
                have h := Finset.single_le_sum (f := fun e => if Sum.inr e ∈ ν.path i then ν.w i
                  else 0) (fun e _ => by split_ifs <;> simp [ν.w_nonneg i]) (Finset.mem_univ e)
                simpa [he] using h
              · exact Finset.sum_nonneg fun e _ => by split_ifs <;> simp [ν.w_nonneg i]
          _ = ∑ e, ∑ i with Sum.inr e ∈ ν.path i, ν.w i := by
              rw [Finset.sum_comm]
              simp only [Finset.sum_filter]
    _ ≤ ∑ e, ν.rate (Sum.inr e) := by
        refine Finset.sum_le_sum fun e _ => ?_
        have h := ν.sum_superset_le {Sum.inr e}
        simp only [Finset.singleton_subset_iff, Finset.prod_singleton] at h
        exact h

end Enc

section WordEnc

open BS5Compile

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {I : Type} [Fintype I]
  (E : Type) [Fintype E] [DecidableEq E]

/-- **Every Clifford + `T` circuit on the phase code with every encoding noisy**: as
`word_inj_statDist_le`, with the encoding of the inputs of the bottom into the phase code done
by noisy encoders with locations `E` (`enoisy`): the outcome distribution is within
`(9 k + 2 |ι|) p_th (p_b / p_th) ^ (3 ^ n) + 100 (3 k + |ι|) p_b + ∑_{e ∈ E} rate e` of
`|(g_k ⋯ g_1 ψ)(y)|²`. No noiseless encoding of a magic state is left; no distillation is done. -/
theorem word_inj_enc_statDist_le (g : Fin k → CTGate ι) (ψ : (ι → F2) → ℂ)
    (hψ : ∑ u, ‖ψ u‖ ^ 2 = 1) {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX)
    (hreg : failBound 51 1 pZ pX ≤ BS5Tower.towerThreshold / 2) (n : ℕ)
    (ν : AdvNoise (enoisy (ucirc g ψ hψ).withWaits.C.readout (wbot g ψ hψ n)
      (wbot_good g ψ hψ n) E) I)
    (hν : ∀ x, ν.rate (Sum.inl x) ≤ biasedRate pZ pX x) :
    totalVariationDistance ν.out (fun y => ‖word g ψ y‖ ^ 2) ≤
      (9 * k + 2 * Fintype.card ι) * (BS5Tower.towerThreshold *
        (failBound 51 1 pZ pX / BS5Tower.towerThreshold) ^ (3 ^ n)) +
        (3 * k + Fintype.card ι) * (100 * failBound 51 1 pZ pX) +
        ∑ e, ν.rate (Sum.inr e) := by
  have h1 := statDist_enoisy_le _ _ _ E ν
  have h2 := word_inj_statDist_le g ψ hψ hZ hX hreg n (bottomOf _ _ _ E ν) hν
  have h3 := totalVariationDistance_triangle ν.out (bottomOf _ _ _ E ν).out (fun y => ‖word g ψ y‖ ^
      2)
  linarith

/-- **The hypotheses are satisfiable at a phase rate above the threshold of the `[[25, 1, 5]]`
tower**: `p_Z = 10⁻⁵`, `p_X = 0` gives `p_b ≤ p_th / 2`. -/
theorem rate_inj_ok : failBound 51 1 (1 / 100000) 0 ≤ BS5Tower.towerThreshold / 2 := by
  have h := lt_towerThreshold
  simp only [failBound]
  norm_num [Nat.choose_two_right] at h ⊢
  linarith

end WordEnc

end PhaseInject
