/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.PrefixRuns
import FTQCLean.FT.Hamiltonian.Coherent.Coherent157Magic
import FTQCLean.FT.Hamiltonian.Model.Runs

/-!
# Lemma 15.7 for the Hamiltonian noise model

Gottesman's Lemma 15.7 (p. 312) for one level of concatenation and the noise of Definition 15.2:
the simulation of a circuit `E` under Hamiltonian noise of strength `η` is `E` under noise with a
fault-path expansion of a smaller rate. The level map on fault paths, the operators
`W' Ω = ∑ Φ ↦ Ω, W Φ` (eq. (15.67)) and the count of the bad extended rectangles are in
`FTQCLean.FT.Hamiltonian.Model.LevelReduction` and, for the tower with magic states, in
`FTQCLean.FT.Hamiltonian.Coherent.Coherent157Magic`, for any weight on fault paths. Here they are
applied to the shared noise model `HamNoise.HamModel`. The bath is any Hilbert space, and every
statement has two forms:

* for integrable terms (`HamNoise.HamModel.IsRegular`), the condition under which the evolution
  exists as a Dyson series; the Hamiltonian of the bath is then a bounded operator at each time;
* for any unitary dynamics `U` of the bath by itself, whatever its Hamiltonian, and a coupling
  integrable in the interaction picture of the bath (`HamNoise.HamModel.bathEvolution`).

Definition 15.2 states no regularity in time and asks nothing of the Hamiltonian of the bath.

## Main statements

* `QHam.IsFaultFamily.levelReduction`: Lemma 15.7 for any locally bounded family of fault-path
  operators of the simulation.
* `HamNoise.HamModel.IsRegular.levelReduction`, `HamNoise.HamModel.levelReduction_bathEvolution`:
  **Lemma 15.7 for the Hamiltonian noise of a simulation.**
* `HamNoise.HamModel.IsRegular.levelReduction_towerW`,
  `HamNoise.HamModel.levelReduction_towerW_bathEvolution`: the level `l + 1` of the tower against
  the level `l`.
* `HamNoise.HamModel.IsRegular.levelReduction_jlevelW`,
  `HamNoise.HamModel.levelReduction_jlevelW_bathEvolution`: one level of the tower with magic
  states, for noise with feed-forward.
* `QHam.exists_uniformReduction`: **Lemma 15.7 with one decoder**, for all families of fault-path
  operators.
* `HamNoise.HamModel.exists_uniformReduction`: the same for the Hamiltonian noise; the decoder does
  not depend on the model, on its rate or on the dynamics of the bath.

**Book erratum:** the book's rate `C(A, t + 1) (2 e p) ^ (t + 1)` rests on eq. (15.72), which fails
with truncated extended rectangles (`NonMarkovianLevel.badness_not_local`); the rate here is
`QHam.levelRateW p ≤ c p ^ 2`, `c = QHam.cohW`, under the smallness condition `c p ≤ 1`. For the
tower with magic states the rates are `(a c ^ 2, (1 + ω) (1 + 259274 c) - 1)`, `a = QHam.rateA`,
under `a c ≤ 1`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Lemma 15.7 (p. 312), eqs. (15.59)-(15.71).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit
  FaultPathExpansion

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]

/-- On a state of the bath of norm at most `1` a locally bounded family of fault-path operators
gives a locally bounded family of states. -/
theorem IsFaultFamily.isLocallyBounded_apply {D : STower.Circuit Out}
    {W : Finset D.L → H₀ →L[ℂ] StateSp (Cfg D.L D.Q) H} {p : ℝ} (hW : IsFaultFamily D W p)
    {h₀ : H₀} (h1 : ‖h₀‖ ≤ 1) : IsLocallyBounded (fun Φ => W Φ h₀) fun _ => p := by
  intro S
  rw [← _root_.sum_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) h1).trans (hW.bound S))

variable {E : STower.Circuit Out} {σ : E.L → ℕ}

/-- **Lemma 15.7 for one level, for any noise with a fault-path expansion** (Gottesman, p. 312,
eqs. (15.59)-(15.66), with the corrected rate). Let `E` be a scheduled Clifford circuit in which
no alive qubit waits, and `W` a locally bounded family of fault-path operators of its simulation
`QHam.ftW E σ` with the rate `p`, `c p ≤ 1`, `c = QHam.cohW`. Let `W' Ω` be the sum of the
operators over the fault paths whose bad extended rectangles are those of `Ω` (eq. (15.67)),
applied to a state `h₀` of the bath of norm at most `1`. Then

* the `W' Ω` sum to the total operator of the simulation (eq. (15.63));
* `W' Ω` is a combination of fault runs of the simulation on fault paths `Φ` with bad extended
  rectangles `Ω`, tensored with bath vectors;
* `‖∑ Ξ ⊇ Ω, W' Ξ‖ ≤ p' ^ |Ω|` with `p' = QHam.levelRateW p ≤ c p ^ 2` (eqs. (15.64)-(15.66)). -/
theorem IsFaultFamily.levelReduction (hσ : IsSched E.prog σ) (hfull : IsFull E.prog σ)
    {W : Finset (ftW E σ).L → H₀ →L[ℂ] StateSp (Cfg (ftW E σ).L (ftW E σ).Q) H} {p : ℝ}
    (hW : IsFaultFamily (ftW E σ) W p) (hp : 0 ≤ p) (hsmall : cohW * p ≤ 1) {h₀ : H₀}
    (h1 : ‖h₀‖ ≤ 1) :
    (∑ Ω, levelW E σ (fun Φ => W Φ h₀) Ω = (∑ Φ, W Φ) h₀) ∧
      (∀ Ω, levelW E σ (fun Φ => W Φ h₀) Ω ∈
        ⨆ Φ ∈ {Φ : Finset (ftW E σ).L | badW E σ Φ = Ω},
          runSpanP (H := H) (ftW E σ) Φ (ftW E σ).prog) ∧
      IsLocallyBounded (levelW E σ fun Φ => W Φ h₀) (fun _ => levelRateW p) ∧
      levelRateW p ≤ cohW * p ^ 2 := by
  refine ⟨?_, fun Ω => ?_, isLocallyBounded_levelW E σ hσ hfull hp hsmall
    (hW.isLocallyBounded_apply h1), levelRateW_le hp hsmall⟩
  · rw [sum_levelW, _root_.sum_apply]
  · exact Submodule.sum_mem _ fun Φ hΦ => Submodule.mem_iSup_of_mem Φ
      (Submodule.mem_iSup_of_mem (mem_filter.mp hΦ).2 (hW.mem Φ h₀))

/-- **Lemma 15.7 for one level, with one decoder for all noises** (Gottesman, p. 312,
eqs. (15.59)-(15.67), with the corrected rate). For a scheduled Clifford circuit `E` in which no
alive qubit waits and whose gates and measurements act on prepared qubits there is a decoder,
which depends only on `E` and its schedule, such that for every locally bounded family `W` of
fault-path operators of the simulation of `E`, with the rate `p`, `c p ≤ 1`, and every state `h₀`
of the bath of norm at most `1`, the decoded operators `W' Ω` satisfy:

* `W' Ω` is a combination of fault runs of `E` on `Ω` with junk and bath (the ideal operation
  outside `Ω`, eq. (15.63));
* the `W' Ω` sum to the decoded final state of the simulation, a state of the same norm whose
  records have the distribution of the decoded records of the simulation (eq. (15.62));
* `‖∑ Ξ ⊇ Ω, W' Ξ‖ ≤ p' ^ |Ω|` with `p' = QHam.levelRateW p` (eqs. (15.64)-(15.66)). -/
theorem exists_uniformReduction (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) (hfull : IsFull E.prog σ) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)),
      IsUniformDecoder E σ J Dec ∧
      ∀ {W : Finset (ftW E σ).L → H₀ →L[ℂ] StateSp (Cfg (ftW E σ).L (ftW E σ).Q) H} {p : ℝ},
        IsFaultFamily (ftW E σ) W p → 0 ≤ p → cohW * p ≤ 1 → ∀ h₀ : H₀, ‖h₀‖ ≤ 1 →
        (∀ Ω, liftH Dec (levelW E σ (fun Φ => W Φ h₀) Ω) ∈ slicesH (H := H) J (runSpanC E Ω)) ∧
          (∑ Ω, liftH Dec (levelW E σ (fun Φ => W Φ h₀) Ω) = liftH Dec ((∑ Φ, W Φ) h₀)) ∧
          ‖liftH Dec ((∑ Φ, W Φ) h₀)‖ = ‖(∑ Φ, W Φ) h₀‖ ∧
          (∀ o, outDistQ (fun q : Cfg E.L E.Q × J => regRec E.prog q.1.1)
              (liftH Dec ((∑ Φ, W Φ) h₀)) o = outDistQ (decR E σ) ((∑ Φ, W Φ) h₀) o) ∧
          IsLocallyBounded (fun Ω => liftH Dec (levelW E σ (fun Φ => W Φ h₀) Ω))
            (fun _ => levelRateW p) := by
  obtain ⟨J, hJ, Dec, hDec⟩ := exists_uniformDecoder_of_prepFirstH E σ hE hσ
  refine ⟨J, hJ, Dec, hDec, fun {W p} hW hp hsmall h₀ h1 => ?_⟩
  obtain ⟨hsum, -, hbd, -⟩ := hW.levelReduction hσ hfull hp hsmall h1
  refine ⟨fun Ω => ?_, ?_, norm_liftH Dec hDec.1.1 _, fun o => outDistQ_liftH hDec.1 _ o,
    fun S => ?_⟩
  · unfold levelW
    rw [liftH_sum]
    exact Submodule.sum_mem _ fun Φ hΦ =>
      hDec.liftH_mem_slicesH (mem_filter.mp hΦ).2.subset (hW.mem Φ h₀)
  · rw [← liftH_sum, hsum]
  · rw [← liftH_sum, norm_liftH Dec hDec.1.1]
    exact hbd S

end QHam

namespace HamNoise.HamModel

open QHam QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit
  FaultPathExpansion MTower

/-! ### One level of the Clifford simulation -/

section Clifford

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {r : ℕ} {η : ℝ} {m : ℕ}

section Level

variable {E : STower.Circuit Out} {σ : E.L → ℕ} {M : HamModel (cliffordData (ftW E σ)) H r}

/-- **Lemma 15.7 for one level under Hamiltonian noise** (Gottesman, p. 312, eqs. (15.59)-(15.66),
with the corrected rate). Let `E` be a scheduled Clifford circuit in which no alive qubit waits, and
`M` the noise of Definition 15.2 on its simulation `QHam.ftW E σ`, with integrable terms, coupling
terms of norm at most `η` and at most `m` of them at each location, so that the fault-path operators
of the simulation have `‖E Φ‖ ≤ p ^ |Φ|` with `p = m η` (Lemma 15.6), and let `c p ≤ 1`,
`c = QHam.cohW`. Let `W' Ω` be the sum of the fault-path operators over the fault paths whose bad
extended rectangles are those of `Ω` (eq. (15.67)), applied to the initial state with a normalized
state `h₀` of the bath. Then

* the `W' Ω` sum to the evolution of the simulation (eq. (15.63));
* `W' Ω` is a combination of fault runs of the simulation on fault paths `Φ` with bad extended
  rectangles `Ω`, tensored with bath vectors; by `QHam.recDist_badW` such runs decode to `E`
  with faults confined to `Ω`, and `HamNoise.HamModel.exists_uniformReduction` gives the decoded
  operators;
* `‖∑ Ξ ⊇ Ω, W' Ξ‖ ≤ p' ^ |Ω|` with `p' = QHam.levelRateW p ≤ c p ^ 2` (eqs. (15.64)-(15.66)).

The rate is not the book's; see the erratum in the module docstring. -/
theorem IsRegular.levelReduction (hM : M.IsRegular) (hσ : IsSched E.prog σ)
    (hfull : IsFull E.prog σ) (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some l) ≤ m) (hsmall : cohW * (m * η) ≤ 1) {h₀ : H}
    (hn₀ : ‖h₀‖ = 1) :
    (∑ Ω, levelW E σ (fun Φ => M.W Φ (initVec _ _ h₀)) Ω = M.evolution (initVec _ _ h₀)) ∧
      (∀ Ω, levelW E σ (fun Φ => M.W Φ (initVec _ _ h₀)) Ω ∈
        ⨆ Φ ∈ {Φ : Finset (ftW E σ).L | badW E σ Φ = Ω},
          runSpanP (H := H) (ftW E σ) Φ (ftW E σ).prog) ∧
      IsLocallyBounded (levelW E σ fun Φ => M.W Φ (initVec _ _ h₀))
        (fun _ => levelRateW (m * η)) ∧
      levelRateW (m * η) ≤ cohW * ((m : ℝ) * η) ^ 2 := by
  have h := (hM.isFaultFamily hη hm).levelReduction hσ hfull (rate_nonneg hη) hsmall hn₀.le
  rw [M.sum_onInit_W] at h
  exact h

/-- **Lemma 15.7 for one level under Hamiltonian noise with any dynamics of the bath**: as
`HamNoise.HamModel.IsRegular.levelReduction`, for unitary operators `U s` as the evolution of the
bath by itself, whatever its Hamiltonian, and a coupling integrable in the interaction picture of
the bath. The fault-path operators are `HamNoise.HamModel.bathW`. -/
theorem levelReduction_bathEvolution {U : ℝ → H →L[ℂ] H} (hU : ∀ s, U s ∈ unitary (H →L[ℂ] H))
    (hM : (M.interactionPicture U).IsRegular) (hσ : IsSched E.prog σ) (hfull : IsFull E.prog σ)
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some l) ≤ m) (hsmall : cohW * (m * η) ≤ 1) {h₀ : H}
    (hn₀ : ‖h₀‖ = 1) :
    (∑ Ω, levelW E σ (fun Φ => M.bathW U Φ (initVec _ _ h₀)) Ω =
        M.bathEvolution U (initVec _ _ h₀)) ∧
      (∀ Ω, levelW E σ (fun Φ => M.bathW U Φ (initVec _ _ h₀)) Ω ∈
        ⨆ Φ ∈ {Φ : Finset (ftW E σ).L | badW E σ Φ = Ω},
          runSpanP (H := H) (ftW E σ) Φ (ftW E σ).prog) ∧
      IsLocallyBounded (levelW E σ fun Φ => M.bathW U Φ (initVec _ _ h₀))
        (fun _ => levelRateW (m * η)) ∧
      levelRateW (m * η) ≤ cohW * ((m : ℝ) * η) ^ 2 := by
  have h := (isFaultFamily_bathEvolution hU hM hη hm).levelReduction hσ hfull (rate_nonneg hη)
    hsmall hn₀.le
  rw [M.sum_onInit_bathW] at h
  exact h

end Level

variable (H) in
/-- **Lemma 15.7 for one level under Hamiltonian noise, with one decoder** (Gottesman, p. 312,
eqs. (15.59)-(15.67), with the corrected rate): `QHam.exists_uniformReduction` for the noise of
Definition 15.2. The decoder depends only on the circuit `E` and the schedule `σ`; it does not
depend on the Hamiltonian, its rate, the dynamics of the bath or its initial state. The first part
is for integrable terms, the second for any unitary dynamics `U` of the bath by itself, whatever
its Hamiltonian, and a coupling integrable in its interaction picture. -/
theorem exists_uniformReduction (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) (hfull : IsFull E.prog σ) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (Cfg (ftW E σ).L (ftW E σ).Q → ℂ) →ₗ[ℂ] (Cfg E.L E.Q × J → ℂ)),
      IsUniformDecoder E σ J Dec ∧
      ∀ {r : ℕ} (M : HamModel (cliffordData (ftW E σ)) H r) {η : ℝ} {m : ℕ},
        (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
        (∀ l, locCount M.cloc M.steps (some l) ≤ m) → cohW * (m * η) ≤ 1 →
        ∀ h₀ : H, ‖h₀‖ = 1 →
        (M.IsRegular →
          (∀ Ω, liftH Dec (levelW E σ (fun Φ => M.W Φ (initVec _ _ h₀)) Ω) ∈
              slicesH (H := H) J (runSpanC E Ω)) ∧
            (∑ Ω, liftH Dec (levelW E σ (fun Φ => M.W Φ (initVec _ _ h₀)) Ω) =
              liftH Dec (M.evolution (initVec _ _ h₀))) ∧
            ‖liftH Dec (M.evolution (initVec _ _ h₀))‖ = 1 ∧
            (∀ o, outDistQ (fun q : Cfg E.L E.Q × J => regRec E.prog q.1.1)
                (liftH Dec (M.evolution (initVec _ _ h₀))) o =
              outDistQ (decR E σ) (M.evolution (initVec _ _ h₀)) o) ∧
            IsLocallyBounded
              (fun Ω => liftH Dec (levelW E σ (fun Φ => M.W Φ (initVec _ _ h₀)) Ω))
              (fun _ => levelRateW (m * η))) ∧
        ∀ U : ℝ → H →L[ℂ] H, (∀ s, U s ∈ unitary (H →L[ℂ] H)) →
          (M.interactionPicture U).IsRegular →
          (∀ Ω, liftH Dec (levelW E σ (fun Φ => M.bathW U Φ (initVec _ _ h₀)) Ω) ∈
              slicesH (H := H) J (runSpanC E Ω)) ∧
            (∑ Ω, liftH Dec (levelW E σ (fun Φ => M.bathW U Φ (initVec _ _ h₀)) Ω) =
              liftH Dec (M.bathEvolution U (initVec _ _ h₀))) ∧
            ‖liftH Dec (M.bathEvolution U (initVec _ _ h₀))‖ = 1 ∧
            (∀ o, outDistQ (fun q : Cfg E.L E.Q × J => regRec E.prog q.1.1)
                (liftH Dec (M.bathEvolution U (initVec _ _ h₀))) o =
              outDistQ (decR E σ) (M.bathEvolution U (initVec _ _ h₀)) o) ∧
            IsLocallyBounded
              (fun Ω => liftH Dec (levelW E σ (fun Φ => M.bathW U Φ (initVec _ _ h₀)) Ω))
              (fun _ => levelRateW (m * η)) := by
  obtain ⟨J, hJ, Dec, hDec, h⟩ := QHam.exists_uniformReduction (H := H) (H₀ := H) E σ hE hσ hfull
  refine ⟨J, hJ, Dec, hDec, fun M η m hη hm hsmall h₀ hn₀ => ⟨fun hM => ?_, fun U hU hM => ?_⟩⟩
  · have h' := h (hM.isFaultFamily hη hm) (rate_nonneg hη) hsmall h₀ hn₀.le
    rw [M.sum_onInit_W, hM.norm_evolution, norm_initVec, hn₀] at h'
    exact h'
  · have h' := h (isFaultFamily_bathEvolution hU hM hη hm) (rate_nonneg hη) hsmall h₀ hn₀.le
    rw [M.sum_onInit_bathW, norm_bathEvolution hU hM, norm_initVec, hn₀] at h'
    exact h'

/-! ### Two consecutive levels of the tower -/

section Tower

variable {C : STower.Circuit Out} {τ : C.L → ℕ} {l : ℕ}
  {M : HamModel (cliffordData (towerW C τ (l + 1))) H r}

/-- **Lemma 15.7 between the levels `l + 1` and `l` of the tower with its waiting steps**, under
Hamiltonian noise with integrable terms on the level `l + 1`, `p = m η`, `c p ≤ 1`: the fault-path
operators of the level `l` (eq. (15.67)) sum to the evolution and are locally bounded with the rate
`c p ^ 2`. -/
theorem IsRegular.levelReduction_towerW (hM : M.IsRegular) (hτ : IsSched C.prog τ)
    (hfull : IsFull C.prog τ) (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some l) ≤ m) (hsmall : cohW * (m * η) ≤ 1) {h₀ : H}
    (hn₀ : ‖h₀‖ = 1) :
    (∑ Ω, levelW (towerW C τ l) (timeW C τ l) (fun Φ => M.W Φ (initVec _ _ h₀)) Ω =
        M.evolution (initVec _ _ h₀)) ∧
      IsLocallyBounded (levelW (towerW C τ l) (timeW C τ l) fun Φ => M.W Φ (initVec _ _ h₀))
        fun _ => cohW * ((m : ℝ) * η) ^ 2 := by
  have hp : 0 ≤ (m : ℝ) * η := rate_nonneg hη
  obtain ⟨h1, -, h3, h4⟩ := IsRegular.levelReduction (E := towerW C τ l) (σ := timeW C τ l) hM
    (isSched_towerW C τ hτ l) (isFull_towerW C τ hfull l) hη hm hsmall hn₀
  exact ⟨h1, fun S => (h3 S).trans
    (prod_le_prod₀ (fun _ _ => levelRateW_nonneg hp) fun _ _ => h4)⟩

/-- **Lemma 15.7 between the levels `l + 1` and `l` of the tower, with any dynamics of the bath**:
as `HamNoise.HamModel.IsRegular.levelReduction_towerW`, for unitary operators `U s` as the evolution
of the bath by itself and a coupling integrable in its interaction picture. -/
theorem levelReduction_towerW_bathEvolution {U : ℝ → H →L[ℂ] H}
    (hU : ∀ s, U s ∈ unitary (H →L[ℂ] H)) (hM : (M.interactionPicture U).IsRegular)
    (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ)
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some l) ≤ m) (hsmall : cohW * (m * η) ≤ 1) {h₀ : H}
    (hn₀ : ‖h₀‖ = 1) :
    (∑ Ω, levelW (towerW C τ l) (timeW C τ l) (fun Φ => M.bathW U Φ (initVec _ _ h₀)) Ω =
        M.bathEvolution U (initVec _ _ h₀)) ∧
      IsLocallyBounded (levelW (towerW C τ l) (timeW C τ l) fun Φ => M.bathW U Φ (initVec _ _ h₀))
        fun _ => cohW * ((m : ℝ) * η) ^ 2 := by
  have hp : 0 ≤ (m : ℝ) * η := rate_nonneg hη
  obtain ⟨h1, -, h3, h4⟩ := levelReduction_bathEvolution (E := towerW C τ l) (σ := timeW C τ l)
    hU hM (isSched_towerW C τ hτ l) (isFull_towerW C τ hfull l) hη hm hsmall hn₀
  exact ⟨h1, fun S => (h3 S).trans
    (prod_le_prod₀ (fun _ _ => levelRateW_nonneg hp) fun _ _ => h4)⟩

end Tower

end Clifford

/-! ### One level of the tower with magic states -/

section Magic

universe u

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {𝓜 : Type} [SMagic 𝓜 A R] {M : 𝓜} {n : ℕ} {ρ : Matrix (R → F2) (R → F2) ℂ} {r : ℕ}
  {Mh : HamModel (levelData ((jlevelW M (n + 1)).toI ρ)) H r} {η : ℝ} {m : ℕ}

/-- The rates `(m η, m η)` of a locally bounded family on a level of the tower. -/
private theorem isLocallyBounded_rate2 {𝓔 : Type*} [SeminormedAddCommGroup 𝓔]
    {W : Finset (jlevelW M (n + 1)).B.L → 𝓔}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount Mh.cloc Mh.steps (some l) ≤ m)
    (hW : IsLocallyBounded W fun l => locCount Mh.cloc Mh.steps (some l) * η) :
    IsLocallyBounded W (rate2 (jlevelW M (n + 1)) (m * η) (m * η)) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  refine fun S => (hW S).trans (prod_le_prod₀ (fun _ _ => by positivity) fun l _ => ?_)
  have e : rate2 (jlevelW M (n + 1)) (m * η) (m * η) l = m * η := by
    unfold rate2; split_ifs <;> rfl
  rw [e]
  gcongr
  exact_mod_cast hm l

/-- **Lemma 15.7 for one level of the scheduled tower with magic states**, under Hamiltonian noise
with feed-forward and integrable terms on the level `n + 1`, with coupling terms of norm at most `η`
and at most `m` of them at each location: the operators `W' Ω` of the level `n` (`QHam.levelJW`,
eq. (15.67)) sum to the evolution (eq. (15.63)) and, if `a m η ≤ 1`, are locally bounded with the
rates `(a (m η)², (1 + m η) (1 + 259274 m η) - 1)` (eqs. (15.64)-(15.66)); see the erratum in the
module docstring. -/
theorem IsRegular.levelReduction_jlevelW (hM : Mh.IsRegular)
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount Mh.cloc Mh.steps (some l) ≤ m) (hac : rateA * (m * η) ≤ 1) :
    (∑ Ω, levelJW M n Mh.W Ω = Mh.evolution) ∧
      IsLocallyBounded (levelJW M n Mh.W)
        (rate2 (jlevelW M n) (rateA * ((m : ℝ) * η) ^ 2)
          ((1 + (m : ℝ) * η) * (1 + 259274 * ((m : ℝ) * η)) - 1)) :=
  ⟨(sum_levelJW M n Mh.W).trans Mh.sum_W,
    isLocallyBounded_levelJW M n Mh.W (rate_nonneg hη) (rate_nonneg hη) hac
      (isLocallyBounded_rate2 hη hm (hM.isLocallyBounded_W hη))⟩

/-- **Lemma 15.7 for one level of the scheduled tower with magic states, with any dynamics of the
bath**: as `HamNoise.HamModel.IsRegular.levelReduction_jlevelW`, for unitary operators `U s` as the
evolution of the bath by itself and a coupling integrable in its interaction picture. -/
theorem levelReduction_jlevelW_bathEvolution {U : ℝ → H →L[ℂ] H}
    (hU : ∀ s, U s ∈ unitary (H →L[ℂ] H)) (hM : (Mh.interactionPicture U).IsRegular)
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount Mh.cloc Mh.steps (some l) ≤ m) (hac : rateA * (m * η) ≤ 1) :
    (∑ Ω, levelJW M n (Mh.bathW U) Ω = Mh.bathEvolution U) ∧
      IsLocallyBounded (levelJW M n (Mh.bathW U))
        (rate2 (jlevelW M n) (rateA * ((m : ℝ) * η) ^ 2)
          ((1 + (m : ℝ) * η) * (1 + 259274 * ((m : ℝ) * η)) - 1)) :=
  ⟨(sum_levelJW M n (Mh.bathW U)).trans (Mh.sum_bathW U),
    isLocallyBounded_levelJW M n (Mh.bathW U) (rate_nonneg hη) (rate_nonneg hη) hac
      (isLocallyBounded_rate2 hη hm (isLocallyBounded_bathW hU hM hη))⟩

end Magic

end HamNoise.HamModel
