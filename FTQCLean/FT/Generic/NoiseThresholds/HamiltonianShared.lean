/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Stabilizer.Tower
import FTQCLean.FT.Generic.CoherentNoise.Close
import FTQCLean.FT.Hamiltonian.Model.Integrable

/-!
# Hamiltonian noise in the general model on circuits over any alphabet

Lemma 15.6 and Theorem 15.5 for circuits over an alphabet of gates and their simulations by gadget
tables are proved for the models `HilbertMB.Kit.ACircuit.HamModel`, whose terms are continuous
during each time step. This file passes from them to the general model `HamNoise.HamModel` of
Definition 15.2 on the data of the circuit (`HamNoise.kitData`), with terms that are only integrable
in time: the outcome distribution of a mixed state of the bath is continuous in the evolution, and
the evolution is a limit of evolutions of stepwise continuous models with the same bound on the
coupling (`HamNoise.HamModel.IsRegular.evolution_mem_of_isClosed_of_isTerm`).

## Main statements

* `QCoh.outDistQ_matB_one`: an operator on the bath alone that preserves norms does not change the
  outcome distribution.
* `HamNoise.statDist_law_le_of_isRegular`: **a bound on the statistical distance for all stepwise
  continuous models of a circuit holds for all models with integrable terms.**
* `HamNoise.statDist_law_le_of_isRegular_of_time`: the same for any initial states, a fixed
  schedule and any readout of the records and the systems.
* `HilbertMB.Kit.ACircuit.CohClose.statDist_of_isRegular`: the last step of Lemma 15.7 in the
  general model.
* `HilbertMB.Kit.exists_level_statDist_levSeq_of_isRegular`,
  `HilbertMB.StabKit.exists_level_statDist_tower_regs_of_isRegular`: Theorem 15.5 in the general
  model for a sequence of gadget tables and with all logical qubits of a stabilizer code at every
  level.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5, Lemmas 15.6 and 15.7 (pp. 309-312).
-/

open Finset

namespace QCoh

open QHam CoherentTower

variable {X : Type} [Fintype X] [DecidableEq X] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {Out : Type} [DecidableEq Out]

/-- **An operator on the bath alone that preserves norms does not change the outcome
distribution** of the computational-basis measurement of the computer. -/
theorem outDistQ_matB_one (f : X → Out) {E : H →L[ℂ] H} (hE : ∀ v, ‖E v‖ = ‖v‖)
    (Ψ : StateSp X H) : outDistQ f (matB 1 E Ψ) = outDistQ f Ψ := by
  funext o
  unfold outDistQ
  refine sum_congr rfl fun p _ => ?_
  rw [matB_apply, sum_eq_single p (fun y _ hy => by rw [Matrix.one_apply_ne' hy, zero_smul])
    (by simp), Matrix.one_apply_eq, one_smul, hE]

end QCoh

namespace QHam

open QCoh CoherentTower

variable {X : Type} [Fintype X] {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type}

/-- The enlarged operator at a vector is continuous in the operator. -/
theorem continuous_ampl_apply (f : PureBath ι H₀) :
    Continuous fun W : H₀ →L[ℂ] StateSp X H => ampl ι W f := by
  refine continuous_iff_continuousAt.2 fun W₀ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h0 : Filter.Tendsto (fun W : H₀ →L[ℂ] StateSp X H => ‖W - W₀‖ * ‖f‖) (nhds W₀)
      (nhds 0) := by
    have h := ((continuous_id.sub continuous_const).norm.mul continuous_const).tendsto' W₀ _
      (f := fun W : H₀ →L[ℂ] StateSp X H => ‖W - W₀‖ * ‖f‖) rfl
    simpa using h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun W => ?_) h0
  have h : ampl ι W f - ampl ι W₀ f = ampl ι (W - W₀) f := by
    ext x i
    rfl
  rw [h]
  exact ((ampl ι (W - W₀)).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_ampl_le _) (norm_nonneg _))

/-- **The statistical distance of the outcome distribution of a mixed state of the bath** from a
distribution is continuous in the operator that prepares the final state. -/
theorem BathMixture.continuous_statDist_law {Out : Type} [Fintype Out] [DecidableEq Out]
    (ρ : BathMixture H₀ ι) (g : X → Out) (τ : Out → ℝ) :
    Continuous fun W : H₀ →L[ℂ] StateSp X H =>
      statDist (ρ.law fun h => outDistQ g (W h)) τ := by
  simp only [← ρ.outDistQ_ampl_purify g]
  have h : Continuous fun Ψ : StateSp X (PureBath ι H) => statDist (outDistQ g Ψ) τ := by
    unfold statDist outDistQ
    fun_prop
  exact h.comp (continuous_ampl_apply ρ.purify)

end QHam

namespace HamNoise

open HilbertMB HilbertMB.Kit HilbertMB.Kit.ACircuit QHam QCoh CoherentTower NonMarkovianModel
  NonMarkovianLimit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B Mm Out : Type}
  [Fintype B] [DecidableEq B] [Fintype Out] [DecidableEq Out] {C : ACircuit A n B Mm Out}

/-- **From stepwise continuous to integrable terms, for any initial states, schedule and
readout**: let `W` prepare the initial states of a model `M` of Definition 15.2 on the data of a
circuit, with integrable terms, and let `f` read an outcome from the records and the systems. If the
outcome distributions of the models continuous during each time step, with the steps and the
schedule of `M` and with the same bounds on the coupling terms, are within `ε` of `τ`, so is that
of `M`. -/
theorem statDist_law_le_of_isRegular_of_time {H₀ H : Type*} [NormedAddCommGroup H₀]
    [NormedSpace ℂ H₀] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
    {ι : Type} {ρ : BathMixture H₀ ι} {f : C.Rec × (B → Lb) → Out} {τ : Out → ℝ} {η ε : ℝ}
    {m : ℕ} {b : C.Rec} (W : H₀ →L[ℂ] StateSp (C.Rec × (B → Lb)) H)
    {M : HamModel (kitData C b) H r}
    (h : ∀ M' : HamModel (kitData C b) H r, M'.IsStepwise → M'.time = M.time →
      (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) M'.steps, ‖M'.hSB a x‖ ≤ η) →
      (∀ i, locCount M'.cloc M'.steps (some i) ≤ m) →
        statDist (ρ.law fun h => outDistQ f (M'.evolution (W h))) τ ≤ ε)
    (hM : M.IsRegular) (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount M.cloc M.steps (some i) ≤ m) :
    statDist (ρ.law fun h => outDistQ f (M.evolution (W h))) τ ≤ ε := by
  have hI : ∀ i, ∃ S : StarSubalgebra ℂ (Matrix ((kitData C b).O i × (kitData C b).Y i)
      ((kitData C b).O i × (kitData C b).Y i) ℂ), ∀ N, (kitData C b).IsTerm i N ↔ N ∈ S :=
    fun i => ⟨⊤, fun N => iff_of_true trivial trivial⟩
  have hc : Continuous fun U : CoherentTower.Op (C.Rec × (B → Lb)) H =>
      statDist (ρ.law fun h => outDistQ f ((U ∘L W) h)) τ :=
    (ρ.continuous_statDist_law f τ).comp
      (continuous_id.clm_comp continuous_const)
  refine hM.evolution_mem_of_isClosed_of_isTerm hI hη (isClosed_le hc continuous_const)
    fun M' hM' hs ht hl hb => ?_
  refine h M' hM' ht hb fun i => ?_
  rw [hl, hs]
  exact hm i

/-- **From stepwise continuous to integrable terms**: if the outcome distributions of all models of
a circuit continuous during each time step, with coupling terms of norm at most `η` and at most `m`
of them at each location, are within `ε` of `τ`, so are those of the models of Definition 15.2 on
the data of the circuit with integrable terms and the same bounds. -/
theorem statDist_law_le_of_isRegular {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {r : ℕ} {ι : Type} {ρ : BathMixture H ι} {τ : Out → ℝ} {η ε : ℝ} {m : ℕ}
    (h : ∀ Mh : C.HamModel H r, (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
      (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) →
        statDist (ρ.law fun h => outDistQ C.readR (Mh.evolution (Mh.initI h))) τ ≤ ε)
    {b : C.Rec} {M : HamModel (kitData C b) H r} (hM : M.IsRegular)
    (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount M.cloc M.steps (some i) ≤ m) :
    statDist (ρ.law fun h => outDistQ C.readR
      (M.evolution (tensV (kitInput C b) h))) τ ≤ ε := by
  have hI : ∀ i, ∃ S : StarSubalgebra ℂ (Matrix ((kitData C b).O i × (kitData C b).Y i)
      ((kitData C b).O i × (kitData C b).Y i) ℂ), ∀ N, (kitData C b).IsTerm i N ↔ N ∈ S :=
    fun i => ⟨⊤, fun N => iff_of_true trivial trivial⟩
  obtain ⟨Mn, hMn, -⟩ := hM.exists_tendsto_evolution_of_isTerm hI hη
  exact statDist_law_le_of_isRegular_of_time
    (HamModel.initI (C := C) (H := H) (r := r) ⟨b, Mn 0, (hMn 0).1⟩).toContinuousLinearMap
    (fun M' hM' _ hb hm' => h ⟨b, M', hM'⟩ hb hm') hM hη hm

end HamNoise

namespace HilbertMB

open Compile QHam QCoh CoherentTower NonMarkovianModel NonMarkovianLimit

namespace Kit

namespace ACircuit

universe w

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B M Out : Type}
  [Fintype B] [DecidableEq B] [Fintype Out] [DecidableEq Out] {C : ACircuit A n B M Out}

/-- **Hamiltonian noise in the general model** (Gottesman, Definition 15.2 and Lemmas 15.6, 15.7):
if every coherent family of the rate `m η` is within `ε` of `τ`, then for every Hamiltonian model
on the data of the circuit, with terms integrable in time, coupling terms of norm at most `η` and
at most `m` of them at each location, and every mixed state of the bath, the outcome distribution
is within `ε` of `τ`. -/
theorem CohClose.statDist_of_isRegular {η ε : ℝ} {τ : Out → ℝ} {m : ℕ}
    (h : CohClose.{w} C (m * η) τ ε) {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {r : ℕ} {b : C.Rec} {Mh : HamNoise.HamModel (HamNoise.kitData C b) H r}
    (hM : Mh.IsRegular) (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) {ι : Type} (ρ : BathMixture H ι) :
    statDist (ρ.law fun h => outDistQ C.readR
      (Mh.evolution (tensV (HamNoise.kitInput C b) h))) τ ≤ ε :=
  HamNoise.statDist_law_le_of_isRegular
    (fun Mh hη hm => h.statDist_of_hamModel Mh hη hm ρ) hM hη hm

end ACircuit

/-- **The threshold theorem for non-Markovian noise and a sequence of gadget tables in the general
model** (Gottesman, Theorem 15.5): `Kit.exists_level_statDist_levSeq` for the Hamiltonian models of
Definition 15.2 on the data of the simulation, with terms integrable in time. -/
theorem exists_level_statDist_levSeq_of_isRegular {Lb : ℕ → Type} [∀ m, Fintype (Lb m)]
    [∀ m, DecidableEq (Lb m)] [∀ m, Inhabited (Lb m)] {A : ∀ m, Alphabet (Lb m)}
    {W Sc Rb : ℕ → Type} [∀ m, Fintype (W m)] [∀ m, DecidableEq (W m)] [∀ m, Nonempty (W m)]
    [∀ m, Fintype (Sc m)] [∀ m, DecidableEq (Sc m)] [∀ m, Fintype (Rb m)]
    [∀ m, DecidableEq (Rb m)] {Out : Type} [Fintype Out] [DecidableEq Out]
    {K : ∀ m, Kit (A (m + 1)) (A m) (W m) (Sc m) (Rb m)} {t : ℕ} {a g : ℝ}
    (hK : ∀ m, (K m).IsFT t) (ht : 1 ≤ t) (ha : 1 ≤ a) (hg : 1 ≤ g)
    (hsz : ∀ m, ((K m).recSize t : ℝ) ≤ a * g ^ m) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ}
    (hle : m * η ≤ seqThreshold a g t) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ s : KSpec (A L) Out, s.circ.IsTerminal → s.n + 2 ≤ T →
      ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
        (b : (levSeq K L s).circ.Rec)
        (Mh : HamNoise.HamModel (HamNoise.kitData (levSeq K L s).circ b) H r), Mh.IsRegular →
        (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
        (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ {ι : Type} (ρ : BathMixture H ι),
          statDist (ρ.law fun h => outDistQ (levSeq K L s).circ.readR (Mh.evolution
            (tensV (HamNoise.kitInput (levSeq K L s).circ b) h))) s.circ.cm.ideal ≤ ε := by
  obtain ⟨L₀, h⟩ := exists_level_statDist_levSeq hK ht ha hg hsz hη0 hle T hε (Out := Out)
  exact ⟨L₀, fun L hL s hs hT H _ _ _ r b Mh hM hη hm ι ρ => HamNoise.statDist_law_le_of_isRegular
    (fun Mh hη hm => h L hL s hs hT H Mh hη hm ρ) hM hη hm⟩

end Kit

namespace StabKit

open Kit

/-- **Theorem 15.5 with all logical qubits of a stabilizer code at every level, in the general
model** (Gottesman, Section 15.8.3): `StabKit.exists_level_statDist_tower_regs` for the Hamiltonian
models of Definition 15.2 on the data of the simulation, with terms integrable in time. -/
theorem exists_level_statDist_tower_regs_of_isRegular {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : StabCode ι} {t : ℕ} {Out : Type} [Fintype Out] [DecidableEq Out]
    (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t) {u : Prop} (hu : ¬u) {η : ℝ}
    (hη0 : 0 ≤ η) {m : ℕ} (hle : m * η ≤ towThreshold S t) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ s : KSpec (towA S.numLogical u L) Out, s.circ.IsTerminal → s.n + 2 ≤ T →
      ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
        (b : (levSeq (towK hk t u) L s).circ.Rec)
        (Mh : HamNoise.HamModel (HamNoise.kitData (levSeq (towK hk t u) L s).circ b) H r),
        Mh.IsRegular → (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
        (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ {κ : Type} (ρ : BathMixture H κ),
          statDist (ρ.law fun h => outDistQ (levSeq (towK hk t u) L s).circ.readR (Mh.evolution
            (tensV (HamNoise.kitInput (levSeq (towK hk t u) L s).circ b) h)))
            s.circ.cm.ideal ≤ ε :=
  exists_level_statDist_levSeq_of_isRegular (towK_isFT hk hd hu) ht (one_le_size S t)
    (one_le_growth hk) (recSize_towK_le_real hk t u) hη0 hle T hε

end StabKit

end HilbertMB
