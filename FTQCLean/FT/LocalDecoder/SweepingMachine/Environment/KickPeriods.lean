/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.ForcedMemory
import FTQCLean.FT.Hamiltonian.FaultPaths.ForcedPeriods
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.HamiltonianMemory

/-!
# Noise periods with field kicks: the noise of a round with forced slots

`field_kick_memory` takes the noise of every round as a `ForcedPeriodNoise`. Here such noise is
built from Hamiltonians: in every period, first the terms at the forced slots of the period act
(any strength), then the terms at the other slots (norm at most `η`)
(`PeriodAmplitudes.forcedAmplitudes_of_periods`). For the coherent kicks `exp(-i φ Z)` of a
classical field the terms are the kicks and the forced slots those with `|φ| > η`; the terms at the
other slots may also contain the coherent noise of a bath
(`docs/research/baths/quantum_dephasing_bath.md`, route B).

The two products give the operators of the period in another order than `layerOp`: at the end of a
round two slots act on the same data qubit, so the operators of a period need not commute. On the
basis of the Pauli errors the two orders differ only by a phase, which is all that the fault paths
need (`ForcedAmplitudes.congr_fun`).

* `ForcedAmplitudes.congr_fun`: the function of the errors may be changed by phases on the basis.
* `listOp_split_basis`: the product of the operators of two disjoint parts of a list is a phase
  times the operator of the whole list, on the basis.
* `KickRound`: the Hamiltonians of a round, split at the forced slots `F`.
* `KickRound.exists_forcedPeriodNoise`: **they give a `ForcedPeriodNoise` with the forced slots `F`
  and the rate `η`.**
-/

open Finset Matrix LocalFamilies BathAmplitudes BathFamilies PeriodAmplitudes NonMarkovianModel
  PeriodHamiltonian
open scoped Kronecker

namespace PeriodAmplitudes

variable {S X E : Type} [Fintype S] [DecidableEq S] [Zero X] [DecidableEq X] [Fintype E]
  [DecidableEq E] {n m : Type} [Fintype n] [Fintype m] {R : Type} [Fintype R]

omit [Fintype S] [DecidableEq E] in
/-- **The function of the errors may be changed by phases on the basis of the errors.** -/
theorem ForcedAmplitudes.congr_fun {A F : Finset S} {p : ℝ}
    {K : Finset S → R → Matrix (n × E) (m × E) ℂ} {W : R → Matrix (n × E) (m × E) ℂ}
    {f g : R → (S → X → ℂ) → Matrix n m ℂ} (h : ForcedAmplitudes A F p K W f)
    (hg : ∀ r, DependsOn (A ∪ F) (g r))
    (hfg : ∀ r (ω : S → X), ∃ c : ℂ, f r (basis ω) = c • g r (basis ω)) :
    ForcedAmplitudes A F p K W g where
  depends := hg
  inter := h.inter
  mem Φ r := by
    refine Submodule.span_le.2 ?_ (h.mem Φ r)
    rintro _ ⟨ω, B, hω, rfl⟩
    obtain ⟨c, hc⟩ := hfg r ω
    rw [hc, smul_kronecker]
    exact Submodule.smul_mem _ c (mem_faultSpan hω B)
  bounded := h.bounded
  total := h.total
  preserves := h.preserves

end PeriodAmplitudes

namespace PeriodHamiltonian

variable {S X ι : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype ι] [DecidableEq ι]
  {P : S → X → Pauli ι} {ls : List S}

omit [DecidableEq X] [AddCommGroup X] in
/-- The operator of a list depends only on the chosen elements. -/
theorem dependsOn_listOp [DecidableEq S] (q : S → Prop) [DecidablePred q] :
    DependsOn (ls.toFinset.filter q) (listOp P q ls) := by
  intro v v' hv
  unfold listOp
  refine congrArg List.prod (List.map_congr_left fun s hs => ?_)
  split_ifs with h
  · rw [hv s (mem_filter.2 ⟨List.mem_toFinset.2 hs, h⟩)]
  · rfl

omit [Fintype X] [DecidableEq X] [AddCommGroup X] [DecidableEq ι] in
theorem toSymp_listPauli_split {q qF qA : S → Prop} [DecidablePred q] [DecidablePred qF]
    [DecidablePred qA] (hq : ∀ s, q s ↔ qF s ∨ qA s) (hd : ∀ s, qF s → ¬ qA s) (ω : S → X) :
    (listPauli P qF ls ω * listPauli P qA ls ω).toSymp = (listPauli P q ls ω).toSymp := by
  rw [GenPauli.toSymp_mul]
  unfold listPauli
  induction ls with
  | nil => simp
  | cons s ls ih =>
    simp only [List.map_cons, List.prod_cons, GenPauli.toSymp_mul, ← ih]
    by_cases hF : qF s
    · have hA := hd s hF
      have h := (hq s).2 (.inl hF)
      simp only [hF, hA, h, ↓reduceIte, GenPauli.toSymp_one]; abel
    · by_cases hA : qA s
      · have h := (hq s).2 (.inr hA)
        simp only [hF, hA, h, ↓reduceIte, GenPauli.toSymp_one]; abel
      · have h : ¬ q s := fun h => ((hq s).1 h).elim hF hA
        simp only [hF, hA, h, ↓reduceIte, GenPauli.toSymp_one]; abel

omit [AddCommGroup X] in
/-- **Two disjoint parts of a list**: on the basis, the product of their operators is a phase times
the operator of the whole. -/
theorem listOp_split_basis {q qF qA : S → Prop} [DecidablePred q] [DecidablePred qF]
    [DecidablePred qA] (hq : ∀ s, q s ↔ qF s ∨ qA s) (hd : ∀ s, qF s → ¬ qA s) (ω : S → X) :
    ∃ c : ℂ, listOp P qF ls (basis ω) * listOp P qA ls (basis ω) = c • listOp P q ls (basis ω) := by
  obtain ⟨a, ha⟩ := GenPauli.toSymp_eq_iff.1 (toSymp_listPauli_split (P := P) (ls := ls) hq hd ω)
  refine ⟨(Pauli.phaseChar a)⁻¹, ?_⟩
  have hne : Pauli.phaseChar a ≠ 0 := by
    rw [Pauli.phaseChar_apply]; exact pow_ne_zero _ Complex.I_ne_zero
  have h1 : listOp P q ls (basis ω) =
      Pauli.phaseChar a • (listOp P qF ls (basis ω) * listOp P qA ls (basis ω)) := by
    rw [listOp_basis, listOp_basis, listOp_basis, ha, map_mul, map_mul, Pauli.toMatrix,
      GenPauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]
  rw [h1, smul_smul, inv_mul_cancel₀ hne, one_smul]

end PeriodHamiltonian

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot Wire dataPauli)
open scoped Matrix.Norms.L2Operator

variable {L : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- The slots of the period `k` with the property `r`. -/
noncomputable def periodPart (L k : ℕ) (r : Slot L → Prop) [DecidablePred r] : Finset (Slot L) :=
  (slots L).toFinset.filter fun s => stepOf s = k ∧ r s

/-- **The Hamiltonians of a round with the forced slots `F`.** In every period, first the terms
`hF` at the forced slots act with the environment Hamiltonian `HF` (any norm `ηF`), then the terms
`hA` at the other slots with `HA` (norm at most `η`). -/
structure KickRound (L : ℕ) (E : Type) [Fintype E] [DecidableEq E] (η : ℝ) (F : Finset (Slot L))
    where
  /-- the environment Hamiltonians of the forced parts -/
  HF : ℕ → ℝ → Matrix E E ℂ
  /-- the terms at the forced slots -/
  hF : Slot L → ℝ → Label → Matrix E E ℂ
  /-- the bounds of the forced terms, of any size -/
  ηF : ℕ → ℝ
  /-- the environment Hamiltonians of the other parts -/
  HA : ℕ → ℝ → Matrix E E ℂ
  /-- the terms at the other slots -/
  hA : Slot L → ℝ → Label → Matrix E E ℂ
  periodF : ∀ k < 6, IsPeriod wirePauli (periodPart L k (· ∈ F)) (HF k) hF (ηF k)
  periodA : ∀ k < 6, IsPeriod wirePauli (periodPart L k (· ∉ F)) (HA k) hA η
  dataF : IsPeriod slotData (periodPart L 6 (· ∈ F)) (HF 6) hF (ηF 6)
  dataA : IsPeriod slotData (periodPart L 6 (· ∉ F)) (HA 6) hA η

namespace KickRound

variable {η : ℝ} {F : Finset (Slot L)} (H : KickRound L E η F)

/-- The operator of the period `k < 6`: the forced part, then the other part. -/
noncomputable def U (k : ℕ) : Matrix (Bits L × E) (Bits L × E) ℂ :=
  timeOrderedExp (hamiltonian wirePauli (periodPart L k (· ∈ F)) (H.HF k) H.hF) 1 *
    timeOrderedExp (hamiltonian wirePauli (periodPart L k (· ∉ F)) (H.HA k) H.hA) 1

/-- The operator of the last period. -/
noncomputable def D : Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ :=
  timeOrderedExp (hamiltonian slotData (periodPart L 6 (· ∈ F)) (H.HF 6) H.hF) 1 *
    timeOrderedExp (hamiltonian slotData (periodPart L 6 (· ∉ F)) (H.HA 6) H.hA) 1

theorem periodPart_notMem (k : ℕ) : periodPart L k (· ∉ F) = stepSet L k \ F := by
  ext s; simp only [periodPart, stepSet, mem_filter, mem_sdiff, List.mem_toFinset]; tauto

theorem periodPart_mem (k : ℕ) : periodPart L k (· ∈ F) = stepSet L k ∩ F := by
  ext s; simp only [periodPart, stepSet, mem_filter, mem_inter, List.mem_toFinset]; tauto

/-- The forced and the other part of a period. -/
theorem forced_part [NeZero L] {X ι : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype ι]
    [DecidableEq ι] [Nonempty E] {P : Slot L → X → Pauli ι} (hP : IsLabelling P) (k : ℕ)
    {HF HA : ℝ → Matrix E E ℂ} {hF hA : Slot L → ℝ → X → Matrix E E ℂ} {ηF : ℝ}
    (hpF : IsPeriod P (periodPart L k (· ∈ F)) HF hF ηF)
    (hpA : IsPeriod P (periodPart L k (· ∉ F)) HA hA η) :
    ∃ K : Finset (Slot L) → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ,
      ForcedAmplitudes (R := Unit) (stepSet L k \ F) (stepSet L k ∩ F) η (fun Φ _ => K Φ)
        (fun _ => timeOrderedExp (hamiltonian P (periodPart L k (· ∈ F)) HF hF) 1 *
          timeOrderedExp (hamiltonian P (periodPart L k (· ∉ F)) HA hA) 1)
        fun _ => listOp P (fun s => stepOf s = k) (slots L) := by
  have : Nonempty (Slot L) := ⟨.finalIdle (.inl (0, 0))⟩
  obtain ⟨K, hK⟩ := forcedAmplitudes_of_periods (ls := slots L) hP slots_nodup
    (qF := fun s => stepOf s = k ∧ s ∈ F) (qA := fun s => stepOf s = k ∧ s ∉ F)
    (fun s h h' => h'.2 h.2) hpF hpA
  have hq : ∀ s, stepOf s = k ↔ (stepOf s = k ∧ s ∈ F) ∨ (stepOf s = k ∧ s ∉ F) := fun s => by
    tauto
  have h1 := (hK.reindex (Equiv.prodPUnit Unit).symm).congr_fun
    (g := fun _ => listOp P (fun s => stepOf s = k) (slots L))
    (fun _ v v' hv => dependsOn_listOp (ls := slots L) (P := P) _ v v' fun s hs =>
      hv s (by
        obtain ⟨h1, h2⟩ := mem_filter.1 hs
        by_cases hF : s ∈ F
        · exact mem_union_right _ (mem_filter.2 ⟨h1, h2, hF⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨h1, h2, hF⟩)))
    fun _ ω => listOp_split_basis hq (fun s h h' => h'.2 h.2) ω
  change ForcedAmplitudes (periodPart L k (· ∉ F)) (periodPart L k (· ∈ F)) η _ _ _ at h1
  rw [periodPart_notMem, periodPart_mem] at h1
  exact ⟨fun Φ => _, h1⟩

variable [NeZero L] [Nonempty E]

/-- **The Hamiltonians of a round give its noise with the forced slots `F` and the rate `η`.** -/
theorem exists_forcedPeriodNoise : ∃ N : ForcedPeriodNoise L E η F, N.U = H.U ∧ N.D = H.D := by
  have h1 : ∀ k, ∃ K : Finset (Slot L) → Matrix (Bits L × E) (Bits L × E) ℂ, k < 6 →
      ForcedAmplitudes (R := Unit) (stepSet L k \ F) (stepSet L k ∩ F) η (fun Φ _ => K Φ)
        (fun _ => H.U k) fun _ => layerOp k := by
    intro k
    by_cases hk : k < 6
    · obtain ⟨K, hK⟩ := forced_part isLabelling_wirePauli k (H.periodF k hk) (H.periodA k hk)
      exact ⟨K, fun _ => hK⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose K hK using h1
  obtain ⟨K', hK'⟩ := forced_part isLabelling_slotData 6 H.dataF H.dataA
  exact ⟨⟨H.U, H.D, K, K', hK, hK'⟩, rfl, rfl⟩

end KickRound

end LocalDecoder.Sweep.Circuit
