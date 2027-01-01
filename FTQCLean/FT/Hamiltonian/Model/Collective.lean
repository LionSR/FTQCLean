/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.NonMarkovian.CollectiveCoupling
import FTQCLean.FT.Hamiltonian.Model.Cut
import FTQCLean.FT.Hamiltonian.Model.Integrable

/-!
# Hamiltonian noise with environments that couple to several qubits at once

Gottesman, Section 15.8.5. In Definition 15.2 every coupling term acts at one location. Theorem 15.5
extends to environments that interact with several qubits at once, if the terms that act on one
qubit have a small total strength. This file states such a coupling for a Hamiltonian model
`HamNoise.HamModel`, and proves the bound of Lemma 15.6 for it.

The model gives the system Hamiltonian, the schedule and the Hamiltonian of the bath. The coupling
is any finite family of self-adjoint operators `V a`. During the time step `j` the term `V a` acts
on the bath and at the locations of the step that act on a set `S j a` of systems. So it is any
operator on these systems and the bath, and it may act at locations that are far from each other.

## Main definitions

* `HamNoise.HamModel.evolutionWith`: the evolution of a model with other coupling terms.
* `HamNoise.HamModel.locsAt`: the locations of a time step on a set of systems.
* `HamNoise.HamModel.IsCollective`: **a coupling of several systems at once.**
* `HamNoise.HamModel.collectiveW`: the fault-path operators, with an operator inserted.

## Main statements

* `HamNoise.HamModel.sum_locsAt_le`: the total strength at a location, from that at the systems.
* `HamNoise.HamModel.IsStepwise.sum_collectiveW_one`: the fault-path operators sum to the evolution.
* `HamNoise.HamModel.IsStepwise.isLocallyBounded_collectiveW`: **the bound of Lemma 15.6**: if every
  term acts on at most `m` systems, every location acts on at most `N` systems and the terms that
  act on one system in one time step have the total strength at most `Λ`, the fault-path operators
  are locally bounded with every rate `q ≤ 1` such that `N Λ ≤ q ^ m`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 15.2, Lemma 15.6, Sections 15.8.1, 15.8.3 and 15.8.5.
-/

open Finset Matrix MeasureTheory

namespace HamNoise.HamModel

open QHam CoherentTower NonMarkovianModel NonMarkovianLimit FaultPathExpansion

variable {I : Interface} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {r r' : ℕ} (M : HamModel I H r)

/-- **The evolution of computer and bath with the coupling terms `V`** in place of those of the
model. -/
noncomputable def evolutionWith (V : Fin (r' + 1) → ℝ → CoherentTower.Op I.X H) :
    CoherentTower.Op I.X H :=
  dysonExp (fun s => M.HS s + matB 1 (M.HB s) + ∑ a, V a s) M.steps

theorem evolutionWith_hSB : M.evolutionWith M.hSB = M.evolution := rfl

open scoped Classical in
/-- **The locations of the time step `j` that act on a system of `S`.** -/
noncomputable def locsAt (j : ℕ) (S : Finset I.Sys) : Finset I.Loc :=
  univ.filter fun l => M.time l = j ∧ ∃ x ∈ S, x ∈ I.supp l

variable {M}

theorem mem_locsAt {j : ℕ} {S : Finset I.Sys} {l : I.Loc} :
    l ∈ M.locsAt j S ↔ M.time l = j ∧ ∃ x ∈ S, x ∈ I.supp l := by
  classical
  simp [locsAt]

/-- A set of systems is acted on by at most as many locations of a time step as it has elements. -/
theorem card_locsAt_le (hI : I.IsLocal) (j : ℕ) (S : Finset I.Sys) : #(M.locsAt j S) ≤ #S := by
  classical
  have h : ∀ l ∈ M.locsAt j S, ∃ x ∈ S, x ∈ I.supp l := fun l hl => (mem_locsAt.1 hl).2
  choose f hf hf' using h
  rw [← card_attach]
  refine card_le_card_of_injOn (fun l => f l.val l.property) (fun l _ => hf _ _)
    fun ⟨l, hl⟩ _ ⟨l', hl'⟩ _ he => Subtype.ext ?_
  by_contra hne
  have hs : Std.Symm fun l l' => M.time l = M.time l' → Disjoint (I.supp l) (I.supp l') :=
    ⟨fun _ _ h e => (h e.symm).symm⟩
  have h1 := M.disjoint.forall (hI.complete l) (hI.complete l') hne
    ((mem_locsAt.1 hl).1.trans (mem_locsAt.1 hl').1.symm)
  exact disjoint_left.1 h1 (hf' l hl) ((show f l hl = f l' hl' from he) ▸ hf' l' hl')

/-- **An interaction of two locations of a time step and the bath is allowed** as a term that acts
at these locations: the product of an operator at the location `i`, one at the location `k`, and any
operator on the bath. Sums of such products are allowed as well. -/
theorem matB_mul_mem_tensAlg_badAlg (hI : I.IsLocal) {Φ : Finset I.Loc} {i k : I.Loc} (hi : i ∈ Φ)
    (hk : k ∈ Φ) (hik : M.time i = M.time k) {A B : Matrix I.X I.X ℂ} (hA : A ∈ I.coup M.time i)
    (hB : B ∈ I.coup M.time k) (E : H →L[ℂ] H) :
    matB (A * B) E ∈ tensAlg H (M.badAlg Φ (M.layer (M.time i))) := by
  have h : ∀ l, M.time l = M.time i → l ∈ M.layer (M.time i) := fun l hl =>
    List.mem_filter.2 ⟨hI.complete l, by simpa using hl⟩
  exact matB_mem_tensAlg (mul_mem (M.coup_le_badAlg Φ (h i rfl) hi hA)
    (M.coup_le_badAlg Φ (h k hik.symm) hk hB)) E

/-- **A coupling of several systems at once** (Section 15.8.5): the terms `V a` are self-adjoint and
integrable in time. During the time step `j` the term `a` acts on the bath and at the locations of
the step that act on a system of `S j a`, and it has the strength `η j a`. -/
structure IsCollective (M : HamModel I H r) (V : Fin (r' + 1) → ℝ → CoherentTower.Op I.X H)
    (S : ℕ → Fin (r' + 1) → Finset I.Sys) (η : ℕ → Fin (r' + 1) → ℝ) : Prop where
  /-- The terms are self-adjoint. -/
  isSelfAdjoint : ∀ a s, IsSelfAdjoint (V a s)
  /-- The terms are integrable over the computation. -/
  integrable : ∀ a, IntegrableOn (V a) (Set.Icc 0 (M.steps : ℝ))
  /-- A term acts at the locations of the time step on its systems, and on the bath. -/
  mem : ∀ j < M.steps, ∀ a, ∀ s ∈ Set.Ico (0 : ℝ) 1,
    V a (j + s) ∈ tensAlg H (M.badAlg (M.locsAt j (S j a)) (M.layer j))
  /-- The strength of a term during a time step. -/
  norm_le : ∀ j < M.steps, ∀ a, ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖V a (j + s)‖ ≤ η j a

variable {V : Fin (r' + 1) → ℝ → CoherentTower.Op I.X H} {S : ℕ → Fin (r' + 1) → Finset I.Sys}
  {η : ℕ → Fin (r' + 1) → ℝ}

theorem IsCollective.nonneg (hV : M.IsCollective V S η) {j : ℕ} (hj : j < M.steps)
    (a : Fin (r' + 1)) : 0 ≤ η j a :=
  (norm_nonneg _).trans (hV.norm_le j hj a 0 ⟨le_rfl, one_pos⟩)

/-- **The averages of the terms are such a coupling**, for every model with the time steps and the
schedule of `M`. -/
theorem IsCollective.stepAverage (hV : M.IsCollective V S η) {M' : HamModel I H r}
    (hs : M'.steps = M.steps) (ht : M'.time = M.time) (n : ℕ) :
    M'.IsCollective (fun a => NonMarkovianModel.stepAverage (V a) M.steps n) S η where
  isSelfAdjoint a := isSelfAdjoint_stepAverage n fun s _ => hV.isSelfAdjoint a s
  integrable a := by
    rw [hs]
    exact (isStepwiseContinuous_stepAverage (hV.integrable a) n).integrableOn
  mem j hj a s h := by
    have h1 : M'.locsAt j (S j a) = M.locsAt j (S j a) := by
      ext l
      rw [mem_locsAt, mem_locsAt, ht]
    have h2 : M'.layer j = M.layer j := by
      unfold layer
      rw [ht]
    rw [h1, h2, badAlg_congr ht]
    exact stepAverage_mem_step (K := (tensAlg H
      (M.badAlg (M.locsAt j (S j a)) (M.layer j))).toSubmodule.restrictScalars ℝ)
      (isClosed_tensAlg _) n (hV.mem j (hs ▸ hj) a) h
  norm_le j hj a _ h := norm_stepAverage_le_step n (hV.norm_le j (hs ▸ hj) a) h

/-- **The total strength at a location**: if every location acts on at most `N` systems and the
terms that act on one system in one time step have the total strength at most `Λ`, the terms that
act at one location have the total strength at most `N Λ`. -/
theorem sum_locsAt_le [DecidableEq I.Sys] (hη : ∀ j < M.steps, ∀ a, 0 ≤ η j a) {N : ℕ}
    (hN : ∀ l, #(I.supp l) ≤ N) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ j < M.steps, ∀ x, ∑ a with x ∈ S j a, η j a ≤ Λ) (l : I.Loc) :
    ∑ p ∈ range M.steps ×ˢ univ with l ∈ M.locsAt p.1 (S p.1 p.2), η p.1 p.2 ≤ N * Λ := by
  have hl := M.time_lt l
  calc ∑ p ∈ range M.steps ×ˢ univ with l ∈ M.locsAt p.1 (S p.1 p.2), η p.1 p.2
      = ∑ j ∈ range M.steps, ∑ a, if l ∈ M.locsAt j (S j a) then η j a else 0 := by
        rw [sum_filter, sum_product]
    _ = ∑ a, if l ∈ M.locsAt (M.time l) (S (M.time l) a) then η (M.time l) a else 0 := by
        refine sum_eq_single _ (fun j _ hj => sum_eq_zero fun a _ => ?_) fun h =>
          absurd (mem_range.2 hl) h
        exact ite_eq_right fun h => absurd (mem_locsAt.1 h).1.symm hj
    _ ≤ ∑ a, ∑ x ∈ I.supp l, if x ∈ S (M.time l) a then η (M.time l) a else 0 := by
        refine sum_le_sum fun a _ => ?_
        have h0 : ∀ x ∈ I.supp l, 0 ≤ if x ∈ S (M.time l) a then η (M.time l) a else 0 :=
          fun x _ => by
            split_ifs
            exacts [hη _ hl a, le_rfl]
        split_ifs with h
        · obtain ⟨x, hx, hx'⟩ := (mem_locsAt.1 h).2
          have h1 := single_le_sum h0 hx'
          rwa [ite_eq_left hx] at h1
        · exact sum_nonneg h0
    _ = ∑ x ∈ I.supp l, ∑ a with x ∈ S (M.time l) a, η (M.time l) a := by
        rw [sum_comm]
        simp only [sum_filter]
    _ ≤ ∑ _x ∈ I.supp l, Λ := sum_le_sum fun x _ => hΛ _ hl x
    _ ≤ N * Λ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hN l)) hΛ0

variable (M) in
/-- **The fault-path operators of a coupling of several systems at once**, with an operator inserted
before the time step `c`: the operator of `Φ` is the sum of those of the sets of terms that act
together at the locations of `Φ`. -/
noncomputable def collectiveW (V : Fin (r' + 1) → ℝ → CoherentTower.Op I.X H)
    (S : ℕ → Fin (r' + 1) → Finset I.Sys) (c : ℕ) (Φ : Finset I.Loc) :
    CoherentTower.Op I.X H →ₗ[ℂ] CoherentTower.Op I.X H :=
  NonMarkovianLimit.collectiveW M.HS (fun s => matB 1 (M.HB s)) V
    (fun j a => M.locsAt j (S j a)) M.steps c Φ

variable {c : ℕ}

namespace IsStepwise

/-- The fault-path operators with a unitary operator inserted sum to a unitary operator. -/
theorem sum_collectiveW_mem_unitary (hM : M.IsStepwise) (hV : M.IsCollective V S η)
    (hVc : ∀ a, IsStepwiseContinuous (V a) M.steps) (hc : c ≤ M.steps)
    {U : CoherentTower.Op I.X H} (hU : U ∈ unitary (CoherentTower.Op I.X H)) :
    ∑ Φ, M.collectiveW V S c Φ U ∈ unitary (CoherentTower.Op I.X H) := by
  unfold collectiveW
  rw [← LinearMap.sum_apply, NonMarkovianLimit.sum_collectiveW]
  exact cutEvolution_mem_unitary hc M.HS_isSelfAdjoint
    (fun s => isSelfAdjoint_matB isHermitian_one (M.HB_isSelfAdjoint s)) hV.isSelfAdjoint
    hM.HS_stepwise hM.matB_HB_stepwise hVc univ hU

/-- **The fault-path operators sum to the evolution** (eq. (15.39)). -/
theorem sum_collectiveW_one (hM : M.IsStepwise)
    (hVc : ∀ a, IsStepwiseContinuous (V a) M.steps) (hc : c ≤ M.steps) :
    ∑ Φ, M.collectiveW V S c Φ 1 = M.evolutionWith V := by
  rcases subsingleton_or_nontrivial (CoherentTower.Op I.X H) with hA | hA
  · exact Subsingleton.elim _ _
  unfold collectiveW
  rw [← LinearMap.sum_apply, NonMarkovianLimit.sum_collectiveW, cutEvolution_one _ _ _ _ hc,
    ← regEvolution_eq_switchedEvolution hM.HS_stepwise hM.matB_HB_stepwise hVc]
  simp only [regEvolution, switchOff, mem_univ, ite_true, evolutionWith]

/-- **The bound of Lemma 15.6 for a coupling of several systems at once** (Section 15.8.5): let
every term act on at most `m` systems, let every location act on at most `N` systems, and let the
terms that act on one system in one time step have the total strength at most `Λ`. Then the
fault-path operators with a unitary operator inserted are locally bounded with the rate `q`, for
every `q ≤ 1` with `N Λ ≤ q ^ m`. -/
theorem isLocallyBounded_collectiveW [DecidableEq I.Sys] (hM : M.IsStepwise) (hI : I.IsLocal)
    (hV : M.IsCollective V S η) (hVc : ∀ a, IsStepwiseContinuous (V a) M.steps)
    (hc : c ≤ M.steps) {m : ℕ} (hm0 : 0 < m) (hm : ∀ j < M.steps, ∀ a, #(S j a) ≤ m) {N : ℕ}
    (hN : ∀ l, #(I.supp l) ≤ N) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ j < M.steps, ∀ x, ∑ a with x ∈ S j a, η j a ≤ Λ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : N * Λ ≤ q ^ m) {U : CoherentTower.Op I.X H}
    (hU : U ∈ unitary (CoherentTower.Op I.X H)) :
    IsLocallyBounded (fun Φ => M.collectiveW V S c Φ U) fun _ => q := by
  rcases subsingleton_or_nontrivial (CoherentTower.Op I.X H) with hA | hA
  · intro T
    rw [Subsingleton.elim (∑ Φ with T ⊆ Φ, M.collectiveW V S c Φ U) 0, norm_zero]
    exact prod_nonneg fun _ _ => hq0
  exact NonMarkovianLimit.isLocallyBounded_collectiveW M.one_le_steps hc M.HS_isSelfAdjoint
    (fun s => isSelfAdjoint_matB isHermitian_one (M.HB_isSelfAdjoint s)) hV.isSelfAdjoint
    hM.HS_stepwise hM.matB_HB_stepwise hVc hV.norm_le hm0
    (fun j hj a => (card_locsAt_le hI j _).trans (hm j hj a)) hq0 hq1
    (fun l => (sum_locsAt_le (fun j hj a => hV.nonneg hj a) hN hΛ0 hΛ l).trans hq) hU

end IsStepwise

end HamNoise.HamModel
