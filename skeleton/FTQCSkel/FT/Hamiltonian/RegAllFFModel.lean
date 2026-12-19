/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RegularityUniv
import FTQCSkel.FT.Hamiltonian.RegAllModel

/-!
# The Hamiltonian model with feed-forward and no regularity in time

The model of Definition 15.2 (p. 308) for a level of a tower with classically controlled gates
(`QHam.FFHamModel`), with the weakest hypothesis under which the evolution of bounded terms is
defined: the terms of the system Hamiltonian of every logical record have integrable entries
during their step, the Hamiltonian of the bath and the coupling terms are Bochner integrable
over the computation, and the evolution is the Dyson series.

## Main definitions

* `QHam.FFHamModelReg lv H r`, `QHam.FFHamModelReg.HS`, `QHam.FFHamModelReg.evolution`.
* `QHam.FFHamModel.toReg`, `QHam.FFHamModel.Noise.toReg`: the models continuous during each
  step, and those with an integrable bath Hamiltonian and coupling, as models with integrable
  terms.

## Main statements

* `QHam.FFHamModelReg.evolution_mem_unitary`: the evolution is unitary.
* `QHam.FFHamModelReg.exists_tendsto_noise`: the evolution is a limit of evolutions of models
  whose system Hamiltonian is continuous during each step.
* `QHam.FFHamModelReg.evolution_mem_of_isClosed`: a closed condition on the evolution that
  holds for all models continuous during each step holds for all models with integrable terms.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309).
-/

open Matrix Finset MeasureTheory

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit MTower QFF

variable {Out : Type} {A : FCircuit Out} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **A Hamiltonian model with feed-forward of a level of a tower, with no regularity in time**
(Definition 15.2 for circuits with classically controlled gates), with bath `H` and `r + 1`
coupling terms. As `QHam.FFHamModel`, with the terms of the system Hamiltonian integrable during
their time step and the Hamiltonian of the bath and the coupling terms integrable over the
computation, instead of continuous during each step. -/
structure FFHamModelReg (lv : ILevel A) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (r : ℕ) where
  /-- The number of time steps. -/
  steps : ℕ
  /-- There is at least one time step. -/
  one_le_steps : 1 ≤ steps
  /-- The time step of every location. -/
  time : lv.B.L → ℕ
  /-- Every location is performed during the computation. -/
  time_lt : ∀ l, time l < steps
  /-- The schedule respects the order of the program. -/
  time_sorted : lv.B.prog.Pairwise fun x y => time x.1 ≤ time y.1
  /-- The locations of one time step act on disjoint qubits. -/
  disjoint : lv.B.prog.Pairwise fun x y =>
    time x.1 = time y.1 → Disjoint (opSupp x.2) (opSupp y.2)
  /-- A location is performed after the locations of smaller rank, whose outcomes its control
  may read. -/
  time_rank : ∀ l l', A.rk (lv.own l) < A.rk (lv.own l') → time l < time l'
  /-- The term of the system Hamiltonian of every location on every logical record, a matrix on
  the cell of the location and the qubits, as a function of the time since the beginning of its
  step. -/
  k : (A.C.L → Bool) → lv.B.L → ℝ → Matrix (Bool × (lv.B.Q → F2)) (Bool × (lv.B.Q → F2)) ℂ
  /-- The terms of the system Hamiltonian are Hermitian. -/
  k_isHermitian : ∀ κ l s, (k κ l s).IsHermitian
  /-- Their entries are integrable during the step. -/
  k_integrable : ∀ κ l a b, IntegrableOn (fun s => k κ l s a b) (Set.Icc 0 1)
  /-- The term of a location acts only on the qubits of the location (and its cell). -/
  k_local : ∀ κ, ∀ x ∈ lv.B.prog, ∀ s b b',
    IsLocalMat (opSupp x.2) (cellBlock (k κ x.1 s) b b')
  /-- **The system Hamiltonian performs the ideal circuit of every logical record**: on the
  states whose cell of the location is clear, the evolution of its term over the step is the
  ideal location of the circuit of the record, written coherently into the cell. -/
  k_ideal : ∀ κ, ∀ x ∈ lv.B.prog, ∀ Ψ : StateSp (Cfg lv.B.L lv.B.Q) H,
    (∀ p : Cfg lv.B.L lv.B.Q, p.1 x.1 = true → Ψ p = 0) →
      dysonExp (fun s => (cellMat x.1 (k κ x.1 s) :
        CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)) 1 Ψ =
          slotOp x.1 (idealK (lv.slice κ) x) (fun _ => ContinuousLinearMap.id ℂ H) Ψ
  /-- **The control is causal**: the term of a location depends only on the outcomes of smaller
  rank than its owner. -/
  k_causal : ∀ κ κ' l, (∀ i, A.rk i < A.rk (lv.own l) → κ i = κ' i) → k κ l = k κ' l
  /-- The Hamiltonian of the bath. -/
  HB : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H
  /-- The Hamiltonian of the bath is self-adjoint. -/
  HB_isSelfAdjoint : ∀ s, IsSelfAdjoint (HB s)
  /-- It acts on the bath only. -/
  HB_mem : ∀ s, HB s ∈ qloc lv.B.L H (∅ : Finset lv.B.Q)
  /-- It is integrable over the computation. -/
  HB_integrable : IntegrableOn HB (Set.Icc 0 (steps : ℝ))
  /-- The terms of the coupling of system and bath. -/
  hSB : Fin (r + 1) → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H
  /-- The coupling terms are self-adjoint. -/
  hSB_isSelfAdjoint : ∀ a s, IsSelfAdjoint (hSB a s)
  /-- They are integrable over the computation. -/
  hSB_integrable : ∀ a, IntegrableOn (hSB a) (Set.Icc 0 (steps : ℝ))
  /-- The location to which a coupling term belongs during a time step, if any. -/
  cloc : ℕ → Fin (r + 1) → Option lv.B.L
  /-- **The coupling is local**: during a time step a coupling term with a location acts on the
  qubits of this location, performed in this step, and the bath. -/
  cloc_some : ∀ j < steps, ∀ a l, cloc j a = some l →
    ∃ x ∈ lv.B.prog, x.1 = l ∧ time l = j ∧
      ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) ∈ qloc lv.B.L H (opSupp x.2)
  /-- A coupling term without a location vanishes during the time step. -/
  cloc_none : ∀ j < steps, ∀ a, cloc j a = none → ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) = 0

namespace FFHamModelReg

variable {lv : ILevel A} {r : ℕ} (M : FFHamModelReg lv H r)

/-- **The system Hamiltonian with feed-forward**: at a time of the step `j`, the sum over the
locations of the step of their terms, each chosen by the decision of the controller read from
the register (`QFF.sel`). -/
noncomputable def HS (s : ℝ) : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
  ∑ l with M.time l = ⌊s⌋₊, selOp (sel lv l) fun κ => cellMat l (M.k κ l (Int.fract s))

/-- **The evolution of computer and bath**: the Dyson series of `H_S + H_B + H_SB` over the
`steps` time steps. -/
noncomputable def evolution : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
  dysonExp (fun s => M.HS s + M.HB s + ∑ a, M.hSB a s) M.steps

/-- The system Hamiltonian with feed-forward is self-adjoint. -/
theorem HS_isSelfAdjoint (hg : IGood A lv) (s : ℝ) : IsSelfAdjoint (M.HS s) :=
  isSelfAdjoint_sum _ fun l _ =>
    isSelfAdjoint_selOp_cellMat (cellInv_sel hg l) fun κ => M.k_isHermitian κ l _

/-- The system Hamiltonian with feed-forward during the time step `j`: the sum over the
locations of the step of their terms on every logical record, each followed by the projection
onto the registers of this record. -/
theorem HS_add (j : ℕ) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    M.HS (j + s) = ∑ l with M.time l = j, ∑ κ,
      selOp (sel lv l) (fun κ' => if κ' = κ then 1 else 0) * cellMat l (M.k κ l s) := by
  simp only [HS, (floor_fract_natCast_add j hs).1, (floor_fract_natCast_add j hs).2]
  exact sum_congr rfl fun l _ => selOp_eq_sum _ _

/-- The term of a location on a logical record, as an operator, is integrable during its
step. -/
theorem intervalIntegrable_cellMat_k (κ : A.C.L → Bool) (l : lv.B.L) :
    IntervalIntegrable
      (fun s => (cellMat l (M.k κ l s) : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
    (integrableOn_cellMat l (M.k_integrable κ l))

/-- **The system Hamiltonian with feed-forward is integrable over the computation.** -/
theorem intervalIntegrable_HS : IntervalIntegrable M.HS volume 0 M.steps :=
  (intervalIntegrable_of_steps (g := fun j s => ∑ l with M.time l = j, ∑ κ,
      selOp (sel lv l) (fun κ' => if κ' = κ then 1 else 0) * cellMat l (M.k κ l s))
    (fun j _ => by simpa only [Finset.sum_fn] using IntervalIntegrable.sum _ fun l _ =>
      IntervalIntegrable.sum _ fun κ _ => (M.intervalIntegrable_cellMat_k κ l).const_mul _)
    fun j _ _ hs => M.HS_add j hs).1

/-- The generator `H_S + H_B + H_SB` of the evolution is integrable over the computation. -/
theorem intervalIntegrable_generator :
    IntervalIntegrable (fun s => M.HS s + M.HB s + ∑ a, M.hSB a s) volume 0 M.steps := by
  have hII : ∀ {f : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H},
      IntegrableOn f (Set.Icc 0 (M.steps : ℝ)) → IntervalIntegrable f volume 0 M.steps :=
    fun hf => (intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg _)).2 hf
  exact (M.intervalIntegrable_HS.add (hII M.HB_integrable)).add
    (intervalIntegrable_sum fun a => hII (M.hSB_integrable a))

/-- **The evolution is unitary.** -/
theorem evolution_mem_unitary (hg : IGood A lv) :
    M.evolution ∈ unitary (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H) :=
  dysonExp_mem_unitary M.steps M.intervalIntegrable_generator fun s _ =>
    ((M.HS_isSelfAdjoint hg s).add (M.HB_isSelfAdjoint s)).add
      (isSelfAdjoint_sum _ fun a _ => M.hSB_isSelfAdjoint a s)

end FFHamModelReg

namespace FFHamModel

variable {lv : ILevel A} {r : ℕ} (M : FFHamModel lv H r)

/-- The entries of the terms of the system Hamiltonian of a model with feed-forward continuous
during each step are integrable during the step. -/
theorem k_integrable (κ : A.C.L → Bool) (l : lv.B.L) (a b : Bool × (lv.B.Q → F2)) :
    IntegrableOn (fun s => M.k κ l s a b) (Set.Icc 0 1) :=
  ((continuous_apply_apply a b).comp_continuousOn (M.k_continuousOn κ l)).integrableOn_Icc

/-- The ideal action of the terms of the system Hamiltonian of a model with feed-forward
continuous during each step, with the Dyson series for the time-ordered exponential. -/
theorem k_ideal_dysonExp (κ : A.C.L → Bool) (x : lv.B.L × CSSTower.Op lv.B.Q)
    (hx : x ∈ lv.B.prog) (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H)
    (hΨ : ∀ p : Cfg lv.B.L lv.B.Q, p.1 x.1 = true → Ψ p = 0) :
    dysonExp (fun s => (cellMat x.1 (M.k κ x.1 s) :
      CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)) 1 Ψ =
        slotOp x.1 (idealK (lv.slice κ) x) (fun _ => ContinuousLinearMap.id ℂ H) Ψ := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · ext p
    exact Subsingleton.elim _ _
  rw [dysonExp_eq_timeOrderedExp zero_le_one
    ((continuous_cellMat x.1).comp_continuousOn (M.k_continuousOn κ x.1))]
  exact M.k_ideal κ x hx Ψ hΨ

namespace Noise

variable {M} (N : M.Noise)

/-- **A model with feed-forward continuous during each step, with an integrable bath
Hamiltonian and coupling, is a model with integrable terms.** -/
noncomputable def toReg : FFHamModelReg lv H r where
  steps := M.steps
  one_le_steps := M.one_le_steps
  time := M.time
  time_lt := M.time_lt
  time_sorted := M.time_sorted
  disjoint := M.disjoint
  time_rank := M.time_rank
  k := M.k
  k_isHermitian := M.k_isHermitian
  k_integrable := M.k_integrable
  k_local := M.k_local
  k_ideal := M.k_ideal_dysonExp
  k_causal := M.k_causal
  HB := N.HB
  HB_isSelfAdjoint := N.HB_isSelfAdjoint
  HB_mem := N.HB_mem
  HB_integrable := N.HB_integrable
  hSB := N.hSB
  hSB_isSelfAdjoint := N.hSB_isSelfAdjoint
  hSB_integrable := N.hSB_integrable
  cloc := M.cloc
  cloc_some := N.cloc_some
  cloc_none := N.cloc_none

/-- The model with integrable terms of an integrable bath Hamiltonian and coupling has the same
evolution. -/
theorem evolution_toReg : N.toReg.evolution = N.evolution :=
  rfl

end Noise

/-- The bath Hamiltonian and the coupling of a model with feed-forward are integrable: the
model is its own noise. -/
noncomputable def selfNoise : M.Noise where
  HB := M.HB
  HB_isSelfAdjoint := M.HB_isSelfAdjoint
  HB_mem := M.HB_mem
  HB_integrable := M.HB_stepwise.integrableOn
  hSB := M.hSB
  hSB_isSelfAdjoint := M.hSB_isSelfAdjoint
  hSB_integrable := fun a => (M.hSB_stepwise a).integrableOn
  cloc_some := M.cloc_some
  cloc_none := M.cloc_none

/-- **A Hamiltonian model with feed-forward continuous during each time step is a model with
integrable terms.** -/
noncomputable def toReg : FFHamModelReg lv H r :=
  M.selfNoise.toReg

/-- The model with integrable terms of a model continuous during each step has the same
evolution. -/
theorem evolution_toReg : M.toReg.evolution = M.evolution :=
  M.evolution_eq_dysonExp.symm

end FFHamModel

namespace FFHamModelReg

variable {lv : ILevel A} {r : ℕ} (M : FFHamModelReg lv H r)

/-- **The evolution of a model with feed-forward and integrable terms is a limit of evolutions
of models whose system Hamiltonian is continuous during each step**, with the same schedule,
the same locations of the coupling terms and, as integrable noise, the bath Hamiltonian and the
coupling of the model. -/
theorem exists_tendsto_noise :
    ∃ (M₀ : ℕ → FFHamModel lv H r) (N : ∀ n, (M₀ n).Noise),
      (∀ n, (M₀ n).steps = M.steps ∧ (M₀ n).time = M.time ∧ (M₀ n).cloc = M.cloc ∧
        (N n).HB = M.HB ∧ (N n).hSB = M.hSB) ∧
      Filter.Tendsto (fun n => (N n).evolution) Filter.atTop (nhds M.evolution) := by
  choose x hxm hxl using fun l => List.mem_map.1 (lv.B.complete l)
  have hx : ∀ y ∈ lv.B.prog, x y.1 = y := fun y hy =>
    List.inj_on_of_nodup_map lv.B.nodup (hxm y.1) hy (hxl y.1)
  let P : lv.B.L → (ℝ → Matrix (Bool × (lv.B.Q → F2)) (Bool × (lv.B.Q → F2)) ℂ) → Prop :=
    fun l f => (∀ s, (f s).IsHermitian) ∧ (∀ a b, IntegrableOn (fun s => f s a b) (Set.Icc 0 1)) ∧
      ∀ s b b', IsLocalMat (opSupp (x l).2) (cellBlock (f s) b b')
  choose F hFH hFc hFl hFe hFt using fun l (f : {f // P l f}) =>
    exists_continuous_generator_tendsto (H := H) l (opSupp (x l).2) f.property.1
      f.property.2.1 f.property.2.2
  have hP : ∀ κ l, P l (M.k κ l) := fun κ l => ⟨M.k_isHermitian κ l, M.k_integrable κ l,
    fun s b b' => by simpa only [hxl] using M.k_local κ (x l) (hxm l) s b b'⟩
  let M₀ : ℕ → FFHamModel lv H r := fun n =>
    { steps := M.steps
      one_le_steps := M.one_le_steps
      time := M.time
      time_lt := M.time_lt
      time_sorted := M.time_sorted
      disjoint := M.disjoint
      time_rank := M.time_rank
      k := fun κ l => F l ⟨M.k κ l, hP κ l⟩ n
      k_isHermitian := fun κ l => hFH l ⟨M.k κ l, hP κ l⟩ n
      k_continuousOn := fun κ l => hFc l ⟨M.k κ l, hP κ l⟩ n
      k_local := fun κ y hy => by simpa only [hx y hy] using hFl y.1 ⟨M.k κ y.1, hP κ y.1⟩ n
      k_ideal := fun κ y hy Ψ hΨ =>
        (congrArg (· Ψ) (hFe y.1 ⟨M.k κ y.1, hP κ y.1⟩ n)).trans (M.k_ideal κ y hy Ψ hΨ)
      k_causal := fun κ κ' l h =>
        congrArg (fun f => F l f n) (Subtype.ext (M.k_causal κ κ' l h))
      HB := 0
      HB_isSelfAdjoint := fun _ => IsSelfAdjoint.zero _
      HB_mem := fun _ => zero_mem _
      HB_stepwise := fun _ _ => ⟨0, continuousOn_const, fun _ _ => rfl⟩
      hSB := 0
      hSB_isSelfAdjoint := fun _ _ => IsSelfAdjoint.zero _
      hSB_stepwise := fun _ _ _ => ⟨0, continuousOn_const, fun _ _ => rfl⟩
      cloc := M.cloc
      cloc_some := fun j hj a l hl => by
        obtain ⟨y, hy, hyl, ht, -⟩ := M.cloc_some j hj a l hl
        exact ⟨y, hy, hyl, ht, fun _ _ => zero_mem _⟩
      cloc_none := fun _ _ _ _ _ _ => rfl }
  let N : ∀ n, (M₀ n).Noise := fun n =>
    { HB := M.HB
      HB_isSelfAdjoint := M.HB_isSelfAdjoint
      HB_mem := M.HB_mem
      HB_integrable := M.HB_integrable
      hSB := M.hSB
      hSB_isSelfAdjoint := M.hSB_isSelfAdjoint
      hSB_integrable := M.hSB_integrable
      cloc_some := M.cloc_some
      cloc_none := M.cloc_none }
  refine ⟨M₀, N, fun n => ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  rcases subsingleton_or_nontrivial (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H) with hA | hA
  · simp only [Subsingleton.elim _ M.evolution]
    exact tendsto_const_nhds
  have hev : ∀ n, (N n).evolution =
      dysonExp (fun s => (M₀ n).HS s + M.HB s + ∑ a, M.hSB a s) M.steps := fun n => rfl
  simp only [hev]
  refine tendsto_dysonExp_of_tendsto_integral (Nat.cast_nonneg _)
    (fun n => (N n).intervalIntegrable_generator) M.intervalIntegrable_generator ?_
  simp only [add_sub_add_right_eq_sub]
  have hΔ : ∀ n κ l, IntervalIntegrable (fun s => (cellMat l (F l ⟨M.k κ l, hP κ l⟩ n s) -
      cellMat l (M.k κ l s) : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)) volume 0 1 :=
    fun n κ l => (((continuous_cellMat l).comp_continuousOn
      (hFc l ⟨M.k κ l, hP κ l⟩ n)).intervalIntegrable_of_Icc zero_le_one).sub
        (M.intervalIntegrable_cellMat_k κ l)
  refine tendsto_integral_norm_sub_of_steps (fun j => (univ.filter fun l => M.time l = j) ×ˢ univ)
    (φ := fun n i s => selOp (sel lv i.1) (fun κ' => if κ' = i.2 then 1 else 0) *
      (cellMat i.1 (F i.1 ⟨M.k i.2 i.1, hP i.2 i.1⟩ n s) - cellMat i.1 (M.k i.2 i.1 s)))
    (fun n i => (hΔ n i.2 i.1).const_mul _) (fun n j _ s hs => ?_) fun i => ?_
  · have h₀ : (M₀ n).HS (j + s) = ∑ l with M.time l = j, ∑ κ,
        selOp (sel lv l) (fun κ' => if κ' = κ then 1 else 0) *
          cellMat l (F l ⟨M.k κ l, hP κ l⟩ n s) := (M₀ n).toReg.HS_add j hs
    rw [h₀, M.HS_add j hs, ← sum_sub_distrib, sum_product]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun κ _ => (mul_sub _ _ _).symm
  · have h := (hFt i.1 ⟨M.k i.2 i.1, hP i.2 i.1⟩).const_mul
      ‖(selOp (sel lv i.1) (fun κ' => if κ' = i.2 then 1 else 0) :
        CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)‖
    rw [mul_zero] at h
    refine squeeze_zero (fun n => intervalIntegral.integral_nonneg zero_le_one
      fun _ _ => norm_nonneg _) (fun n => ?_) h
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one ((hΔ n i.2 i.1).const_mul _).norm
      ((hΔ n i.2 i.1).norm.const_mul _) fun s _ => norm_mul_le _ _

/-- **A closed condition on the evolution that holds for all Hamiltonian models with
feed-forward continuous during each time step, with the schedule and the locations of the
coupling terms of `M` and coupling terms of norm at most `η`, holds for `M`.** -/
theorem evolution_mem_of_isClosed {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    {S : Set (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)} (hS : IsClosed S)
    (h : ∀ M' : FFHamModel lv H r, M'.steps = M.steps → M'.time = M.time → M'.cloc = M.cloc →
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M'.steps, ‖M'.hSB a s‖ ≤ η) → M'.evolution ∈ S) :
    M.evolution ∈ S := by
  obtain ⟨M₀, N, h1, h2⟩ := M.exists_tendsto_noise
  refine hS.mem_of_tendsto h2 (Filter.Eventually.of_forall fun n => ?_)
  obtain ⟨hs, ht, hc, hB, hh⟩ := h1 n
  refine (N n).evolution_mem_of_isClosed (η := η) (fun a s hs' => ?_) hS
    fun M' hs' ht' _ hc' hη' => h M' (hs'.trans hs) (ht'.trans ht) (hc'.trans hc) hη'
  rw [hh]
  exact hη a s (by rwa [hs] at hs')

end FFHamModelReg

end QHam
