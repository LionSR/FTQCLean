/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.RegAllGenerator

/-!
# The Hamiltonian model with no regularity in time

Definition 15.2 (p. 308) lets every term of the Hamiltonian `H = H_S + H_B + H_SB` vary in time
and states no regularity. `QHam.HamModel` asks every term to be continuous during each time step.
This file states the model with the weakest hypothesis under which the evolution of bounded
terms is defined: the terms of the system Hamiltonian have integrable entries during their step,
the Hamiltonian of the bath and the coupling terms are Bochner integrable over the computation,
and the evolution is the Dyson series (`NonMarkovianModel.dysonExp`).

## Main definitions

* `QHam.HamModelReg D H r`: a Hamiltonian model of the circuit `D` with integrable terms.
* `QHam.HamModelReg.HS`, `QHam.HamModelReg.evolution`.
* `QHam.HamModel.toReg`, `QHam.HamModel.Noise.toReg`: a model continuous during each step, and
  such a model with an integrable bath Hamiltonian and coupling, are models with integrable
  terms, with the same evolution.

## Main statements

* `QHam.HamModelReg.evolution_mem_unitary`: the evolution is unitary.
* `QHam.HamModelReg.exists_tendsto_noise`: the evolution is a limit of evolutions of models
  whose system Hamiltonian is continuous during each step, with the bath Hamiltonian and the
  coupling of the model.
* `QHam.HamModelReg.evolution_mem_of_isClosed`: a closed condition on the evolution that holds
  for all models continuous during each step holds for all models with integrable terms.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309).
-/

open Matrix Finset MeasureTheory

namespace NonMarkovianModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function equal during the time step `[j, j + 1)` to a function integrable on `[0, 1]`,
shifted to the step, is integrable on the step, with the same integral. -/
theorem intervalIntegrable_step {f g : ℝ → E} {j : ℕ} (hg : IntervalIntegrable g volume 0 1)
    (hfg : ∀ s ∈ Set.Ico (0 : ℝ) 1, f (j + s) = g s) :
    IntervalIntegrable f volume j (j + 1) ∧
      ∫ t in (j : ℝ)..j + 1, f t = ∫ s in (0 : ℝ)..1, g s := by
  have hj : (j : ℝ) ≤ j + 1 := by linarith
  have h := hg.comp_sub_right (j : ℝ)
  rw [zero_add, add_comm] at h
  have heq : Set.EqOn f (fun t => g (t - j)) (Set.Ico (j : ℝ) (j + 1)) := fun t ht => by
    have := hfg (t - j) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rwa [add_sub_cancel] at this
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ico_of_le hj] at h ⊢
    exact h.congr_fun heq.symm measurableSet_Ico
  · rw [intervalIntegral.integral_of_le hj, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (heq.mono Set.Ioo_subset_Ico_self),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hj,
      intervalIntegral.integral_comp_sub_right]
    simp

/-- **A function equal during each of the `D` time steps to a function integrable on `[0, 1]`**,
shifted to the step, is integrable on `[0, D]`, and its integral is the sum of the integrals of
these functions. -/
theorem intervalIntegrable_of_steps {f : ℝ → E} {D : ℕ} {g : ℕ → ℝ → E}
    (hg : ∀ j < D, IntervalIntegrable (g j) volume 0 1)
    (hfg : ∀ j < D, ∀ s ∈ Set.Ico (0 : ℝ) 1, f (j + s) = g j s) :
    IntervalIntegrable f volume 0 D ∧
      ∫ t in (0 : ℝ)..D, f t = ∑ j ∈ range D, ∫ s in (0 : ℝ)..1, g j s := by
  have hstep : ∀ j < D, IntervalIntegrable f volume (j : ℝ) ((j + 1 : ℕ) : ℝ) := fun j hj => by
    rw [Nat.cast_succ]
    exact (intervalIntegrable_step (hg j hj) (hfg j hj)).1
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ)) hstep
  simp only [Nat.cast_zero, Nat.cast_succ] at hsum
  refine ⟨by simpa using IntervalIntegrable.trans_iterate (a := fun k : ℕ => (k : ℝ)) hstep, ?_⟩
  rw [← hsum]
  exact sum_congr rfl fun j hj =>
    (intervalIntegrable_step (hg j (mem_range.1 hj)) (hfg j (mem_range.1 hj))).2

omit [NormedSpace ℝ E] in
/-- **`L¹` convergence from the time steps**: if during each of the `D` time steps `F n - G` is
a finite sum of functions whose integrals of norms over `[0, 1]` tend to zero, then
`∫₀ᴰ ‖F n - G‖ → 0`. -/
theorem tendsto_integral_norm_sub_of_steps {ι : Type*} {F : ℕ → ℝ → E} {G : ℝ → E} {D : ℕ}
    (I : ℕ → Finset ι) {φ : ℕ → ι → ℝ → E} (hφ : ∀ n i, IntervalIntegrable (φ n i) volume 0 1)
    (hFG : ∀ n, ∀ j < D, ∀ s ∈ Set.Ico (0 : ℝ) 1,
      F n (j + s) - G (j + s) = ∑ i ∈ I j, φ n i s)
    (hlim : ∀ i, Filter.Tendsto (fun n => ∫ s in (0 : ℝ)..1, ‖φ n i s‖) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => ∫ t in (0 : ℝ)..D, ‖F n t - G t‖) Filter.atTop (nhds 0) := by
  have hsum : ∀ n (s : Finset ι), IntervalIntegrable (fun t => ∑ i ∈ s, φ n i t) volume 0 1 :=
    fun n s => by simpa only [Finset.sum_fn] using IntervalIntegrable.sum s fun i _ => hφ n i
  have hnorm : ∀ n (s : Finset ι),
      IntervalIntegrable (fun t => ∑ i ∈ s, ‖φ n i t‖) volume 0 1 :=
    fun n s => by simpa only [Finset.sum_fn] using IntervalIntegrable.sum s fun i _ => (hφ n i).norm
  refine squeeze_zero (fun n => intervalIntegral.integral_nonneg (Nat.cast_nonneg D)
    fun _ _ => norm_nonneg _) (fun n => ?_)
    (by simpa using tendsto_finsetSum (range D) fun j _ => tendsto_finsetSum (I j) fun i _ =>
      hlim i : Filter.Tendsto (fun n => ∑ j ∈ range D, ∑ i ∈ I j,
        ∫ s in (0 : ℝ)..1, ‖φ n i s‖) Filter.atTop (nhds 0))
  rw [(intervalIntegrable_of_steps (f := fun t => ‖F n t - G t‖)
    (g := fun j s => ‖∑ i ∈ I j, φ n i s‖) (fun j _ => (hsum n (I j)).norm)
    fun j hj s hs => by rw [hFG n j hj s hs]).2]
  refine sum_le_sum fun j _ => ?_
  rw [← intervalIntegral.integral_finsetSum fun i _ => (hφ n i).norm]
  exact intervalIntegral.integral_mono_on zero_le_one (hsum n (I j)).norm (hnorm n (I j))
    fun s _ => norm_sum_le _ _

end NonMarkovianModel

namespace QHam

/-- The time step of the time `j + s` is `j`, and the time since its beginning is `s`, for
`s ∈ [0, 1)`. -/
theorem floor_fract_natCast_add (j : ℕ) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    ⌊(j : ℝ) + s⌋₊ = j ∧ Int.fract ((j : ℝ) + s) = s := by
  refine ⟨?_, by rw [Int.fract_natCast_add, Int.fract_eq_self.mpr hs]⟩
  rw [Nat.floor_eq_iff (by linarith [hs.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)])]
  constructor <;> linarith [hs.1, hs.2]

end QHam

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **A Hamiltonian model of a circuit with a schedule, with no regularity in time**
(Definition 15.2), with bath `H` and `r + 1` coupling terms. As `QHam.HamModel`, with the terms
of the system Hamiltonian integrable during their time step and the Hamiltonian of the bath and
the coupling terms integrable over the computation, instead of continuous during each step. -/
structure HamModelReg (D : STower.Circuit Out) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (r : ℕ) where
  /-- The number of time steps. -/
  steps : ℕ
  /-- There is at least one time step. -/
  one_le_steps : 1 ≤ steps
  /-- The time step of every location. -/
  time : D.L → ℕ
  /-- Every location is performed during the computation. -/
  time_lt : ∀ l, time l < steps
  /-- The schedule respects the order of the program. -/
  time_sorted : D.prog.Pairwise fun x y => time x.1 ≤ time y.1
  /-- The locations of one time step act on disjoint qubits. -/
  disjoint : D.prog.Pairwise fun x y => time x.1 = time y.1 → Disjoint (opSupp x.2) (opSupp y.2)
  /-- The term of the system Hamiltonian of every location, a matrix on the cell of the location
  and the qubits, as a function of the time since the beginning of its step. -/
  k : D.L → ℝ → Matrix (Bool × (D.Q → F2)) (Bool × (D.Q → F2)) ℂ
  /-- The terms of the system Hamiltonian are Hermitian. -/
  k_isHermitian : ∀ l s, (k l s).IsHermitian
  /-- Their entries are integrable during the step. -/
  k_integrable : ∀ l a b, IntegrableOn (fun s => k l s a b) (Set.Icc 0 1)
  /-- The term of a location acts only on the qubits of the location (and its cell). -/
  k_local : ∀ x ∈ D.prog, ∀ s b b', IsLocalMat (opSupp x.2) (cellBlock (k x.1 s) b b')
  /-- **The system Hamiltonian performs the ideal circuit**: on the states whose cell of the
  location is clear, the evolution of its term over the step is the ideal location, written
  coherently into the cell. -/
  k_ideal : ∀ x ∈ D.prog, ∀ Ψ : StateSp (Cfg D.L D.Q) H,
    (∀ p : Cfg D.L D.Q, p.1 x.1 = true → Ψ p = 0) →
      dysonExp (fun s => (cellMat x.1 (k x.1 s) : CoherentTower.Op (Cfg D.L D.Q) H)) 1 Ψ =
        slotOp x.1 (idealK D x) (fun _ => ContinuousLinearMap.id ℂ H) Ψ
  /-- The Hamiltonian of the bath. -/
  HB : ℝ → CoherentTower.Op (Cfg D.L D.Q) H
  /-- The Hamiltonian of the bath is self-adjoint. -/
  HB_isSelfAdjoint : ∀ s, IsSelfAdjoint (HB s)
  /-- It acts on the bath only. -/
  HB_mem : ∀ s, HB s ∈ qloc D.L H (∅ : Finset D.Q)
  /-- It is integrable over the computation. -/
  HB_integrable : IntegrableOn HB (Set.Icc 0 (steps : ℝ))
  /-- The terms of the coupling of system and bath. -/
  hSB : Fin (r + 1) → ℝ → CoherentTower.Op (Cfg D.L D.Q) H
  /-- The coupling terms are self-adjoint. -/
  hSB_isSelfAdjoint : ∀ a s, IsSelfAdjoint (hSB a s)
  /-- They are integrable over the computation. -/
  hSB_integrable : ∀ a, IntegrableOn (hSB a) (Set.Icc 0 (steps : ℝ))
  /-- The location to which a coupling term belongs during a time step, if any. -/
  cloc : ℕ → Fin (r + 1) → Option D.L
  /-- **The coupling is local**: during a time step a coupling term with a location acts on the
  qubits of this location, performed in this step, and the bath. -/
  cloc_some : ∀ j < steps, ∀ a l, cloc j a = some l →
    ∃ x ∈ D.prog, x.1 = l ∧ time l = j ∧
      ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) ∈ qloc D.L H (opSupp x.2)
  /-- A coupling term without a location vanishes during the time step. -/
  cloc_none : ∀ j < steps, ∀ a, cloc j a = none → ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) = 0

namespace HamModelReg

variable {D : STower.Circuit Out} {r : ℕ} (M : HamModelReg D H r)

/-- **The system Hamiltonian**: at a time of the step `j`, the sum of the terms of the locations
of the step. -/
noncomputable def HS (s : ℝ) : CoherentTower.Op (Cfg D.L D.Q) H :=
  ∑ l with M.time l = ⌊s⌋₊, cellMat l (M.k l (Int.fract s))

/-- **The evolution of computer and bath**: the Dyson series of `H_S + H_B + H_SB` over the
`steps` time steps. -/
noncomputable def evolution : CoherentTower.Op (Cfg D.L D.Q) H :=
  dysonExp (fun s => M.HS s + M.HB s + ∑ a, M.hSB a s) M.steps

/-- The system Hamiltonian is self-adjoint. -/
theorem HS_isSelfAdjoint (s : ℝ) : IsSelfAdjoint (M.HS s) :=
  isSelfAdjoint_sum _ fun l _ => isSelfAdjoint_cellMat l (M.k_isHermitian l _)

/-- The system Hamiltonian during the time step `j`: the sum of the terms of its locations. -/
theorem HS_add (j : ℕ) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    M.HS (j + s) = ∑ l with M.time l = j, cellMat l (M.k l s) := by
  rw [HS, (floor_fract_natCast_add j hs).1, (floor_fract_natCast_add j hs).2]

/-- The term of a location, as an operator, is integrable during its step. -/
theorem intervalIntegrable_cellMat_k (l : D.L) :
    IntervalIntegrable (fun s => (cellMat l (M.k l s) : CoherentTower.Op (Cfg D.L D.Q) H))
      volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
    (integrableOn_cellMat l (M.k_integrable l))

/-- **The system Hamiltonian is integrable over the computation.** -/
theorem intervalIntegrable_HS : IntervalIntegrable M.HS volume 0 M.steps :=
  (intervalIntegrable_of_steps (g := fun j s => ∑ l with M.time l = j, cellMat l (M.k l s))
    (fun j _ => by simpa only [Finset.sum_fn] using
      IntervalIntegrable.sum _ fun l _ => M.intervalIntegrable_cellMat_k l)
    fun j _ _ hs => M.HS_add j hs).1

/-- The generator `H_S + H_B + H_SB` of the evolution is integrable over the computation. -/
theorem intervalIntegrable_generator :
    IntervalIntegrable (fun s => M.HS s + M.HB s + ∑ a, M.hSB a s) volume 0 M.steps := by
  have hII : ∀ {f : ℝ → CoherentTower.Op (Cfg D.L D.Q) H},
      IntegrableOn f (Set.Icc 0 (M.steps : ℝ)) → IntervalIntegrable f volume 0 M.steps :=
    fun hf => (intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg _)).2 hf
  exact (M.intervalIntegrable_HS.add (hII M.HB_integrable)).add
    (intervalIntegrable_sum fun a => hII (M.hSB_integrable a))

/-- **The evolution is unitary.** -/
theorem evolution_mem_unitary :
    M.evolution ∈ unitary (CoherentTower.Op (Cfg D.L D.Q) H) :=
  dysonExp_mem_unitary M.steps M.intervalIntegrable_generator fun s _ =>
    ((M.HS_isSelfAdjoint s).add (M.HB_isSelfAdjoint s)).add
      (isSelfAdjoint_sum _ fun a _ => M.hSB_isSelfAdjoint a s)

end HamModelReg

namespace HamModel

variable {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r)

/-- The entries of the terms of the system Hamiltonian of a model continuous during each step
are integrable during the step. -/
theorem k_integrable (l : D.L) (a b : Bool × (D.Q → F2)) :
    IntegrableOn (fun s => M.k l s a b) (Set.Icc 0 1) :=
  ((continuous_apply_apply a b).comp_continuousOn (M.k_continuousOn l)).integrableOn_Icc

/-- The ideal action of the terms of the system Hamiltonian of a model continuous during each
step, with the Dyson series for the time-ordered exponential. -/
theorem k_ideal_dysonExp (x : D.L × CSSTower.Op D.Q) (hx : x ∈ D.prog)
    (Ψ : StateSp (Cfg D.L D.Q) H) (hΨ : ∀ p : Cfg D.L D.Q, p.1 x.1 = true → Ψ p = 0) :
    dysonExp (fun s => (cellMat x.1 (M.k x.1 s) : CoherentTower.Op (Cfg D.L D.Q) H)) 1 Ψ =
      slotOp x.1 (idealK D x) (fun _ => ContinuousLinearMap.id ℂ H) Ψ := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · ext p
    exact Subsingleton.elim _ _
  rw [dysonExp_eq_timeOrderedExp zero_le_one
    ((continuous_cellMat x.1).comp_continuousOn (M.k_continuousOn x.1))]
  exact M.k_ideal x hx Ψ hΨ

namespace Noise

variable {M} (N : M.Noise)

/-- **A model continuous during each step with an integrable bath Hamiltonian and coupling is a
model with integrable terms.** -/
noncomputable def toReg : HamModelReg D H r where
  steps := M.steps
  one_le_steps := M.one_le_steps
  time := M.time
  time_lt := M.time_lt
  time_sorted := M.time_sorted
  disjoint := M.disjoint
  k := M.k
  k_isHermitian := M.k_isHermitian
  k_integrable := M.k_integrable
  k_local := M.k_local
  k_ideal := M.k_ideal_dysonExp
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

/-- **A Hamiltonian model continuous during each time step is a model with integrable terms.** -/
noncomputable def toReg : HamModelReg D H r :=
  (Classical.choose M.exists_noise_eq).toReg

/-- The model with integrable terms of a model continuous during each step has the same
evolution. -/
theorem evolution_toReg : M.toReg.evolution = M.evolution :=
  (Classical.choose_spec M.exists_noise_eq).2.2

end HamModel

namespace HamModelReg

variable {D : STower.Circuit Out} {r : ℕ} (M : HamModelReg D H r)

/-- **The evolution of a model with integrable terms is a limit of evolutions of models whose
system Hamiltonian is continuous during each step**, with the same schedule, the same locations
of the coupling terms and, as integrable noise, the bath Hamiltonian and the coupling of the
model. -/
theorem exists_tendsto_noise :
    ∃ (M₀ : ℕ → HamModel D H r) (N : ∀ n, (M₀ n).Noise),
      (∀ n, (M₀ n).steps = M.steps ∧ (M₀ n).time = M.time ∧ (M₀ n).cloc = M.cloc ∧
        (N n).HB = M.HB ∧ (N n).hSB = M.hSB) ∧
      Filter.Tendsto (fun n => (N n).evolution) Filter.atTop (nhds M.evolution) := by
  choose x hxm hxl using fun l => List.mem_map.1 (D.complete l)
  have hx : ∀ y ∈ D.prog, x y.1 = y := fun y hy =>
    List.inj_on_of_nodup_map D.nodup (hxm y.1) hy (hxl y.1)
  choose kn hkH hkc hkl hke hkt using fun l => exists_continuous_generator_tendsto (H := H) l
    (opSupp (x l).2) (M.k_isHermitian l) (M.k_integrable l) fun s b b' => by
      simpa only [hxl] using M.k_local (x l) (hxm l) s b b'
  let M₀ : ℕ → HamModel D H r := fun n =>
    { steps := M.steps
      one_le_steps := M.one_le_steps
      time := M.time
      time_lt := M.time_lt
      time_sorted := M.time_sorted
      disjoint := M.disjoint
      k := fun l => kn l n
      k_isHermitian := fun l => hkH l n
      k_continuousOn := fun l => hkc l n
      k_local := fun y hy => by simpa only [hx y hy] using hkl y.1 n
      k_ideal := fun y hy Ψ hΨ => (congrArg (· Ψ) (hke y.1 n)).trans (M.k_ideal y hy Ψ hΨ)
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
  rcases subsingleton_or_nontrivial (CoherentTower.Op (Cfg D.L D.Q) H) with hA | hA
  · simp only [Subsingleton.elim _ M.evolution]
    exact tendsto_const_nhds
  have hII : ∀ {f : ℝ → CoherentTower.Op (Cfg D.L D.Q) H},
      IntegrableOn f (Set.Icc 0 (M.steps : ℝ)) → IntervalIntegrable f volume 0 M.steps :=
    fun hf => (intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg _)).2 hf
  have hev : ∀ n, (N n).evolution =
      dysonExp (fun s => (M₀ n).HS s + M.HB s + ∑ a, M.hSB a s) M.steps := fun n => rfl
  simp only [hev]
  refine tendsto_dysonExp_of_tendsto_integral (Nat.cast_nonneg _) (fun n =>
    (((M₀ n).HS_stepwise.intervalIntegrable.add (hII M.HB_integrable)).add
      (intervalIntegrable_sum fun a => hII (M.hSB_integrable a)))) M.intervalIntegrable_generator ?_
  simp only [add_sub_add_right_eq_sub]
  refine tendsto_integral_norm_sub_of_steps (fun j => univ.filter fun l => M.time l = j)
    (φ := fun n l s => cellMat l (kn l n s) - cellMat l (M.k l s)) (fun n l =>
      (((continuous_cellMat l).comp_continuousOn (hkc l n)).intervalIntegrable_of_Icc
        zero_le_one).sub (M.intervalIntegrable_cellMat_k l)) (fun n j _ s hs => ?_) hkt
  rw [sum_sub_distrib, ← M.HS_add j hs, HamModel.HS, (floor_fract_natCast_add j hs).1,
    (floor_fract_natCast_add j hs).2]

/-- **A closed condition on the evolution that holds for all Hamiltonian models continuous
during each time step, with the schedule and the locations of the coupling terms of `M` and
coupling terms of norm at most `η`, holds for `M`.** -/
theorem evolution_mem_of_isClosed {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    {S : Set (CoherentTower.Op (Cfg D.L D.Q) H)} (hS : IsClosed S)
    (h : ∀ M' : HamModel D H r, M'.steps = M.steps → M'.time = M.time → M'.cloc = M.cloc →
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M'.steps, ‖M'.hSB a s‖ ≤ η) → M'.evolution ∈ S) :
    M.evolution ∈ S := by
  obtain ⟨M₀, N, h1, h2⟩ := M.exists_tendsto_noise
  refine hS.mem_of_tendsto h2 (Filter.Eventually.of_forall fun n => ?_)
  obtain ⟨hs, ht, hc, hB, hh⟩ := h1 n
  refine (N n).evolution_mem_of_isClosed (η := η) (fun a s hs' => ?_) hS
    fun M' hs' ht' _ hc' hη' => h M' (hs'.trans hs) (ht'.trans ht) (hc'.trans hc) hη'
  rw [hh]
  exact hη a s (by rwa [hs] at hs')

end HamModelReg

end QHam
