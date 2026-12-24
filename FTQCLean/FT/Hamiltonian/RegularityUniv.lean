/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RwThreshold
import FTQCLean.FT.Hamiltonian.RegularityChain

/-!
# Theorem 15.5 for words with a bath and a coupling with no regularity in time

Theorem 15.5 (p. 309) in the Hamiltonian model of Definition 15.2 (p. 308) for words of Clifford
gates and `T`, with the statistical distance, for every Hamiltonian of the bath that is
integrable in time and every strongly measurable coupling of each qubit to the bath of norm at
most `η`: no continuity in time is assumed. The Hamiltonian model with feed-forward of the level
(its schedule, its system Hamiltonian, the locations of its coupling terms) is chosen before the
bath Hamiltonian and the coupling, and the evolution is the Dyson series
(`QHam.FFHamModel.Noise.evolution`). The bound is obtained from the models with a bath and a
coupling continuous during each time step, of which the evolution is a limit
(`QHam.FFHamModel.Noise.evolution_mem_of_isClosed`).

## Main definitions

* `QHam.FFHamModel.Noise`: an integrable bath Hamiltonian and coupling on the schedule of a model
  with feed-forward; `QHam.FFHamModel.Noise.evolution`.
* `QHam.FFSimulatesReg`, `QHam.Thm155WordDistanceReg`: the statements.

## Main statements

* `QHam.FFHamModel.Noise.evolution_eq_dysonExp`, `QHam.FFHamModel.Noise.evolution_mem_unitary`,
  `QHam.FFHamModel.Noise.evolution_mem_of_isClosed`.
* `QHam.exists_hamModel_sched_noise`: the model of a scheduled circuit ordered by its schedule,
  with every integrable bath Hamiltonian and measurable bounded coupling of the qubits.
* `QHam.exists_hamModel_wfill_noise`, `QHam.exists_ffHamModel_fillW_noise`: the models of a
  circuit and of a level filled with waits, with every integrable bath Hamiltonian and
  measurable bounded coupling of the qubits.
* `QHam.exists_ffHamModelW_noise`: the model of the scheduled tower, with every integrable bath
  Hamiltonian and measurable bounded coupling of the qubits.
* `QHam.thm155WordDistance_reg`: Theorem 15.5 for words.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309).
-/

open Matrix Finset MeasureTheory

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded

section Noise

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

namespace FFHamModel

variable {A : FCircuit Out} {lv : ILevel A} {r : ℕ} (M : FFHamModel lv H r)

/-- **An integrable bath Hamiltonian and coupling on the schedule of a model with feed-forward**
(Definition 15.2 with no regularity in time, `HamNoise.HamModel.Noise`): the Hamiltonian of the bath
and the coupling terms of `M` are replaced by Bochner integrable ones, with the same locations of
the coupling terms. -/
abbrev Noise (M : FFHamModel lv H r) : Type _ := M.val.Noise

namespace Noise

variable {M} (N : M.Noise)

/-- The Hamiltonian of the bath. -/
noncomputable abbrev HB : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H := N.val.cfgHB

/-- The terms of the coupling of system and bath. -/
abbrev hSB : Fin (r + 1) → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H := N.val.hSB

/-- **The evolution of computer and bath** with the bath Hamiltonian and the coupling `N`
(`HamNoise.HamModel.evolution`). -/
noncomputable def evolution : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H := N.val.evolution

/-- The evolution is the Dyson series of `H_S + H_B + H_SB` over the `steps` time steps. -/
theorem evolution_eq_dysonExp :
    N.evolution = dysonExp (fun s => M.HS s + N.HB s + ∑ a, N.hSB a s) M.steps :=
  N.evolution_eq

/-- **The evolution is unitary.** -/
theorem evolution_mem_unitary :
    N.evolution ∈ unitary (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H) :=
  N.property.1.evolution_mem_unitary

/-- **A closed condition on the evolution that holds for all models with feed-forward with the
schedule, the system Hamiltonian and the locations of the coupling terms of `M` and coupling
terms of norm at most `η` holds for every integrable bath Hamiltonian and coupling of norm at
most `η`.** -/
theorem evolution_mem_of_isClosed {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖N.hSB a s‖ ≤ η)
    {S : Set (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)} (hS : IsClosed S)
    (h : ∀ M' : FFHamModel lv H r, M'.steps = M.steps → M'.time = M.time → M'.k = M.k →
      M'.cloc = M.cloc → (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M'.steps, ‖M'.hSB a s‖ ≤ η) →
      M'.evolution ∈ S) : N.evolution ∈ S :=
  HamNoise.HamModel.Noise.evolution_mem_of_isClosed M.property N hη hS
    fun M' hM' hs ht hk hc hη' =>
      h ⟨M', hM'⟩ hs ht (funext fun _ => funext fun l => congrFun (congrFun hk l) _) hc hη'

end Noise

/-- **An integrable bath Hamiltonian and coupling on the schedule of a Hamiltonian model of the
circuit of a level is one on every model with feed-forward of the level** with the same number of
time steps, the same schedule and the same locations of the coupling terms. -/
theorem exists_noise_of_hamModel {lv : ILevel A} {r : ℕ} {M₀ : HamModel lv.B H r}
    (N₀ : M₀.Noise) (M : FFHamModel lv H r) (h1 : M.steps = M₀.steps) (h2 : M.time = M₀.time)
    (h3 : M.cloc = M₀.cloc) : ∃ N : M.Noise, N.HB = N₀.HB ∧ N.hSB = N₀.hSB :=
  HamNoise.HamModel.exists_noise M.property.isRegular N₀.HB_isSelfAdjoint N₀.HB_mem
    (by rw [show M.val.steps = M₀.steps from h1]; exact N₀.HB_integrable) N₀.hSB_isSelfAdjoint
    (by rw [show M.val.steps = M₀.steps from h1]; exact N₀.hSB_integrable)
    (by rw [show M.val.steps = M₀.steps from h1, show M.val.time = M₀.time from h2,
      show M.val.cloc = M₀.cloc from h3]; exact N₀.cloc_some)
    (by rw [show M.val.steps = M₀.steps from h1, show M.val.cloc = M₀.cloc from h3]
        exact N₀.cloc_none)

end FFHamModel

open scoped Classical in
/-- **The Hamiltonian model of Definition 15.2 for a scheduled circuit ordered by its schedule,
with no regularity in time of the bath and of the coupling.** For a circuit `D` with a schedule
`σ` of its program, the program ordered by `σ` and every step below `N ≥ 1`, there is a
Hamiltonian model of `D` with `N` steps, the schedule `σ` and at most two coupling terms at
every location, such that for every self-adjoint Hamiltonian `HB` of the bath integrable over
the computation and every strongly measurable self-adjoint coupling `g q` of each qubit `q` of
norm at most `η`, there are coupling terms on the locations of the model, of norm at most `η`,
whose sum at every time is the sum of the `g q` over the qubits on which a location acts during
the step. -/
theorem exists_hamModel_sched_noise (D : STower.Circuit Out) (σ : D.L → ℕ) (N : ℕ)
    (hσ : IsSched D.prog σ) (hs : D.prog.Pairwise fun x y => σ x.1 ≤ σ y.1)
    (hN : ∀ l, σ l < N) (hN1 : 1 ≤ N) :
    ∃ M : HamModel D H (Fintype.card D.Q - 1),
      M.steps = N ∧ M.time = σ ∧ (∀ l, locCount M.cloc M.steps (some l) ≤ 2) ∧
      ∀ (HB : ℝ → CoherentTower.Op (Cfg D.L D.Q) H),
        (∀ s, IsSelfAdjoint (HB s)) → (∀ s, HB s ∈ qloc D.L H (∅ : Finset D.Q)) →
        IntegrableOn HB (Set.Icc 0 (M.steps : ℝ)) →
        ∀ (g : D.Q → ℝ → CoherentTower.Op (Cfg D.L D.Q) H),
          (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc D.L H {q}) →
          (∀ q, AEStronglyMeasurable (g q) (volume.restrict (Set.Icc 0 (M.steps : ℝ)))) →
          ∀ {η : ℝ}, 0 ≤ η → (∀ q s, ‖g q s‖ ≤ η) →
          ∃ N' : M.Noise, N'.HB = HB ∧
            (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖N'.hSB a s‖ ≤ η) ∧
            ∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, N'.hSB a (j + s) =
              ∑ q with Busy D.prog σ j q, g q (j + s) := by
  obtain ⟨k, hkH, hkloc, hkid⟩ := exists_ideal_terms D
  /- The location of the coupling slot `a` at the step `j`: a location acting on its qubit
  during the step, if any. -/
  let cloc : ℕ → Fin (Fintype.card D.Q - 1 + 1) → Option D.L := fun j a =>
    (slotQubit a).bind fun q =>
      if h : Busy D.prog σ j q then some (Classical.choose h).1 else none
  have hcl : ∀ j a l, cloc j a = some l → ∃ q, slotQubit a = some q ∧ Busy D.prog σ j q ∧
      ∃ x ∈ D.prog, x.1 = l ∧ σ x.1 = j ∧ q ∈ opSupp x.2 := by
    intro j a l h
    cases hq : slotQubit a with
    | none => simp [cloc, hq] at h
    | some q =>
      simp only [cloc, hq, Option.bind_some] at h
      split_ifs at h with hb
      obtain ⟨hx, hj, hqx⟩ := Classical.choose_spec hb
      exact ⟨q, rfl, hb, _, hx, Option.some_injective _ h, hj, hqx⟩
  have hcn : ∀ j a q, cloc j a = none → slotQubit a = some q → ¬ Busy D.prog σ j q := by
    intro j a q h hq hb
    simp [cloc, hq, hb] at h
  have hz : IsSelfAdjoint (0 : CoherentTower.Op (Cfg D.L D.Q) H) := isSelfAdjoint_zero_op
  let M : HamModel D H (Fintype.card D.Q - 1) := ⟨{
    steps := N
    one_le_steps := hN1
    time := σ
    time_lt := hN
    time_sorted := List.pairwise_map.2 hs
    disjoint := HamNoise.pairwise_disjoint_iff.1 <| hσ.imp fun h he => by
      by_contra hd
      exact (h hd).ne he
    causal := fun _ => trivial
    k := fun l _ _ => k l
    k_isHermitian := fun l _ _ => hkH l
    k_isTerm := fun l _ _ => hkloc l
    k_ideal := fun l _ => hkid l
    HB := 0
    HB_isSelfAdjoint := fun _ => IsSelfAdjoint.zero _
    hSB := fun _ => 0
    hSB_isSelfAdjoint := fun _ _ => hz
    cloc := cloc
    cloc_some := fun j _ a l h => (HamNoise.coupling_iff (f := fun _ => 0)).1 <| by
      obtain ⟨q, -, -, x, hx, rfl, hj, -⟩ := hcl j a l h
      exact ⟨x, hx, rfl, hj, fun _ _ => zero_mem _⟩
    cloc_none := fun _ _ _ _ _ _ => rfl },
  { k_continuousOn := fun _ _ => continuousOn_const
    HB_stepwise := IsStepwiseContinuous.of_continuousOn continuousOn_const
    hSB_stepwise := fun _ => IsStepwiseContinuous.of_continuousOn continuousOn_const }⟩
  refine ⟨M, rfl, rfl, fun l => ?_, fun HB hB hBm hBi g hgs hgm hgi η hη hgη => ?_⟩
  · set x₀ := D.prog[seqTime D l]'(seqTime_lt D l)
    refine (card_le_card (t := {σ l} ×ˢ (opSupp x₀.2).image qubitSlot)
      fun p hp => ?_).trans ?_
    · simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hp
      obtain ⟨q, hq, -, x, hx, hxl, hj, hqx⟩ := hcl p.1 p.2 l hp.2
      have hx₀ : x₀ = x := by
        simp only [x₀, ← hxl]
        exact getElem_seqTime D hx
      rw [mem_product, mem_singleton, mem_image, ← hxl, hj]
      exact ⟨rfl, q, hx₀ ▸ hqx, (eq_qubitSlot_of_slotQubit hq).symm⟩
    · rw [card_product, card_singleton, one_mul]
      exact card_image_le.trans (card_opSupp_le_two _)
  /- The coupling term of the slot `a`: the coupling of its qubit during the steps at which a
  location acts on it. -/
  let c : ℕ → D.Q → ℝ → CoherentTower.Op (Cfg D.L D.Q) H :=
    fun j q t => if Busy D.prog σ j q then g q t else 0
  let hSB : Fin (Fintype.card D.Q - 1 + 1) → ℝ → CoherentTower.Op (Cfg D.L D.Q) H :=
    fun a t => (slotQubit a).elim 0 fun q => c ⌊t⌋₊ q t
  have hSBeq : ∀ (j : ℕ) a, ∀ s ∈ Set.Ico (0 : ℝ) 1,
      hSB a (j + s) = (slotQubit a).elim 0 fun q => c j q (j + s) := by
    intro j a s hs
    simp only [hSB, floor_natCast_add hs]
  have hcSA : ∀ j q t, IsSelfAdjoint (c j q t) := fun j q t => by
    simp only [c]
    split_ifs
    · exact hgs q t
    · exact hz
  have hgI : ∀ q, IntegrableOn (g q) (Set.Icc 0 (N : ℝ)) := fun q =>
    Integrable.of_bound (hgi q) η (ae_restrict_of_forall_mem measurableSet_Icc fun s _ => hgη q s)
  obtain ⟨N', hNB, hNS⟩ := HamNoise.HamModel.exists_noise M.property.isRegular hB hBm hBi
    (hSB := hSB)
    (fun a t => by
      simp only [hSB]
      cases slotQubit a with
      | none => exact hz
      | some q => exact hcSA _ q t)
    (fun a => by
      cases hq : slotQubit a with
      | none =>
        have h0 : hSB a = 0 := by
          funext t
          simp [hSB, hq]
        rw [h0]
        exact integrableOn_zero
      | some q =>
        have heq : hSB a = (Nat.floor ⁻¹' {j | Busy D.prog σ j q}).indicator (g q) := by
          funext t
          simp only [hSB, hq, Option.elim_some, c, Set.indicator_apply, Set.mem_preimage,
            Set.mem_ofPred_eq]
        rw [heq]
        exact (hgI q).indicator (Nat.measurable_floor MeasurableSet.of_discrete))
    (fun j _ a l h => by
      obtain ⟨q, hq, hb, x, hx, rfl, hj, hqx⟩ := hcl j a l h
      refine ⟨x, hx, rfl, hj, fun s hs => ?_⟩
      rw [hSBeq j a s hs, hq, Option.elim_some]
      simp only [c, hb, ↓reduceIte]
      exact qloc_mono (singleton_subset_iff.2 hqx) (hgm q _))
    (fun j _ a h s hs => by
      rw [hSBeq j a s hs]
      cases hq : slotQubit a with
      | none => rfl
      | some q => simp [c, hcn j a q h hq])
  refine ⟨N', hNB, ?_, ?_⟩ <;> rw [show HamModel.Noise.hSB N' = hSB from hNS]
  · intro a s _
    simp only [hSB]
    cases slotQubit a with
    | none => simpa using hη
    | some q =>
      simp only [Option.elim_some, c]
      split_ifs
      · exact hgη q _
      · simpa using hη
  · intro j _ s hs
    rw [Finset.sum_congr rfl fun a _ => hSBeq j a s hs, sum_slotQubit_elim, sum_filter]

open scoped Classical in
/-- **The Hamiltonian model of a circuit with its waiting steps, with no regularity in time of the
bath and of the coupling.** For a scheduled circuit `F` there is a Hamiltonian model of the
filled circuit with the schedule of the circuit and at most two coupling terms at every location
such that, for every self-adjoint Hamiltonian `HB` of the bath, integrable over the computation,
and every strongly measurable self-adjoint coupling `g q` of each qubit `q` to the bath of norm
at most `η`, there are coupling terms on the locations of the model, of norm at most `η`, whose
sum at every time is the sum of the `g q` over the qubits that are alive during the step. -/
theorem exists_hamModel_wfill_noise (F : STower.Circuit Out) (τ : F.L → ℕ)
    (hτ : IsSched F.prog τ) :
    ∃ M : HamModel (wfill F τ) H (Fintype.card (wfill F τ).Q - 1),
      M.steps = wsteps τ ∧ M.time = wtime F.prog τ ∧
      (∀ l, locCount M.cloc M.steps (some l) ≤ 2) ∧
      ∀ (HB : ℝ → CoherentTower.Op (Cfg (wfill F τ).L (wfill F τ).Q) H),
        (∀ s, IsSelfAdjoint (HB s)) →
        (∀ s, HB s ∈ qloc (wfill F τ).L H (∅ : Finset (wfill F τ).Q)) →
        IntegrableOn HB (Set.Icc 0 (M.steps : ℝ)) →
        ∀ (g : (wfill F τ).Q → ℝ → CoherentTower.Op (Cfg (wfill F τ).L (wfill F τ).Q) H),
          (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc (wfill F τ).L H {q}) →
          (∀ q, AEStronglyMeasurable (g q) (volume.restrict (Set.Icc 0 (M.steps : ℝ)))) →
          ∀ {η : ℝ}, 0 ≤ η → (∀ q s, ‖g q s‖ ≤ η) →
          ∃ N : M.Noise, N.HB = HB ∧
            (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖N.hSB a s‖ ≤ η) ∧
            ∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, N.hSB a (j + s) =
              ∑ q with Alive (wfill F τ).prog (wtime F.prog τ) j q, g q (j + s) := by
  obtain ⟨M, h1, h2, h3, h⟩ := exists_hamModel_sched_noise (H := H) (wfill F τ) (wtime F.prog τ)
    (wsteps τ) (isSched_wprog hτ) (sorted_wprog F.prog τ) (wtime_lt F.prog τ) (Nat.le_add_left 1 _)
  refine ⟨M, h1, h2, h3, fun HB hB hBm hBi g hgs hgm hgi η hη hgη => ?_⟩
  obtain ⟨N, hN1, hN2, hN3⟩ := h HB hB hBm hBi g hgs hgm hgi hη hgη
  refine ⟨N, hN1, hN2, fun j hj s hs => ?_⟩
  rw [hN3 j hj s hs, sum_filter, sum_filter]
  exact sum_congr rfl fun q _ => if_congr ⟨fun ⟨x, hx, hxj, hq⟩ =>
    ⟨⟨x, hx, hq, hxj.le⟩, ⟨x, hx, hq, hxj.ge⟩⟩, fun ha => isFull_wprog F.prog τ j q ha⟩ rfl rfl

variable {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

open scoped Classical in
/-- **The Hamiltonian model with feed-forward of a scheduled level filled with waits, with no
regularity in time of the bath and of the coupling.** Let a level filled with waits along a
schedule `τ` be good, with the rank of the owner of a location a monotone function of its time
step. There is a Hamiltonian model with feed-forward of the filled level with its schedule, with
at most two coupling terms at every location, such that for every self-adjoint Hamiltonian `HB`
of the bath, integrable over the computation, and every strongly measurable self-adjoint
coupling `g q` of each qubit `q` to the bath of norm at most `η`, there are coupling terms on the
locations of the model, of norm at most `η`, whose sum at every time is the sum of the `g q`
over the qubits that are alive during the step. -/
theorem exists_ffHamModel_fillW_noise (lv : JLevel A R) (τ : lv.B.L → ℕ)
    (hg : JGood A (lv.fillW τ)) (hτ : IsSched lv.B.prog τ)
    (hrk : ∀ l l' : (lv.fillW τ).B.L, A.rk ((lv.fillW τ).own l) < A.rk ((lv.fillW τ).own l') →
      wtime lv.B.prog τ l < wtime lv.B.prog τ l')
    {σ : Matrix (R → F2) (R → F2) ℂ} (hσ : IsDensity σ) :
    ∃ Mh : FFHamModel ((lv.fillW τ).toI σ) H (Fintype.card (lv.fillW τ).B.Q - 1),
      Mh.time = wtime lv.B.prog τ ∧ (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ 2) ∧
      ∀ (HB : ℝ → CoherentTower.Op (Cfg (lv.fillW τ).B.L (lv.fillW τ).B.Q) H),
        (∀ s, IsSelfAdjoint (HB s)) →
        (∀ s, HB s ∈ qloc (lv.fillW τ).B.L H (∅ : Finset (lv.fillW τ).B.Q)) →
        IntegrableOn HB (Set.Icc 0 (Mh.steps : ℝ)) →
        ∀ (g : (lv.fillW τ).B.Q → ℝ →
            CoherentTower.Op (Cfg (lv.fillW τ).B.L (lv.fillW τ).B.Q) H),
          (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc (lv.fillW τ).B.L H {q}) →
          (∀ q, AEStronglyMeasurable (g q) (volume.restrict (Set.Icc 0 (Mh.steps : ℝ)))) →
          ∀ {η : ℝ}, 0 ≤ η → (∀ q s, ‖g q s‖ ≤ η) →
          ∃ N : Mh.Noise, N.HB = HB ∧
            (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖N.hSB a s‖ ≤ η) ∧
            ∀ j < Mh.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, N.hSB a (j + s) =
              ∑ q with Alive (lv.fillW τ).B.prog (wtime lv.B.prog τ) j q, g q (j + s) := by
  obtain ⟨M₀, -, htime, hcount, hN₀⟩ := exists_hamModel_wfill_noise (H := H) lv.B τ hτ
  obtain ⟨M, h1, h2, -, -, h5⟩ := exists_ffHamModel_of_hamModel (hg.igood hσ) M₀
    (fun l l' h => by rw [htime]; exact hrk l l' h)
  refine ⟨M, h2.trans htime, by rw [h1, h5]; exact hcount,
    fun HB hB hBm hBi g hgs hgm hgi η hη hgη => ?_⟩
  rw [h1] at hBi hgi
  obtain ⟨N₀, hNB, hNη, hNsum⟩ := hN₀ HB hB hBm hBi g hgs hgm hgi hη hgη
  obtain ⟨N, hNB', hNh⟩ := FFHamModel.exists_noise_of_hamModel N₀ M h1 h2 h5
  refine ⟨N, hNB'.trans hNB, by rw [hNh, h1]; exact hNη, fun j hj s hs => ?_⟩
  rw [hNh]
  rw [h1] at hj
  exact hNsum j hj s hs

open scoped Classical in
/-- **The Hamiltonian model of Definition 15.2 on the scheduled tower with magic states, with no
regularity in time of the bath and of the coupling.** There is a Hamiltonian model with
feed-forward of the level `n` with its constructed schedule, with at most two coupling terms at
every location, such that for every self-adjoint Hamiltonian `HB` of the bath, integrable over
the computation, and every strongly measurable self-adjoint coupling `g q` of each qubit `q` to
the bath of norm at most `η`, there are coupling terms on the locations of the model, of norm at
most `η`, whose sum at every time is the sum of the `g q` over the qubits that are alive during
the step. -/
theorem exists_ffHamModelW_noise (M : MagicIn A R) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (n : ℕ) :
    ∃ Mh : FFHamModel ((jlevelW M n).toI σ) H (Fintype.card (jlevelW M n).B.Q - 1),
      Mh.time = jtimeW M n ∧ (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ 2) ∧
      ∀ (HB : ℝ → CoherentTower.Op (Cfg (jlevelW M n).B.L (jlevelW M n).B.Q) H),
        (∀ s, IsSelfAdjoint (HB s)) →
        (∀ s, HB s ∈ qloc (jlevelW M n).B.L H (∅ : Finset (jlevelW M n).B.Q)) →
        IntegrableOn HB (Set.Icc 0 (Mh.steps : ℝ)) →
        ∀ (g : (jlevelW M n).B.Q → ℝ →
            CoherentTower.Op (Cfg (jlevelW M n).B.L (jlevelW M n).B.Q) H),
          (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc (jlevelW M n).B.L H {q}) →
          (∀ q, AEStronglyMeasurable (g q) (volume.restrict (Set.Icc 0 (Mh.steps : ℝ)))) →
          ∀ {η : ℝ}, 0 ≤ η → (∀ q s, ‖g q s‖ ≤ η) →
          ∃ N : Mh.Noise, N.HB = HB ∧
            (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖N.hSB a s‖ ≤ η) ∧
            ∀ j < Mh.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, N.hSB a (j + s) =
              ∑ q with Alive (jlevelW M n).B.prog (jtimeW M n) j q, g q (j + s) := by
  cases n with
  | zero =>
    exact exists_ffHamModel_fillW_noise (jlevel0 M) (seqTime (jlevel0 M).B) (jgood_levelW M 0)
      (isSched_seqTime _) (rank_jtimeW M 0) hσ
  | succ n =>
    exact exists_ffHamModel_fillW_noise (jlevelW M n).next ((jlevelW M n).injTime (jtimeW M n))
      (jgood_levelW M (n + 1)) (isSched_injTime M n) (rank_jtimeW M (n + 1)) hσ

end Noise

section Simulates

variable {Out : Type} [DecidableEq Out] [Fintype Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped Classical in
variable (H) in
/-- **A scheduled level simulates `ideal` within statistical distance `ε` in the Hamiltonian
model with coupling strength `η`, with no regularity in time** (Definition 15.2 with one coupling
term per qubit). There is a Hamiltonian model with feed-forward of the level with the schedule
`σt` such that, for every self-adjoint Hamiltonian `HB` of the bath, integrable over the
computation, and every strongly measurable self-adjoint coupling `g q` of each qubit `q` to the
bath with `‖g q s‖ ≤ η`, the coupling at every time being the sum of the `g q` over the qubits
alive during the time step: from the register state `φ₀` and every normalized state of the bath,
the distribution of the outcomes is within statistical distance `ε` of `ideal`. The system
Hamiltonian does not depend on the bath and on the coupling. -/
def FFSimulatesReg {A : FCircuit Out} (lv : ILevel A) (σt : lv.B.L → ℕ)
    (φ₀ : (lv.B.Q → F2) → ℂ) (ideal : Out → ℝ) (η ε : ℝ) : Prop :=
  ∃ M : FFHamModel lv H (Fintype.card lv.B.Q - 1), M.time = σt ∧
    ∀ (HB : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H), (∀ s, IsSelfAdjoint (HB s)) →
      (∀ s, HB s ∈ qloc lv.B.L H (∅ : Finset lv.B.Q)) →
      IntegrableOn HB (Set.Icc 0 (M.steps : ℝ)) →
      ∀ (g : lv.B.Q → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H),
        (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc lv.B.L H {q}) →
        (∀ q, AEStronglyMeasurable (g q) (volume.restrict (Set.Icc 0 (M.steps : ℝ)))) →
        (∀ q s, ‖g q s‖ ≤ η) →
        ∃ N : M.Noise, N.HB = HB ∧
          (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, N.hSB a (j + s) =
            ∑ q with Alive lv.B.prog σt j q, g q (j + s)) ∧
          ∀ h₀ : H, ‖h₀‖ = 1 →
            statDist (outDistQ (fun p => A.C.readout (lv.dec (regRec lv.B.prog p.1)))
              (N.evolution (vec 0 φ₀ h₀))) ideal ≤ ε

end Simulates

universe u

/-- **Theorem 15.5 for words of Clifford and `T` gates with the statistical distance and no
regularity in time of the bath and of the coupling** (the statement). There is a threshold
`pT > 0` such that for every bath, every word `gl` on the register `|0…0⟩`, every coupling
strength `η < pT` and every `ε > 0`, some level of the scheduled tower of the word, of the size
stated, simulates the output distribution of the word within statistical distance `ε` in the
Hamiltonian model, for every integrable Hamiltonian of the bath and every measurable coupling of
norm at most `η`. -/
def Thm155WordDistanceReg : Prop :=
  ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulatesReg H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1))) η ε

/-- **Theorem 15.5 in the Hamiltonian model of Definition 15.2 for words of Clifford and `T`
gates, with the statistical distance, with no regularity in time of the bath and of the
coupling** (Gottesman, Theorem 15.5, p. 309). As `QHam.thm155WordDistance_rw`; the Hamiltonian of
the bath is any self-adjoint operator-valued function integrable over the computation and the
coupling of each qubit is strongly measurable of norm at most `η`. The restrictions of
`QHam.thm155WordDistance_rw` other than continuity in time remain; the Hamiltonian of the bath
is bounded at each time. -/
theorem thm155WordDistance_reg : Thm155WordDistanceReg.{u} := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_distillW_le_rw.{u}
  refine ⟨1 / (13440 * a * b), by positivity, fun H _ _ _ ι _ _ gl η hη0 hηT δ hδ => ?_⟩
  obtain ⟨r, n, h⟩ := exists_rounds_level_word ha hb (by positivity : 0 ≤ 2 * η)
    (two_mul_lt_of_lt hηT) hδ gl
  obtain ⟨hs, h2η, haη, hN₀, -, -, he⟩ := h n le_rfl
  refine ⟨r, n, hs, ?_⟩
  set F := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)
  obtain ⟨Mh, h1, h4, hN⟩ := exists_ffHamModelW_noise (H := H) F isDensity_sigmaT n
  refine ⟨Mh, h1, fun HB hB hBm hBi g hgs hgm hgi hgη => ?_⟩
  obtain ⟨Nz, hNB, hNη, hNsum⟩ := hN HB hB hBm hBi g hgs hgm hgi hη0 hgη
  refine ⟨Nz, hNB, hNsum, fun h₀ hh₀ => ?_⟩
  rw [← adaptLaw_ccirc_word]
  exact Nz.evolution_mem_of_isClosed (S := {U | statDist (outDistQ _ (U (vec 0 _ h₀))) _ ≤ _})
    hNη (isClosed_le (by unfold statDist outDistQ; fun_prop) continuous_const)
    fun M' hst _ _ hcl hη' => (hab (ccirc gl.get) (cmag gl.get) r n M' hη'
      (fun l => by rw [hcl, hst]; exact h4 l) h2η haη hN₀ h₀ hh₀).trans he

end QHam
