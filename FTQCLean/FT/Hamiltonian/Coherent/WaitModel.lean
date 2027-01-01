/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Model.Instance
import FTQCLean.FT.Hamiltonian.Coherent.WaitFill
import FTQCLean.FT.Hamiltonian.Model.Level
import Mathlib.MeasureTheory.Function.Floor

/-!
# The Hamiltonian model of a scheduled circuit

For a scheduled circuit of the Clifford tower the Hamiltonian model of Definition 15.2
(`HamNoise.HamModel`) is constructed for every bath and every coupling of one term per qubit: the
schedule of the model is the schedule of the circuit, all the gates of a time step being
performed during the step; the system Hamiltonian performs the locations; the coupling term of
a qubit acts at every time step at which a location (a gate or a wait) acts on the qubit, and
belongs to that location. Every location then carries at most two coupling terms, one for each
of its qubits. The Hamiltonians of the bath and of the coupling need not be continuous or
bounded in time; if they are integrable, the model is regular. A circuit filled with its waiting
steps (`QHam.wfill`) with its schedule is an instance.

The coupling term of a qubit is switched off at the steps at which no location acts on the qubit: a
qubit that is not yet prepared, or already measured, is not coupled to the bath. This restricts
Definition 15.2, where the sum runs over all qubits at all times.

A model of the circuit of a level of a tower gives a model with classical feed-forward, with the
same bath and coupling.

## Main statements

* `QHam.isSched_seqTime`: one location per time step is a schedule.
* `QHam.exists_hamModel_sched`: the Hamiltonian model of a scheduled circuit ordered by its
  schedule.
* `QHam.exists_hamModel_level`: the Hamiltonian model of a level with feed-forward.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 15.2 (p. 308).
-/

open Matrix Finset MeasureTheory

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit MTower
open HamNoise (HamModel cliffordData levelData qubitAlg)

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- One location per time step, in the order of the program, is a schedule. -/
theorem isSched_seqTime (D : STower.Circuit Out) : IsSched D.prog (seqTime D) :=
  List.pairwise_iff_getElem.2 fun i j hi hj hij _ => by
    rw [seqTime_getElem, seqTime_getElem]
    exact hij

section Slots

variable {Q : Type} [Fintype Q]

/-- The qubit of the coupling slot `a`: the `a`-th qubit in a fixed enumeration of the qubits,
if any. -/
noncomputable def slotQubit (a : Fin (Fintype.card Q - 1 + 1)) : Option Q :=
  if h : (a : ℕ) < Fintype.card Q then some ((Fintype.equivFin Q).symm ⟨a, h⟩) else none

/-- The coupling slot of a qubit. -/
noncomputable def qubitSlot (q : Q) : Fin (Fintype.card Q - 1 + 1) :=
  Fin.castLE (by omega) (Fintype.equivFin Q q)

/-- The qubit of the coupling slot of `q` is `q`. -/
theorem slotQubit_qubitSlot (q : Q) : slotQubit (qubitSlot q) = some q := by
  simp [slotQubit, qubitSlot]

/-- A coupling slot with the qubit `q` is the slot of `q`. -/
theorem eq_qubitSlot_of_slotQubit {a : Fin (Fintype.card Q - 1 + 1)} {q : Q}
    (h : slotQubit a = some q) : a = qubitSlot q := by
  unfold slotQubit at h
  split_ifs at h with ha
  obtain rfl := Option.some_injective _ h
  ext
  simp [qubitSlot]

/-- The coupling slots are injective on the qubits. -/
theorem qubitSlot_injective : Function.Injective (qubitSlot (Q := Q)) := fun q q' h => by
  have := slotQubit_qubitSlot q
  rw [h, slotQubit_qubitSlot] at this
  exact (Option.some_injective _ this).symm

/-- A sum over the coupling slots of a function of their qubits is a sum over the qubits. -/
theorem sum_slotQubit_elim {M : Type*} [AddCommMonoid M] (f : Q → M) :
    ∑ a, (slotQubit a).elim 0 f = ∑ q, f q := by
  refine (Fintype.sum_of_injective qubitSlot qubitSlot_injective f _ (fun a ha => ?_)
    fun q => by rw [slotQubit_qubitSlot]; rfl).symm
  cases h : slotQubit a with
  | none => rfl
  | some q => exact absurd ⟨q, (eq_qubitSlot_of_slotQubit h).symm⟩ ha

end Slots

/-- A location acts on at most two qubits. -/
theorem card_opSupp_le_two {Q : Type} [DecidableEq Q] (op : CSSTower.Op Q) :
    #(opSupp op) ≤ 2 := by
  cases op with
  | cnot a c _ => exact (card_insert_le _ _).trans (by simp)
  | _ => simp [opSupp]

omit [CompleteSpace H] in
/-- The operators on qubits and bath grow with the set of qubits. -/
theorem tensAlg_qubitAlg_mono {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
    {S T : Finset Q} (h : S ⊆ T) : tensAlg H (qubitAlg L S) ≤ tensAlg H (qubitAlg L T) :=
  tensAlg_mono (Subalgebra.map_mono fun _ hN => IsLocalMat.mono hN h)

open scoped Classical in
/-- **The Hamiltonian model of Definition 15.2 for a scheduled circuit ordered by its
schedule.** For a circuit `D` with a schedule `σ` of its program, the program ordered by `σ` and
every step below `N ≥ 1`, any self-adjoint Hamiltonian `HB` of the bath and any self-adjoint
coupling `g q` of each qubit `q` to the bath of norm at most `η`, there is a Hamiltonian model of
`D` with `N` steps, the schedule `σ`, the bath `HB`, coupling terms of norm at most `η` whose sum at
every time is the sum of the `g q` over the qubits on which a location acts during the step, and at
most two coupling terms at every location. The model is regular if `HB` and the `g q` are integrable
over the computation. -/
theorem exists_hamModel_sched (D : STower.Circuit Out) (σ : D.L → ℕ) (N : ℕ)
    (hσ : IsSched D.prog σ) (hs : D.prog.Pairwise fun x y => σ x.1 ≤ σ y.1)
    (hN : ∀ l, σ l < N) (hN1 : 1 ≤ N) (HB : ℝ → H →L[ℂ] H) (hB : ∀ s, IsSelfAdjoint (HB s))
    (g : D.Q → ℝ → CoherentTower.Op (Cfg D.L D.Q) H) (hg : ∀ q s, IsSelfAdjoint (g q s))
    (hgm : ∀ q s, g q s ∈ tensAlg H (qubitAlg D.L {q})) {η : ℝ} (hη : 0 ≤ η)
    (hgη : ∀ q s, ‖g q s‖ ≤ η) :
    ∃ M : HamModel (cliffordData D) H (Fintype.card D.Q - 1),
      M.steps = N ∧ M.time = σ ∧ M.HB = HB ∧ (∀ a s, ‖M.hSB a s‖ ≤ η) ∧
      (∀ l, locCount M.cloc M.steps (some l) ≤ 2) ∧
      (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, M.hSB a (j + s) =
        ∑ q with Busy D.prog σ j q, g q (j + s)) ∧
      (IntegrableOn HB (Set.Icc 0 (N : ℝ)) → (∀ q, IntegrableOn (g q) (Set.Icc 0 (N : ℝ))) →
        M.IsRegular) := by
  obtain ⟨k, hkH, hkloc, hkid⟩ := exists_ideal_terms D
  /- The coupling term of the slot `a`: the coupling of its qubit during the steps at which a
  location acts on it. -/
  let c : ℕ → D.Q → ℝ → CoherentTower.Op (Cfg D.L D.Q) H :=
    fun j q t => if Busy D.prog σ j q then g q t else 0
  let hSB : Fin (Fintype.card D.Q - 1 + 1) → ℝ → CoherentTower.Op (Cfg D.L D.Q) H :=
    fun a t => (slotQubit a).elim 0 fun q => c ⌊t⌋₊ q t
  let cloc : ℕ → Fin (Fintype.card D.Q - 1 + 1) → Option D.L := fun j a =>
    (slotQubit a).bind fun q =>
      if h : Busy D.prog σ j q then some (Classical.choose h).1 else none
  have hSBeq : ∀ (j : ℕ) a, ∀ s ∈ Set.Ico (0 : ℝ) 1,
      hSB a (j + s) = (slotQubit a).elim 0 fun q => c j q (j + s) := by
    intro j a s hs
    simp only [hSB, (floor_fract_natCast_add j hs).1]
  have hcSA : ∀ j q t, IsSelfAdjoint (c j q t) := fun j q t => by
    simp only [c]
    split_ifs
    · exact hg q t
    · exact IsSelfAdjoint.zero _
  have hcl : ∀ j a l, cloc j a = some l → ∃ q, slotQubit a = some q ∧
      ∃ x ∈ D.prog, x.1 = l ∧ σ x.1 = j ∧ q ∈ opSupp x.2 ∧ c j q = g q := by
    intro j a l h
    cases hq : slotQubit a with
    | none => simp [cloc, hq] at h
    | some q =>
      simp only [cloc, hq, Option.bind_some] at h
      split_ifs at h with hb
      obtain ⟨hx, hj, hqx⟩ := Classical.choose_spec hb
      exact ⟨q, rfl, _, hx, Option.some_injective _ h, hj, hqx, by simp [c, hb]⟩
  refine ⟨{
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
    HB := HB
    HB_isSelfAdjoint := hB
    hSB := hSB
    hSB_isSelfAdjoint := fun a t => by
      simp only [hSB]
      cases slotQubit a with
      | none => exact IsSelfAdjoint.zero _
      | some q => exact hcSA _ q t
    cloc := cloc
    cloc_some := fun j _ a l h => by
      obtain ⟨q, hq, x, hx, rfl, hj, hqx, hc⟩ := hcl j a l h
      refine ⟨hj, fun s hs => ?_⟩
      rw [hSBeq j a s hs, hq, Option.elim_some, hc]
      exact tensAlg_qubitAlg_mono (singleton_subset_iff.2 ((opOf_eq' D hx).symm ▸ hqx)) (hgm q _)
    cloc_none := fun j _ a h s hs => by
      rw [hSBeq j a s hs]
      cases hq : slotQubit a with
      | none => rfl
      | some q =>
        simp only [cloc, hq, Option.bind_some, dite_eq_right_iff, reduceCtorEq, imp_false] at h
        simp [c, h] }, rfl, rfl, rfl, ?_, ?_, ?_, fun hBi hgi => ⟨?_, hBi, ?_⟩⟩
  · intro a s
    change ‖hSB a s‖ ≤ η
    simp only [hSB]
    cases slotQubit a with
    | none => simpa using hη
    | some q =>
      simp only [Option.elim_some, c]
      split_ifs
      · exact hgη q _
      · simpa using hη
  · intro l
    set x₀ := D.prog[seqTime D l]'(seqTime_lt D l)
    refine (card_le_card (t := {σ l} ×ˢ (opSupp x₀.2).image qubitSlot)
      fun p hp => ?_).trans ?_
    · simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hp
      obtain ⟨q, hq, x, hx, hxl, hj, hqx, -⟩ := hcl p.1 p.2 l hp.2
      have hx₀ : x₀ = x := by
        simp only [x₀, ← hxl]
        exact getElem_seqTime D hx
      rw [mem_product, mem_singleton, mem_image, ← hxl, hj]
      exact ⟨rfl, q, hx₀ ▸ hqx, (eq_qubitSlot_of_slotQubit hq).symm⟩
    · rw [card_product, card_singleton, one_mul]
      exact card_image_le.trans (card_opSupp_le_two _)
  · intro j _ s hs
    refine (Finset.sum_congr rfl fun a _ => hSBeq j a s hs).trans ?_
    rw [sum_slotQubit_elim, sum_filter]
  · exact fun l _ a b => continuousOn_const.integrableOn_Icc
  · intro a
    change IntegrableOn (hSB a) (Set.Icc 0 (N : ℝ))
    simp only [hSB]
    cases slotQubit a with
    | none => exact integrableOn_zero
    | some q =>
      exact (hgi q).indicator (t := {t : ℝ | Busy D.prog σ ⌊t⌋₊ q})
        (Nat.measurable_floor (MeasurableSet.of_discrete (s := {j | Busy D.prog σ j q})))

/-- **The Hamiltonian model of Definition 15.2 for a level with feed-forward.** A model of the
circuit of a good level in which every location is performed after the locations of smaller rank
gives a model of the level, in which the system Hamiltonian performs at every location the gate
chosen by the logical outcomes of smaller rank; the schedule, the bath and the coupling are the
same. -/
theorem exists_hamModel_level {A : FCircuit Out} {lv : ILevel A} (hg : IGood A lv) {r : ℕ}
    (M₀ : HamModel (cliffordData lv.B) H r)
    (hrk : ∀ l l', A.rk (lv.own l) < A.rk (lv.own l') → M₀.time l < M₀.time l') :
    ∃ M : HamModel (levelData lv) H r, M.steps = M₀.steps ∧ M.time = M₀.time ∧ M.HB = M₀.HB ∧
      M.hSB = M₀.hSB ∧ M.cloc = M₀.cloc ∧ (M₀.IsRegular → M.IsRegular) := by
  choose k hkH hkloc hkid using fun κ : A.C.L → Bool => exists_ideal_terms (lv.slice κ)
  exact ⟨{
    steps := M₀.steps
    one_le_steps := M₀.one_le_steps
    time := M₀.time
    time_lt := M₀.time_lt
    time_sorted := M₀.time_sorted
    disjoint := M₀.disjoint
    causal := fun l => ⟨fun κ κ' h => hg.flags κ κ' l h, fun l' h => hrk l' l h⟩
    k := fun l p _ => k (HamNoise.pastExt l p) l
    k_isHermitian := fun l _ _ => hkH _ l
    k_isTerm := fun l _ _ => hkloc _ l
    k_ideal := fun l _ => hkid _ l
    HB := M₀.HB
    HB_isSelfAdjoint := M₀.HB_isSelfAdjoint
    hSB := M₀.hSB
    hSB_isSelfAdjoint := M₀.hSB_isSelfAdjoint
    cloc := M₀.cloc
    cloc_some := M₀.cloc_some
    cloc_none := M₀.cloc_none }, rfl, rfl, rfl, rfl, rfl,
    fun h => ⟨fun _ _ _ _ => continuousOn_const.integrableOn_Icc, h.HB_integrable,
      h.hSB_integrable⟩⟩

end QHam
