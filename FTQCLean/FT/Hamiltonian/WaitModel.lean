/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Instance
import FTQCLean.FT.Hamiltonian.WaitFill

/-!
# The Hamiltonian model of a circuit with its waiting steps

For a scheduled circuit with its waiting steps as locations (`QHam.wfill`) the Hamiltonian model
of Definition 15.2 is constructed for every bath and every coupling of one term per qubit: the
schedule of the model is the schedule of the circuit, all the gates of a time step being
performed during the step; the system Hamiltonian performs the locations; the coupling term of
a qubit acts at every time step at which a location (a gate or a wait) acts on the qubit, and
belongs to that location. Every location then carries at most two coupling terms, one for each
of its qubits, so the count of coupling terms per location, a hypothesis in the model with a
given schedule, is a theorem.

The coupling term of a qubit is switched off at the steps before the first and after the last
location of the qubit: a qubit that is not yet prepared, or already measured, is not coupled to
the bath. This restricts Definition 15.2, where the sum runs over all qubits at all times.

## Main statements

* `QHam.isSched_seqTime`: one location per time step is a schedule.
* `QHam.busy_wprog_iff`: in the filled circuit a location acts on a qubit at a step exactly when
  the qubit is alive.
* `QHam.exists_hamModel_sched`: the Hamiltonian model of a scheduled circuit ordered by its
  schedule.
* `QHam.exists_hamModel_wfill`: the Hamiltonian model of a circuit with its waiting steps.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 15.2 (p. 308).
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- One location per time step, in the order of the program, is a schedule. -/
theorem isSched_seqTime (D : STower.Circuit Out) : IsSched D.prog (seqTime D) :=
  List.pairwise_iff_getElem.2 fun i j hi hj hij _ => by
    rw [seqTime_getElem, seqTime_getElem]
    exact hij

/-- In the filled program a location acts on the qubit `q` at the step `j` exactly when `q` is
alive at `j`. -/
theorem busy_wprog_iff {L Q : Type} [DecidableEq Q] [Fintype L] [Fintype Q]
    (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (j : ℕ) (q : Q) :
    Busy (wprog P τ) (wtime P τ) j q ↔ Alive P τ j q := by
  constructor
  · rintro ⟨x, hx, hxj, hq⟩
    simp only [wprog, wlayer, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map,
      List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and] at hx
    obtain ⟨i, -, ⟨y, ⟨hy, -⟩, rfl⟩ | ⟨c, -, rfl⟩⟩ := hx
    · exact ⟨⟨y, hy, hq, hxj.le⟩, ⟨y, hy, hq, hxj.ge⟩⟩
    · have hqc : q = c.val.2 := Finset.mem_singleton.1 hq
      have hcj : (c.val.1 : ℕ) = j := hxj
      have h := c.property.1
      rw [hcj, ← hqc] at h
      exact h
  · intro h
    have hj : j < wsteps τ := by
      obtain ⟨y, -, -, hy⟩ := h.2
      exact lt_of_le_of_lt hy (lt_wsteps τ y.1)
    by_cases hb : Busy P τ j q
    · obtain ⟨x, hx, hxj, hq⟩ := hb
      refine ⟨(Sum.inl x.1, x.2), ?_, hxj, hq⟩
      simp only [wprog, wlayer, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map,
        List.mem_filter]
      exact ⟨j, hj, Or.inl ⟨x, ⟨hx, by simpa using hxj⟩, rfl⟩⟩
    · let c : WCell P τ := ⟨(⟨j, hj⟩, q), h, hb⟩
      refine ⟨(Sum.inr c, CSSTower.Op.wait q), ?_, rfl, Finset.mem_singleton_self q⟩
      simp only [wprog, wlayer, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map,
        List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and]
      exact ⟨j, hj, Or.inr ⟨c, by simp [c], rfl⟩⟩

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

open scoped Classical in
/-- **The Hamiltonian model of Definition 15.2 for a scheduled circuit ordered by its
schedule.** For a circuit `D` with a schedule
`σ` of its program, the program ordered by `σ` and every step below `N ≥ 1`, any continuous
self-adjoint Hamiltonian `HB` of the bath and any continuous self-adjoint coupling `g q` of each
qubit `q` to the bath of norm at most `η`, there is a Hamiltonian model of `D` with `N` steps,
the schedule `σ`, the bath `HB`, coupling terms of norm at most `η` whose sum at every time is
the sum of the `g q` over the qubits on which a location acts during the step, and at most two
coupling terms at every location. -/
theorem exists_hamModel_sched (D : STower.Circuit Out) (σ : D.L → ℕ) (N : ℕ)
    (hσ : IsSched D.prog σ) (hs : D.prog.Pairwise fun x y => σ x.1 ≤ σ y.1)
    (hN : ∀ l, σ l < N) (hN1 : 1 ≤ N)
    (HB : ℝ → CoherentTower.Op (Cfg D.L D.Q) H) (hB : ∀ s, IsSelfAdjoint (HB s))
    (hBm : ∀ s, HB s ∈ qloc D.L H (∅ : Finset D.Q)) (hBc : Continuous HB)
    (g : D.Q → ℝ → CoherentTower.Op (Cfg D.L D.Q) H) (hg : ∀ q s, IsSelfAdjoint (g q s))
    (hgm : ∀ q s, g q s ∈ qloc D.L H {q}) (hgc : ∀ q, Continuous (g q)) {η : ℝ} (hη : 0 ≤ η)
    (hgη : ∀ q s, ‖g q s‖ ≤ η) :
    ∃ M : HamModel D H (Fintype.card D.Q - 1),
      M.steps = N ∧ M.time = σ ∧ M.HB = HB ∧
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) ∧
      (∀ l, locCount M.cloc M.steps (some l) ≤ 2) ∧
      ∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, M.hSB a (j + s) =
        ∑ q with Busy D.prog σ j q, g q (j + s) := by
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
    simp only [hSB, floor_natCast_add hs]
  have hcSA : ∀ j q t, IsSelfAdjoint (c j q t) := fun j q t => by
    simp only [c]
    split_ifs
    · exact hg q t
    · exact isSelfAdjoint_zero_op (L := D.L) (Q := D.Q)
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
  refine ⟨⟨{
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
    HB := fun s => entW D.L (HB s) 0 0
    HB_isSelfAdjoint := fun s => HamNoise.isSelfAdjoint_entW (hB s) 0
    hSB := hSB
    hSB_isSelfAdjoint := fun a t => by
      simp only [hSB]
      cases slotQubit a with
      | none => exact isSelfAdjoint_zero_op (L := D.L) (Q := D.Q)
      | some q => exact hcSA _ q t
    cloc := cloc
    cloc_some := fun j _ a l h => (HamNoise.coupling_iff (f := hSB a)).1 <| by
      obtain ⟨q, hq, x, hx, rfl, hj, hqx, hc⟩ := hcl j a l h
      refine ⟨x, hx, rfl, hj, fun s hs => ?_⟩
      rw [hSBeq j a s hs, hq, Option.elim_some, hc]
      exact qloc_mono (singleton_subset_iff.2 hqx) (hgm q _)
    cloc_none := fun j _ a h s hs => by
      rw [hSBeq j a s hs]
      cases hq : slotQubit a with
      | none => rfl
      | some q =>
        simp only [cloc, hq, Option.bind_some, dite_eq_right_iff, reduceCtorEq, imp_false] at h
        simp [c, h] },
  { k_continuousOn := fun _ _ => continuousOn_const
    HB_stepwise := HamNoise.isStepwiseContinuous_entW (.of_continuousOn hBc.continuousOn) 0
    hSB_stepwise := fun a j _ => by
      refine ⟨fun s => (slotQubit a).elim 0 fun q => c j q (j + s), ?_,
        fun s hs => hSBeq j a s hs⟩
      cases slotQubit a with
      | none => exact continuousOn_const
      | some q =>
        simp only [Option.elim_some, c]
        split_ifs
        · exact ((hgc q).comp (continuous_const.add continuous_id)).continuousOn
        · exact continuousOn_const }⟩, rfl, rfl,
    funext fun s => HamNoise.matB_one_entW (hBm s), ?_, ?_, ?_⟩
  · intro a s _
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

open scoped Classical in
/-- **The Hamiltonian model of Definition 15.2 for a circuit with its waiting steps.** For a
scheduled circuit `F`, any continuous self-adjoint Hamiltonian `HB` of the bath and any continuous
self-adjoint coupling `g q` of each qubit `q` to the bath of norm at most `η`, there is a
Hamiltonian model of the filled circuit with the schedule of the circuit, the bath `HB`, coupling
terms of norm at most `η` whose sum at every time is the sum of the `g q` over the qubits on
which a location acts during the step, and at most two coupling terms at every location. -/
theorem exists_hamModel_wfill (F : STower.Circuit Out) (τ : F.L → ℕ) (hτ : IsSched F.prog τ)
    (HB : ℝ → CoherentTower.Op (Cfg (wfill F τ).L (wfill F τ).Q) H)
    (hB : ∀ s, IsSelfAdjoint (HB s))
    (hBm : ∀ s, HB s ∈ qloc (wfill F τ).L H (∅ : Finset (wfill F τ).Q)) (hBc : Continuous HB)
    (g : (wfill F τ).Q → ℝ → CoherentTower.Op (Cfg (wfill F τ).L (wfill F τ).Q) H)
    (hg : ∀ q s, IsSelfAdjoint (g q s)) (hgm : ∀ q s, g q s ∈ qloc (wfill F τ).L H {q})
    (hgc : ∀ q, Continuous (g q)) {η : ℝ} (hη : 0 ≤ η) (hgη : ∀ q s, ‖g q s‖ ≤ η) :
    ∃ M : HamModel (wfill F τ) H (Fintype.card (wfill F τ).Q - 1),
      M.steps = wsteps τ ∧ M.time = wtime F.prog τ ∧ M.HB = HB ∧
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) ∧
      (∀ l, locCount M.cloc M.steps (some l) ≤ 2) ∧
      ∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, M.hSB a (j + s) =
        ∑ q with Busy (wfill F τ).prog (wtime F.prog τ) j q, g q (j + s) :=
  exists_hamModel_sched (wfill F τ) (wtime F.prog τ) (wsteps τ) (isSched_wprog hτ)
    (sorted_wprog F.prog τ) (wtime_lt F.prog τ) (Nat.le_add_left 1 _) HB hB hBm hBc g hg hgm hgc
    hη hgη

end QHam
