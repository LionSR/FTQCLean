/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.NoiseThresholds.HamiltonianExists

/-!
# Hamiltonian models with a given schedule

Gottesman, Definition 15.2: in a Hamiltonian model of a circuit the locations of one time step are
performed at the same time. A schedule of the locations is admissible if it respects the order of
the list, if the locations of one step act on different systems, and if the parameter of a location
depends only on the outcomes of the earlier steps. This file shows that every admissible schedule
has Hamiltonian models, with any bounded coupling at each location; `Kit.ACircuit.exists_hamModel`
is the case of one location per step.

## Main statements

* `Kit.ACircuit.exists_hamModel_of_schedule`: models with a given schedule.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308).
-/

open Matrix Finset

namespace HilbertMB

open HilbertStrip Compile QHam CoherentTower NonMarkovianModel NonMarkovianLimit

namespace Kit

namespace ACircuit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B M Out : Type}
  [Fintype B] [DecidableEq B] (C : ACircuit A n B M Out) {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Hamiltonian models with a given schedule exist** (Definition 15.2): for an admissible schedule
`time` of the locations in the steps `0, …, N - 1`, every initial value of the cells, every bounded
self-adjoint Hamiltonian `HB` of the bath and every bounded self-adjoint coupling `V i` at each
location `i`, there is a model with this schedule, the Hamiltonian `HB` of the bath and the coupling
`V i` during the step of the location `i`. It has one coupling term at each location. -/
theorem exists_hamModel_of_schedule {time : Fin (n + 2) → ℕ} {N : ℕ} (hN : ∀ i, time i < N)
    (hmono : Monotone time)
    (hdisj : ∀ i j, i ≠ j → time i = time j → Disjoint (C.blk i) (C.blk j))
    (hcausal : ∀ i (o o' : C.Rec), (∀ j, time j < time i → o j = o' j) →
      C.selAt i o = C.selAt i o')
    (blank : C.Rec) {HB : H →L[ℂ] H} (hHB : IsSelfAdjoint HB)
    {V : Fin (n + 2) → CoherentTower.Op (C.Rec × (B → Lb)) H} (hV : ∀ i, IsSelfAdjoint (V i))
    (hVm : ∀ i, V i ∈ tensAlg H (C.locAlg time blank i)) :
    ∃ Mh : C.HamModel H (n + 1), Mh.blank = blank ∧ Mh.steps = N ∧ Mh.time = time ∧
      (∀ s, Mh.HB s = HB) ∧
      (∀ i, ∀ s ∈ Set.Ico (0 : ℝ) 1, Mh.hSB i (time i + s) = V i) ∧
      (∀ η : ℝ, 0 ≤ η → (∀ i, ‖V i‖ ≤ η) → ∀ a s, ‖Mh.hSB a s‖ ≤ η) ∧
      ∀ i, locCount Mh.cloc Mh.steps (some i) ≤ 1 := by
  choose k hk hkid using fun (i : Fin (n + 2)) (p : A.P (C.prog.sh i)) =>
    exists_generator A (C.prog.sh i) p (blank i)
  let h : Fin (n + 1 + 1) → ℝ → CoherentTower.Op (C.Rec × (B → Lb)) H := fun a s =>
    if ⌊s⌋₊ = time a then V a else 0
  let cl : ℕ → Fin (n + 1 + 1) → Option (Fin (n + 2)) := fun j a =>
    if time a = j then some a else none
  have hh : ∀ (j : ℕ) a, ∀ s ∈ Set.Ico (0 : ℝ) 1, h a (j + s) = if j = time a then V a else 0 := by
    intro j a s hs
    have hfl : ⌊(j : ℝ) + s⌋₊ = j := by
      rw [Nat.floor_eq_iff (by linarith [hs.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)])]
      constructor <;> linarith [hs.1, hs.2]
    simp only [h, hfl]
  have hcl : ∀ {j a i}, cl j a = some i → a = i ∧ time i = j := by
    intro j a i hi
    simp only [cl] at hi
    split_ifs at hi with ha
    obtain rfl := Option.some.inj hi
    exact ⟨rfl, ha⟩
  refine ⟨⟨blank,
    { steps := N
      one_le_steps := (Nat.succ_le_succ (Nat.zero_le _)).trans (hN 0)
      time := time
      time_lt := hN
      time_sorted := HamNoise.pairwise_finRange_le_iff.2 fun _ _ h => hmono h
      disjoint := (HamNoise.pairwise_finRange_iff fun _ _ h e => (h e.symm).symm).2 hdisj
      causal := hcausal
      k := fun i p _ => k i p
      k_isHermitian := fun i p _ => hk i p
      k_isTerm := fun _ _ _ => trivial
      k_ideal := fun i p a x y => by
        exact (congrFun (congrFun (cellDyson_eq_cellEvol
          (continuousOn_const (c := k i p))) (a, x)) (blank i, y)).trans (hkid i p a x y)
      HB := fun _ => HB
      HB_isSelfAdjoint := fun _ => hHB
      hSB := h
      hSB_isSelfAdjoint := fun a s => ?_
      cloc := cl
      cloc_some := fun j _ a i hi => ?_
      cloc_none := fun j _ a hn s hs => ?_ },
    { k_continuousOn := fun _ _ => continuousOn_const
      HB_stepwise := fun _ _ => ⟨fun _ => HB, continuousOn_const, fun _ _ => rfl⟩
      hSB_stepwise := fun a j _ => ⟨fun _ => if j = time a then V a else 0,
        continuousOn_const, fun s hs => hh j a s hs⟩ }⟩, rfl, rfl, rfl, fun _ => rfl,
    fun i s hs => (hh (time i) i s hs).trans (ite_eq_left rfl), fun η hη0 hη a s => ?_, fun i => ?_⟩
  · simp only [h]
    split_ifs
    exacts [hV _, IsSelfAdjoint.zero _]
  · obtain ⟨rfl, rfl⟩ := hcl hi
    exact ⟨rfl, fun s hs => by
      rw [hh _ a s hs, ite_eq_left rfl]
      exact hVm a⟩
  · rw [hh j a s hs]
    refine ite_eq_right fun hj => ?_
    simp [cl, hj] at hn
  · change ‖h a s‖ ≤ η
    simp only [h]
    split_ifs
    exacts [hη _, by rwa [norm_zero]]
  · change locCount cl N (some i) ≤ 1
    refine card_le_one.2 fun x hx y hy => ?_
    obtain ⟨hx1, hx2⟩ := hcl (mem_filter.1 hx).2
    obtain ⟨hy1, hy2⟩ := hcl (mem_filter.1 hy).2
    exact Prod.ext (hx2.symm.trans hy2) (hx1.trans hy1.symm)

end ACircuit

end Kit

end HilbertMB
