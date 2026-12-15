/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.WaitFill
import FTQCLean.FT.Hamiltonian.WaitStab
import FTQCLean.FT.Noise.Amplitude
import Mathlib.Data.Finset.Sum

/-!
# Waits before the first location of a qubit

In the Hamiltonian model of Definition 15.2 every qubit of the computer is coupled to the bath
at every time. The scheduled circuits of `FTQCLean.FT.Hamiltonian.WaitFill` have a location on a
qubit only from the step of its first location to that of its last one (`QHam.Alive`), so the
coupling of a qubit before its first location, typically its preparation, has no location to
belong to.

This file adds these locations. For a program `P` with a schedule `τ` and a set `T` of excluded
qubits, a *prewait* is a plain wait on a qubit `q ∉ T` at a step `j` before every location acting
on `q` (`QHam.Fresh`); a qubit on which no location acts carries a prewait at every step. The
circuit `QHam.pfill D σ T` has the locations of `D` and the prewaits, step after step, the
prewaits of a step first; its readout ignores the cells of the prewaits.

A fault at a prewait acts on a qubit that the next location on it prepares, and the preparation
absorbs it. The book (p. 312, L15808) lets a qubit prepared late wait error-free from the start;
here these waits are coupled to the bath like any other location. The record distribution, the
spacetime stabilizers and the Gram form of Lemma 15.7 of `D` carry over to `QHam.pfill` with
every fault path of the prewaits declared good (`FTQCSkel.FT.Hamiltonian.PreRecord`,
`FTQCSkel.FT.Hamiltonian.PreStab`).

The coupling after the last location of a qubit, typically a measurement, is not added: the bath
could then read the outcome of the measurement (see the docstring of `QHam.HamSimulatesPre`).

## Main definitions

* `QHam.Fresh`, `QHam.Done`: no location on the qubit up to the step; every location on the
  qubit before the step.
* `QHam.PCell`, `QHam.pprog`, `QHam.pfill`: the prewaits and the circuit with them.
* `QHam.preW`: a weight on the fault paths of `QHam.pfill` grouped by the fault path of `D`.

## Main statements

* `QHam.pprog_nodup`, `QHam.isSched_pprog`, `QHam.sorted_pprog`: the program is a scheduled
  program ordered by its time steps.
* `QHam.prepFirstH_pfill`: its locations act on prepared qubits if those of `D` do.
* `QHam.regRec_pfill`: the register of the cells of `D` is the register of `D`.
* `QHam.isLocallyBounded_preW`: grouping keeps local bounds at the locations of `D`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 (p. 309), Lemma 15.7 (p. 312).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower

section Prog

variable {L Q : Type} [DecidableEq Q]

/-- **The qubit `q` is fresh at the step `j`**: every location acting on `q` is at a later
step. A qubit on which no location acts is fresh at every step. -/
def Fresh (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (j : ℕ) (q : Q) : Prop :=
  ∀ x ∈ P, q ∈ opSupp x.2 → j < τ x.1

/-- **The qubit `q` is done at the step `j`**: some location acts on `q`, and all of them are at
earlier steps. -/
def Done (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (j : ℕ) (q : Q) : Prop :=
  (∃ x ∈ P, q ∈ opSupp x.2) ∧ ∀ x ∈ P, q ∈ opSupp x.2 → τ x.1 < j

variable [Fintype L]

/-- **The prewait cells** of a scheduled program: the steps `j` of the schedule and the qubits
`q ∉ T` such that `q` is fresh at `j`. -/
abbrev PCell (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (T : Set Q) : Type :=
  {c : Fin (wsteps τ) × Q // c.2 ∉ T ∧ Fresh P τ c.1 c.2}

/-- The time step of a location of the program with its prewaits. -/
def ptime (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (T : Set Q) : L ⊕ PCell P τ T → ℕ :=
  Sum.elim τ fun c => (c.val.1 : ℕ)

@[simp]
theorem ptime_inl (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (T : Set Q) (l : L) :
    ptime P τ T (Sum.inl l) = τ l := rfl

theorem ptime_lt (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (T : Set Q) (x : L ⊕ PCell P τ T) :
    ptime P τ T x < wsteps τ := by
  rcases x with l | c
  · exact lt_wsteps τ l
  · exact c.val.1.isLt

variable [Fintype Q]

open scoped Classical in
noncomputable instance PCell.instFintype (P : List (L × CSSTower.Op Q)) (τ : L → ℕ)
    (T : Set Q) : Fintype (PCell P τ T) :=
  Subtype.fintype _

/-- The prewaits of the step `j`. -/
noncomputable def pwaits (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (T : Set Q) (j : ℕ) :
    List ((L ⊕ PCell P τ T) × CSSTower.Op Q) :=
  ((univ : Finset (PCell P τ T)).toList.filter fun c => (c.val.1 : ℕ) = j).map
    fun c => (Sum.inr c, CSSTower.Op.wait c.val.2)

/-- The locations of the step `j` of the program with its prewaits: the prewaits of the step,
then the locations of the program at the step. -/
noncomputable def player (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (T : Set Q) (j : ℕ) :
    List ((L ⊕ PCell P τ T) × CSSTower.Op Q) :=
  pwaits P τ T j ++ (P.filter fun x => τ x.1 = j).map fun x => (Sum.inl x.1, x.2)

/-- **The program with its prewaits**, step after step. -/
noncomputable def pprog (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (T : Set Q) :
    List ((L ⊕ PCell P τ T) × CSSTower.Op Q) :=
  (List.range (wsteps τ)).flatMap (player P τ T)

/-- The locations of the step `j` of the program with its prewaits. -/
theorem mem_player {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} {T : Set Q} {j : ℕ}
    {e : (L ⊕ PCell P τ T) × CSSTower.Op Q} :
    e ∈ player P τ T j ↔ (∃ c : PCell P τ T, (c.val.1 : ℕ) = j ∧
      e = (Sum.inr c, CSSTower.Op.wait c.val.2)) ∨
      ∃ y ∈ P, τ y.1 = j ∧ e = (Sum.inl y.1, y.2) := by
  simp only [player, pwaits, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨c, hc, rfl⟩ | ⟨y, ⟨hy, hj⟩, rfl⟩)
    · exact Or.inl ⟨c, hc, rfl⟩
    · exact Or.inr ⟨y, hy, hj, rfl⟩
  · rintro (⟨c, hc, rfl⟩ | ⟨y, hy, hj, rfl⟩)
    · exact Or.inl ⟨c, hc, rfl⟩
    · exact Or.inr ⟨y, ⟨hy, hj⟩, rfl⟩

/-- The locations of the step `j` have the time step `j`. -/
theorem ptime_of_mem_player {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} {T : Set Q} {j : ℕ}
    {e : (L ⊕ PCell P τ T) × CSSTower.Op Q} (he : e ∈ player P τ T j) : ptime P τ T e.1 = j := by
  rcases mem_player.mp he with ⟨c, hc, rfl⟩ | ⟨y, -, hj, rfl⟩
  · exact hc
  · exact hj

/-- The locations of the program with its prewaits: those of the program and a prewait on every
prewait cell. -/
theorem mem_pprog {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} {T : Set Q}
    {e : (L ⊕ PCell P τ T) × CSSTower.Op Q} :
    e ∈ pprog P τ T ↔ (∃ y ∈ P, e = (Sum.inl y.1, y.2)) ∨
      ∃ c : PCell P τ T, e = (Sum.inr c, CSSTower.Op.wait c.val.2) := by
  simp only [pprog, List.mem_flatMap, List.mem_range, mem_player]
  constructor
  · rintro ⟨j, -, ⟨c, -, rfl⟩ | ⟨y, hy, -, rfl⟩⟩
    · exact Or.inr ⟨c, rfl⟩
    · exact Or.inl ⟨y, hy, rfl⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨c, rfl⟩)
    · exact ⟨τ y.1, lt_wsteps τ y.1, Or.inr ⟨y, hy, rfl, rfl⟩⟩
    · exact ⟨c.val.1, c.val.1.isLt, Or.inl ⟨c, rfl, rfl⟩⟩

/-- The locations of the program with its prewaits have distinct labels. -/
theorem pprog_nodup (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (T : Set Q)
    (hP : (P.map Prod.fst).Nodup) : ((pprog P τ T).map Prod.fst).Nodup := by
  rw [pprog, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · simp only [player, pwaits, List.map_append, List.map_map]
    refine List.Nodup.append ?_ ?_ ?_
    · exact ((Finset.nodup_toList _).filter _).map (fun _ _ h => Sum.inr_injective h)
    · have h : ((P.filter fun x => decide (τ x.1 = j)).map Prod.fst).Nodup :=
        hP.sublist (List.filter_sublist.map _)
      simpa [List.map_map, Function.comp_def] using h.map Sum.inl_injective
    · simp [List.disjoint_left]
  · refine List.pairwise_lt_range.imp fun {i j} hij => ?_
    rw [Function.onFun, List.disjoint_left]
    intro x hx hx'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e', he', hee⟩ := List.mem_map.mp hx'
    have h1 := ptime_of_mem_player he
    have h2 := ptime_of_mem_player he'
    rw [hee] at h2
    omega

/-- Every label of the program with its prewaits is the label of a location. -/
theorem pprog_complete (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (T : Set Q)
    (hP : ∀ l : L, l ∈ P.map Prod.fst) (x : L ⊕ PCell P τ T) :
    x ∈ (pprog P τ T).map Prod.fst := by
  rcases x with l | c
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (hP l)
    exact List.mem_map.mpr ⟨_, mem_pprog.mpr (Or.inl ⟨y, hy, rfl⟩), rfl⟩
  · exact List.mem_map.mpr ⟨_, mem_pprog.mpr (Or.inr ⟨c, rfl⟩), rfl⟩

/-- The program with its prewaits is ordered by the time steps. -/
theorem sorted_pprog (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (T : Set Q) :
    (pprog P τ T).Pairwise fun x y => ptime P τ T x.1 ≤ ptime P τ T y.1 := by
  rw [pprog, List.pairwise_flatMap]
  refine ⟨fun j _ => List.pairwise_of_forall_mem_list fun x hx y hy => ?_, ?_⟩
  · rw [ptime_of_mem_player hx, ptime_of_mem_player hy]
  · refine List.pairwise_lt_range.imp fun {i j} hij x hx y hy => ?_
    rw [ptime_of_mem_player hx, ptime_of_mem_player hy]
    exact hij.le

/-- The locations of one step of the program with its prewaits act on disjoint sets of qubits:
a prewait acts on a qubit that is fresh at its step. -/
theorem pairwise_disjoint_player {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} (hτ : IsSched P τ)
    (T : Set Q) (j : ℕ) :
    (player P τ T j).Pairwise fun x y => Disjoint (opSupp x.2) (opSupp y.2) := by
  rw [player, pwaits, List.pairwise_append, List.pairwise_map, List.pairwise_map]
  refine ⟨?_, ?_, ?_⟩
  · refine ((Finset.nodup_toList _).filter _).imp_of_mem fun {c c'} hc hc' hne => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hc hc'
    simp only [opSupp, Finset.disjoint_singleton]
    intro hq
    exact hne (Subtype.ext (Prod.ext (Fin.ext (hc.2.trans hc'.2.symm)) hq))
  · refine (hτ.sublist List.filter_sublist).imp_of_mem fun {x y} hx hy h => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    by_contra hd
    have := h hd
    omega
  · intro x hx y hy
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
    simp only [List.mem_filter, decide_eq_true_eq] at hc hy'
    simp only [opSupp, Finset.disjoint_singleton_left]
    intro hq
    have := c.property.2 y' hy'.1 hq
    omega

/-- **The time steps of the program with its prewaits are a schedule.** -/
theorem isSched_pprog {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} (hτ : IsSched P τ)
    (T : Set Q) : IsSched (pprog P τ T) (ptime P τ T) := by
  rw [IsSched, pprog, List.pairwise_flatMap]
  refine ⟨fun j _ => (pairwise_disjoint_player hτ T j).imp fun h h' => absurd h h', ?_⟩
  refine List.pairwise_lt_range.imp fun {i j} hij x hx y hy _ => ?_
  rw [ptime_of_mem_player hx, ptime_of_mem_player hy]
  exact hij

/-- **The program with its prewaits acts on prepared qubits** if the program does and is
scheduled: the prewaits are plain waits. -/
theorem prepFirstH_pprog {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} (hτ : IsSched P τ)
    {g : L → Bool} {S : Set Q} (hP : PrepFirstH g S P) (T : Set Q) :
    PrepFirstH (Sum.elim g fun _ => false) S (pprog P τ T) := by
  rw [prepFirstH_iff] at hP ⊢
  intro A x B hW q hq
  have hx : x ∈ pprog P τ T := hW ▸ List.mem_append_right _ List.mem_cons_self
  rcases mem_pprog.mp hx with ⟨y, hy, rfl⟩ | ⟨c, rfl⟩
  · obtain ⟨A', B', hP'⟩ := List.append_of_mem hy
    have hq' : Needs g y q := hq
    rcases hP A' y B' hP' q hq' with h | ⟨z, hz, hzq⟩
    · exact Or.inl h
    · right
      have hzP : z ∈ P := hP' ▸ List.mem_append_left _ hz
      have hlt : τ z.1 < τ y.1 := by
        have h := (List.pairwise_append.mp (hP' ▸ hτ)).2.2 z hz y List.mem_cons_self
        refine h (Finset.not_disjoint_iff.mpr ⟨q, ?_, mem_opSupp_of_needs hq'⟩)
        rw [hzq]
        exact Finset.mem_singleton_self q
      refine ⟨(Sum.inl z.1, z.2), ?_, hzq⟩
      have hzW : (Sum.inl z.1, z.2) ∈ pprog P τ T := mem_pprog.mpr (Or.inl ⟨z, hzP, rfl⟩)
      rw [hW] at hzW
      rcases List.mem_append.mp hzW with h | h
      · exact h
      · have hs := sorted_pprog P τ T
        rw [hW] at hs
        have h2 := (List.pairwise_append.mp hs).2.1
        rw [List.pairwise_cons] at h2
        rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg (fun e => ptime P τ T e.1) h) (by
            simp only [ptime_inl]; omega)
        · have := h2.1 _ h
          simp only [ptime_inl] at this
          omega
  · exact absurd hq.1 (by simp)

end Prog

section Circuit

variable {Out : Type}

/-- **The circuit with its prewaits**: the qubits of `D`, the locations of `D` and a plain wait
on every prewait cell of the schedule `σ` outside `T`, in the order of the time steps; the
readout ignores the cells of the prewaits. -/
noncomputable def pfill (D : STower.Circuit Out) (σ : D.L → ℕ) (T : Set D.Q) :
    STower.Circuit Out where
  Q := D.Q
  L := D.L ⊕ PCell D.prog σ T
  prog := pprog D.prog σ T
  nodup := pprog_nodup D.prog σ T D.nodup
  complete := pprog_complete D.prog σ T D.complete
  basis := Sum.elim D.basis fun _ => false
  readout := fun r => D.readout fun l => r (Sum.inl l)
  had := Sum.elim D.had fun _ => false
  ph := Sum.elim D.ph fun _ => false
  dg := Sum.elim D.dg fun _ => false

theorem pfill_prog (D : STower.Circuit Out) (σ : D.L → ℕ) (T : Set D.Q) :
    (pfill D σ T).prog = pprog D.prog σ T := rfl

/-- The gates of the circuit with its prewaits: those of `D`; a prewait is a plain wait. -/
theorem gates_pfill (D : STower.Circuit Out) (σ : D.L → ℕ) (T : Set D.Q) :
    (pfill D σ T).gates = Sum.elim D.gates fun _ => false := by
  funext x
  rcases x with l | c <;> rfl

/-- **The locations of the circuit with its prewaits act on prepared qubits** if those of `D`
do. -/
theorem prepFirstH_pfill (D : STower.Circuit Out) (σ : D.L → ℕ) (T : Set D.Q)
    (hσ : IsSched D.prog σ) {S : Set D.Q} (hD : PrepFirstH D.gates S D.prog) :
    PrepFirstH (pfill D σ T).gates S (pfill D σ T).prog := by
  rw [gates_pfill]
  exact prepFirstH_pprog hσ hD T

/-- **The register of the circuit with its prewaits**, at the cells of `D`, is the register of
`D`. -/
theorem regRec_pfill (D : STower.Circuit Out) (σ : D.L → ℕ) (T : Set D.Q)
    (s : (pfill D σ T).L → Bool) (l : D.L) :
    regRec (pfill D σ T).prog s (Sum.inl l) = regRec D.prog (fun l => s (Sum.inl l)) l := by
  by_cases hm : ∃ y ∈ D.prog, y.1 = l ∧ ∃ q, y.2 = Op.meas q
  · obtain ⟨y, hy, rfl, hq⟩ := hm
    have e1 : regRec (pfill D σ T).prog s (Sum.inl y.1) = s (Sum.inl y.1) :=
      foldl_qupd_of_exists s _ (pprog D.prog σ T) 0
        ⟨(Sum.inl y.1, y.2), mem_pprog.mpr (Or.inl ⟨y, hy, rfl⟩), rfl, hq⟩
    have e2 : regRec D.prog (fun l => s (Sum.inl l)) y.1 = s (Sum.inl y.1) :=
      foldl_qupd_of_exists (fun l => s (Sum.inl l)) _ D.prog 0 ⟨y, hy, rfl, hq⟩
    rw [e1, e2]
  · push Not at hm
    have e2 : regRec D.prog (fun l => s (Sum.inl l)) l = false :=
      foldl_qupd_of_forall (fun l => s (Sum.inl l)) l D.prog 0 hm
    have e1 : regRec (pfill D σ T).prog s (Sum.inl l) = false := by
      refine foldl_qupd_of_forall s _ (pprog D.prog σ T) 0 fun x hx hxl q hq => ?_
      rcases mem_pprog.mp hx with ⟨y, hy, rfl⟩ | ⟨c, rfl⟩
      · exact hm y hy (Sum.inl.inj hxl) q hq
      · exact Sum.inr_ne_inl hxl
    rw [e1, e2]

end Circuit

section Weights

variable {L C E : Type*} [Fintype L] [Fintype C] [DecidableEq L] [DecidableEq C]

/-- **The fault paths of the circuit with its prewaits grouped by their fault path in the
circuit**: the sum of a weight over the fault paths `Φ` with `Φ.toLeft = Φ₀`. -/
def preW [AddCommMonoid E] (W : Finset (L ⊕ C) → E) (Φ₀ : Finset L) : E :=
  ∑ Φ with Φ.toLeft = Φ₀, W Φ

omit [DecidableEq C] in
/-- A sum of the grouped weight over a property of the fault paths of the circuit is the sum of
the weight over the fault paths whose part in the circuit has the property. -/
theorem sum_preW [AddCommMonoid E] (W : Finset (L ⊕ C) → E) (p : Finset L → Prop)
    [DecidablePred p] :
    ∑ Φ₀ with p Φ₀, preW W Φ₀ = ∑ Φ with p Φ.toLeft, W Φ := by
  rw [sum_filter, sum_filter, ← sum_fiberwise univ Finset.toLeft
    (fun Φ => if p Φ.toLeft then W Φ else 0)]
  refine sum_congr rfl fun Φ₀ _ => ?_
  rw [preW]
  split_ifs with h
  · exact sum_congr rfl fun Φ hΦ => by simp [(mem_filter.mp hΦ).2, h]
  · exact (sum_eq_zero fun Φ hΦ => by simp [(mem_filter.mp hΦ).2, h]).symm

/-- **Grouping keeps local bounds at the locations of the circuit**: if a weight on the fault
paths of the circuit with its prewaits is locally bounded with the rates `ρ`, the grouped
weight is locally bounded with the rates of the locations of the circuit; no bound at the
prewaits is needed. -/
theorem isLocallyBounded_preW [SeminormedAddCommGroup E] {W : Finset (L ⊕ C) → E}
    {ρ : L ⊕ C → ℝ} (hW : IsLocallyBounded W ρ) :
    IsLocallyBounded (preW W) fun l => ρ (Sum.inl l) := by
  intro S
  rw [sum_preW W (S ⊆ ·)]
  have e : ∑ Φ with S ⊆ Φ.toLeft, W Φ = ∑ Φ with S.map .inl ⊆ Φ, W Φ := by
    rw [sum_filter, sum_filter]
    exact sum_congr rfl fun Φ _ => if_congr map_inl_subset_iff_subset_toLeft.symm rfl rfl
  rw [e]
  exact (hW _).trans_eq (prod_map S _ ρ)

end Weights

end QHam
