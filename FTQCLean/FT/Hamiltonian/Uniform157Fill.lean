/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157PauliB

/-!
# Lemma 15.7: the ideal run of the simulation with waits

The simulation with waits (`QHam.ftW`) is the Steane simulation with its locations sorted by
time and a wait at every idle qubit. Its ideal run is the ideal run of the simulation at the
configurations whose wait cells are `0` (`QHam.runC_ftW`), so a Pauli frame that fixes the
ideal run of the simulation fixes that of the simulation with waits (`QHam.act_runC_ftW`).
The gadgets are then studied in the program of the simulation, block after block.

## Main statements

* `QHam.skprod_sumElim`, `QHam.skprod_sumElim_eq_zero`: the Kraus operator of a branch of a
  program with plain waits is that of the program without them if no wait cell is `1`, and `0`
  otherwise; `QHam.skprod_wfill`, the same for the circuit with its waiting steps.
* `QHam.runC_ftW`, `QHam.act_runC_ftW`: the statements for the simulation with waits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755); Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

section Waits

variable {L C Q : Type} [Fintype Q] [DecidableEq Q]

/-- The location of a program with waits that is a location of the program without them: a
location labelled by `Sum.inl l` is the location `l`, a wait labelled by `Sum.inr c` is none. -/
def leftLoc (x : (L ⊕ C) × Op Q) : Option (L × Op Q) :=
  Sum.elim (fun l => some (l, x.2)) (fun _ => none) x.1

/-- **The plain waits of a branch with the value `0` act as the identity**: the Kraus operator
of a branch of a program whose locations labelled by `Sum.inr` are plain waits is that of the
program without the waits, when the waits have the value `0`. -/
theorem skprod_sumElim (β had ph dg : L → Bool) (m : L ⊕ C → Bool)
    (hm : ∀ c, m (Sum.inr c) = false) :
    ∀ P : List ((L ⊕ C) × Op Q), (∀ x ∈ P, ∀ c, x.1 = Sum.inr c → ∃ q, x.2 = Op.wait q) →
      skprod (Sum.elim β fun _ => false) (Sum.elim had fun _ => false)
          (Sum.elim ph fun _ => false) (Sum.elim dg fun _ => false) 0 P m =
        skprod β had ph dg 0 (P.filterMap leftLoc) fun l => m (Sum.inl l) := by
  intro P
  induction P using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton P x ih =>
    intro hP
    have ih' := ih fun y hy => hP y (List.mem_append_left _ hy)
    obtain ⟨l | c, op⟩ := x
    · rw [List.filterMap_append, skprod_snoc, ih',
        List.filterMap_cons_some (by rfl), List.filterMap_nil, skprod_snoc]
      rfl
    · obtain ⟨q, rfl⟩ := hP _ (List.mem_append_right _ List.mem_cons_self) c rfl
      rw [List.filterMap_append, skprod_snoc, ih', List.filterMap_cons_none (by rfl),
        List.filterMap_nil, List.append_nil]
      have h := congrFun (skraus_wait false false false false q) false
      simp only [Sum.elim_inr, Pi.zero_apply, hm c, h, Bool.false_eq_true, ↓reduceIte,
        Matrix.one_mul]

/-- **A plain wait with the value `1` kills the branch**: the Kraus operator of a branch of a
program with a plain wait whose cell has the value `1` is `0`. -/
theorem skprod_sumElim_eq_zero (β had ph dg : L → Bool) (m : L ⊕ C → Bool)
    {P : List ((L ⊕ C) × Op Q)} {c : C} {q : Q} (hx : (Sum.inr c, Op.wait q) ∈ P)
    (hc : m (Sum.inr c) = true) :
    skprod (Sum.elim β fun _ => false) (Sum.elim had fun _ => false)
        (Sum.elim ph fun _ => false) (Sum.elim dg fun _ => false) 0 P m = 0 := by
  rw [skprod_eq_prod]
  refine List.prod_eq_zero (List.mem_reverse.mpr (List.mem_map.mpr ⟨_, hx, ?_⟩))
  have h := congrFun (skraus_wait false false false false q) true
  simpa [hc] using h

end Waits

section Fill

variable {L Q : Type} [Fintype L] [Fintype Q] [DecidableEq Q]

/-- The locations of the filled program that are locations of the program are the program
sorted by the schedule. -/
theorem filterMap_wprog (P : List (L × Op Q)) (τ : L → ℕ) :
    (wprog P τ).filterMap leftLoc = sortP τ (wsteps τ) P := by
  rw [wprog, sortP, List.filterMap_flatMap]
  refine List.flatMap_congr fun j _ => ?_
  have e : ∀ l : List (WCell P τ), l.filterMap
      (leftLoc ∘ fun c => ((Sum.inr c : L ⊕ WCell P τ), Op.wait c.val.2)) = [] :=
    fun _ => List.filterMap_eq_nil_iff.mpr fun _ _ => rfl
  rw [wlayer, List.filterMap_append, List.filterMap_map, List.filterMap_map, e, List.append_nil]
  exact List.filterMap_some

end Fill

variable {Out : Type}

/-- The ideal run of a circuit is the column of the ideal Kraus operator of the branch. -/
theorem runC_idealM_prog (D : STower.Circuit Out) (p : Cfg D.L D.Q) :
    runC D.prog (idealM D) p = kcol D.basis D.had D.ph D.dg 0 D.prog p.1 p.2 := by
  rw [runC_idealM_apply D D.prog D.nodup (fun _ h => h) p]
  exact ite_eq_left fun l hl => absurd (D.complete l) hl

/-- **The Kraus operator of a branch of the filled circuit** is that of the circuit if the waits
have the value `0`, and `0` otherwise. -/
theorem skprod_wfill (F : STower.Circuit Out) (τ : F.L → ℕ) (hτ : IsSched F.prog τ)
    (m : (wfill F τ).L → Bool) :
    skprod (wfill F τ).basis (wfill F τ).had (wfill F τ).ph (wfill F τ).dg 0 (wfill F τ).prog m =
      if ∀ c, m (Sum.inr c) = false then
        skprod F.basis F.had F.ph F.dg 0 F.prog fun l => m (Sum.inl l)
      else 0 := by
  split_ifs with h
  · refine (skprod_sumElim F.basis F.had F.ph F.dg m h _ fun x hx c hc => ?_).trans ?_
    · rcases mem_wprog.mp hx with ⟨y, -, rfl⟩ | ⟨c', rfl⟩
      · exact absurd hc Sum.inl_ne_inr
      · exact ⟨_, rfl⟩
    · exact (congrArg (fun P => skprod F.basis F.had F.ph F.dg 0 P fun l => m (Sum.inl l))
        (filterMap_wprog F.prog τ)).trans
          (skprod_sortP _ _ _ _ _ _ hτ (fun y _ => lt_wsteps _ y.1) _)
  · push Not at h
    obtain ⟨c, hc⟩ := h
    exact skprod_sumElim_eq_zero F.basis F.had F.ph F.dg m
      (mem_wprog.mpr (Or.inr ⟨c, rfl⟩)) (by simpa using hc)

-- The ideal run does not use that the locations of `E` act on prepared qubits.
set_option linter.unusedVariables false in
/-- **The ideal run of the simulation with waits** is the ideal run of the simulation at the
configurations whose wait cells are `0`, and `0` elsewhere. -/
theorem runC_ftW (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    runC (ftW E σ).prog (idealM (ftW E σ)) p =
      if ∀ c : WCell (sft E.fixC).prog (sftTime E.fixC σ), p.1 (Sum.inr c) = false then
        runC (sft E.fixC).prog (idealM (sft E.fixC)) (fun l => p.1 (Sum.inl l), p.2)
      else 0 := by
  rw [runC_idealM_prog, runC_idealM_prog]
  simp only [kcol]
  rw [skprod_wfill _ _ (isSched_sftTime E.fixC σ (isSched_fixC hσ))]
  split_ifs <;> rfl

/-- **A frame that fixes the ideal run of the simulation fixes that of the simulation with
waits**, with no flip and no phase on the wait cells. -/
theorem act_runC_ftW (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ)
    (U : PFrame (sft E.fixC).L (sft E.fixC).Q)
    (hU : U.act (runC (sft E.fixC).prog (idealM (sft E.fixC))) =
      runC (sft E.fixC).prog (idealM (sft E.fixC))) :
    (⟨Sum.elim U.flip fun _ => false, Sum.elim U.cph fun _ _ => 1, U.pauli⟩ :
        PFrame (ftW E σ).L (ftW E σ).Q).act (runC (ftW E σ).prog (idealM (ftW E σ))) =
      runC (ftW E σ).prog (idealM (ftW E σ)) := by
  set U' : PFrame (ftW E σ).L (ftW E σ).Q :=
    ⟨Sum.elim U.flip fun _ => false, Sum.elim U.cph fun _ _ => 1, U.pauli⟩
  funext p
  obtain ⟨s, x⟩ := p
  have key := runC_ftW E σ hE hσ
  have hfl : ∀ c, (s + U'.flip) (Sum.inr c) = s (Sum.inr c) := fun c => QCoh.bool_add_false _
  by_cases h : ∀ c : WCell (sft E.fixC).prog (sftTime E.fixC σ), s (Sum.inr c) = false
  · have hph : U'.ph s = U.ph fun l => s (Sum.inl l) := by
      refine (Fintype.prod_sum_type fun l => U'.cph l (s l)).trans ?_
      simp [U', PFrame.ph]
    simp only [PFrame.act, key, hfl, h, hph, implies_true, ↓reduceIte]
    rw [← congrFun hU (fun l => s (Sum.inl l), x)]
    rfl
  · simp only [PFrame.act, key, hfl, h, ↓reduceIte, Matrix.mulVec, dotProduct, mul_zero,
      Finset.sum_const_zero]

end QHam
