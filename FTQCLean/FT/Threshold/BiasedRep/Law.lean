/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedRep.Simulate
import FTQCLean.FT.Threshold.Fibonacci.Track
import Mathlib.Data.List.TakeWhile

/-!
# The outcome of the encoded circuit

With any faults the outcome distribution of the encoded circuit (`BiasedRep.enc`) is that of the
circuit `D` with the faults `BiasedRep.logFault` (`BiasedRep.lawOf_outcome_enc`), when the choices
of `D` read earlier records and do not depend on the tape. The fixed choices of the simulation are
those of the run of the encoded circuit without tape (`BiasedRep.choiceD`): the decoded record of
this run is the record of `D` with the faults `BiasedRep.logFault`, so these are the choices of `D`
with these faults, and `D` makes them with every tape. The fresh bits of the simulated circuit are
uniform, since the tape of the gadget of a location enters its own fresh bit by addition and not the
fresh bits of the locations before it.

## Main definitions

* `BiasedRep.choiceE`, `BiasedRep.choiceD`: the fixed choices.

## Main statements

* `BiasedRep.outcome_enc`, `BiasedRep.lawOf_outcome_enc`.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section IV; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Definition 14.2, Section 15.5.
-/

open Finset

namespace BiasedRep

open CSSTower (Op PF Fault PSt SelectCircuit Select Choice lawOf)

variable {Out : Type} {D : SelectCircuit Out} {t u : ℕ}

/-! ### The choices -/

/-- **The choices of the encoded circuit** with the faults `F` and without tape. -/
noncomputable def choiceE (F : D.L × Lab t u → Fault) : Choice (Qb D.Q t) (D.L × Lab t u) :=
  (enc D t u).choicesOn ((enc D t u).record F 0)

/-- **The choices of `D`** on the decoded record of the encoded circuit without tape. -/
noncomputable def choiceD (F : D.L × Lab t u → Fault) : Choice D.Q D.L :=
  D.choicesOn (decRec D ((enc D t u).record F 0))

theorem choiceE_encSel (hD : D.ChecksBefore) (F : D.L × Lab t u → Fault) :
    ∀ x ∈ D.prog, ∀ g ∈ D.sel x.1, choiceE F (encSel D t u x.1 g) = choiceD F g :=
  fun _ hx _ hg => choice_encSel hD hx hg _

/-- **The outcome of the encoded circuit is an outcome of `D`** with the faults
`BiasedRep.logFault`. -/
theorem outcome_enc (hD : D.ChecksBefore) (hT : D.TapeFree) (F : D.L × Lab t u → Fault)
    (ch : D.L × Bool → Bool) (ω : D.L × Lab t u → Bool) :
    (enc D t u).outcome F ω =
      D.outcome (logFault (choiceD F) F ch) (logTape (choiceD F) (choiceE F) F ch ω) := by
  set c := choiceD F with hcdef
  set G := logFault c F ch
  set τ := logTape c (choiceE F) F ch
  have hc := choiceE_encSel hD F
  have h0 : (enc D t u).recordWith (choiceE F) F 0 = (enc D t u).record F 0 := by
    unfold SelectCircuit.recordWith SelectCircuit.record
    exact congrArg _ ((enc D t u).run_eq_runWith checksBefore_enc F 0).symm
  have h1 : D.recordWith c G (τ 0) = decRec D ((enc D t u).record F 0) := by
    refine (recordWith_tests hc F ch 0).symm.trans
      ((congrArg (fun r => D.recordWith c (tests D r) 0) h0).trans ?_)
    unfold SelectCircuit.recordWith decRec SelectCircuit.record
    exact congrArg _ (D.run_eq_runWith hD _ 0).symm
  have h2 : D.record G (τ 0) = decRec D ((enc D t u).record F 0) := by
    rw [← h1]
    unfold SelectCircuit.recordWith SelectCircuit.record
    exact congrArg _ (D.run_eq_runWith_of_choice hD c G (τ 0) fun x _ g _ => by rw [h1]; rfl)
  have h3 : ∀ ω, ∀ x ∈ D.prog, ∀ g ∈ D.sel x.1, g.choice (D.record G (τ ω)) = c g := by
    intro ω x hx g hg
    rw [hT G (τ ω) x hx g hg, ← hT G (τ 0) x hx g hg, h2]
    rfl
  have h4 : D.recordWith c (tests D ((enc D t u).recordWith (choiceE F) F ω)) 0 =
      D.record G (τ ω) := by
    rw [recordWith_tests hc F ch ω]
    unfold SelectCircuit.recordWith
    rw [← D.runWith_congr (h3 ω) G (τ ω)]
    exact congrArg _ (D.run_eq_runWith hD G (τ ω)).symm
  have h5 : decRec D ((enc D t u).recordWith (choiceE F) F ω) = D.record G (τ ω) := by
    rw [← h4]
    exact congrArg D.recOf (D.run_eq_runWith_of_choice hD c
      (tests D ((enc D t u).recordWith (choiceE F) F ω)) 0 fun x hx g hg =>
        (congrArg g.choice h4).trans (h3 ω x hx g hg))
  have h6 : (enc D t u).run F ω = (enc D t u).runWith (choiceE F) F ω := by
    refine (enc D t u).run_eq_runWith_of_choice checksBefore_enc _ F ω fun y hy g hg => ?_
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy
    cases a with
    | close =>
      rcases List.mem_cons.mp hg with rfl | hg
      · exact Subsingleton.elim (α := Fin 1) _ _
      · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
        rw [hc x hx g' hg']
        refine (choice_encSel hD hx hg' _).trans ?_
        rw [h5]
        exact h3 ω x hx g' hg'
    | _ => exact absurd hg List.not_mem_nil
  change D.readout (decRec D ((enc D t u).recOf ((enc D t u).run F ω))) = _
  rw [h6]
  exact congrArg D.readout h5

/-! ### The fresh bits are uniform -/

/-- The run of the encoded circuit reads the tape of its gadgets. -/
theorem encRun_congr {c : Choice (Qb D.Q t) (D.L × Lab t u)} {F : D.L × Lab t u → Fault}
    {ω ω' : D.L × Lab t u → Bool} {pre : List (D.L × Op D.Q)}
    (h : ∀ x ∈ pre, ∀ a, ω (x.1, a) = ω' (x.1, a)) : encRun c F ω pre = encRun c F ω' pre := by
  refine List.foldl_ext _ _ _ fun st y hy => ?_
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
  have h1 : ω y.1 = ω' y.1 := by
    have := h x hx y.1.2
    rwa [← (fst_gad (List.mem_map_of_mem hy) : y.1.1 = x.1)] at this
  unfold SelectCircuit.stepWith SelectCircuit.stepPair
  rw [h1]

/-- The label of a gadget whose tape is the fresh bit of the location. -/
def tapeLab (b : Bool) {Q : Type} : Op Q → Lab t u
  | .prep _ => if b then .fresh false 0 else .anc false 0
  | .meas _ => if b then .fresh false 0 else .anc true 0
  | _ => .fresh false 0

variable (D t u) in
/-- The shift of the tape of a gadget. -/
noncomputable def tapeShift (l : D.L) (y : D.L × Lab t u) : Bool :=
  decide (y = (l, tapeLab (D.basis l) (D.opAt l)))

theorem gadTape_shift (l : D.L) (ω : D.L × Lab t u → Bool) (x z : Bool) :
    gadTape l (D.basis l) (D.opAt l) (ω + tapeShift D t u l) x z =
      gadTape l (D.basis l) (D.opAt l) ω x z + 1 := by
  have key : ∀ {n : ℕ} (f : Fin (n + 1) → Lab t u), Function.Injective f →
      tapeLab (D.basis l) (D.opAt l) = f 0 →
        ∑ i, (ω + tapeShift D t u l) (l, f i) = ∑ i, ω (l, f i) + 1 := by
    intro n f hf h0
    simp only [Pi.add_apply]
    rw [sum_add_distrib]
    congr 1
    rw [sum_eq_single 0]
    · rw [tapeShift, h0]
      simp
      rfl
    · intro i _ hi
      rw [tapeShift, h0]
      simp only [Prod.mk.injEq, true_and, hf.eq_iff, hi, decide_false]
      rfl
    · exact fun h => absurd (mem_univ _) h
  have hf : ∀ p, Function.Injective (Lab.fresh p : Fin (2 * t + 1) → Lab t u) :=
    fun p i j h => by simpa using h
  have ha : ∀ p, Function.Injective (Lab.anc p : Fin (2 * u + 1) → Lab t u) :=
    fun p i j h => by simpa using h
  revert key
  unfold gadTape
  generalize D.opAt l = op
  generalize D.basis l = b
  intro key
  cases op <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    first
      | exact key _ (hf _) rfl
      | exact key _ (ha _) rfl
      | (rw [key _ (hf _) rfl]; grind)
      | (rw [key _ (ha _) rfl]; grind)

/-- The fresh bit of a location reads the tape of the gadgets up to it. -/
theorem logTape_congr {c : Choice D.Q D.L} {c' : Choice (Qb D.Q t) (D.L × Lab t u)}
    {F : D.L × Lab t u → Fault} {ch : D.L × Bool → Bool} {ω ω' : D.L × Lab t u → Bool} {l : D.L}
    (h : ∀ x ∈ upTo D l, ∀ a, ω (x, a) = ω' (x, a)) :
    logTape c c' F ch ω l = logTape c c' F ch ω' l := by
  have h1 : stBefore c' F ω l = stBefore c' F ω' l := encRun_congr fun x hx =>
    h x.1 (List.mem_append_left _ (List.mem_map_of_mem hx))
  have h2 : ∀ a, ω (l, a) = ω' (l, a) := h l (List.mem_append_right _ (List.mem_singleton_self _))
  unfold logTape gadTape
  rw [h1]
  simp only [h2]

/-- **The outcome distribution of the encoded circuit is that of `D`** with the faults
`BiasedRep.logFault`. -/
theorem lawOf_outcome_enc [DecidableEq Out] (hD : D.ChecksBefore) (hT : D.TapeFree)
    (F : D.L × Lab t u → Fault) (ch : D.L × Bool → Bool) :
    lawOf ((enc D t u).outcome F) = lawOf (D.outcome (logFault (choiceD F) F ch)) := by
  have h := CSSTower.lawOf_comp_of_triangular
    (logTape (choiceD F) (choiceE F) F ch) (tapeShift D t u) ?_ (D.prog.map Prod.fst) D.complete ?_
      (D.outcome (logFault (choiceD F) F ch))
  · rw [← h]
    exact congrArg lawOf (funext (outcome_enc hD hT F ch))
  · intro ω l
    have h1 : stBefore (choiceE F) F (ω + tapeShift D t u l) l = stBefore (choiceE F) F ω l := by
      refine encRun_congr fun x hx a => ?_
      have hne : x.1 ≠ l := by simpa using List.mem_takeWhile_imp hx
      simp only [Pi.add_apply, tapeShift, Prod.mk.injEq, hne, false_and, decide_false]
      exact add_zero _
    unfold logTape
    rw [h1, gadTape_shift]
  · suffices h : ∀ (P pre : List (D.L × Op D.Q)), D.prog = pre ++ P →
        (P.map Prod.fst).Pairwise fun a a' => ∀ ω,
          logTape (choiceD F) (choiceE F) F ch (ω + tapeShift D t u a') a =
            logTape (choiceD F) (choiceE F) F ch ω a from h D.prog [] rfl
    intro P
    induction P with
    | nil => exact fun _ _ => List.Pairwise.nil
    | cons x P ih =>
      intro pre h
      rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun a' ha' ω => logTape_congr fun y hy a => ?_, ih (pre ++ [x]) (by rw [h]; simp)⟩
      have hne : y ≠ a' := fun he => D.notMem_rest h (upTo_eq h ▸ hy) (he ▸ ha')
      simp only [Pi.add_apply, tapeShift, Prod.mk.injEq, hne, false_and, decide_false]
      exact add_zero _

end BiasedRep
