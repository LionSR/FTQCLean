/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Program.Runs
import FTQCLean.FT.Universal.Schedule.LinProg
import FTQCLean.FT.Universal.Program.WaitedProgram

/-!
# The runs of the first time steps of the program of a circuit with feed-forward

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (items 3 to 5:
time steps, wait locations on idle qubits, measurements during the circuit whose results control
later locations) and Section 15.3.

The program of a circuit with feed-forward runs its location `x` at the steps `2 θ x.1 + 2` and
`2 θ x.1 + 3` (`FProg.progTime`), after the resets of its qubits. The locations at the steps before
`2 i + 2` are thus the resets of those steps and the whole translations of the locations of the
circuit at the steps `θ x.1 < i`. This file reads the runs of these locations, faults allowed only
at the injections:

* in the circuit filled with wait locations, the waits without fault are dropped
  (`QSpec.runOps_wfill_le`);
* in the program, the runs of the first steps are those of the resets, then of the translations,
  without fault, of the locations of the circuit at the steps `θ x.1 < i`, their measurements
  showing the outcomes `o` (`FProg.runOps_prog_filter_le`).

## Main statements

* `QSpec.runOps_wfill_le`: **the runs of the first steps of a filled circuit.**
* `FProg.runOps_prog_filter_le`: **the runs of the first steps of the program.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Section 15.3.
-/

open Finset

namespace HilbertMB

namespace MemTower

open MemEC

/-! ### The filled circuit -/

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)
  (τ : Fin (n + 2) → ℕ)

/-- **The location of the filled circuit at the location `j`**: the last one of its group. -/
def wpos (j : Fin (n + 2)) : Fin (A.wn τ + 2) :=
  A.wEq τ ⟨j, A.wlast τ j⟩

theorem wpos_strictMono : StrictMono (A.wpos τ) := fun _ _ h =>
  (A.wEq_lt_iff τ).2 (Or.inl h)

@[simp] theorem wtime_wpos (j : Fin (n + 2)) : A.wtime τ (A.wpos τ j) = τ j := by
  rw [wpos, wtime_wEq, wstep_last]

@[simp] theorem wfill_kind_wpos (j : Fin (n + 2)) : (A.wfill τ).kind (A.wpos τ j) = A.kind j :=
  A.wfill_kind_last τ j

/-- A location of the filled circuit which is no location `wpos j` is a wait. -/
theorem exists_idle_of_ne_wpos (y : Fin (A.wn τ + 2)) (h : ∀ j, A.wpos τ j ≠ y) :
    ∃ q, (A.wfill τ).kind y = QK.idle q := by
  obtain ⟨⟨j, t⟩, rfl⟩ := (A.wEq τ).surjective y
  by_cases ht : t.val < (A.wcells τ j).length
  · exact ⟨_, A.wfill_kind_wait τ j t ht⟩
  · exact absurd (by rw [wpos, A.eq_wlast_of_not_lt τ ht]) (h j)

/-- An injection of the filled circuit is a location `wpos j`. -/
theorem exists_wpos_of_isInj {y : Fin (A.wn τ + 2)} (h : ((A.wfill τ).kind y).IsInj) :
    ∃ j, A.wpos τ j = y := by
  by_contra h'
  push Not at h'
  obtain ⟨q, hq⟩ := A.exists_idle_of_ne_wpos τ y h'
  exact QK.not_isInj_idle q (hq ▸ h)

/-- **The locations of the filled circuit before the step `c` which are not waits** are the
locations `wpos j` of the locations `j` before the step `c`, in order. -/
theorem filter_wpos (c : ℕ) :
    ((List.finRange (A.wn τ + 2)).filter fun y => decide (A.wtime τ y < c)).filter
        (fun y => decide (∃ j, A.wpos τ j = y)) =
      ((List.finRange (n + 2)).filter fun j => decide (τ j < c)).map (A.wpos τ) := by
  refine List.SortedLT.eq_of_mem_iff (List.Pairwise.sortedLT
    (((List.pairwise_lt_finRange _).filter _).filter _)) (List.Pairwise.sortedLT
      (List.pairwise_map.2 (((List.pairwise_lt_finRange _).filter _).imp fun h =>
        A.wpos_strictMono τ h))) fun y => ?_
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨h1, j, rfl⟩
    exact ⟨j, by rwa [wtime_wpos] at h1, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨by rwa [wtime_wpos], j, rfl⟩

/-- **The runs of the first steps of a filled circuit**, faults only at injections: those of the
locations of the circuit before the same step, the waits dropped. -/
theorem runOps_wfill_le (c : ℕ) (F : Fin (A.wn τ + 2) → Prop) (b : Fin (A.wn τ + 2) → F2)
    (hF : ∀ y, F y → ((A.wfill τ).kind y).IsInj) (r : Q → F2) :
    runOps (((List.finRange (A.wn τ + 2)).filter fun y => decide (A.wtime τ y < c)).map
        fun y => (((A.wfill τ).kind y).op, F y, b y)) r ≤
      runOps (((List.finRange (n + 2)).filter fun j => decide (τ j < c)).map
        fun j => ((A.kind j).op, F (A.wpos τ j), b (A.wpos τ j))) r := by
  obtain ⟨h1, -⟩ := runOps_le_filter (fun y => (((A.wfill τ).kind y).op, F y, b y))
    (fun y => decide (∃ j, A.wpos τ j = y)) _ (fun y _ hy => by
      have hy' : ∀ j, A.wpos τ j ≠ y := by simpa using hy
      obtain ⟨q, hq⟩ := A.exists_idle_of_ne_wpos τ y hy'
      refine ⟨by rw [hq]; trivial, fun r => ?_⟩
      change (((A.wfill τ).kind y).op).sp (F y) r (b y) ≤ 1
      rw [hq]
      refine sp_idle_le_one (fun h => ?_) q r _
      obtain ⟨j, hj⟩ := A.exists_wpos_of_isInj τ (hF y h)
      exact hy' j hj) r
  rw [filter_wpos, List.map_map] at h1
  refine h1.trans (le_of_eq ?_)
  congr 2
  funext j
  simp

end QSpec

/-! ### The program -/

namespace FProg

open CSSTower HTower STower MTower SteaneCh

variable {Out : Type} (A : FCircuit Out)

/-- The location of the reset of the qubit `u` in the program. -/
noncomputable def rpos (J : Finset A.C.Q) (u : UQ A) : Fin ((progKs A J).length + 2) :=
  ⟨resetLoc u, by
    have h : resetLoc u < Fintype.card (A.C.Q ⊕ Option A.C.L) := resetLoc_lt u
    rw [progKs, List.length_append, length_resetKs]
    omega⟩

theorem length_progSt (J : Finset A.C.Q) (θ : A.C.L → ℕ) :
    (progSt A J θ).length = (progKs A J).length + 2 := by
  rw [progSt, List.length_append, List.length_zip, length_progTs A J θ, min_self]
  rfl

/-- **The located steps of the program are those of its locations, in order.** -/
theorem map_finRange_progSt (J : Finset A.C.Q) (θ : A.C.L → ℕ) :
    (List.finRange ((progKs A J).length + 2)).map
      (fun j => ((prog A J).kind j, progTime A J θ j)) = progSt A J θ := by
  refine List.ext_getElem (by simp [length_progSt]) fun t h₁ h₂ => ?_
  have e := getElem?_progSt A J θ ⟨t, by simpa using h₁⟩
  rw [List.getElem?_eq_getElem h₂, Option.some_inj] at e
  simp [e]

/-- The reset of `u` and its step. -/
theorem progSt_rpos (J : Finset A.C.Q) (θ : A.C.L → ℕ) (u : UQ A) :
    (prog A J).kind (rpos A J u) = resetK (J.map ⟨Sum.inl, Sum.inl_injective⟩) u ∧
      progTime A J θ (rpos A J u) = resetT A θ u := by
  have e := getElem?_progSt A J θ (rpos A J u)
  have hu := resetLoc_lt u
  rw [progSt_eq, List.append_assoc, List.getElem?_append_left (by simpa [rpos] using hu),
    List.getElem?_map] at e
  have e' : (Finset.univ : Finset (UQ A)).toList[(rpos A J u).val]? = some u := by
    rw [List.getElem?_eq_getElem (by simpa [rpos] using hu)]
    exact congrArg some (getElem_resetLoc u)
  rw [e', Option.map_some, Option.some_inj, Prod.mk.injEq] at e
  exact ⟨e.1.symm, e.2.symm⟩

/-- The resets come first in the program, in the order of the qubits. -/
theorem eq_map_rpos (J : Finset A.C.Q) {LR M : List (Fin ((progKs A J).length + 2))}
    (h : List.finRange ((progKs A J).length + 2) = LR ++ M)
    (hl : LR.length = (Finset.univ : Finset (UQ A)).toList.length) :
    LR = (Finset.univ : Finset (UQ A)).toList.map (rpos A J) := by
  refine List.ext_getElem (by simpa using hl) fun t h₁ h₂ => ?_
  have e := congrArg (·[t]?) h
  simp only [List.getElem?_append_left h₁, List.getElem?_eq_getElem h₁] at e
  have ht : t < (progKs A J).length + 2 := by
    have := congrArg List.length h
    simp only [List.length_finRange, List.length_append] at this
    omega
  rw [List.getElem?_eq_getElem (by simpa using ht), List.getElem_finRange, Option.some_inj] at e
  rw [← e, List.getElem_map]
  refine Fin.ext ?_
  simp only [rpos, Fin.cast_mk]
  exact (resetLoc_getElem (by simpa using h₂)).symm

section Body

variable {ι : Type} (kd : ι → QK (UQ A)) (tm : ι → ℕ) (F : ι → Prop) (b : ι → F2)

/-- A location `k`, neither an injection nor a measurement, at the step `t`: before the step `c`
it runs without fault and shows the outcome `0`. -/
theorem single_filter (c : ℕ) (hF : ∀ j, F j → (kd j).IsInj)
    (hb : ∀ j, (∀ q, kd j ≠ .measZ q) → b j = 0) {k : QK (UQ A)} (hk : ¬ k.IsInj)
    (hk' : ∀ q, k ≠ .measZ q) {t : ℕ} {Lx : List ι}
    (hx : Lx.map (fun j => (kd j, tm j)) = [(k, t)]) :
    (∀ j ∈ Lx, ∀ q, kd j ≠ .measZ q) ∧
      (Lx.filter fun j => decide (tm j < c)).map (fun j => ((kd j).op, F j, b j)) =
        if t < c then [(k.op, False, 0)] else [] := by
  obtain ⟨a, rfl, ha⟩ := List.map_eq_singleton_iff.1 hx
  simp only [Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  refine ⟨fun j hj => by rw [List.mem_singleton.1 hj]; exact hk', ?_⟩
  have hFa : F a = False := eq_false fun h => hk (hF a h)
  by_cases h : tm a < c <;> simp [h, hFa, hb a hk']

/-- **The steps of the translation of one location `x` before the step `2 i + 2`**: all of them
if `θ x.1 < i`, none otherwise; the measurement shows the outcome `bx`. -/
theorem loc_filter (θ : A.C.L → ℕ) (i : ℕ) (hF : ∀ j, F j → (kd j).IsInj)
    (hb : ∀ j, (∀ q, kd j ≠ .measZ q) → b j = 0) (x : A.C.L × Op A.C.Q) (Lx : List ι)
    (hx : Lx.map (fun j => (kd j, tm j)) = (trOp A x).zip (trTs A θ x)) :
    ∃ bx : F2, (∀ j ∈ Lx, ∀ l, kd j = .measZ (.inr (some l)) → l = x.1 ∧ b j = bx) ∧
      ∀ o : A.C.L → F2, o x.1 = bx →
        (Lx.filter fun j => decide (tm j < 2 * i + 2)).map (fun j => ((kd j).op, F j, b j)) =
          if θ x.1 < i then trSteps A o x else [] := by
  obtain ⟨l, op⟩ := x
  cases op with
  | prep q =>
    obtain ⟨h1, h2⟩ := single_filter A kd tm F b (2 * i + 2) hF hb (k := .prep (.inl q))
      (t := 2 * θ l + 2) id
      (fun _ h => by cases h) (hx.trans rfl)
    refine ⟨0, fun j hj l' hl' => absurd hl' (h1 j hj _), fun o _ => ?_⟩
    rw [h2]
    by_cases hθ : θ l < i
    · simp [hθ, show 2 * θ l + 2 < 2 * i + 2 by omega, trSteps, trOp, kbit]
    · simp [hθ, show ¬ 2 * θ l + 2 < 2 * i + 2 by omega]
  | cnot a a' _ =>
    obtain ⟨h1, h2⟩ := single_filter A kd tm F b (2 * i + 2) hF hb (k := .cx (.inl a) (.inl a'))
      (t := 2 * θ l + 2) id (fun _ h => by cases h) (hx.trans rfl)
    refine ⟨0, fun j hj l' hl' => absurd hl' (h1 j hj _), fun o _ => ?_⟩
    rw [h2]
    by_cases hθ : θ l < i
    · simp [hθ, show 2 * θ l + 2 < 2 * i + 2 by omega, trSteps, trOp, kbit]
    · simp [hθ, show ¬ 2 * θ l + 2 < 2 * i + 2 by omega]
  | wait q =>
    cases hh : A.had (fun _ => false) l
    · obtain ⟨h1, h2⟩ := single_filter A kd tm F b (2 * i + 2) hF hb
        (k := .phase (.inl q) fun m =>
          if A.ph (recOf A m) l then (if A.C.dg l then 3 else 1) else 0)
        (t := 2 * θ l + 2) id (fun _ h => by cases h) (hx.trans (by simp [trOp, trTs, hh]))
      refine ⟨0, fun j hj l' hl' => absurd hl' (h1 j hj _), fun o _ => ?_⟩
      rw [h2]
      by_cases hθ : θ l < i
      · simp [hθ, show 2 * θ l + 2 < 2 * i + 2 by omega, trSteps, trOp, hh, kbit]
      · simp [hθ, show ¬ 2 * θ l + 2 < 2 * i + 2 by omega]
    · obtain ⟨h1, h2⟩ := single_filter A kd tm F b (2 * i + 2) hF hb (k := .had (.inl q))
        (t := 2 * θ l + 2) id (fun _ h => by cases h) (hx.trans (by simp [trOp, trTs, hh]))
      refine ⟨0, fun j hj l' hl' => absurd hl' (h1 j hj _), fun o _ => ?_⟩
      rw [h2]
      by_cases hθ : θ l < i
      · simp [hθ, show 2 * θ l + 2 < 2 * i + 2 by omega, trSteps, trOp, hh, kbit]
      · simp [hθ, show ¬ 2 * θ l + 2 < 2 * i + 2 by omega]
  | meas q =>
    have hx' : Lx.map (fun j => (kd j, tm j)) =
        [(.cx (.inl q) (.inr (some l)), 2 * θ l + 2), (.measZ (.inr (some l)), 2 * θ l + 3)] :=
      hx
    obtain ⟨a₁, L₁, rfl, h₁, h₁'⟩ := List.map_eq_cons_iff.1 hx'
    obtain ⟨a₂, rfl, h₂⟩ := List.map_eq_singleton_iff.1 h₁'
    simp only [Prod.mk.injEq] at h₁ h₂
    refine ⟨b a₂, fun j hj l' hl' => ?_, fun o ho => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · rw [h₁.1] at hl'
        cases hl'
      · rw [h₂.1] at hl'
        cases hl'
        exact ⟨rfl, rfl⟩
    · have ho' : o l = b a₂ := ho
      have hF₁ : F a₁ = False := eq_false fun h => by
        have h' := hF a₁ h
        rw [h₁.1] at h'
        exact h'
      have hF₂ : F a₂ = False := eq_false fun h => by
        have h' := hF a₂ h
        rw [h₂.1] at h'
        exact h'
      have hb₁ : b a₁ = 0 := hb a₁ fun q' h => by rw [h₁.1] at h; cases h
      by_cases hθ : θ l < i
      · simp [h₁.2, h₂.2, h₁.1, h₂.1, hθ, trSteps, trOp, kbit, ho', hF₁, hF₂, hb₁,
          show 2 * θ l + 3 < 2 * i + 2 by omega]
      · simp [h₁.2, h₂.2, hθ, show ¬ 2 * θ l + 3 < 2 * i + 2 by omega]

/-- **The steps of the translations of a list `P` of locations before the step `2 i + 2`**: the
translations, without fault, of the locations of `P` at the steps `θ x.1 < i`, the measurements
showing the outcomes `o`. -/
theorem body_filter (θ : A.C.L → ℕ) (i : ℕ) (hF : ∀ j, F j → (kd j).IsInj)
    (hb : ∀ j, (∀ q, kd j ≠ .measZ q) → b j = 0) :
    ∀ (P : List (A.C.L × Op A.C.Q)) (LB : List ι), (P.map Prod.fst).Nodup →
      LB.map (fun j => (kd j, tm j)) = P.flatMap (fun x => (trOp A x).zip (trTs A θ x)) →
      ∃ o : A.C.L → F2, (∀ j ∈ LB, ∀ l, kd j = .measZ (.inr (some l)) → o l = b j) ∧
        (LB.filter fun j => decide (tm j < 2 * i + 2)).map (fun j => ((kd j).op, F j, b j)) =
          (P.filter fun x => decide (θ x.1 < i)).flatMap (trSteps A o)
  | [], LB, _, h => by
    rw [List.flatMap_nil, List.map_eq_nil_iff] at h
    subst h
    exact ⟨0, by simp, by simp⟩
  | x :: P, LB, hnd, h => by
    rw [List.flatMap_cons, List.map_eq_append_iff] at h
    obtain ⟨Lx, Lr, rfl, hx, hr⟩ := h
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨o', ho', he⟩ := body_filter θ i hF hb P Lr hnd.2 hr
    obtain ⟨bx, hbx, hLx⟩ := loc_filter A kd tm F b θ i hF hb x Lx hx
    have hP : ∀ y ∈ P, y.1 ≠ x.1 := fun y hy e => hnd.1 (e ▸ List.mem_map_of_mem hy)
    have hlab : ∀ j ∈ Lr, ∀ l, kd j = .measZ (.inr (some l)) → l ≠ x.1 := by
      intro j hj l hl
      have hm : (kd j, tm j) ∈ P.flatMap (fun x => (trOp A x).zip (trTs A θ x)) := by
        rw [← hr]
        exact List.mem_map_of_mem hj
      obtain ⟨y, hy, hjy⟩ := List.mem_flatMap.1 hm
      rcases (mem_zip_trOp A θ hjy).2.2.1 (.inr (some l))
          (by rw [hl]; simp [QK.supp, QK.op, MemEC.QOp.supp]) with ⟨_, -, e, -⟩ | e
      · exact absurd e Sum.inr_ne_inl
      · rw [Option.some_injective _ (Sum.inr_injective e)]
        exact hP y hy
    refine ⟨Function.update o' x.1 bx, fun j hj l hl => ?_, ?_⟩
    · rcases List.mem_append.1 hj with hj | hj
      · obtain ⟨rfl, e⟩ := hbx j hj l hl
        rw [Function.update_self, e]
      · rw [Function.update_of_ne (hlab j hj l hl), ho' j hj l hl]
    · have e2 : (P.filter fun x => decide (θ x.1 < i)).flatMap (trSteps A o') =
          (P.filter fun x => decide (θ x.1 < i)).flatMap
            (trSteps A (Function.update o' x.1 bx)) :=
        List.flatMap_congr fun y hy => by
          simp only [trSteps, Function.update_of_ne (hP y (List.mem_of_mem_filter hy))]
      rw [List.filter_append, List.map_append,
        hLx (Function.update o' x.1 bx) (Function.update_self _ _ _), he, e2,
        List.filter_cons]
      by_cases hθ : θ x.1 < i <;> simp [hθ]

end Body

/-- **The resets of the program before the step `c`**, `F u` whether the reset of `u` is
faulty. -/
noncomputable def resetSteps (J : Finset A.C.Q) (θ : A.C.L → ℕ) (c : ℕ) (F : UQ A → Prop) :
    List (Step (UQ A) (UQ A → F2)) :=
  ((Finset.univ : Finset (UQ A)).toList.filter fun u => decide (resetT A θ u < c)).map fun u =>
    ((resetK (J.map ⟨Sum.inl, Sum.inl_injective⟩) u).op, F u, 0)

/-- The resets keep the memory. -/
theorem runMem_resetSteps (J : Finset A.C.Q) (θ : A.C.L → ℕ) (c : ℕ) (F : UQ A → Prop)
    (r : UQ A → F2) : runMem (resetSteps A J θ c F) r = r := by
  refine runMem_of_noMeas (fun s hs => ?_) r
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hs
  unfold resetK
  split_ifs <;> trivial

/-- **The runs of the first steps of the program**, faults only at injections: those of the
resets before the step `2 i + 2`, then those of the translations, without fault, of the locations
of the circuit at the steps `θ x.1 < i`, their measurements showing outcomes `o`, the outcome at
each measurement of the program. -/
theorem runOps_prog_filter_le (J : Finset A.C.Q) (θ : A.C.L → ℕ) (i : ℕ)
    (F : Fin ((progKs A J).length + 2) → Prop) (b : Fin ((progKs A J).length + 2) → F2)
    (hF : ∀ j, F j → ((prog A J).kind j).IsInj)
    (hb : ∀ j, (∀ q, (prog A J).kind j ≠ .measZ q) → b j = 0)
    (hnd : (A.C.prog.map Prod.fst).Nodup) :
    ∃ o : A.C.L → F2, (∀ j l, (prog A J).kind j = .measZ (.inr (some l)) → o l = b j) ∧
      runOps (((List.finRange ((progKs A J).length + 2)).filter
          fun j => decide (progTime A J θ j < 2 * i + 2)).map
            fun j => (((prog A J).kind j).op, F j, b j)) 0 ≤
        runOps ((A.C.prog.filter fun x => decide (θ x.1 < i)).flatMap (trSteps A o)) 0 *
          runOps (resetSteps A J θ (2 * i + 2) (F ∘ rpos A J)) 0 := by
  have hmap := map_finRange_progSt A J θ
  rw [progSt_eq, List.map_eq_append_iff] at hmap
  obtain ⟨L₁, LS, hfin, h₁, hS⟩ := hmap
  rw [List.map_eq_append_iff] at h₁
  obtain ⟨LR, LB, rfl, hR, hB⟩ := h₁
  have hLR : LR = (Finset.univ : Finset (UQ A)).toList.map (rpos A J) :=
    eq_map_rpos A J (by rw [hfin, List.append_assoc])
      (by rw [← List.length_map (f := fun j => ((prog A J).kind j, progTime A J θ j)), hR,
        List.length_map])
  obtain ⟨o, ho, hBo⟩ := body_filter A (prog A J).kind (progTime A J θ) F b θ i hF hb
    A.C.prog LB hnd hB
  have hSi : ∀ j ∈ LS, (prog A J).kind j = QK.idle (.inr none) := fun j hj => by
    have h : ((prog A J).kind j, progTime A J θ j) ∈
        LS.map fun j => ((prog A J).kind j, progTime A J θ j) := List.mem_map_of_mem hj
    rw [hS] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
  have hRk : ∀ u q : UQ A, resetK (J.map ⟨Sum.inl, Sum.inl_injective⟩) u ≠ .measZ q :=
    fun u q h => by
      unfold resetK at h
      split_ifs at h
  refine ⟨o, fun j l hl => ?_, ?_⟩
  · have hj : j ∈ LR ++ LB ++ LS := hfin ▸ List.mem_finRange j
    rcases List.mem_append.1 hj with hj | hj
    · rcases List.mem_append.1 hj with hj | hj
      · rw [hLR] at hj
        obtain ⟨u, -, rfl⟩ := List.mem_map.1 hj
        rw [(progSt_rpos A J θ u).1] at hl
        exact absurd hl (hRk u _)
      · exact ho j hj l hl
    · rw [hSi j hj] at hl
      cases hl
  · have hRs : (LR.filter fun j => decide (progTime A J θ j < 2 * i + 2)).map
        (fun j => (((prog A J).kind j).op, F j, b j)) =
          resetSteps A J θ (2 * i + 2) (F ∘ rpos A J) := by
      rw [hLR, List.filter_map, List.map_map, resetSteps]
      refine congrArg₂ List.map (funext fun u => ?_) (List.filter_congr fun u _ => ?_)
      · have hu := progSt_rpos A J θ u
        simp only [Function.comp_apply, hu.1, hb _ (hu.1 ▸ hRk u)]
      · simp [(progSt_rpos A J θ u).2]
    have hS1 : runOps ((LS.filter fun j => decide (progTime A J θ j < 2 * i + 2)).map
        (fun j => (((prog A J).kind j).op, F j, b j)))
          (runMem ((LR.filter fun j => decide (progTime A J θ j < 2 * i + 2)).map
            (fun j => (((prog A J).kind j).op, F j, b j)) ++
              (LB.filter fun j => decide (progTime A J θ j < 2 * i + 2)).map
                (fun j => (((prog A J).kind j).op, F j, b j))) 0) ≤ 1 := by
      refine runOps_le_one (fun s hs r => ?_) _
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs
      have hj' := hSi j (List.mem_of_mem_filter hj)
      change ((prog A J).kind j).op.sp (F j) r (b j) ≤ 1
      rw [hj']
      exact QSpec.sp_idle_le_one (fun h => QK.not_isInj_idle _ (hj' ▸ hF j h)) _ r _
    rw [hfin, List.filter_append, List.filter_append, List.map_append, List.map_append,
      runOps_append, runOps_append]
    refine (mul_le_mul' hS1 le_rfl).trans ?_
    rw [one_mul, hRs, hBo, runMem_resetSteps]

end FProg

end MemTower

end HilbertMB
