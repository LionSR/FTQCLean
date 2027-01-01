/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.SelectRunLift

/-!
# Transversal circuits

The gadgets of the Fibonacci scheme act on blocks qubit by qubit: the same small circuit `C` on
every place `a : A` of the blocks. `CSSTower.Circuit.transversal` is the circuit of the copies of
`C`, with a common readout, and `CSSTower.Circuit.run_transversal` says that its run is the run of
`C` on every slice.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section III; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Section 11.1.
-/

open Finset

namespace CSSTower

namespace Circuit

variable {Out Out' : Type} (C : Circuit Out) (A : Type) [Fintype A] [DecidableEq A]

/-- A location of the copy `a`. -/
def sliceLoc {A : Type} (a : A) (x : C.L × Op C.Q) : (A × C.L) × Op (A × C.Q) :=
  ((a, x.1), x.2.map (Prod.mk a) (Prod.mk_right_injective a))

/-- **The transversal circuit**: a copy of `C` for every `a : A`, with the readout `rd`. -/
noncomputable abbrev transversal (rd : (A × C.L → Bool) → Out') : Circuit Out' where
  Q := A × C.Q
  L := A × C.L
  prog := (univ : Finset A).toList.flatMap fun a => C.prog.map (C.sliceLoc a)
  nodup := by
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun a _ => ?_, (nodup_toList _).imp fun {a b} hab => ?_⟩
    · have : (C.prog.map (C.sliceLoc a)).map Prod.fst = (C.prog.map Prod.fst).map (Prod.mk a) := by
        simp only [List.map_map]
        rfl
      rw [this]
      exact C.nodup.map (Prod.mk_right_injective a)
    · intro l hl hl'
      simp only [List.map_map, List.mem_map, Function.comp_apply, sliceLoc] at hl hl'
      obtain ⟨x, -, rfl⟩ := hl
      obtain ⟨y, -, hy⟩ := hl'
      exact hab (Prod.ext_iff.mp hy).1.symm
  complete l := by
    obtain ⟨x, hx, hl⟩ := List.mem_map.mp (C.complete l.2)
    exact List.mem_map.mpr ⟨C.sliceLoc l.1 x, List.mem_flatMap.mpr ⟨l.1, mem_toList.mpr
      (mem_univ _), List.mem_map_of_mem hx⟩, Prod.ext rfl hl⟩
  basis x := C.basis x.2
  readout := rd

variable {A}

/-- The slice `a` of a state. -/
def slice (a : A) (s : PSt (A × C.Q) (A × C.L)) : PSt C.Q C.L :=
  (s.comap (Prod.mk a)).relab (Prod.mk a)

omit [Fintype A] in
theorem slice_run (β : C.L → Bool) (F : A × C.L → PF) (ω : A × C.L → Bool)
    (P : List (C.L × Op C.Q)) (s : PSt (A × C.Q) (A × C.L)) (a : A) :
    C.slice a (run (fun x => β x.2) (P.map (C.sliceLoc a)) F ω s) =
      run β P (fun l => F (a, l)) (fun l => ω (a, l)) (C.slice a s) := by
  have e : P.map (C.sliceLoc a) = (P.map fun x => ((a, x.1), x.2)).map
      fun x => (x.1, x.2.map (Prod.mk a) (Prod.mk_right_injective a)) := by
    simp only [List.map_map]
    rfl
  rw [slice, e, run_map, run_relab _ (Prod.mk_right_injective a)]
  rfl

omit [Fintype A] in
theorem slice_run_of_ne (β : A × C.L → Bool) (F : A × C.L → PF) (ω : A × C.L → Bool)
    (P : List (C.L × Op C.Q)) (s : PSt (A × C.Q) (A × C.L)) {a b : A} (hab : a ≠ b) :
    C.slice a (run β (P.map (C.sliceLoc b)) F ω s) = C.slice a s := by
  refine PSt.ext (funext fun q => ?_) (funext fun l => ?_)
  · refine run_v_of_notMem (fun x hx hq => ?_) s
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    rw [sliceLoc, CSSTower.Op.supp_map] at hq
    obtain ⟨q', -, hq'⟩ := List.mem_map.mp hq
    exact hab (Prod.ext_iff.mp hq').1.symm
  · refine run_r_of_notMem (fun h => ?_) s
    rw [List.map_map] at h
    obtain ⟨y, -, hy⟩ := List.mem_map.mp h
    exact hab (Prod.ext_iff.mp hy).1.symm

/-- **The run of a transversal circuit** is the run of `C` on every slice. -/
theorem run_transversal (rd : (A × C.L → Bool) → Out') (β : C.L → Bool) (F : A × C.L → PF)
    (ω : A × C.L → Bool) (s : PSt (A × C.Q) (A × C.L)) (a : A) :
    C.slice a (run (fun x : A × C.L => β x.2) (C.transversal A rd).prog F ω s) =
      run β C.prog (fun l => F (a, l)) (fun l => ω (a, l)) (C.slice a s) := by
  have key : ∀ (as : List A), as.Nodup → ∀ s : PSt (A × C.Q) (A × C.L),
      C.slice a (run (fun x : A × C.L => β x.2) (as.flatMap fun a => C.prog.map (C.sliceLoc a))
        F ω s) = if a ∈ as then run β C.prog (fun l => F (a, l)) (fun l => ω (a, l)) (C.slice a s)
          else C.slice a s := by
    intro as
    induction as with
    | nil => intro _ s; simp
    | cons b as ih =>
      intro hb s
      rw [List.nodup_cons] at hb
      rw [List.flatMap_cons, run_append, ih hb.2]
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_right hb.1, slice_run, ite_eq_left List.mem_cons_self]
      · rw [C.slice_run_of_ne _ F ω C.prog s hab]
        simp [hab]
  have := key _ (nodup_toList (univ : Finset A)) s
  rwa [ite_eq_left (mem_toList.mpr (mem_univ a))] at this

end Circuit

end CSSTower
