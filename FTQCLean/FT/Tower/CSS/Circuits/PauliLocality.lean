/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.PauliCircuit

/-!
# Locality of the runs of CSS circuits

A location of a CSS circuit changes the bits of its own qubits and its own cell of the record only,
and what it writes there depends only on the bits of its qubits. So a program leaves alone the
qubits it does not act on and the cells of the locations it does not contain. These facts are used
for every code of a tower.

## Main statements

* `CSSTower.step_v_of_notMem`, `CSSTower.step_r_of_ne`, `CSSTower.step_v_congr`,
  `CSSTower.step_r_congr`: one location.
* `CSSTower.run_v_of_notMem`, `CSSTower.run_r_of_notMem`, `CSSTower.run_r_of_noMeas`,
  `CSSTower.run_congr_w`: a program.
* `CSSTower.block_notMem_rest`: the labels of the block of a location do not occur in later blocks.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 14.2 (the simulation of a circuit gadget by gadget).
-/

namespace CSSTower

section Generic

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

theorem step_v_of_notMem {b : Bool} {l : L} {op : Op Q} {f : PF} {w : Bool} {s : PSt Q L}
    {u : Q} (hu : u ∉ op.supp) : (step b l op f w s).v u = s.v u := by
  cases op with
  | cnot a c h =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hu
    cases b <;> simp [step, hu.1, hu.2]
  | _ =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hu
    cases b <;> simp [step, hu]

theorem step_r_of_ne {b : Bool} {l : L} {op : Op Q} {f : PF} {w : Bool} {s : PSt Q L}
    {l' : L} (h : l' ≠ l) : (step b l op f w s).r l' = s.r l' := by
  cases op <;> cases b <;> simp [step, h]

theorem step_v_congr {b : Bool} {l : L} {op : Op Q} {f : PF} {w : Bool} {s s' : PSt Q L}
    (h : ∀ u ∈ op.supp, s.v u = s'.v u) {u : Q} (hu : u ∈ op.supp) :
    (step b l op f w s).v u = (step b l op f w s').v u := by
  cases op with
  | cnot a c hac =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h hu
    rcases hu with rfl | rfl <;> cases b <;> simp [step, Function.update_apply, h.1, h.2]
  | _ =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at h hu
    subst hu
    cases b <;> simp [step, h]

theorem step_r_congr {b : Bool} {l : L} {op : Op Q} {f : PF} {w : Bool} {s s' : PSt Q L}
    (h : ∀ u ∈ op.supp, s.v u = s'.v u) (hr : s.r l = s'.r l) :
    (step b l op f w s).r l = (step b l op f w s').r l := by
  cases op with
  | meas q =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at h
    cases b <;> simp [step, h, hr]
  | _ => cases b <;> simp [step, hr]

variable {β : L → Bool} {F : L → PF} {ω : L → Bool}

theorem run_v_of_notMem {P : List (L × Op Q)} {u : Q} (h : ∀ x ∈ P, u ∉ x.2.supp)
    (s : PSt Q L) : (run β P F ω s).v u = s.v u := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [run_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      step_v_of_notMem (h x List.mem_cons_self)]

theorem run_r_of_notMem {P : List (L × Op Q)} {l : L} (h : l ∉ P.map Prod.fst)
    (s : PSt Q L) : (run β P F ω s).r l = s.r l := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [run_cons, ih h.2, step_r_of_ne h.1]

/-- A program without measurement does not change the record. -/
theorem run_r_of_noMeas (β : L → Bool) (P : List (L × Op Q)) (F : L → PF) (ω : L → Bool)
    (h : ∀ x ∈ P, ∀ q, x.2 ≠ .meas q) (s : PSt Q L) : (run β P F ω s).r = s.r := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [run_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    obtain ⟨l, op⟩ := x
    cases op with
    | meas q => exact absurd rfl (h _ List.mem_cons_self q)
    | _ => cases β l <;> rfl

/-- A run in a picture ignores the fresh bits of the locations of basis `false`. -/
theorem run_congr_w {β : L → Bool} {P' : List (L × Op Q)} {F : L → PF} {τ τ' : L → Bool}
    (h : ∀ x ∈ P', β x.1 = true → τ x.1 = τ' x.1) (s : PSt Q L) :
    run β P' F τ s = run β P' F τ' s := by
  induction P' generalizing s with
  | nil => rfl
  | cons x P' ih =>
    rw [run_cons, run_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    by_cases hb : β x.1 = true
    · rw [h x List.mem_cons_self hb]
    · have hb' : β x.1 = false := by simpa using hb
      obtain ⟨l, op⟩ := x
      simp only at hb' ⊢
      rw [hb']
      cases op <;> rfl

end Generic

section Blocks

variable {L : Type}

/-- **The blocks of a compiled program are disjoint**: if the blocks of distinct locations have
distinct labels, the labels of the block of a location do not occur in the later blocks. -/
theorem block_notMem_rest {Lf X Y : Type} {blk : L × X → List (Lf × Y)} {P pre rest : List (L × X)}
    {x : L × X} (hP : (P.map Prod.fst).Nodup) (hpre : pre ++ x :: rest = P)
    (hblk : ∀ x y, x ∈ P → y ∈ P → x.1 ≠ y.1 → ∀ s ∈ (blk x).map Prod.fst,
      s ∉ (blk y).map Prod.fst) :
    ∀ s ∈ (blk x).map Prod.fst, s ∉ (rest.flatMap blk).map Prod.fst := by
  intro s hs hm
  rw [List.map_flatMap, List.mem_flatMap] at hm
  obtain ⟨y, hy, hsy⟩ := hm
  subst hpre
  rw [List.map_append, List.nodup_append] at hP
  exact hblk x y (by simp) (by simp [hy])
    (fun he => (List.nodup_cons.mp hP.2.1).1 (he ▸ List.mem_map_of_mem hy)) s hs hsy

end Blocks

end CSSTower
