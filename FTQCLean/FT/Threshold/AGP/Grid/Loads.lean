/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Count
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The locations of the placed gadgets at their places

This file relates the lists of locations of the placed gadgets of the `[[7, 1, 3]]` code to the
places of `FTQCLean.FT.Threshold.AGP.Grid.Count`, by kernel computations over the lists: the errors
of a location are among those of its place, and the numbers of rests, of moves (with the
preparations and the measurements) and of `CNOT`s at a place are bounded by numbers `AGP.Grid.bnd`
that depend on the kind of the place and of the simulated location only.

## Main definitions

* `AGP.Grid.lkind`: the kind of a location, `0` for a rest, `2` for a `CNOT`, `1` otherwise.
* `AGP.Grid.load`, `AGP.Grid.runs`: the numbers of rests, of other one-qubit locations and of
  `CNOT`s at a place.
* `AGP.Grid.bnd`: the bounds of these numbers.
* `AGP.Grid.placeRate`: the rate of a place from the rates of the kinds of locations.

## Main statements

* `AGP.Grid.ecRow_mem`, `AGP.Grid.gadRow_mem`: the errors of the locations.
* `AGP.Grid.ec_load`, `AGP.Grid.gad_load`: the numbers of locations (kernel computations).

Source: K. M. Svore, D. P. DiVincenzo and B. M. Terhal, arXiv:quant-ph/0604090, Section 4 (the
types of locations); A. M. Stephens, A. G. Fowler and L. C. L. Hollenberg, arXiv:quant-ph/0702201.
-/

namespace AGP

namespace Grid

/-! ### The errors of the locations -/

/-- All errors of a location with the values `t` are in the list `l`. -/
def okRow (t : Row) (l : List ℕ) : Bool :=
  cond (Nat.beq t.2.1 0 && Nat.beq t.2.2.1 0) (l.any (Nat.beq 0) && l.any (Nat.beq t.1))
    ([((false, false), false), ((true, false), false), ((false, true), false),
      ((true, true), false), ((false, false), true), ((true, false), true), ((false, true), true),
      ((true, true), true)].all fun f => l.any (Nat.beq (nev t f false)))

theorem mem_of_any {l : List ℕ} {n : ℕ} (h : l.any (Nat.beq n) = true) : n ∈ l := by
  obtain ⟨m, hm, h⟩ := List.any_eq_true.mp h
  exact Nat.eq_of_beq_eq_true h ▸ hm

theorem nev_mem_of_okRow {t : Row} {l : List ℕ} (h : okRow t l = true) (f : CSSTower.PF) :
    nev t f false ∈ l := by
  rw [okRow] at h
  cases h0 : (Nat.beq t.2.1 0 && Nat.beq t.2.2.1 0) with
  | true =>
    rw [h0, Bool.cond_true, Bool.and_eq_true] at h
    rw [Bool.and_eq_true] at h0
    obtain ⟨⟨a, b⟩, d⟩ := f
    simp only [nev, Nat.eq_of_beq_eq_true h0.1, Nat.eq_of_beq_eq_true h0.2, ite_self,
      Nat.xor_zero, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact mem_of_any h.2
    · exact mem_of_any h.1
  | false =>
    rw [h0, Bool.cond_false, List.all_eq_true] at h
    refine mem_of_any (h f ?_)
    obtain ⟨⟨a, b⟩, d⟩ := f
    cases a <;> cases b <;> cases d <;> simp

/-- The locations of a list have numbers below `n` and errors in the lists `S`. -/
def okRows (n : ℕ) (S : ℕ → List ℕ) (l : List Ent) (t : List Row) : Bool :=
  Nat.beq l.length t.length &&
    (l.zip t).all fun x => Nat.blt x.1.2.1 n && okRow x.2 (S x.1.2.1)

theorem mem_of_okRows {n : ℕ} {S : ℕ → List ℕ} {l : List Ent} {t : List Row}
    (h : okRows n S l t = true) (i : Fin l.length) (f : CSSTower.PF) :
    (l.get i).2.1 < n ∧ nev (t.getD i.val (0, 0, 0, 0)) f false ∈ S (l.get i).2.1 := by
  rw [okRows, Bool.and_eq_true] at h
  have hl := Nat.eq_of_beq_eq_true h.1
  have hi : i.val < t.length := hl ▸ i.isLt
  have hz : i.val < (l.zip t).length := by
    rw [List.length_zip]
    exact lt_min i.isLt hi
  have h1 := List.all_eq_true.mp h.2 _ (List.getElem_mem hz)
  rw [List.getElem_zip, Bool.and_eq_true] at h1
  refine ⟨Nat.blt_eq.mp h1.1, ?_⟩
  rw [List.getD_eq_getElem _ _ hi]
  exact nev_mem_of_okRow h1.2 f

theorem okRows_ec : ∀ tw : Bool, ∀ p ∈ [Pic.X, Pic.Z],
    okRows 109 (fun n => (spE p).getD n []) (ecL tw) (ecRows p tw) = true := by
  decide +kernel

theorem okRows_go : ∀ tw u : Bool, ∀ d : Option (Fin 4), ∀ p ∈ [Pic.X, Pic.Z],
    okRows 7 spG1 (goL tw d u) (gadRows p labs (goL tw d u)) = true := by
  decide +kernel

theorem okRows_prep : ∀ tw b : Bool, ∀ p ∈ [Pic.X, Pic.Z],
    okRows 7 spG1 (prepL tw b) (gadRows p labs (prepL tw b)) = true := by
  decide +kernel

theorem okRows_meas : ∀ tw b : Bool, ∀ p ∈ [Pic.X, Pic.Z],
    okRows 7 spG1 (measL tw b) (gadRows p (List.replicate 7 0) (measL tw b)) = true := by
  decide +kernel

theorem okRows_cnot : ∀ tw u : Bool, ∀ d : Fin 4, ∀ p ∈ [Pic.X, Pic.Z],
    okRows 35 (spG2 p) (cnotL tw d u)
      (gadRows p (labs ++ labs.map (· <<< 4)) (cnotL tw d u)) = true := by
  decide +kernel

/-- **The errors of a location of an EC gadget** are those of its place. -/
theorem ecRow_mem (tw : Bool) (p : Pic) (i : Fin (ecL tw).length) (f : CSSTower.PF) :
    ((ecL tw).get i).2.1 < 109 ∧ nev ((ecRows p tw).getD i.val (0, 0, 0, 0)) f false ∈
      (spE p).getD ((ecL tw).get i).2.1 [] :=
  mem_of_okRows (okRows_ec tw p (by cases p <;> simp)) i f

/-- An operation is a `CNOT`. -/
def isCnot {Q : Type} : CSSTower.Op Q → Bool
  | .cnot _ _ _ => true
  | _ => false

theorem spG_getD (c : Bool) (p : Pic) {n : ℕ} (h : n < if c then 35 else 7) :
    (spG c p).getD n [] = if c then spG2 p n else spG1 n := by
  cases c <;>
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    simp [spG, h]

/-- **The errors of a location of a gadget** are those of its place, except in the gadget of an
arriving state. -/
theorem gadRow_mem {Q : Type} (tw b : Bool) {g : Option (Fin 4) × Bool} {op : CSSTower.Op Q}
    (hg : arrives g.1 op = false) (p : Pic) (i : Fin (gadE tw b g op).length) (f : CSSTower.PF) :
    ((gadE tw b g op).get i).2.1 < (if isCnot op then 35 else 7) ∧
      nev ((gadRows p (gadOut op) (gadE tw b g op)).getD i.val (0, 0, 0, 0)) f false ∈
        (spG (isCnot op) p).getD ((gadE tw b g op).get i).2.1 [] := by
  have hp : p ∈ [Pic.X, Pic.Z] := by cases p <;> simp
  have key : ((gadE tw b g op).get i).2.1 < (if isCnot op then 35 else 7) ∧
      nev ((gadRows p (gadOut op) (gadE tw b g op)).getD i.val (0, 0, 0, 0)) f false ∈
        (if isCnot op then spG2 p ((gadE tw b g op).get i).2.1
          else spG1 ((gadE tw b g op).get i).2.1) := by
    cases op with
    | prep q =>
      have h0 : gadE tw b g (.prep q) = prepL tw b := ite_eq_left (by simpa [arrives] using hg)
      revert i
      rw [h0]
      exact fun i => mem_of_okRows (okRows_prep tw b p hp) i f
    | cnot a c h => exact mem_of_okRows (okRows_cnot tw g.2 (g.1.getD 0) p hp) i f
    | meas q => exact mem_of_okRows (okRows_meas tw b p hp) i f
    | wait q => exact mem_of_okRows (okRows_go tw g.2 g.1 p hp) i f
  exact ⟨key.1, by rw [spG_getD _ _ key.1]; exact key.2⟩

/-! ### The numbers of the locations -/

/-- **The kind of a location**: `0` for a rest, `2` for a `CNOT`, `1` for a move, a preparation and
a measurement. -/
def lkind (x : Ent) : ℕ :=
  match x.1 with
  | .cnot _ _ => 2
  | .restG _ | .restM _ => match x.2.2.1 with
    | none => 0
    | some _ => 1
  | _ => 1

/-- One more location in the numbers of rests, of other one-qubit locations and of `CNOT`s. -/
def addKind (x : Ent) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  match lkind x with
  | 0 => (Nat.succ t.1, t.2)
  | 1 => (t.1, Nat.succ t.2.1, t.2.2)
  | _ => (t.1, t.2.1, Nat.succ t.2.2)

/-- **The numbers of the locations** at the place `m`: rests, other one-qubit locations,
`CNOT`s. -/
def load (m : ℕ) (l : List Ent) : ℕ × ℕ × ℕ :=
  l.foldr (fun x t => cond (Nat.beq x.2.1 m) (addKind x t) t) (0, 0, 0)

/-- The numbers of the locations of the runs of a list with equal places. -/
def runs : List Ent → List (ℕ × ℕ × ℕ × ℕ)
  | [] => []
  | x :: l => match runs l with
    | [] => [(x.2.1, addKind x (0, 0, 0))]
    | (m, t) :: r => cond (Nat.beq x.2.1 m) ((m, addKind x t) :: r)
        ((x.2.1, addKind x (0, 0, 0)) :: (m, t) :: r)

/-- **The bounds of the numbers of locations at a place** of the kind `k` in the exRec of a location
of the kind `j`: the number of one-qubit locations, the number of those which are not rests, the
number of `CNOT`s. The numbers `(23, 1)`, `(23, 8)`, … are those of the paths of a data qubit. -/
def bnd (tw : Bool) (j k : ℕ) : ℕ × ℕ × ℕ :=
  match k with
  | 0 => (1, 0, 0)
  | 1 => (1, 1, 0)
  | 2 => (0, 0, 1)
  | 3 => if tw then (12, 0, 0) else (1, 1, 0)
  | 4 => match j with
    | 0 => if tw then (98, 0, 0) else (23, 1, 0)
    | 1 => if tw then (98, 16, 0) else (23, 8, 0)
    | _ => if tw then (70, 15, 0) else (12, 6, 0)
  | _ => if tw then (83, 15, 0) else (11, 7, 0)

/-- The numbers `n` respect the bounds `b`. -/
def within (n b : ℕ × ℕ × ℕ) : Bool :=
  Nat.ble (Nat.add n.1 n.2.1) b.1 && Nat.ble n.2.1 b.2.1 && Nat.ble n.2.2 b.2.2

/-- The kind of a location of the simulated circuit, as `AGP.Grid.lkind`. -/
def opKind {Q : Type} (d : Option (Fin 4)) : CSSTower.Op Q → ℕ
  | .cnot _ _ _ => 2
  | .wait _ => match d with
    | none => 0
    | some _ => 1
  | _ => 1

theorem ec_load : ∀ tw : Bool,
    ((List.range 109).all fun m => within (load m (ecL tw)) (bnd tw 0 (kindE m))) = true := by
  decide +kernel

/-- The runs of a list are at different places, and their numbers respect the bounds. -/
def okRuns (B : ℕ → ℕ × ℕ × ℕ) (l : List Ent) : Bool :=
  decide ((runs l).map Prod.fst).Nodup && (runs l).all fun x => within x.2 (B x.1)

theorem go_load : ∀ tw u : Bool, ∀ d : Option (Fin 4),
    okRuns (fun _ => bnd tw (opKind d (.wait ())) 4) (goL tw d u) = true := by
  decide +kernel

theorem prep_load : ∀ tw b : Bool, okRuns (fun _ => bnd tw 1 4) (prepL tw b) = true ∧
    okRuns (fun _ => bnd tw 1 4) (measL tw b) = true := by
  decide +kernel

theorem cnot_load : ∀ tw u : Bool, ∀ d : Fin 4,
    okRuns (fun m => bnd tw 2 (kindG true m)) (cnotL tw d u) = true := by
  decide +kernel

theorem gad_load {Q : Type} (tw b : Bool) {g : Option (Fin 4) × Bool} {op : CSSTower.Op Q}
    (hg : arrives g.1 op = false) :
    okRuns (fun m => bnd tw (opKind g.1 op) (kindG (isCnot op) m)) (gadE tw b g op) = true := by
  cases op with
  | prep q =>
    rw [show gadE tw b g (.prep q) = prepL tw b from
      ite_eq_left (by simpa [arrives] using hg)]
    exact (prep_load tw b).1
  | cnot a c h => exact cnot_load tw g.2 (g.1.getD 0)
  | meas q => exact (prep_load tw b).2
  | wait q => exact go_load tw g.2 g.1

/-- **The rate of a place** from the rates `R` of the kinds of locations. -/
def placeRate (R : ℕ → ℝ) (b : ℕ × ℕ × ℕ) : ℝ :=
  ((b.1 : ℝ) - b.2.1) * R 0 + b.2.1 * R 1 + b.2.2 * R 2

theorem lkind_lt (x : Ent) : lkind x < 3 := by
  unfold lkind
  split
  · norm_num
  · split <;> norm_num
  · split <;> norm_num
  · norm_num

/-- The rate of a set of locations with the numbers `t` of the kinds. -/
def loadRate (R : ℕ → ℝ) (t : ℕ × ℕ × ℕ) : ℝ := t.1 * R 0 + t.2.1 * R 1 + t.2.2 * R 2

theorem loadRate_addKind (R : ℕ → ℝ) (x : Ent) (t : ℕ × ℕ × ℕ) :
    loadRate R (addKind x t) = R (lkind x) + loadRate R t := by
  have := lkind_lt x
  rw [addKind]
  generalize lkind x = k at *
  interval_cases k <;> simp only [loadRate, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] <;>
    ring

theorem loadRate_le {R : ℕ → ℝ} (h0 : 0 ≤ R 0) (h01 : R 0 ≤ R 1) (h2 : 0 ≤ R 2)
    {t b : ℕ × ℕ × ℕ} (h : within t b = true) : loadRate R t ≤ placeRate R b := by
  simp only [within, Bool.and_eq_true] at h
  obtain ⟨⟨h3, h4⟩, h5⟩ := h
  have h3 : (t.1 + t.2.1 : ℝ) ≤ b.1 := by exact_mod_cast Nat.le_of_ble_eq_true h3
  have h4 : (t.2.1 : ℝ) ≤ b.2.1 := by exact_mod_cast Nat.le_of_ble_eq_true h4
  have h5 : (t.2.2 : ℝ) ≤ b.2.2 := by exact_mod_cast Nat.le_of_ble_eq_true h5
  rw [placeRate, loadRate]
  have h6 := mul_le_mul_of_nonneg_right h3 h0
  have h7 := mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr h01)
  have h8 := mul_le_mul_of_nonneg_right h5 h2
  linarith

theorem beq_eq_decide (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h
    simp
  · rw [decide_eq_false h, Bool.eq_false_iff]
    exact fun h' => h (Nat.eq_of_beq_eq_true h')

/-- The rates of the locations at the place `m`. -/
theorem sum_load (R : ℕ → ℝ) (m : ℕ) (l : List Ent) :
    (l.map fun x => if x.2.1 = m then R (lkind x) else 0).sum = loadRate R (load m l) := by
  induction l with
  | nil => simp [load, loadRate]
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    change _ = loadRate R (cond (Nat.beq x.2.1 m) (addKind x (load m l)) (load m l))
    rw [beq_eq_decide]
    by_cases hx : x.2.1 = m
    · rw [ite_eq_left hx, decide_eq_true hx, Bool.cond_true, loadRate_addKind]
    · rw [ite_eq_right hx, decide_eq_false hx, Bool.cond_false, zero_add]

/-- The rates of the locations at the place `m`, by runs. -/
theorem sum_runs (R : ℕ → ℝ) (m : ℕ) (l : List Ent) :
    (l.map fun x => if x.2.1 = m then R (lkind x) else 0).sum =
      ((runs l).map fun x => if x.1 = m then loadRate R x.2 else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h0 : loadRate R (addKind x (0, 0, 0)) = R (lkind x) := by
      rw [loadRate_addKind]
      simp [loadRate]
    rw [List.map_cons, List.sum_cons, ih, runs]
    cases runs l with
    | nil => simp [h0]
    | cons y r =>
      obtain ⟨m', t⟩ := y
      simp only [beq_eq_decide]
      by_cases hx : x.2.1 = m'
      · rw [decide_eq_true hx, Bool.cond_true]
        simp only [List.map_cons, List.sum_cons, loadRate_addKind, hx]
        split_ifs <;> ring
      · rw [decide_eq_false hx, Bool.cond_false]
        simp only [List.map_cons, List.sum_cons, h0]

/-- The rates of the locations at the place `m` add up to at most the rate of the place. -/
theorem sum_le_of_okRuns {R : ℕ → ℝ} (h0 : 0 ≤ R 0) (h01 : R 0 ≤ R 1) (h2 : 0 ≤ R 2)
    {B : ℕ → ℕ × ℕ × ℕ} {l : List Ent} (h : okRuns B l = true) (m : ℕ)
    (hB : 0 ≤ placeRate R (B m)) :
    (l.map fun x => if x.2.1 = m then R (lkind x) else 0).sum ≤ placeRate R (B m) := by
  rw [sum_runs]
  rw [okRuns, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, ha⟩ := h
  revert hn ha
  generalize runs l = r
  intro hn ha
  induction r with
  | nil => simpa using hB
  | cons x r ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.all_cons, Bool.and_eq_true] at ha
    rw [List.map_cons, List.sum_cons]
    by_cases hx : x.1 = m
    · have hz : (r.map fun x => if x.1 = m then loadRate R x.2 else 0).sum = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        refine ite_eq_right fun h : z.1 = m => hn.1 ?_
        rw [hx, ← h]
        exact List.mem_map_of_mem hz
      rw [ite_eq_left hx, hz, add_zero]
      exact hx ▸ loadRate_le h0 h01 h2 ha.1
    · rw [ite_eq_right hx, zero_add]
      exact ih hn.2 ha.2

end Grid

end AGP
