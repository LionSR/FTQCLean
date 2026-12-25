/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.GridCells

/-!
# The places of the qubits of a scheduled circuit

A qubit of a circuit placed on a lattice visits several sites. This file numbers them: `stops σ P q`
is the list of the sites that the qubit `q` has visited in the program `P`, that of its preparation
and those at which its moves have arrived, and `slot σ P q` is the number of the site at which it
is now. For a program whose qubits walk along the schedule (`CSSTower.Walk`), the number and the
sites are those of the walk (`AGP.Grid.walk_inv`), and every location but a preparation follows
a location of the same qubit at the time step before (`AGP.Grid.exists_prev`).

## Main definitions

* `AGP.Grid.stops`, `AGP.Grid.slot`: the sites visited by a qubit; the number of the present one.
* `AGP.Grid.wst`: the states of the qubits before a location.

## Main statements

* `AGP.Grid.walk_inv`, `AGP.Grid.getD_stops`: the present site is the last one of the stops.
* `AGP.Grid.exists_prev`: **a qubit has a location at every time step.**
* `AGP.Grid.time_lt`: the locations of a qubit are in the order of time.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Section 15.2.2.
-/

namespace AGP

namespace Grid

open CSSTower (Sch QSt live Walk wend WPre wpost)

variable {Q L : Type} [DecidableEq Q]

/-- The site that a location adds to the stops of the qubit `q`. -/
def visit (σ : Sch) (q : Q) : CSSTower.Op Q → List (ℤ × ℤ)
  | .prep q' => if q' = q then [σ.2.2] else []
  | .wait q' => if q' = q ∧ σ.1 ≠ none then [σ.2.2 + unit σ.1] else []
  | _ => []

/-- **The sites visited by the qubit `q`** in a scheduled program. -/
def stops (σ : L → Sch) (P : List (L × CSSTower.Op Q)) (q : Q) : List (ℤ × ℤ) :=
  P.flatMap fun x => visit (σ x.1) q x.2

/-- **The number of the site at which the qubit `q` is** after a scheduled program. -/
def slot (σ : L → Sch) (P : List (L × CSSTower.Op Q)) (q : Q) : ℕ := (stops σ P q).length - 1

/-- **The states of the qubits before the location `m`.** -/
def wst (σ : L → Sch) (P : List (L × CSSTower.Op Q)) (m : ℕ) : Q → QSt :=
  wend σ (fun _ => none) (P.take m)

variable {σ : L → Sch} {P : List (L × CSSTower.Op Q)}

@[simp]
theorem unit_none : unit none = 0 := rfl

theorem stops_append (P' : List (L × CSSTower.Op Q)) (q : Q) :
    stops σ (P ++ P') q = stops σ P q ++ stops σ P' q :=
  List.flatMap_append

theorem stops_take_succ {m : ℕ} (hm : m < P.length) (q : Q) :
    stops σ (P.take (m + 1)) q = stops σ (P.take m) q ++ visit (σ P[m].1) q P[m].2 := by
  rw [List.take_add_one, stops_append, List.getElem?_eq_getElem hm]
  simp [stops]

theorem length_visit_le (a : Sch) (q : Q) (op : CSSTower.Op Q) : (visit a q op).length ≤ 1 := by
  cases op with
  | prep q' => by_cases h : q' = q <;> simp [visit, h]
  | wait q' => by_cases h : q' = q ∧ a.1 ≠ none <;> simp [visit, h]
  | cnot a c h => simp [visit]
  | meas q' => simp [visit]

theorem visit_of_notMem {a : Sch} {q : Q} {op : CSSTower.Op Q} (h : q ∉ op.supp) :
    visit a q op = [] := by
  cases op with
  | prep q' => exact ite_eq_right fun h' : q' = q => h (by simp [CSSTower.Op.supp, h'])
  | wait q' => exact ite_eq_right fun h' : q' = q ∧ _ => h (by simp [CSSTower.Op.supp, h'.1])
  | cnot a c hac => rfl
  | meas q' => rfl

theorem length_stops_take_le (m : ℕ) (q : Q) : (stops σ (P.take m) q).length ≤ m := by
  induction m with
  | zero => simp [stops]
  | succ m ih =>
    by_cases hm : m < P.length
    · rw [stops_take_succ hm, List.length_append]
      have := length_visit_le (σ P[m].1) q P[m].2
      omega
    · rw [List.take_of_length_le (by omega)] at ih ⊢
      omega

theorem slot_take_le (m : ℕ) (q : Q) : slot σ (P.take m) q ≤ m :=
  (Nat.sub_le _ _).trans (length_stops_take_le m q)

/-- The stops of a prefix are a prefix of the stops. -/
theorem stops_prefix {m m' : ℕ} (h : m ≤ m') (q : Q) :
    stops σ (P.take m) q <+: stops σ (P.take m') q := by
  obtain ⟨R, hR⟩ := List.take_prefix_take_left (l := P) h
  rw [← hR, stops_append]
  exact List.prefix_append _ _

theorem slot_mono {m m' : ℕ} (h : m ≤ m') (q : Q) :
    slot σ (P.take m) q ≤ slot σ (P.take m') q :=
  Nat.sub_le_sub_right (stops_prefix h q).length_le 1

/-! ### The walk by the number of the location -/

theorem wst_succ {m : ℕ} (hm : m < P.length) :
    wst σ P (m + 1) = wpost (σ P[m].1) (wst σ P m) P[m].2 := by
  rw [wst, wst, List.take_add_one, List.getElem?_eq_getElem hm, CSSTower.wend_append]
  rfl

theorem wpre_wst (hw : Walk σ (fun _ => none) P) {m : ℕ} (hm : m < P.length) :
    WPre (σ P[m].1) (wst σ P m) P[m].2 := by
  have h : P = P.take m ++ P[m] :: P.drop (m + 1) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  rw [h] at hw
  exact ((CSSTower.walk_append.mp hw).2).1

/-- **The stops follow the walk**: a qubit that is not prepared has visited no site and has no
location; the site of a live qubit is the last one of its stops, and its last location is at the
time step before. -/
theorem walk_inv (hw : Walk σ (fun _ => none) P) : ∀ m ≤ P.length, ∀ q,
    (wst σ P m q = none → stops σ (P.take m) q = [] ∧
      ∀ i (hi : i < P.length), i < m → q ∉ P[i].2.supp) ∧
    ∀ t p, wst σ P m q = live t p → (stops σ (P.take m) q).getLast? = some p ∧
      (∀ i (hi : i < P.length), i < m → q ∈ P[i].2.supp → (σ P[i].1).2.1 < t) ∧
      ∃ i, ∃ hi : i < P.length, i < m ∧ q ∈ P[i].2.supp ∧ (σ P[i].1).2.1 + 1 = t ∧
        stops σ (P.take (i + 1)) q = stops σ (P.take m) q
  | 0, _, q => ⟨fun _ => ⟨by simp [stops], fun i _ h => absurd h (Nat.not_lt_zero i)⟩,
      fun t p h => by simp [wst] at h⟩
  | m + 1, hm, q => by
    have hm' : m < P.length := hm
    obtain ⟨ih1, ih2⟩ := walk_inv hw m (Nat.le_of_lt hm') q
    have hpre := wpre_wst hw hm'
    have hs := wst_succ (σ := σ) hm'
    have ht := stops_take_succ (σ := σ) hm' q
    by_cases hq : q ∈ P[m].2.supp
    · -- the location `m` acts on `q`
      have hall : ∀ i (hi : i < P.length), i < m → q ∈ P[i].2.supp →
          (σ P[i].1).2.1 < (σ P[m].1).2.1 := by
        intro i hi him hqi
        generalize P[m] = x at hpre hq
        obtain ⟨l, op⟩ := x
        cases op with
        | prep q' =>
          obtain rfl : q = q' := by simpa [CSSTower.Op.supp] using hq
          exact absurd hqi ((ih1 hpre.2).2 i hi him)
        | wait q' =>
          obtain rfl : q = q' := by simpa [CSSTower.Op.supp] using hq
          exact (ih2 _ _ hpre).2.1 i hi him hqi
        | meas q' =>
          obtain rfl : q = q' := by simpa [CSSTower.Op.supp] using hq
          exact (ih2 _ _ hpre.2).2.1 i hi him hqi
        | cnot a c hac =>
          rcases (by simpa [CSSTower.Op.supp] using hq : q = a ∨ q = c) with rfl | rfl
          · exact (ih2 _ _ hpre.2.1).2.1 i hi him hqi
          · exact (ih2 _ _ hpre.2.2).2.1 i hi him hqi
      have hpost : wst σ P (m + 1) q ≠ none ∧ ∀ t p, wst σ P (m + 1) q = live t p →
          t = (σ P[m].1).2.1 + 1 ∧ (stops σ (P.take (m + 1)) q).getLast? = some p := by
        rw [hs, ht]
        generalize P[m] = x at hpre hq
        obtain ⟨l, op⟩ := x
        cases op with
        | prep q' =>
          obtain rfl : q = q' := by simpa [CSSTower.Op.supp] using hq
          simp [wpost, visit, (ih1 hpre.2).1, eq_comm]
        | wait q' =>
          obtain rfl : q = q' := by simpa [CSSTower.Op.supp] using hq
          have h1 := (ih2 _ _ hpre).1
          by_cases hd : (σ l).1 = none
          · simp [wpost, visit, hd, h1, unit_none, eq_comm]
          · simp [wpost, visit, hd, eq_comm]
        | meas q' =>
          obtain rfl : q = q' := by simpa [CSSTower.Op.supp] using hq
          simp [wpost]
        | cnot a c hac =>
          rcases (by simpa [CSSTower.Op.supp] using hq : q = a ∨ q = c) with rfl | rfl
          · simp [wpost, visit, hac, (ih2 _ _ hpre.2.1).1, eq_comm]
          · simp [wpost, visit, (ih2 _ _ hpre.2.2).1, eq_comm]
      refine ⟨fun h => absurd h hpost.1, fun t p h => ?_⟩
      obtain ⟨rfl, h2⟩ := hpost.2 t p h
      refine ⟨h2, fun i hi him hqi => ?_, m, hm', Nat.lt_succ_self m, hq, rfl, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp him with him | rfl
      · exact (hall i hi him hqi).trans (Nat.lt_succ_self _)
      · exact Nat.lt_succ_self _
    · -- the location `m` does not act on `q`
      have h1 : wst σ P (m + 1) q = wst σ P m q := by
        rw [hs, CSSTower.wpost_of_notMem hq]
      have h2 : stops σ (P.take (m + 1)) q = stops σ (P.take m) q := by
        rw [ht, visit_of_notMem hq, List.append_nil]
      rw [h1, h2]
      refine ⟨fun h => ⟨(ih1 h).1, fun i hi him => ?_⟩, fun t p h => ⟨(ih2 t p h).1,
        fun i hi him hqi => ?_, ?_⟩⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp him with him | rfl
        · exact (ih1 h).2 i hi him
        · exact hq
      · rcases Nat.lt_succ_iff_lt_or_eq.mp him with him | rfl
        · exact (ih2 t p h).2.1 i hi him hqi
        · exact absurd hqi hq
      · obtain ⟨i, hi, him, h3⟩ := (ih2 t p h).2.2
        exact ⟨i, hi, him.trans (Nat.lt_succ_self m), h3⟩

/-- **The present site of a live qubit** is the site with its number on the whole stops. -/
theorem getD_stops (hw : Walk σ (fun _ => none) P) {m : ℕ} (hm : m ≤ P.length) {q : Q} {t : ℕ}
    {p : ℤ × ℤ} (h : wst σ P m q = live t p) :
    (stops σ P q).getD (slot σ (P.take m) q) 0 = p := by
  obtain ⟨h1, -⟩ := (walk_inv hw m hm q).2 t p h
  obtain ⟨R, hR⟩ := stops_prefix (σ := σ) (P := P) hm q
  rw [List.take_length] at hR
  rw [slot, ← hR]
  obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp h1
  rw [hl]
  simp

/-- The state of a qubit before a location that acts on it. -/
theorem wst_of_mem (hw : Walk σ (fun _ => none) P) {j : ℕ} (hj : j < P.length) {q : Q}
    (hq : q ∈ P[j].2.supp) :
    (wst σ P j q = none ∧ P[j].2 = .prep q) ∨ ∃ p, wst σ P j q = live (σ P[j].1).2.1 p := by
  have hpre := wpre_wst hw hj
  generalize P[j] = x at hpre hq
  obtain ⟨l, op⟩ := x
  cases op with
  | prep q' =>
    obtain rfl : q = q' := by simpa [CSSTower.Op.supp] using hq
    exact .inl ⟨hpre.2, rfl⟩
  | wait q' =>
    obtain rfl : q = q' := by simpa [CSSTower.Op.supp] using hq
    exact .inr ⟨_, hpre⟩
  | meas q' =>
    obtain rfl : q = q' := by simpa [CSSTower.Op.supp] using hq
    exact .inr ⟨_, hpre.2⟩
  | cnot a c hac =>
    rcases (by simpa [CSSTower.Op.supp] using hq : q = a ∨ q = c) with rfl | rfl
    · exact .inr ⟨_, hpre.2.1⟩
    · exact .inr ⟨_, hpre.2.2⟩

/-- **The locations of a qubit are in the order of time.** -/
theorem time_lt (hw : Walk σ (fun _ => none) P) {i j : ℕ} (hij : i < j) (hj : j < P.length) {q : Q}
    (hqi : q ∈ (P[i]'(hij.trans hj)).2.supp) (hqj : q ∈ P[j].2.supp) :
    (σ (P[i]'(hij.trans hj)).1).2.1 < (σ P[j].1).2.1 := by
  obtain ⟨h1, h2⟩ := walk_inv hw j hj.le q
  rcases wst_of_mem hw hj hqj with ⟨h, -⟩ | ⟨p, h⟩
  · exact absurd hqi ((h1 h).2 i _ hij)
  · exact (h2 _ _ h).2.1 i _ hij hqi

/-- **A qubit has a location at the time step before each of its locations** after the first one,
and it is at the same site. -/
theorem exists_prev (hw : Walk σ (fun _ => none) P) {i j : ℕ} (hij : i < j) (hj : j < P.length)
    {q : Q} (hqi : q ∈ (P[i]'(hij.trans hj)).2.supp) (hqj : q ∈ P[j].2.supp) :
    ∃ k, ∃ hk : k < P.length, q ∈ P[k].2.supp ∧ (σ P[k].1).2.1 + 1 = (σ P[j].1).2.1 ∧
      slot σ (P.take (k + 1)) q = slot σ (P.take j) q := by
  obtain ⟨h1, h2⟩ := walk_inv hw j hj.le q
  rcases wst_of_mem hw hj hqj with ⟨h, -⟩ | ⟨p, h⟩
  · exact absurd hqi ((h1 h).2 i _ hij)
  · obtain ⟨k, hk, -, h3, h4, h5⟩ := (h2 _ _ h).2.2
    exact ⟨k, hk, h3, h4, by rw [slot, slot, h5]⟩

end Grid

end AGP
