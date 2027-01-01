/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.CSSLoc
import FTQCLean.FT.Generic.Locality.PlaneTime
import FTQCLean.FT.Threshold.AGP.Grid.Slots
import FTQCLean.FT.Threshold.AGP.Grid.Tower

/-!
# The placed circuits as circuits on a square grid in time steps

A placed CSS circuit (`AGP.Grid.Placed`) is a circuit with a schedule: every location has a time and
the site of its first qubit, and a wait location may move its qubit to a neighbouring site. This
file writes it as a circuit over the alphabet `Kit.cssAlphabet` (`AGP.Grid.kitOf`). A system is a
qubit with the number of the site that it visits, so a move is an exchange of the present system of
the qubit with its next one, which is in `|0⟩`. The systems have sites on the grid, and the circuit
satisfies the local notion `Kit.KSpec.OnGridInTime` of the library: it runs in time steps with a
location on every system in use, a site holds one system in use at a time, and the two systems of
a location are neighbours (`AGP.Grid.kitOf_onGridInTime`). For a circuit on two lines all sites are
in the rows `0` and `1` (`AGP.Grid.exists_site_of_blk`).

## Main definitions

* `AGP.Grid.seat`: the system of a qubit before a location.
* `AGP.Grid.kitOf`: **the placed circuit over the gate alphabet.**

## Main statements

* `AGP.Grid.kitOf_onGridInTime`: **a placed circuit is a circuit on the square grid in time
  steps.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Section 15.2.2.
-/

open Finset

namespace AGP

namespace Grid

open CSSTower (Sch QSt live Walk wend WPre wpost)
open HilbertMB HilbertMB.Kit

/-! ### The systems of the qubits -/

section Seat

variable {Q L : Type} [DecidableEq Q] {σ : L → Sch} {P : List (L × CSSTower.Op Q)}

theorem slot_le_length (m : ℕ) (q : Q) : slot σ (P.take m) q < P.length + 1 := by
  rcases Nat.le_total m P.length with h | h
  · exact Nat.lt_succ_of_le ((slot_take_le m q).trans h)
  · have h1 := slot_take_le (σ := σ) (P := P) P.length q
    rw [List.take_length] at h1
    rw [List.take_of_length_le h]
    exact Nat.lt_succ_of_le h1

variable (σ P) in
/-- **The system of the qubit `q` before the location `m`**: the qubit with the number of the site
at which it is. -/
def seat (m : ℕ) (q : Q) : Q × Fin (P.length + 1) := (q, ⟨slot σ (P.take m) q, slot_le_length m q⟩)

theorem seat_injective (m : ℕ) : Function.Injective (seat σ P m) := fun _ _ h =>
  congrArg Prod.fst h

theorem seat_eq_iff {m m' : ℕ} {q q' : Q} :
    seat σ P m q = seat σ P m' q' ↔ q = q' ∧ slot σ (P.take m) q = slot σ (P.take m') q' := by
  simp [seat, Prod.ext_iff]

variable (σ P) in
/-- The site of a system: the site with its number on the way of the qubit. -/
def pt (x : Q × Fin (P.length + 1)) : ℤ × ℤ := (stops σ P x.1).getD x.2 0

theorem pt_seat (hw : Walk σ (fun _ => none) P) {m : ℕ} (hm : m ≤ P.length) {q : Q} {t : ℕ}
    {p : ℤ × ℤ} (h : wst σ P m q = live t p) : pt σ P (seat σ P m q) = p :=
  getD_stops hw hm h

/-- Whether a location moves its qubit. -/
def mvOf (a : Sch) : Bool := a.1.isSome

theorem slot_succ_of_visit {m : ℕ} (hm : m < P.length) {q : Q}
    (h : visit (σ P[m].1) q P[m].2 = []) :
    slot σ (P.take (m + 1)) q = slot σ (P.take m) q := by
  rw [slot, slot, stops_take_succ hm, h, List.append_nil]

/-- **The systems of the qubits after a location**, and the sites of a location: a qubit that is
not moved keeps its system. -/
theorem nextSeat (hw : Walk σ (fun _ => none) P) {m : ℕ} (hm : m < P.length) :
    NextSeat (seat σ P m) (seat σ P (m + 1)) (mvOf (σ P[m].1)) P[m].2 := by
  have hpre := wpre_wst hw hm
  have hs : ∀ q, visit (σ P[m].1) q P[m].2 = [] → seat σ P (m + 1) q = seat σ P m q :=
    fun q hq => seat_eq_iff.mpr ⟨rfl, slot_succ_of_visit hm hq⟩
  have hv := fun q => stops_take_succ (σ := σ) hm q
  have hinv := walk_inv hw m hm.le
  generalize P[m] = x at hpre hs hv
  obtain ⟨l, op⟩ := x
  cases op with
  | cnot a c hac => exact funext fun q => hs q rfl
  | meas q' => exact funext fun q => hs q rfl
  | prep q' =>
    refine funext fun q => ?_
    by_cases hq : q' = q
    · subst hq
      have h1 := ((hinv q').1 hpre).1
      refine seat_eq_iff.mpr ⟨rfl, ?_⟩
      rw [slot, slot, hv q', h1]
      simp [visit]
    · exact hs q (by simp [visit, hq])
  | wait q' =>
    cases hd : (σ l).1 with
    | none =>
      rw [mvOf, hd]
      exact funext fun q => hs q (by simp [visit, hd])
    | some d =>
      rw [mvOf, hd]
      have h1 := ((hinv q').2 _ _ hpre).1
      have h2 : slot σ (P.take (m + 1)) q' = slot σ (P.take m) q' + 1 := by
        obtain ⟨r, hr⟩ := List.getLast?_eq_some_iff.mp h1
        rw [slot, slot, hv q', hr]
        simp [visit, hd]
      refine ⟨fun h => ?_, funext fun q => ?_⟩
      · have := (seat_eq_iff.mp h).2
        omega
      · by_cases hq : q = q'
        · subst hq
          simp
        · have h3 : seat σ P m q ≠ seat σ P (m + 1) q' := fun h => hq (seat_eq_iff.mp h).1
          rw [hs q (by simp [visit, Ne.symm hq]), Function.comp_apply,
            Equiv.swap_apply_of_ne_of_ne ((seat_injective m).ne hq) h3]

/-- **The sites of the systems of a location are the sites of its schedule**: `seat m q` and
`seat (m + 1) q` for its qubits `q`; different systems are at different sites. -/
theorem covers_pt (hw : Walk σ (fun _ => none) P) {m : ℕ} (hm : m < P.length) :
    (∀ q ∈ P[m].2.supp, Covers (σ P[m].1) (pt σ P (seat σ P m q)) ∧
      Covers (σ P[m].1) (pt σ P (seat σ P (m + 1) q))) ∧
    ∀ q ∈ P[m].2.supp, ∀ q' ∈ P[m].2.supp, ∀ x y, (x = seat σ P m q ∨ x = seat σ P (m + 1) q) →
      (y = seat σ P m q' ∨ y = seat σ P (m + 1) q') → x ≠ y →
        (σ P[m].1).1 ≠ none ∧ ((pt σ P x = (σ P[m].1).2.2 ∧
          pt σ P y = (σ P[m].1).2.2 + unit (σ P[m].1).1) ∨
          (pt σ P y = (σ P[m].1).2.2 ∧ pt σ P x = (σ P[m].1).2.2 + unit (σ P[m].1).1)) := by
  have hpre := wpre_wst hw hm
  have hn := nextSeat hw hm
  have hs := wst_succ (σ := σ) hm
  have h1 : ∀ q t p, wst σ P m q = live t p → pt σ P (seat σ P m q) = p :=
    fun q t p h => pt_seat hw hm.le h
  have h2 : ∀ q t p, wst σ P (m + 1) q = live t p → pt σ P (seat σ P (m + 1) q) = p :=
    fun q t p h => pt_seat hw hm h
  generalize P[m] = x at hpre hn hs
  obtain ⟨l, op⟩ := x
  cases op with
  | prep q =>
    have hk : seat σ P (m + 1) = seat σ P m := hn
    have h3 : pt σ P (seat σ P m q) = (σ l).2.2 := by
      rw [← hk]
      exact h2 q ((σ l).2.1 + 1) _ (by rw [hs]; simp [wpost])
    simp only [CSSTower.Op.supp, List.mem_singleton, forall_eq, hk, or_self, h3]
    exact ⟨⟨.inl rfl, .inl rfl⟩, fun x y hx hy h => absurd (hx.trans hy.symm) h⟩
  | meas q =>
    have hk : seat σ P (m + 1) = seat σ P m := hn
    have h3 : pt σ P (seat σ P m q) = (σ l).2.2 := h1 q _ _ hpre.2
    simp only [CSSTower.Op.supp, List.mem_singleton, forall_eq, hk, or_self, h3]
    exact ⟨⟨.inl rfl, .inl rfl⟩, fun x y hx hy h => absurd (hx.trans hy.symm) h⟩
  | cnot a c hac =>
    have hk : seat σ P (m + 1) = seat σ P m := hn
    have h3 : pt σ P (seat σ P m a) = (σ l).2.2 := h1 a _ _ hpre.2.1
    have h4 : pt σ P (seat σ P m c) = (σ l).2.2 + unit (σ l).1 := h1 c _ _ hpre.2.2
    simp only [CSSTower.Op.supp, hk, or_self, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, h3, h4]
    refine ⟨⟨⟨.inl rfl, .inl rfl⟩, .inr rfl, .inr rfl⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact fun x y hx hy h => absurd (hx.trans hy.symm) h
    · rintro x y rfl rfl -
      exact ⟨hpre.1, .inl ⟨h3, h4⟩⟩
    · rintro x y rfl rfl -
      exact ⟨hpre.1, .inr ⟨h3, h4⟩⟩
    · exact fun x y hx hy h => absurd (hx.trans hy.symm) h
  | wait q =>
    have h3 : pt σ P (seat σ P m q) = (σ l).2.2 := h1 q _ _ hpre
    have h4 : pt σ P (seat σ P (m + 1) q) = (σ l).2.2 + unit (σ l).1 :=
      h2 q ((σ l).2.1 + 1) _ (by rw [hs]; simp [wpost])
    simp only [CSSTower.Op.supp, List.mem_singleton, forall_eq]
    refine ⟨⟨.inl h3, .inr h4⟩, fun x y hx hy h => ?_⟩
    have h5 : seat σ P m q ≠ seat σ P (m + 1) q := by
      rintro h5
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
    have h6 : (σ l).1 ≠ none := fun h6 => h5 (by
      rw [mvOf, h6] at hn
      exact (congrFun hn q).symm)
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl h
    · exact ⟨h6, .inl ⟨h3, h4⟩⟩
    · exact ⟨h6, .inr ⟨h3, h4⟩⟩
    · exact absurd rfl h

end Seat

/-! ### The circuit over the alphabet -/

section Kit

variable {Out : Type} (C : CSSTower.Circuit Out) (σ : C.L → Sch)

omit σ in
theorem lt_length {C : CSSTower.Circuit Out} (h2 : 2 ≤ C.prog.length)
    (j : Fin (C.prog.length - 2 + 2)) : j.val < C.prog.length := by
  have := j.isLt
  omega

/-- **A placed circuit over the gate alphabet** `Kit.cssAlphabet`: its locations in their order on
the systems `seat`, all in `|0⟩` at the start, the record as the classical memory. -/
noncomputable def kitOf (hw : Walk σ (fun _ => none) C.prog) (h2 : 2 ≤ C.prog.length) :
    KSpec cssAlphabet Out where
  n := C.prog.length - 2
  B := C.Q × Fin (C.prog.length + 1)
  M := C.L → Bool
  neB := by
    have h : 0 < C.prog.length := by omega
    have h1 : C.prog[0].2.supp ≠ [] := by cases C.prog[0].2 <;> simp [CSSTower.Op.supp]
    exact ⟨(List.exists_mem_of_ne_nil _ h1).choose, 0⟩
  circ :=
    { prog :=
        { sh := fun j => shOf (C.basis (C.prog[j.val]'(lt_length h2 j)).1)
            (mvOf (σ (C.prog[j.val]'(lt_length h2 j)).1)) (C.prog[j.val]'(lt_length h2 j)).2
          pos := fun j => sysOf (seat_injective j.val) _ _ _ (nextSeat hw (lt_length h2 j))
          sel := fun _ _ => ()
          upd := fun j r v => updOf _ (C.prog[j.val]'(lt_length h2 j)).1 _ _ v r }
      input := Pi.single 0 1
      input_norm := by simp [dotProduct, Pi.single_apply]
      m0 := 0
      read := fun r _ => C.readout r }

variable {C σ} {hw : Walk σ (fun _ => none) C.prog} {h2 : 2 ≤ C.prog.length}

/-- **The systems of a location**: those of its qubits, before and after it. -/
theorem mem_blk_kitOf (j : Fin (C.prog.length - 2 + 2)) (x : C.Q × Fin (C.prog.length + 1)) :
    x ∈ (kitOf C σ hw h2).circ.prog.blk j ↔
      ∃ q ∈ (C.prog[j.val]'(lt_length h2 j)).2.supp,
        x = seat σ C.prog j q ∨ x = seat σ C.prog (j + 1) q :=
  mem_sysOf (seat_injective j.val) _ _ _ (nextSeat hw (lt_length h2 j)) x

/-- The time step of a location. -/
def timeOf (σ : C.L → Sch) (h2 : 2 ≤ C.prog.length) (j : Fin (C.prog.length - 2 + 2)) : ℕ :=
  (σ (C.prog[j.val]'(lt_length h2 j)).1).2.1

/-- **A system in use at a time step has a location in it.** -/
theorem exists_mem_blk_of_inUse {A : Alphabet F2} {V Mm : Type} {n : ℕ} {P : Prog A V Mm n}
    {τ : Fin (n + 2) → ℕ} (h : P.IsFull τ) {x : V} {t : ℕ} (hx : P.InUse τ x t) :
    ∃ k, x ∈ P.blk k ∧ τ k = t := by
  obtain ⟨i, j, hi, hj, h1, h2⟩ := hx
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h2
  induction d generalizing j with
  | zero => exact ⟨j, hj, hd⟩
  | succ d ih =>
    obtain ⟨k, hk, hk'⟩ := h i j x hi hj (by omega)
    exact ih k hk (by omega) (by omega)

/-- A translation of the grid that brings the sites of a schedule to coordinates `≥ 0`. -/
theorem exists_shift {L : Type} [Finite L] (σ : L → Sch) :
    ∃ X Y : ℕ, (OnLines σ → Y = 0) ∧ ∀ l p, Covers (σ l) p → 0 ≤ p.1 + X ∧ 0 ≤ p.2 + Y := by
  classical
  have := Fintype.ofFinite L
  refine ⟨∑ l, ((σ l).2.2.1.natAbs + 1),
    if OnLines σ then 0 else ∑ l, ((σ l).2.2.2.natAbs + 1), fun h => ite_eq_left h,
    fun l p hp => ?_⟩
  have h1 := Finset.single_le_sum (f := fun l => (σ l).2.2.1.natAbs + 1) (fun _ _ => Nat.zero_le _)
    (mem_univ l)
  have h2 := Finset.single_le_sum (f := fun l => (σ l).2.2.2.natAbs + 1) (fun _ _ => Nat.zero_le _)
    (mem_univ l)
  have h3 : ∀ d, -1 ≤ (unit d).1 ∧ -1 ≤ (unit d).2 := by decide
  have h4 : -(((σ l).2.2.1.natAbs + 1 : ℕ) : ℤ) ≤ p.1 ∧
      -(((σ l).2.2.2.natAbs + 1 : ℕ) : ℤ) ≤ p.2 := by
    have h5 := h3 (σ l).1
    rcases hp with rfl | rfl
    · omega
    · simp only [Prod.fst_add, Prod.snd_add]
      omega
  refine ⟨by omega, ?_⟩
  split_ifs with h
  · rcases h l p hp with h6 | h6 <;> omega
  · omega

theorem gridAdj_unit {p : ℤ × ℤ} {d : Option (Fin 4)} (hd : d ≠ none) {X Y : ℤ}
    (h1 : 0 ≤ p.1 + X) (h2 : 0 ≤ p.2 + Y) (h3 : 0 ≤ (p + unit d).1 + X)
    (h4 : 0 ≤ (p + unit d).2 + Y) :
    Geometry.GridAdj ((p.1 + X).toNat, (p.2 + Y).toNat)
      (((p + unit d).1 + X).toNat, ((p + unit d).2 + Y).toNat) := by
  obtain _ | d := d
  · exact absurd rfl hd
  · fin_cases d <;> simp only [unit, Prod.fst_add, Prod.snd_add, Geometry.GridAdj] at * <;> omega

/-! ### The sites of a program on the systems of the qubits

The next statements hold for every program, over any alphabet, whose locations act on the systems of
the qubits of the placed circuit before and after them. -/

section OnSeats

variable {A : Alphabet F2} {Mm : Type}
  {P : Prog A (C.Q × Fin (C.prog.length + 1)) Mm (C.prog.length - 2)}
  (hP : ∀ j x, x ∈ P.blk j ↔ ∃ q ∈ (C.prog[j.val]'(lt_length h2 j)).2.supp,
    x = seat σ C.prog j q ∨ x = seat σ C.prog (j + 1) q)

include hw hP in
/-- Locations that are not in the order of their time steps act on different systems. -/
theorem disjoint_blk {i j : Fin (C.prog.length - 2 + 2)} (hij : i < j)
    (hτ : timeOf σ h2 j ≤ timeOf σ h2 i) : Disjoint (P.blk i) (P.blk j) := by
  rw [Finset.disjoint_left]
  intro x hi hj
  obtain ⟨q, hq, hx⟩ := (hP i x).mp hi
  obtain ⟨q', hq', hx'⟩ := (hP j x).mp hj
  have h1 : q = q' := by
    rcases hx with rfl | rfl <;> rcases hx' with h | h <;> exact (seat_eq_iff.mp h).1
  subst h1
  exact absurd (time_lt hw hij (lt_length h2 j) hq hq') (Nat.not_lt.mpr hτ)

/-- Different locations have different labels. -/
theorem label_ne {i j : Fin (C.prog.length - 2 + 2)} (hij : i < j) :
    (C.prog[i.val]'(lt_length h2 i)).1 ≠ (C.prog[j.val]'(lt_length h2 j)).1 := by
  intro h
  have h1 := (List.nodup_iff_injective_get.mp C.nodup)
  have h3 := h1 (a₁ := ⟨i, by simpa using lt_length h2 i⟩) (a₂ := ⟨j, by
    simpa using lt_length h2 j⟩) (by simpa using h)
  exact absurd (congrArg Fin.val h3) (Nat.ne_of_lt hij)

include hw hP in
/-- **A system has a location in every time step between two of its locations.** -/
theorem isFull_of_blk : P.IsFull (timeOf σ h2) := by
  intro i j x hi hj hτ
  obtain ⟨q, hq, hx⟩ := (hP i x).mp hi
  obtain ⟨q', hq', hx'⟩ := (hP j x).mp hj
  have h1 : q = q' := by
    rcases hx with rfl | rfl <;> rcases hx' with h | h <;> exact (seat_eq_iff.mp h).1
  subst h1
  have hij : i.val < j.val := by
    rcases Nat.lt_trichotomy i.val j.val with h | h | h
    · exact h
    · exact absurd hτ (by rw [Fin.ext h]; exact lt_irrefl _)
    · exact absurd (time_lt hw h (lt_length h2 i) hq' hq) (Nat.not_lt.mpr hτ.le)
  obtain ⟨k, hk, hqk, ht, hs⟩ := exists_prev hw hij (lt_length h2 j) hq hq'
  refine ⟨⟨k, show k < C.prog.length - 2 + 2 by omega⟩,
    (hP _ x).mpr ⟨q, hqk, .inr ?_⟩, ht⟩
  have h3 : x = seat σ C.prog j q := by
    rcases hx' with h | h
    · exact h
    · -- the system before `j` comes after that before `i + 1`, so `x` is the one before `j`
      have h4 : slot σ (C.prog.take (j + 1)) q ≤ slot σ (C.prog.take j) q := by
        rcases hx with h' | h'
        · rw [← (seat_eq_iff.mp (h'.symm.trans h)).2]
          exact slot_mono hij.le q
        · rw [← (seat_eq_iff.mp (h'.symm.trans h)).2]
          exact slot_mono hij q
      exact h.trans (seat_eq_iff.mpr ⟨rfl, le_antisymm h4 (slot_mono (Nat.le_succ _) q)⟩)
  exact h3.trans (seat_eq_iff.mpr ⟨rfl, hs.symm⟩)

include hw hP in
/-- **The sites of a placed circuit**: it runs in time steps with a location on every system in
use, a site holds one system in use at a time, the systems of a location are neighbours; the sites
of a circuit on two lines are in the rows `0` and `1`. -/
theorem exists_site_of_blk (ha : Apart σ) :
    ∃ site : C.Q × Fin (C.prog.length + 1) → ℕ × ℕ,
      (∀ x y t, P.InUse (timeOf σ h2) x t →
        P.InUse (timeOf σ h2) y t → site x = site y → x = y) ∧
      (∀ i c c', c ≠ c' → Geometry.GridAdj (site (P.pos i c))
        (site (P.pos i c'))) ∧
      (OnLines σ → ∀ i, ∀ x ∈ P.blk i, (site x).2 < 2) := by
  obtain ⟨X, Y, hY, hXY⟩ := exists_shift σ
  have hcov : ∀ i, ∀ x ∈ P.blk i,
      Covers (σ (C.prog[i.val]'(lt_length h2 i)).1) (pt σ C.prog x) := by
    intro i x hx
    obtain ⟨q, hq, hx⟩ := (hP i x).mp hx
    obtain ⟨h3, h4⟩ := (covers_pt hw (lt_length h2 i)).1 q hq
    rcases hx with rfl | rfl
    · exact h3
    · exact h4
  -- two systems of a location
  have hpair : ∀ i, ∀ x ∈ P.blk i,
      ∀ y ∈ P.blk i, x ≠ y →
      (σ (C.prog[i.val]'(lt_length h2 i)).1).1 ≠ none ∧
        ((pt σ C.prog x = (σ (C.prog[i.val]'(lt_length h2 i)).1).2.2 ∧
          pt σ C.prog y = (σ (C.prog[i.val]'(lt_length h2 i)).1).2.2 +
            unit (σ (C.prog[i.val]'(lt_length h2 i)).1).1) ∨
          (pt σ C.prog y = (σ (C.prog[i.val]'(lt_length h2 i)).1).2.2 ∧
          pt σ C.prog x = (σ (C.prog[i.val]'(lt_length h2 i)).1).2.2 +
            unit (σ (C.prog[i.val]'(lt_length h2 i)).1).1)) := by
    intro i x hx y hy hxy
    obtain ⟨q, hq, hx⟩ := (hP i x).mp hx
    obtain ⟨q', hq', hy⟩ := (hP i y).mp hy
    exact (covers_pt hw (lt_length h2 i)).2 q hq q' hq' x y hx hy hxy
  have hadj : ∀ i, ∀ x ∈ P.blk i,
      ∀ y ∈ P.blk i, x ≠ y →
      Geometry.GridAdj (((pt σ C.prog x).1 + X).toNat, ((pt σ C.prog x).2 + Y).toNat)
        (((pt σ C.prog y).1 + X).toNat, ((pt σ C.prog y).2 + Y).toNat) := by
    intro i x hx y hy hxy
    have hx' := hXY _ _ (hcov i x hx)
    have hy' := hXY _ _ (hcov i y hy)
    obtain ⟨hd, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := hpair i x hx y hy hxy
    · rw [h3] at hx'
      rw [h4] at hy'
      rw [h3, h4]
      exact gridAdj_unit hd hx'.1 hx'.2 hy'.1 hy'.2
    · rw [h3] at hy'
      rw [h4] at hx'
      rw [h3, h4]
      exact Geometry.GridAdj.symm (gridAdj_unit hd hy'.1 hy'.2 hx'.1 hx'.2)
  refine ⟨fun x => (((pt σ C.prog x).1 + X).toNat, ((pt σ C.prog x).2 + Y).toNat),
    fun x y t hx hy hxy => ?_, fun i c c' hc => ?_, fun hl i x hx => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := exists_mem_blk_of_inUse (isFull_of_blk (hw := hw) hP) hx
    obtain ⟨j, hj, hτ⟩ := exists_mem_blk_of_inUse (isFull_of_blk (hw := hw) hP) hy
    have hx' := hXY _ _ (hcov i x hi)
    have hy' := hXY _ _ (hcov j y hj)
    have hp : pt σ C.prog x = pt σ C.prog y := by
      simp only [Prod.mk.injEq] at hxy
      ext <;> omega
    have hij : (C.prog[i.val]'(lt_length h2 i)).1 = (C.prog[j.val]'(lt_length h2 j)).1 := by
      by_contra hne
      exact ha _ _ hne hτ.symm _ (hcov i x hi) (hp ▸ hcov j y hj)
    have hij' : i = j := by
      have h3 := List.nodup_iff_injective_get.mp C.nodup
        (a₁ := ⟨i, by simpa using lt_length h2 i⟩) (a₂ := ⟨j, by simpa using lt_length h2 j⟩)
        (by simpa using hij)
      exact Fin.ext (Fin.mk.inj h3)
    subst hij'
    by_contra hne
    have h4 := hadj i x hi y hj hne
    rw [hp] at h4
    simp only [Geometry.GridAdj] at h4
    omega
  · exact hadj i _ (mem_map_of_mem _ (mem_univ c)) _ (mem_map_of_mem _ (mem_univ c'))
      (P.pos i |>.injective.ne hc)
  · have h3 := hl _ _ (hcov i x hx)
    have h4 := hY hl
    simp only
    omega

end OnSeats

/-- **The order of the locations is that of a schedule.** -/
theorem isSched_kitOf : (kitOf C σ hw h2).circ.prog.IsSched id (timeOf σ h2) :=
  fun i j hij hτ => ⟨by
    rw [Finset.image_id, Finset.image_id]
    exact disjoint_blk (hw := hw) mem_blk_kitOf hij hτ,
    fun _ _ => rfl, fun _ _ => rfl, fun r v w => updOf_comm (label_ne (h2 := h2) hij) v w r⟩

/-- **A placed circuit is a circuit on the square grid in time steps** (Gottesman, Definition 10.1,
Section 15.2.2). -/
theorem kitOf_onGridInTime (ha : Apart σ) : (kitOf C σ hw h2).OnGridInTime := by
  obtain ⟨site, h3, h4, -⟩ := exists_site_of_blk (hw := hw) (h2 := h2) mem_blk_kitOf ha
  exact ⟨site, timeOf σ h2, isSched_kitOf, isFull_of_blk (hw := hw) mem_blk_kitOf, h3, h4⟩

end Kit

end Grid

end AGP
