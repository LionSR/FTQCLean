/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Scheduling.Refine

/-!
# A circuit on two parallel lines

Gottesman, Section 15.2.2, Figure 15.3: a circuit whose systems lie on a line and whose locations
act on systems at a distance at most `R` is performed on two parallel lines. The first line holds
the systems of the circuit, the second one is the lane on which the locations between distant
systems are routed, by at most `D` locations each. One time step of the circuit becomes a period of
`(R + 1) D + 1` time steps. After one step in which every system waits, the locations are performed
in `R + 1` turns of `D` steps, those whose first system is at a position congruent to `c` modulo
`R + 1` in the turn `c`, so that two locations of one turn use disjoint parts of the lane. All
systems without a location wait, on both lines.

A wait location of the lane during the turn of a location that uses this part of the lane belongs to
this location, and a wait location of the first line belongs to the location of the circuit that
acts on this system in the period. The other wait locations of the lane belong to no location: they
act before the lane is used or after it, and nothing is assumed about its state. Hence at most
`2 (R + 1) ((R + 1) D + 1)` locations belong to one location of the circuit, whatever its length and
the number of its systems.

## Main definitions

* `Kit.LocData.IsCore`: a list of locations that performs a location elsewhere.
* `Kit.Strip`: the data of the arrangement; `Kit.Strip.locs`, `Kit.Strip.time`, `Kit.Strip.own`.

## Main statements

* `Kit.Strip.refines`: **the arrangement performs the circuit.**
* `Kit.Strip.prod_own_le`: the rate of the faults that belong to a location.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.2.2, Figure 15.3.
-/

open Finset Matrix

namespace HilbertMB

namespace Kit

open HilbertStrip Compile

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb}

/-- **A list of locations that performs the location `i` on the systems `ι b`** (Gottesman,
Section 15.2.2), with the outcome `out`: the parameters are functions of that of `i`, and the
memory is changed as by `i`. -/
structure LocData.IsCore {V V' Mm I : Type} [Fintype V'] [DecidableEq V'] (D : LocData A V Mm I)
    (i : I) (ι : V ↪ V') {L : ℕ} (C : LocData A V' Mm (Fin L))
    (out : (∀ r, A.Ov (C.sh r)) → A.Ov (D.sh i)) : Prop where
  memL : ∀ v m, C.memL v (List.finRange L) m = D.upd i m (out v)
  ops : ∀ v m, C.ops (fun _ => False) v (List.finRange L) m ≤
    (locSp (D.sh i) False (D.sel i m) (out v)).map (liftA ((D.pos i).trans ι)).toLinearMap
  sel : ∀ r m m', D.sel i m = D.sel i m' → C.sel r m = C.sel r m'
  upd : ∀ r, (∀ m w, C.upd r m w = m) ∨
    ∃ h : A.Ov (C.sh r) → A.Ov (D.sh i), ∀ m w, C.upd r m w = D.upd i m (h w)

/-- **The arrangement of a circuit on two lines** (Gottesman, Section 15.2.2, Figure 15.3): the
position `x b` of every system, the time step `τ i` of every location, the first position `lo i` of
its systems, which lie in `lo i, …, lo i + R`, a list of at most `D` locations on the two lines
that performs it, and a wait location for every system of the two lines. -/
structure Strip {Out : Type} (s : KSpec A Out) (N R D : ℕ) where
  /-- The positions of the systems. -/
  x : s.B ↪ Fin N
  /-- The time steps of the locations. -/
  τ : Fin (s.n + 2) → ℕ
  isSched : s.circ.prog.IsSched id τ
  isFull : s.circ.prog.IsFull τ
  /-- The first position of a location. -/
  lo : Fin (s.n + 2) → ℕ
  exists_lo : ∀ i, ∃ b ∈ s.circ.prog.blk i, (x b).val = lo i
  lo_le : ∀ i, ∀ b ∈ s.circ.prog.blk i, lo i ≤ x b ∧ x b ≤ lo i + R
  /-- The number of locations that perform a location. -/
  L : Fin (s.n + 2) → ℕ
  L_le : ∀ i, L i ≤ D
  /-- The locations that perform a location. -/
  core : ∀ i, LocData A (Fin N × Bool) s.M (Fin (L i))
  /-- The outcome of a location. -/
  out : ∀ i, (∀ r, A.Ov ((core i).sh r)) → A.Ov (s.circ.prog.sh i)
  isCore : ∀ i, s.circ.prog.data.IsCore i (x.trans ⟨fun p => (p, false), fun _ _ h =>
    congrArg Prod.fst h⟩) (core i) (out i)
  core_mem : ∀ i r, ∀ z ∈ univ.map ((core i).pos r), if z.2 then lo i ≤ z.1 ∧ z.1 ≤ lo i + R else
    ∃ b ∈ s.circ.prog.blk i, x b = z.1
  /-- The wait locations. -/
  wait : Fin N × Bool → Σ σ : A.Sh, (Fin (A.ar σ) ↪ Fin N × Bool) × A.P σ
  wait_blk : ∀ z, univ.map (wait z).2.1 = {z}
  wait_le : ∀ z w, (locSp (wait z).1 False (wait z).2.2 w).map (liftA (wait z).2.1).toLinearMap ≤
    (1 : Submodule ℂ (Matrix (Fin N × Bool → Lb) (Fin N × Bool → Lb) ℂ))
  D_pos : 0 < D

namespace Strip

variable {Out : Type} {s : KSpec A Out} {N R D : ℕ} (S : Strip s N R D)

/-- The systems of the circuit on the first line. -/
def ι : s.B ↪ Fin N × Bool :=
  S.x.trans ⟨fun p => (p, false), fun _ _ h => congrArg Prod.fst h⟩

/-! ### The times -/

/-- The number of time steps of a period. -/
def per (R D : ℕ) : ℕ := (R + 1) * D + 1

/-- The first time step of the turn of a location. -/
def start (i : Fin (s.n + 2)) : ℕ := S.τ i * per R D + (1 + S.lo i % (R + 1) * D)

/-- The number of time steps. -/
def len : ℕ := (univ.sup S.τ + 1) * per R D

theorem per_pos : 0 < per R D := Nat.succ_pos _

theorem turn_le (i : Fin (s.n + 2)) {r : ℕ} (hr : r < D) :
    1 + S.lo i % (R + 1) * D + r < per R D := by
  have h1 : S.lo i % (R + 1) + 1 ≤ R + 1 := Nat.mod_lt _ (Nat.succ_pos R)
  have h2 := Nat.mul_le_mul_right D h1
  rw [per]
  rw [Nat.add_mul, one_mul] at h2
  omega

theorem add_div_per (i : Fin (s.n + 2)) {r : ℕ} (hr : r < per R D) :
    (S.τ i * per R D + r) / per R D = S.τ i := by
  rw [Nat.mul_comm, Nat.mul_add_div per_pos, Nat.div_eq_of_lt hr, Nat.add_zero]

theorem start_add_div (i : Fin (s.n + 2)) {r : ℕ} (hr : r < D) :
    (S.start i + r) / per R D = S.τ i := by
  rw [start, Nat.add_assoc]
  exact S.add_div_per i (S.turn_le i hr)

theorem start_div (i : Fin (s.n + 2)) : S.start i / per R D = S.τ i :=
  S.start_add_div i S.D_pos

theorem lt_start (i : Fin (s.n + 2)) : S.τ i * per R D < S.start i := by
  rw [start]
  omega

theorem mul_per_lt_len (i : Fin (s.n + 2)) {r : ℕ} (hr : r < per R D) :
    S.τ i * per R D + r < S.len := by
  have h : (S.τ i + 1) * per R D ≤ (univ.sup S.τ + 1) * per R D :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ (le_sup (f := S.τ) (mem_univ i)))
  rw [Nat.succ_mul] at h
  rw [len]
  omega

/-! ### The parts of the two lines used by a location -/

/-- **The systems at the disposal of the location `i` in the time step `t`**: its systems on the
first line during the period, and a part of the second line during its turn. -/
def Reg (i : Fin (s.n + 2)) (t : ℕ) (z : Fin N × Bool) : Prop :=
  if z.2 then (S.start i ≤ t ∧ t < S.start i + D) ∧ S.lo i ≤ z.1 ∧ z.1 ≤ S.lo i + R else
    t / per R D = S.τ i ∧ ∃ b ∈ s.circ.prog.blk i, S.x b = z.1

variable {S}

theorem reg_true {i : Fin (s.n + 2)} {t : ℕ} {p : Fin N} : S.Reg i t (p, true) ↔
    (S.start i ≤ t ∧ t < S.start i + D) ∧ S.lo i ≤ p ∧ p ≤ S.lo i + R := Iff.rfl

theorem reg_false {i : Fin (s.n + 2)} {t : ℕ} {p : Fin N} : S.Reg i t (p, false) ↔
    t / per R D = S.τ i ∧ ∃ b ∈ s.circ.prog.blk i, S.x b = p := by
  simp [Reg]

theorem Reg.div {i : Fin (s.n + 2)} {t : ℕ} {z : Fin N × Bool} (h : S.Reg i t z) :
    t / per R D = S.τ i := by
  obtain ⟨p, _ | _⟩ := z
  · exact (reg_false.1 h).1
  · obtain ⟨⟨h1, h2⟩, -⟩ := reg_true.1 h
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact S.start_add_div i (by omega)

theorem Reg.lo_le {i : Fin (s.n + 2)} {t : ℕ} {z : Fin N × Bool} (h : S.Reg i t z) :
    S.lo i ≤ z.1 ∧ z.1 ≤ S.lo i + R := by
  obtain ⟨p, _ | _⟩ := z
  · obtain ⟨-, b, hb, rfl⟩ := reg_false.1 h
    exact S.lo_le i b hb
  · exact (reg_true.1 h).2

variable (S) in
/-- Two locations of one time step on a common system are equal. -/
theorem eq_of_blk {i j : Fin (s.n + 2)} (h : S.τ i = S.τ j) {b : s.B}
    (hi : b ∈ s.circ.prog.blk i) (hj : b ∈ s.circ.prog.blk j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have h1 := (S.isSched i j hij h.ge).1
    rw [image_id, image_id] at h1
    exact absurd hj (disjoint_left.1 h1 hi)
  · exact hij
  · have h1 := (S.isSched j i hij h.le).1
    rw [image_id, image_id] at h1
    exact absurd hi (disjoint_left.1 h1 hj)

/-- **Every system is at the disposal of at most one location at a time.** -/
theorem Reg.eq {i j : Fin (s.n + 2)} {t : ℕ} {z : Fin N × Bool} (hi : S.Reg i t z)
    (hj : S.Reg j t z) : i = j := by
  have hτ := hi.div.symm.trans hj.div
  obtain ⟨p, _ | _⟩ := z
  · obtain ⟨-, b, hb, rfl⟩ := reg_false.1 hi
    obtain ⟨-, b', hb', h⟩ := reg_false.1 hj
    obtain rfl := S.x.injective h
    exact S.eq_of_blk hτ hb hb'
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := reg_true.1 hi
    obtain ⟨⟨h5, h6⟩, h7, h8⟩ := reg_true.1 hj
    rw [start, hτ] at h1 h2
    rw [start] at h5 h6
    have key : ∀ {c c' : ℕ}, S.τ j * per R D + (1 + c * D) ≤ t →
        t < S.τ j * per R D + (1 + c' * D) + D → c ≤ c' := fun {c c'} h h' => by
      refine Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right (a := D) ?_)
      rw [Nat.succ_mul]
      omega
    have hc : S.lo i ≡ S.lo j [MOD R + 1] := le_antisymm (key h1 h6) (key h5 h2)
    have hlo := hc.eq_of_abs_lt (by rw [abs_lt]; push_cast; constructor <;> omega)
    obtain ⟨b, hb, hb'⟩ := S.exists_lo i
    obtain ⟨b', hb₁, hb₁'⟩ := S.exists_lo j
    obtain rfl := S.x.injective (Fin.ext (hb'.trans (hlo.trans hb₁'.symm)))
    exact S.eq_of_blk hτ hb hb₁

/-! ### The locations on the two lines -/

variable (S)

/-- The locations of the turns. -/
def cores : LocData A (Fin N × Bool) s.M (Σ i, Fin (S.L i)) where
  sh y := (S.core y.1).sh y.2
  pos y := (S.core y.1).pos y.2
  sel y := (S.core y.1).sel y.2
  upd y := (S.core y.1).upd y.2

/-- The time step of a location of a turn. -/
def coreTime (y : Σ i, Fin (S.L i)) : ℕ := S.start y.1 + y.2

/-- **The wait locations**: every system of the second line, and every system of the first line in
the periods in which a location of the circuit acts on it, waits in the time steps in which it is in
no location of a turn. -/
def Idle (t : ℕ) (z : Fin N × Bool) : Prop :=
  (z.2 = true ∨ ∃ i, S.Reg i t z) ∧ ¬∃ y, S.coreTime y = t ∧ z ∈ univ.map (S.cores.pos y)

/-- The names of the wait locations. -/
abbrev WaitI : Type := {j : Fin S.len × (Fin N × Bool) // S.Idle j.1 j.2}

noncomputable instance : Fintype S.WaitI := by
  classical
  exact inferInstance

/-- **The locations on the two lines.** -/
def locs : LocData A (Fin N × Bool) s.M (S.WaitI ⊕ Σ i, Fin (S.L i)) :=
  S.cores.before fun j => S.wait j.val.2

/-- The time steps of the locations. -/
def time : S.WaitI ⊕ (Σ i, Fin (S.L i)) → ℕ := Sum.elim (fun j => j.val.1) S.coreTime

open Classical in
/-- **The location of the circuit to which a location belongs**, if any. -/
noncomputable def own : S.WaitI ⊕ (Σ i, Fin (S.L i)) → Option (Fin (s.n + 2)) :=
  Sum.elim (fun j => if h : ∃ i, S.Reg i j.val.1 j.val.2 then some h.choose else none)
    fun y => some y.1

variable {S}

theorem mem_wait {j : S.WaitI} {z : Fin N × Bool} :
    z ∈ univ.map (S.locs.pos (.inl j)) ↔ z = j.val.2 := by
  have h : univ.map (S.locs.pos (.inl j)) = {j.val.2} := S.wait_blk j.val.2
  rw [h, mem_singleton]

theorem reg_core {y : Σ i, Fin (S.L i)} {z : Fin N × Bool} (h : z ∈ univ.map (S.cores.pos y)) :
    S.Reg y.1 (S.coreTime y) z := by
  have hr : y.2.val < D := y.2.isLt.trans_le (S.L_le y.1)
  have h1 := S.core_mem y.1 y.2 z h
  obtain ⟨p, _ | _⟩ := z
  · exact reg_false.2 ⟨S.start_add_div y.1 hr, by simpa using h1⟩
  · exact reg_true.2 ⟨⟨Nat.le_add_right _ _, Nat.add_lt_add_left hr _⟩, by simpa using h1⟩

theorem own_inl {j : S.WaitI} {i : Fin (s.n + 2)} (h : S.own (.inl j) = some i) :
    S.Reg i j.val.1 j.val.2 := by
  classical
  by_cases h1 : ∃ i, S.Reg i j.val.1 j.val.2
  · have h2 : S.own (.inl j) = some h1.choose := dite_eq_left h1
    obtain rfl := Option.some_injective _ (h.symm.trans h2)
    exact h1.choose_spec
  · have h2 : S.own (.inl j) = none := dite_eq_right h1
    exact absurd (h.symm.trans h2) (Option.some_ne_none i)

theorem own_inl_none {j : S.WaitI} (h : S.own (.inl j) = none) (i : Fin (s.n + 2)) :
    ¬S.Reg i j.val.1 j.val.2 := fun hi => by
  classical
  have h1 : ∃ i, S.Reg i j.val.1 j.val.2 := ⟨i, hi⟩
  have h2 : S.own (.inl j) = some h1.choose := dite_eq_left h1
  exact absurd (h2.symm.trans h) (Option.some_ne_none _)

theorem own_reg {y : S.WaitI ⊕ Σ i, Fin (S.L i)} {i : Fin (s.n + 2)} (h : S.own y = some i)
    {z : Fin N × Bool} (hz : z ∈ univ.map (S.locs.pos y)) : S.Reg i (S.time y) z := by
  cases y with
  | inl j =>
    rw [mem_wait.1 hz]
    exact own_inl h
  | inr y =>
    obtain rfl := Option.some_injective _ h
    exact reg_core hz

theorem own_of_reg {y : S.WaitI ⊕ Σ i, Fin (S.L i)} {i : Fin (s.n + 2)} {z : Fin N × Bool}
    (hz : z ∈ univ.map (S.locs.pos y)) (h : S.Reg i (S.time y) z) : S.own y = some i := by
  cases hy : S.own y with
  | some j => rw [(own_reg hy hz).eq h]
  | none =>
    cases y with
    | inl j => exact absurd (mem_wait.1 hz ▸ h) (own_inl_none hy i)
    | inr y => exact absurd hy (Option.some_ne_none _)

theorem own_time {y : S.WaitI ⊕ Σ i, Fin (S.L i)} {i : Fin (s.n + 2)} (h : S.own y = some i) :
    S.time y / per R D = S.τ i := by
  cases y with
  | inl j => exact (own_inl h).div
  | inr y =>
    obtain rfl := Option.some_injective _ h
    exact S.start_add_div _ (y.2.isLt.trans_le (S.L_le y.1))

/-- **Two locations of one time step act on different systems.** -/
theorem eq_of_time {x y : S.WaitI ⊕ Σ i, Fin (S.L i)} (h : S.time x = S.time y) {z : Fin N × Bool}
    (hx : z ∈ univ.map (S.locs.pos x)) (hy : z ∈ univ.map (S.locs.pos y)) : x = y := by
  have key : ∀ (j : S.WaitI) (y : Σ i, Fin (S.L i)), j.val.1.val = S.coreTime y →
      z ∈ univ.map (S.locs.pos (.inl j)) → z ∉ univ.map (S.cores.pos y) := fun j y h hj hy =>
    j.property.2 ⟨y, h.symm, mem_wait.1 hj ▸ hy⟩
  rcases x with j | ⟨i, r⟩ <;> rcases y with j' | ⟨i', r'⟩
  · exact congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext h)
      ((mem_wait.1 hx).symm.trans (mem_wait.1 hy))))
  · exact absurd hy (key j _ h hx)
  · exact absurd hx (key j' _ h.symm hy)
  · obtain rfl : i = i' := (reg_core hx).eq
      ((show S.coreTime ⟨i', r'⟩ = S.coreTime ⟨i, r⟩ from h.symm) ▸ reg_core hy)
    have h1 : S.start i + r.val = S.start i + r'.val := h
    obtain rfl : r = r' := Fin.ext (Nat.add_left_cancel h1)
    rfl

/-- **Every system in use is in a location in every time step.** -/
theorem exists_loc {t : ℕ} (ht : t < S.len) {z : Fin N × Bool}
    (hz : z.2 = true ∨ ∃ i, S.Reg i t z) : ∃ y, S.time y = t ∧ z ∈ univ.map (S.locs.pos y) := by
  by_cases h : ∃ y, S.coreTime y = t ∧ z ∈ univ.map (S.cores.pos y)
  · obtain ⟨y, h1, h2⟩ := h
    exact ⟨.inr y, h1, h2⟩
  · exact ⟨.inl ⟨(⟨t, ht⟩, z), hz, h⟩, rfl, mem_wait.2 rfl⟩

variable (S) in
theorem len_pos : 1 < S.len := by
  have h1 := S.turn_le 0 S.D_pos
  have h2 := S.mul_per_lt_len 0 (r := 1) (by omega)
  omega

variable (S) in
theorem two_le_card : 2 ≤ Fintype.card (S.WaitI ⊕ Σ i, Fin (S.L i)) := by
  obtain ⟨b⟩ : Nonempty s.B := s.neB
  obtain ⟨y, h1, -⟩ := exists_loc (S := S) (zero_lt_one.trans S.len_pos) (z := (S.x b, true))
    (.inl rfl)
  obtain ⟨y', h2, -⟩ := exists_loc (S := S) S.len_pos (z := (S.x b, true)) (.inl rfl)
  exact Fintype.one_lt_card_iff.2 ⟨y, y', fun h => by rw [h, h2] at h1; exact one_ne_zero h1⟩

/-! ### The order of the locations -/

/-- The locations of one turn, without the wait locations. -/
theorem filterMap_timeList (i : Fin (s.n + 2)) :
    (timeList S.time S.two_le_card fun y => S.own y = some i).filterMap Sum.getRight? =
      (List.finRange (S.L i)).map (Sigma.mk i) := by
  classical
  have h1 : ∀ y : Σ i, Fin (S.L i), y ∈ (timeList S.time S.two_le_card fun y =>
      S.own y = some i).filterMap Sum.getRight? ↔ y.1 = i := fun y => by
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨x, hx, h⟩
      rw [Sum.getRight?_eq_some_iff.1 h] at hx
      exact Option.some_injective _ ((mem_timeList S.time S.two_le_card).1 hx)
    · exact fun h => ⟨.inr y, (mem_timeList S.time S.two_le_card).2 (congrArg some h), rfl⟩
  have : Std.Antisymm fun a b : Σ i, Fin (S.L i) => a.1 = i ∧ b.1 = i ∧
    S.coreTime a < S.coreTime b := ⟨fun _ _ h h' => absurd h.2.2 h'.2.2.asymm⟩
  have : Std.Irrefl fun a b : Σ i, Fin (S.L i) => a.1 = i ∧ b.1 = i ∧
    S.coreTime a < S.coreTime b := ⟨fun _ h => lt_irrefl _ h.2.2⟩
  refine List.Pairwise.eq_of_mem_iff (r := fun a b => a.1 = i ∧ b.1 = i ∧
    S.coreTime a < S.coreTime b) (h₁ := ?_) (h₂ := ?_) fun y => ?_
  · have h2 := ((nodup_timeList S.time S.two_le_card fun y => S.own y = some i).and
      (pairwise_timeList S.time S.two_le_card fun y => S.own y = some i))
    refine (List.pairwise_filterMap.2 (h2.imp_of_mem fun {a b} ha hb hab c hc d hd => ?_))
    rw [Sum.getRight?_eq_some_iff.1 hc] at ha hab
    rw [Sum.getRight?_eq_some_iff.1 hd] at hb hab
    have hc1 := Option.some_injective _ ((mem_timeList S.time S.two_le_card).1 ha)
    have hd1 := Option.some_injective _ ((mem_timeList S.time S.two_le_card).1 hb)
    refine ⟨hc1, hd1, lt_of_le_of_ne hab.2 fun h => hab.1 ?_⟩
    obtain ⟨c, r⟩ := c
    obtain ⟨d, r'⟩ := d
    obtain rfl : c = d := hc1.trans hd1.symm
    have h3 : S.start c + r.val = S.start c + r'.val := h
    rw [Fin.ext (Nat.add_left_cancel h3)]
  · refine List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun h => ⟨rfl, rfl, ?_⟩)
    exact Nat.add_lt_add_left h _
  · rw [h1, List.mem_map]
    constructor
    · rintro rfl
      exact ⟨y.2, List.mem_finRange _, rfl⟩
    · rintro ⟨r, -, rfl⟩
      rfl

/-- The operations of the memory of two locations that belong to different locations. -/
theorem indep_mem {x y : S.WaitI ⊕ Σ i, Fin (S.L i)} (h : ∀ i j, S.own x = some i →
      S.own y = some j → i ≠ j → s.circ.prog.data.Indep i j) (hxy : ∀ i r r', x = .inr ⟨i, r⟩ →
        y ≠ .inr ⟨i, r'⟩) :
    (∀ m v, S.locs.sel y (S.locs.upd x m v) = S.locs.sel y m) ∧
      (∀ m w, S.locs.sel x (S.locs.upd y m w) = S.locs.sel x m) ∧
        ∀ m v w, S.locs.upd y (S.locs.upd x m v) w = S.locs.upd x (S.locs.upd y m w) v := by
  rcases x with j | ⟨i, r⟩ <;> rcases y with j' | ⟨i', r'⟩
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  · have hii : i ≠ i' := fun h1 => by
      subst h1
      exact hxy i r r' rfl rfl
    obtain ⟨-, h1, h2, h3⟩ := h i i' rfl rfl hii
    have hu := (S.isCore i).upd r
    have hu' := (S.isCore i').upd r'
    refine ⟨fun m v => (S.isCore i').sel r' _ _ ?_, fun m w => (S.isCore i).sel r _ _ ?_,
      fun m v w => ?_⟩
    · rcases hu with hu | ⟨g, hu⟩
      · exact congrArg _ (hu m v)
      · exact (congrArg _ (hu m v)).trans (h1 m _)
    · rcases hu' with hu' | ⟨g, hu'⟩
      · exact congrArg _ (hu' m w)
      · exact (congrArg _ (hu' m w)).trans (h2 m _)
    · change (S.core i').upd r' ((S.core i).upd r m v) w =
        (S.core i).upd r ((S.core i').upd r' m w) v
      rcases hu with hu | ⟨g, hu⟩ <;> rcases hu' with hu' | ⟨g', hu'⟩
      · exact ((hu' _ w).trans (hu m v)).trans
          ((congrArg (fun x => (S.core i).upd r x v) (hu' m w)).trans (hu m v)).symm
      · exact (congrArg (fun x => (S.core i').upd r' x w) (hu m v)).trans (hu _ v).symm
      · exact (hu' _ w).trans (congrArg (fun x => (S.core i).upd r x v) (hu' m w)).symm
      · exact ((hu' _ w).trans
          (congrArg (fun x => s.circ.prog.data.upd i' x (g' w)) (hu m v))).trans
              ((h3 m _ _).trans ((hu _ v).trans
            (congrArg (fun x => s.circ.prog.data.upd i x (g v)) (hu' m w))).symm)

variable (S) in
/-- Locations of the circuit in another order than that of their turns are independent. -/
theorem indep_of_start {i j : Fin (s.n + 2)} (hij : i < j) (h : S.start j ≤ S.start i) :
    s.circ.prog.data.Indep i j := by
  have h1 := Nat.div_le_div_right (c := per R D) h
  rw [S.start_div, S.start_div] at h1
  have h2 := S.isSched i j hij h1
  rw [image_id, image_id] at h2
  exact h2

/-- Different locations of one time step of the circuit are independent. -/
theorem indep_of_τ {i j : Fin (s.n + 2)} (hij : i ≠ j) (h : S.τ i = S.τ j) :
    s.circ.prog.data.Indep i j := by
  have key : ∀ {i j}, i < j → S.τ i = S.τ j → s.circ.prog.data.Indep i j := fun hij h => by
    have h2 := S.isSched _ _ hij h.ge
    rw [image_id, image_id] at h2
    exact h2
  exact (lt_or_gt_of_ne hij).elim (fun h1 => key h1 h) fun h1 => (key h1 h.symm).symm

theorem blockKey_some {y : S.WaitI ⊕ Σ i, Fin (S.L i)} {i : Fin (s.n + 2)} (h : S.own y = some i) :
    LocData.blockKey S.time S.start (LocData.blockOf S.own y) = 2 * S.start i := by
  rw [LocData.Refines.blockOf_eq_inl.2 h]
  rfl

theorem blockKey_none {y : S.WaitI ⊕ Σ i, Fin (S.L i)} (h : S.own y = none) :
    LocData.blockKey S.time S.start (LocData.blockOf S.own y) = 2 * S.time y + 1 := by
  rw [LocData.Refines.blockOf_eq_inr.2 ⟨h, rfl⟩]
  rfl

/-- A system in a location that belongs to none is on the second line. -/
theorem snd_of_own_none {y : S.WaitI ⊕ Σ i, Fin (S.L i)} (h : S.own y = none) {z : Fin N × Bool}
    (hz : z ∈ univ.map (S.locs.pos y)) : z.2 = true := by
  cases y with
  | inl j =>
    rw [mem_wait.1 hz]
    exact j.property.1.resolve_right fun ⟨i, hi⟩ => own_inl_none h i hi
  | inr y => exact absurd h (Option.some_ne_none _)

/-- **Two locations on a common system** whose order in time is not that of the locations they
belong to are equal. -/
theorem eq_of_blockKey {x y : S.WaitI ⊕ Σ i, Fin (S.L i)} (hxy : S.time x ≤ S.time y)
    (hne : LocData.blockOf S.own x ≠ LocData.blockOf S.own y)
    (hk : LocData.blockKey S.time S.start (LocData.blockOf S.own y) ≤
      LocData.blockKey S.time S.start (LocData.blockOf S.own x)) {z : Fin N × Bool}
    (hx : z ∈ univ.map (S.locs.pos x)) (hy : z ∈ univ.map (S.locs.pos y)) : x = y := by
  rcases hxy.eq_or_lt with h | hlt
  · exact eq_of_time h hx hy
  exfalso
  cases hox : S.own x with
  | none =>
    have hz := snd_of_own_none hox hx
    rw [blockKey_none hox] at hk
    cases hoy : S.own y with
    | none =>
      rw [blockKey_none hoy] at hk
      omega
    | some j =>
      rw [blockKey_some hoy] at hk
      obtain ⟨p, b⟩ := z
      obtain rfl : b = true := hz
      obtain ⟨⟨h1, h2⟩, h3⟩ := reg_true.1 (own_reg hoy hy)
      have h4 : S.Reg j (S.time x) (p, true) := reg_true.2 ⟨⟨by omega, by omega⟩, h3⟩
      exact absurd (hox.symm.trans (own_of_reg hx h4)) (Option.some_ne_none j).symm
  | some i =>
    rw [blockKey_some hox] at hk
    have hi := own_reg hox hx
    cases hoy : S.own y with
    | none =>
      have hz := snd_of_own_none hoy hy
      rw [blockKey_none hoy] at hk
      obtain ⟨p, b⟩ := z
      obtain rfl : b = true := hz
      obtain ⟨⟨h1, h2⟩, h3⟩ := reg_true.1 hi
      omega
    | some j =>
      rw [blockKey_some hoy] at hk
      have hj := own_reg hoy hy
      have hij : i ≠ j := fun h => hne (by
        rw [LocData.Refines.blockOf_eq_inl.2 hox, LocData.Refines.blockOf_eq_inl.2 hoy, h])
      refine hij (Reg.eq (t := S.time y) (z := z) ?_ hj)
      obtain ⟨p, _ | _⟩ := z
      · obtain ⟨h1, h2⟩ := reg_false.1 hi
        refine reg_false.2 ⟨le_antisymm ?_ (h1.symm.trans_le (Nat.div_le_div_right hxy)), h2⟩
        rw [hj.div, ← S.start_div, ← S.start_div]
        exact Nat.div_le_div_right (Nat.le_of_mul_le_mul_left hk Nat.zero_lt_two)
      · obtain ⟨⟨h1, h2⟩, h3⟩ := reg_true.1 hi
        obtain ⟨⟨h4, h5⟩, h6⟩ := reg_true.1 hj
        exact reg_true.2 ⟨⟨by omega, by omega⟩, h3⟩

/-- Without faults the wait locations do nothing. -/
theorem ops_locs_le (v : ∀ y, A.Ov (S.locs.sh y)) (l : List (S.WaitI ⊕ Σ i, Fin (S.L i)))
    (m : s.M) : S.locs.ops (fun _ => False) v l m ≤
      S.cores.ops (fun _ => False) (fun y => v (.inr y)) (l.filterMap Sum.getRight?) m :=
  LocData.ops_before_le S.cores (fun j : S.WaitI => S.wait j.val.2) v
    (fun j w => S.wait_le j.val.2 w) (fun _ h => h) (fun _ h => h) l m

/-- **The arrangement on two lines performs the circuit** (Gottesman, Section 15.2.2,
Figure 15.3). -/
theorem refines : S.locs.Refines S.time S.two_le_card s.circ.prog.data S.start S.ι S.own
    fun i v => S.out i fun r => v (.inr ⟨i, r⟩) where
  mem_blk y j b hy hb := by
    obtain ⟨-, b', hb', h⟩ := reg_false.1 (own_reg hy hb)
    exact S.x.injective h ▸ hb'
  exists_blk j b hb := by
    have h1 : S.Reg j (S.τ j * per R D + 0) (S.ι b) :=
      reg_false.2 ⟨S.add_div_per j per_pos, b, hb, rfl⟩
    obtain ⟨y, hy, hz⟩ := exists_loc (S.mul_per_lt_len j per_pos) (.inr ⟨j, h1⟩)
    exact ⟨y, own_of_reg hz (hy ▸ h1), hz⟩
  free y hy := by
    refine ⟨fun b hb => Bool.false_ne_true (snd_of_own_none hy hb), ?_⟩
    cases y with
    | inl j => exact fun _ _ => rfl
    | inr y => exact absurd hy (Option.some_ne_none _)
  indep x y hne hxy h := by
    refine ⟨disjoint_left.2 fun z hx hy => ?_, indep_mem (fun i j hi hj hij => ?_)
      fun i r r' hx hy => ?_⟩
    · exact h.elim (fun h => hne (eq_of_time (le_antisymm hxy h) hx hy))
        fun h => hne (eq_of_blockKey hxy h.1 h.2 hx hy)
    · have h1 := Nat.div_le_div_right (c := per R D) hxy
      rw [own_time hi, own_time hj] at h1
      have h2 : S.τ j ≤ S.τ i := by
        rcases h with h | ⟨-, h⟩
        · have h3 := Nat.div_le_div_right (c := per R D) h
          rwa [own_time hi, own_time hj] at h3
        · rw [blockKey_some hi, blockKey_some hj] at h
          rw [← S.start_div, ← S.start_div]
          exact Nat.div_le_div_right (Nat.le_of_mul_le_mul_left h Nat.zero_lt_two)
      exact indep_of_τ hij (le_antisymm h1 h2)
    · subst hx hy
      have h1 : S.start i + r.val ≤ S.start i + r'.val := hxy
      rcases h with h | ⟨h, -⟩
      · have h2 : S.start i + r'.val ≤ S.start i + r.val := h
        obtain rfl : r = r' := Fin.ext (by omega)
        exact hne rfl
      · exact h rfl
  lane z hz y hy hy' := by
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hy'
    have h1 := own_reg hi hy
    obtain ⟨p, _ | _⟩ := z
    · obtain ⟨-, b, -, rfl⟩ := reg_false.1 h1
      exact absurd (mem_map_of_mem S.ι (mem_univ b)) hz
    · obtain ⟨y', h2, h3⟩ := exists_loc (S := S) (zero_lt_one.trans S.len_pos) (z := (p, true))
        (.inl rfl)
      refine ⟨y', h3, ?_⟩
      have h4 := (reg_true.1 h1).1.1
      have h5 := S.lt_start i
      omega
  memL i v m := by
    refine (LocData.memL_before _ _ _ _ _).trans ?_
    rw [filterMap_timeList]
    exact (S.cores.memL_comap (Sigma.mk i) _ _ m).symm.trans ((S.isCore i).memL _ m)
  ops i v m := by
    refine (ops_locs_le v _ m).trans ?_
    rw [filterMap_timeList]
    refine (S.cores.ops_comap (Sigma.mk i) (F := fun _ => False) (F' := fun _ => False)
      (fun _ => Iff.rfl) _ _ m).ge.trans (((S.isCore i).ops _ m).trans ?_)
    refine (Eq.le ?_).trans (map_liftA_le_slicesM S.ι _)
    rw [← Submodule.map_comp]
    exact congrArg (fun f => Submodule.map (AlgHom.toLinearMap f) _)
      (liftA_trans (s.circ.prog.data.pos i) S.ι)

/-! ### Rates -/

variable (S) in
/-- **The number of locations that belong to one location** does not depend on the length of the
circuit or on the number of its systems. -/
theorem card_own_le (har : ∀ σ, 0 < A.ar σ) (i : Fin (s.n + 2)) [DecidablePred fun y =>
    S.own y = some i] : #(univ.filter fun y => S.own y = some i) ≤ per R D * ((R + 1) * 2) := by
  let z : S.WaitI ⊕ (Σ i, Fin (S.L i)) → Fin N × Bool := fun y => S.locs.pos y ⟨0, har _⟩
  have hz : ∀ y, z y ∈ univ.map (S.locs.pos y) := fun y => mem_map_of_mem _ (mem_univ _)
  have h1 : #(range (per R D) ×ˢ (range (R + 1) ×ˢ (univ : Finset Bool))) =
      per R D * ((R + 1) * 2) := by
    rw [card_product, card_product, card_range, card_range]
    rfl
  rw [← h1]
  refine card_le_card_of_injOn (fun y => (S.time y % per R D, (z y).1.val - S.lo i, (z y).2))
    (fun y hy => ?_) fun y hy y' hy' h => ?_
  · have h2 := (own_reg (mem_filter.1 hy).2 (hz y)).lo_le
    exact mem_product.2 ⟨mem_range.2 (Nat.mod_lt _ per_pos),
      mem_product.2 ⟨mem_range.2 (by dsimp only; omega), mem_univ _⟩⟩
  · have h2 := (mem_filter.1 hy).2
    have h2' := (mem_filter.1 hy').2
    have h3 := (own_reg h2 (hz y)).lo_le
    have h3' := (own_reg h2' (hz y')).lo_le
    obtain ⟨h4, h5, h6⟩ : S.time y % per R D = S.time y' % per R D ∧
        (z y).1.val - S.lo i = (z y').1.val - S.lo i ∧ (z y).2 = (z y').2 :=
      ⟨congrArg Prod.fst h, congrArg (fun q => q.2.1) h, congrArg (fun q => q.2.2) h⟩
    have h7 : S.time y = S.time y' := by
      rw [← Nat.div_add_mod (S.time y) (per R D), ← Nat.div_add_mod (S.time y') (per R D),
        own_time h2, own_time h2', h4]
    have h8 : z y = z y' := Prod.ext (Fin.ext (by omega)) h6
    exact eq_of_time h7 (hz y) (h8 ▸ hz y')

variable (S) in
/-- **The rate of the faults that belong to a location.** If a location of a fragile shape is
performed by one location, and the locations that perform the others and the wait locations are not
fragile, the amplitude of a fault at the location is that of a fault at a fragile location, if it is
one, and of faults at a bounded number of other locations. -/
theorem prod_own_le (har : ∀ σ, 0 < A.ar σ) {fr : A.Sh → Bool} (hw : ∀ z, fr (S.wait z).1 = false)
    (hfr : ∀ i r, fr ((S.core i).sh r) = true → fr (s.circ.prog.sh i) = true ∧ S.L i ≤ 1)
    {r : Bool → ℝ} (hr : ∀ b, 0 ≤ r b) (i : Fin (s.n + 2)) [DecidablePred fun y =>
      S.own y = some i] : ∏ y with S.own y = some i, (1 + r (fr (S.locs.sh y))) ≤
        (1 + r false) ^ (per R D * ((R + 1) * 2)) *
          (1 + if fr (s.circ.prog.sh i) then r true else 0) := by
  classical
  rw [← prod_filter_not_mul_prod_filter _ fun y => fr (S.locs.sh y) = true]
  refine mul_le_mul ?_ ?_ (prod_nonneg fun y _ => by linarith [hr (fr (S.locs.sh y))])
    (pow_nonneg (by linarith [hr false]) _)
  · refine (prod_congr rfl fun y hy => ?_).trans_le ((prod_const (1 + r false)).le.trans
      (pow_le_pow_right₀ (by linarith [hr false])
        ((card_filter_le _ _).trans (S.card_own_le har i))))
    rw [Bool.eq_false_iff.2 (mem_filter.1 hy).2]
  · have h1 : ∀ y, S.own y = some i → fr (S.locs.sh y) = true → ∃ r, y = .inr ⟨i, r⟩ := by
      rintro (j | ⟨i', r⟩) hy h
      · exact absurd ((hw j.val.2).symm.trans h) Bool.false_ne_true
      · obtain rfl := Option.some_injective _ hy
        exact ⟨r, rfl⟩
    by_cases h : ∃ r, fr ((S.core i).sh r) = true
    · obtain ⟨r₀, h2⟩ := h
      obtain ⟨h3, h4⟩ := hfr i r₀ h2
      have h5 : (univ.filter fun y => S.own y = some i).filter (fun y => fr (S.locs.sh y) = true) ⊆
          {.inr ⟨i, r₀⟩} := fun y hy => by
        obtain ⟨hy, hy'⟩ := mem_filter.1 hy
        obtain ⟨r, rfl⟩ := h1 y (mem_filter.1 hy).2 hy'
        rw [mem_singleton, Fin.ext (show r.val = r₀.val by omega)]
      refine (prod_le_prod_of_subset_of_one_le₀ h5 (fun y _ => ?_) fun y _ _ => ?_).trans_eq ?_
      · linarith [hr (fr (S.locs.sh y))]
      · linarith [hr (fr (S.locs.sh y))]
      · rw [prod_singleton, ite_eq_left h3]
        exact congrArg (1 + r ·) h2
    · rw [filter_eq_empty_iff.2, prod_empty]
      · split_ifs <;> linarith [hr true]
      · intro y hy h6
        obtain ⟨r, rfl⟩ := h1 y (mem_filter.1 hy).2 h6
        exact h ⟨r, h6⟩

end Strip

end Kit

end HilbertMB
