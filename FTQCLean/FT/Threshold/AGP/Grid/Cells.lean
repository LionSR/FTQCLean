/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.WalkLift

/-!
# The sites of the placed gadgets

A location covers the site of its first qubit and the site at one unit step in its direction: a
move exchanges its qubit with an empty site, and a `CNOT` acts on neighbours. In the simulation
`FT(C)` with the placed gadgets of the `[[7, 1, 3]]` code, two locations of the same time step cover
disjoint sites if this is so in `C` (`AGP.Grid.apart_lift` in
`FTQCLean.FT.Threshold.AGP.Grid.Apart`). This file contains the checks of the gadgets by the kernel
and the comparison of the gadgets of two locations.

On the grid the gadget of a location stays in the cells of the sites that the location covers. On
the two lines a horizontal move passes the slot between its two slots, which belongs to a site of
the other line. The time steps from `6` to `48` are kept for the moves of the locations that start
on the line `0`, those from `49` to `91` for the locations that start on the line `1`. The first `6`
time steps of a gadget overlap with the decoding of the ancillas of the gadget before.

## Main definitions

* `AGP.Grid.Covers`, `AGP.Grid.Apart`: the sites of a location; locations at the same time use
  disjoint sites.
* `AGP.Grid.occ`, `AGP.Grid.okS`: the checks of the kernel.

## Main statements

* `AGP.Grid.prep_okL`, `AGP.Grid.go_okL`, `AGP.Grid.cnot_okL`: the locations of a gadget at the
  same time use disjoint sites in the cells of its location.
* `AGP.Grid.grid_sep`, `AGP.Grid.lines_sep`: **two gadgets with a common site at the same time
  belong to locations with a common site.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.2.2; K. M. Svore, D. P. DiVincenzo and B. M. Terhal,
arXiv:quant-ph/0604090, Section 3; A. M. Stephens, A. G. Fowler and L. C. L. Hollenberg,
arXiv:quant-ph/0702201.
-/

namespace AGP

namespace Grid

open CSSTower (Sch)

/-! ### The sites of a location -/

/-- **The sites of a location**: that of its first qubit, and the one in its direction. -/
def Covers (σ : Sch) (p : ℤ × ℤ) : Prop := p = σ.2.2 ∨ p = σ.2.2 + unit σ.1

/-- Two locations at the same time have no common site. -/
def Sep (a b : Sch) : Prop := a.2.1 = b.2.1 → ∀ p, Covers a p → ¬ Covers b p

/-- **Locations at the same time use disjoint sites** (Gottesman, Definition 10.1). -/
def Apart {L : Type} (σ : L → Sch) : Prop := ∀ l l', l ≠ l' → Sep (σ l) (σ l')

/-- **A schedule on two lines.** -/
def OnLines {L : Type} (σ : L → Sch) : Prop := ∀ l p, Covers (σ l) p → p.2 = 0 ∨ p.2 = 1

theorem Sep.symm {a b : Sch} (h : Sep a b) : Sep b a := fun ht p hb ha => h ht.symm p ha hb

theorem covers_mvS {T : ℕ} {p₀ : ℤ × ℤ} {a : Sch} {p : ℤ × ℤ} :
    Covers (mvS T p₀ a) p ↔ ∃ p', p = p₀ + p' ∧ Covers a p' := by
  constructor
  · rintro (h | h)
    · exact ⟨_, h, .inl rfl⟩
    · exact ⟨_, h.trans (add_assoc ..), .inr rfl⟩
  · rintro ⟨p', rfl, rfl | rfl⟩
    · exact .inl rfl
    · exact .inr (add_assoc ..).symm

theorem Sep.mvS {a b : Sch} (h : Sep a b) (T : ℕ) (p₀ : ℤ × ℤ) : Sep (mvS T p₀ a) (mvS T p₀ b) := by
  intro ht p ha hb
  obtain ⟨p', rfl, ha'⟩ := covers_mvS.mp ha
  obtain ⟨p'', hp, hb'⟩ := covers_mvS.mp hb
  obtain rfl := add_left_cancel hp
  exact h (Nat.add_left_cancel ht) _ ha' hb'

/-! ### The check of disjointness -/

/-- The number of a site at a time step. -/
def siteBit (t : ℕ) (p : ℤ × ℤ) : ℕ :=
  1 <<< ((t * 16 + (p.2 + 4).toNat) * 64 + (p.1 + 20).toNat)

/-- The mask of the sites of a location at its time step. -/
def bits (a : Sch) : ℕ := siteBit a.2.1 a.2.2 ||| siteBit a.2.1 (a.2.2 + unit a.1)

/-- **The masks of the locations are pairwise disjoint**, and disjoint from `m`. -/
def occ : List Sch → ℕ → Bool
  | [], _ => true
  | a :: l, m => cond (Nat.beq (m &&& bits a) 0) (occ l (m ||| bits a)) false

theorem testBit_bits {a : Sch} {p : ℤ × ℤ} (h : Covers a p) :
    (bits a).testBit ((a.2.1 * 16 + (p.2 + 4).toNat) * 64 + (p.1 + 20).toNat) = true := by
  rcases h with rfl | rfl <;> simp [bits, siteBit, Nat.one_shiftLeft, Nat.testBit_two_pow_self]

theorem sep_of_bits {a b : Sch} (h : bits a &&& bits b = 0) : Sep a b := by
  intro ht p ha hb
  have h1 := testBit_bits ha
  have h2 := testBit_bits hb
  rw [← ht] at h2
  have h3 := congrArg (Nat.testBit · ((a.2.1 * 16 + (p.2 + 4).toNat) * 64 + (p.1 + 20).toNat)) h
  simp [h1, h2] at h3

theorem occ_spec : ∀ {l : List Sch} {m : ℕ}, occ l m = true →
    (∀ a ∈ l, m &&& bits a = 0) ∧ l.Pairwise Sep
  | [], _, _ => ⟨by simp, .nil⟩
  | a :: l, m, h => by
    rw [occ] at h
    cases hb : Nat.beq (m &&& bits a) 0
    · rw [hb] at h
      exact absurd h (by simp)
    · rw [hb] at h
      obtain ⟨h1, h2⟩ := occ_spec h
      have h3 : ∀ b ∈ l, m &&& bits b = 0 ∧ bits a &&& bits b = 0 := fun b hb => by
        have h4 := h1 b hb
        rwa [Nat.and_or_distrib_right, Nat.or_eq_zero_iff] at h4
      refine ⟨fun b hb' => ?_, List.pairwise_cons.mpr ⟨fun b hb => sep_of_bits (h3 b hb).2, h2⟩⟩
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact Nat.eq_of_beq_eq_true hb
      · exact (h3 b hb').1

/-! ### The cells of a gadget -/

/-- The time window of the horizontal moves of the locations that start on the line `u`. -/
def win (u : Bool) (t : ℕ) : Bool :=
  if u then Nat.ble 49 t && Nat.blt t 92 else Nat.ble 6 t && Nat.blt t 49

/-- **The sites which a gadget with the direction `d` may use**, relative to its cell. On the grid
these are the cells of its location, on the two lines the slots of its location, and on the line `1`
in the window of its tag also the slot between them. -/
def okP (tw : Bool) (d : Option (Fin 4)) (u : Bool) (t : ℕ) (p : ℤ × ℤ) : Bool :=
  if tw then
    Nat.blt t 118 && if p.2 = 0 then
      Nat.blt t 112 && (decide (p.1 / 7 = 0) || decide (p.1 / 7 = (cellOff true d).1 / 7))
    else decide (p.2 = 1) && Nat.ble 6 t &&
      ((win u t || Nat.ble 92 t) &&
        (decide (p.1 / 7 = 0) || decide (p.1 / 7 = (cellOff true d).1 / 7)) ||
        win u t && (decide (d = some 0 ∧ p.1 / 7 = 1) || decide (d = some 1 ∧ p.1 / 7 = -1)))
  else Nat.blt t 32 && (Nat.ble 6 t || decide (p.2 % 4 = 2)) &&
    (Nat.blt t 26 || decide (p.2 % 4 ≠ 2)) &&
    (decide (p.1 / 7 = 0 ∧ p.2 / 4 = 0) || decide (p.1 / 7 = (unit d).1 ∧ p.2 / 4 = (unit d).2))

/-- The check of the sites of a location. -/
def okS (tw : Bool) (d : Option (Fin 4)) (u : Bool) (a : Sch) : Bool :=
  okP tw d u a.2.1 a.2.2 && okP tw d u a.2.1 (a.2.2 + unit a.1)

/-- **The locations that replace a location**: its gadget `l` and the EC gadgets in the cells with
the displacements `o`. -/
def full (tw : Bool) (l : List Ent) (o : List (ℤ × ℤ)) : List Sch :=
  l.map esch ++ o.flatMap fun p => (ecL tw).map fun e => mvS 0 p (esch e)

/-- The two checks. -/
def okL (tw : Bool) (d : Option (Fin 4)) (u : Bool) (l : List Sch) : Bool :=
  occ l 0 && l.all (okS tw d u)

theorem prep_okL : ∀ tw u b : Bool, (∀ d, okL tw d u (full tw (prepG tw b d) [0]) = true) ∧
    okL tw none u (full tw (measL tw b) []) = true := by
  decide +kernel

theorem go_okL : ∀ tw u : Bool, ∀ d : Option (Fin 4),
    okL tw d u (full tw (goL tw d u) [cellOff tw d]) = true := by
  decide +kernel

theorem cnot_okL : ∀ tw u : Bool, ∀ d : Fin 4,
    okL tw (some d) u (full tw (cnotL tw d u) [0, cellOff tw (some d)]) = true := by
  decide +kernel

/-! ### Two locations -/

theorem okP_of_covers {tw : Bool} {d : Option (Fin 4)} {u : Bool} {a : Sch}
    (h : okS tw d u a = true) {p : ℤ × ℤ} (hp : Covers a p) : okP tw d u a.2.1 p = true := by
  rw [okS, Bool.and_eq_true] at h
  rcases hp with rfl | rfl
  · exact h.1
  · exact h.2

/-- **On the grid**, two gadgets with a common site at the same time belong to locations with a
common site. -/
theorem grid_sep {t t' s s' : ℕ} {d d' : Option (Fin 4)} {u u' : Bool} {p p' q q' : ℤ × ℤ}
    (h : okP false d u s p = true) (h' : okP false d' u' s' p' = true)
    (ht : period false * t + s = period false * t' + s')
    (hp : orig false q + p = orig false q' + p') :
    t = t' ∧ ∃ x, Covers (d, t, q) x ∧ Covers (d', t', q') x := by
  simp only [okP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true,
    ↓reduceIte, Nat.blt_eq, Nat.ble_eq, period, orig, Prod.ext_iff, Prod.fst_add,
    Prod.snd_add] at h h' ht hp
  have htt : t = t' := by omega
  refine ⟨htt, p / (7, 4) + q, ?_, ?_⟩
  · rcases h.2 with h | h
    · exact .inl (Prod.ext (by simp [h.1]) (by simp [h.2]))
    · exact .inr (Prod.ext (by simp [h.1, add_comm]) (by simp [h.2, add_comm]))
  · have e : p / (7, 4) + q = p' / (7, 4) + q' :=
      Prod.ext (by simp; omega) (by simp; omega)
    rw [e]
    rcases h'.2 with h | h
    · exact .inl (Prod.ext (by simp [h.1]) (by simp [h.2]))
    · exact .inr (Prod.ext (by simp [h.1, add_comm]) (by simp [h.2, add_comm]))

/-- The slot of a site used by a gadget on the two lines: a slot of the location, or in the window
of its tag the slot between two sites of its line. -/
theorem lines_cell {t s : ℕ} {d : Option (Fin 4)} {u : Bool} {p q : ℤ × ℤ}
    (h : okP true d u s p = true) : s < 118 ∧ (s < 6 → p.2 = 0) ∧ (112 ≤ s → p.2 = 1) ∧
    ((∃ x : ℤ × ℤ, Covers (d, t, q) x ∧ Covers (d, t, q) (x.1, q.2) ∧
        2 * x.1 + x.2 = 2 * q.1 + q.2 + p.1 / 7 ∧ (p.2 = 0 ∨ win u s = true ∨ 92 ≤ s)) ∨
      (p.2 = 1 ∧ win u s = true ∧ ∃ x : ℤ, Covers (d, t, q) (x, q.2) ∧
        Covers (d, t, q) (x + 1, q.2) ∧ 2 * x + q.2 + 1 = 2 * q.1 + q.2 + p.1 / 7)) := by
  have own : (p.1 / 7 = 0 ∨ p.1 / 7 = (cellOff true d).1 / 7) →
      ∃ x : ℤ × ℤ, Covers (d, t, q) x ∧ Covers (d, t, q) (x.1, q.2) ∧
        2 * x.1 + x.2 = 2 * q.1 + q.2 + p.1 / 7 := by
    rintro (h | h)
    · exact ⟨q, .inl rfl, .inl rfl, by rw [h, add_zero]⟩
    · refine ⟨q + unit d, .inr rfl, ?_, ?_⟩
      · rcases d with _ | d
        · exact .inl (by simp [unit])
        · fin_cases d
          · exact .inr (by simp [unit, Prod.ext_iff])
          · exact .inr (by simp [unit, Prod.ext_iff])
          · exact .inl (by simp [unit])
          · exact .inl (by simp [unit])
      · have key : ∀ d : Option (Fin 4), (cellOff true d).1 / 7 = 2 * (unit d).1 + (unit d).2 := by
          decide +kernel
        rw [h, key]
        simp only [Prod.fst_add, Prod.snd_add]
        ring
  simp only [okP, Bool.and_eq_true, ↓reduceIte, Nat.blt_eq] at h
  obtain ⟨hs, h⟩ := h
  split_ifs at h with h0
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.blt_eq] at h
    obtain ⟨x, h1, h2, h3⟩ := own h.2
    exact ⟨hs, fun _ => h0, fun h' => absurd h.1 (by omega), .inl ⟨x, h1, h2, h3, .inl h0⟩⟩
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
    obtain ⟨⟨h1, h6⟩, h⟩ := h
    refine ⟨hs, fun h' => absurd h6 (by omega), fun _ => h1, ?_⟩
    rcases h with ⟨hw, h⟩ | ⟨hw, h⟩
    · obtain ⟨x, h1, h2, h3⟩ := own h
      exact .inl ⟨x, h1, h2, h3, .inr hw⟩
    · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact .inr ⟨h1, hw, q.1, .inl rfl, .inr (by simp [unit, Prod.ext_iff]), by omega⟩
      · exact .inr ⟨h1, hw, q.1 - 1, .inr (by simp [unit, Prod.ext_iff]; rfl), .inl (by simp),
          by omega⟩

/-- **On the two lines**, two gadgets with a common site at the same time belong to locations with
a common site. -/
theorem lines_sep {t t' s s' : ℕ} {d d' : Option (Fin 4)} {p p' q q' : ℤ × ℤ}
    (h : okP true d (decide (q.2 = 1)) s p = true)
    (h' : okP true d' (decide (q'.2 = 1)) s' p' = true)
    (hq : ∀ x, Covers (d, t, q) x → x.2 = 0 ∨ x.2 = 1)
    (hq' : ∀ x, Covers (d', t', q') x → x.2 = 0 ∨ x.2 = 1)
    (ht : period true * t + s = period true * t' + s')
    (hp : orig true q + p = orig true q' + p') :
    t = t' ∧ ∃ x, Covers (d, t, q) x ∧ Covers (d', t', q') x := by
  obtain ⟨h1, h2, h3, h4⟩ := lines_cell (t := t) (q := q) h
  obtain ⟨h1', h2', h3', h4'⟩ := lines_cell (t := t') (q := q') h'
  simp only [period, orig, ↓reduceIte, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at ht hp
  have htt : t = t' := by
    clear h4 h4'
    omega
  subst htt
  obtain rfl : s = s' := by
    clear h4 h4'
    omega
  refine ⟨rfl, ?_⟩
  have hv := hq q (.inl rfl)
  have hv' := hq' q' (.inl rfl)
  -- the tags of two gadgets on the line `1` before the time step `92`
  have hw : win (decide (q.2 = 1)) s = true → win (decide (q'.2 = 1)) s = true → q.2 = q'.2 := by
    rcases hv with hv | hv <;> rcases hv' with hv' | hv' <;> simp [win, hv, hv'] <;> omega
  have hlt : ∀ u, win u s = true → s < 92 := by
    intro u h
    cases u <;> simp [win] at h <;> omega
  rcases h4 with ⟨x, hx, hx', hs, hr⟩ | ⟨hr, hw1, x, hx, hx', hs⟩ <;>
    rcases h4' with ⟨y, hy, hy', hs', hr'⟩ | ⟨hr', hw1', y, hy, hy', hs'⟩
  · have e : x = y := by
      have hx2 := hq x hx
      have hy2 := hq' y hy
      exact Prod.ext (by omega) (by omega)
    exact ⟨x, hx, e ▸ hy⟩
  · have hvv : q.2 = q'.2 := by
      have := hlt _ hw1'
      exact hw ((hr.resolve_left (by omega)).resolve_right (by omega)) hw1'
    have hx2 := hq x hx
    refine ⟨_, hx', ?_⟩
    rw [hvv]
    rcases hv' with hv' | hv'
    · rwa [show x.1 = y by omega]
    · rwa [show x.1 = y + 1 by omega]
  · have hvv : q.2 = q'.2 := by
      have := hlt _ hw1
      exact hw hw1 ((hr'.resolve_left (by omega)).resolve_right (by omega))
    have hy2 := hq' y hy
    refine ⟨(y.1, q'.2), ?_, hy'⟩
    rw [← hvv]
    rcases hv with hv | hv
    · rwa [show y.1 = x by omega]
    · rwa [show y.1 = x + 1 by omega]
  · have hvv := hw hw1 hw1'
    refine ⟨_, hx, ?_⟩
    rwa [hvv, show x = y by omega]

end Grid

end AGP
