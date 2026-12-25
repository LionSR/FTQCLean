/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SweepRule.Async.Dual
import FTQCLean.FT.SweepRule.Async.MasterEquation

/-!
# The jumps of the four-dimensional toric code with Toom's rule

The events of the dynamics in continuous time, and what they do to a Pauli error.

* `check`, `form_check`: the checks of both sectors as Pauli operators, and their outcomes.
* `evPauli`, `evCond`: the Pauli operator and the condition of every jump.
* `evStep_singleton`: **one event alone acts as its jump operator does.**
* `sec_run`: many small steps are the asynchronous dynamics of `async_threshold` in each sector.

The theorem on the master equation is not in this file yet.
-/

open Finset hiding restrict
open ConstantOverheadTeleport SweepRule.SmallSteps SweepRule.MasterEquation BoundMagic

namespace SweepRule.Dim

variable {L : ℕ}

/-! ### Errors, checks and jumps -/

/-- The qubits: the faces of the lattice. -/
abbrev Face (L : ℕ) := {c : Cell 4 L // #c.2 = 2}

/-- The cell on the lattice of the sector `b`: the dual lattice for the second sector. -/
def side (b : Bool) (c : Cell 4 L) : Cell 4 L := if b then dualCell c else c

theorem side_side (b : Bool) (c : Cell 4 L) : side b (side b c) = c := by
  cases b <;> simp [side, dualCell_dualCell]

theorem card_side (b : Bool) (c : Cell 4 L) : #(side b c).2 = 2 ↔ #c.2 = 2 := by
  cases b
  · rfl
  · exact card_dualCell c rfl

/-- The errors of the sector `b` in the Pauli error `a`, as a chain on the lattice of this sector:
the `Z` part for `b = false`, the `X` part for `b = true`. -/
def sec (b : Bool) : Symp (Face L) F2 →+ (Cell 4 L → F2) where
  toFun a c := if h : #(side b c).2 = 2 then (if b then Symp.x a else Symp.z a) ⟨side b c, h⟩ else 0
  map_zero' := by funext c; cases b <;> simp
  map_add' a a' := by
    funext c
    by_cases h : #(side b c).2 = 2 <;> cases b <;> simp [h]

/-- The Pauli error with the errors `E` in the sector `b` and none in the other one. -/
def lift (b : Bool) (E : Cell 4 L → F2) : Symp (Face L) F2 :=
  if b then Symp.mk (fun f => E (side b f)) 0 else Symp.mk 0 (fun f => E (side b f))

theorem sec_lift {E : Cell 4 L → F2} (hE : IsChain 2 E) (b b' : Bool) :
    sec b' (lift b E) = if b = b' then E else 0 := by
  funext c
  have h0 : #(side b' c).2 ≠ 2 → E c = 0 := fun h => by
    by_contra h'
    exact h ((card_side b' c).2 (hE c h'))
  by_cases h : #(side b' c).2 = 2
  · cases b <;> cases b' <;> simp_all [sec, lift, side_side]
  · cases b <;> cases b' <;> simp_all [sec, lift]

theorem lift_sec (a : Symp (Face L) F2) :
    lift false (sec false a) + lift true (sec true a) = a := by
  apply Symp.ext_xz <;> funext f <;> simp [lift, sec, side_side, f.property]

theorem isChain_sec (b : Bool) (a : Symp (Face L) F2) : IsChain 2 (sec b a) := fun c hc => by
  by_contra h
  exact hc (dite_eq_right fun h' => h ((card_side b c).1 h'))

variable [NeZero L]

/-- The check `c` of the sector `b`, as a Pauli operator. For edges `c` these are the checks of
arXiv:1010.2901, equations (29) and (30), with `X` and `Z` exchanged. For other `c` it is `1`. -/
def check (z : Bool × Cell 4 L) : Symp (Face L) F2 :=
  let u : Face L → F2 := fun f => boundary (Pi.single (side z.1 f) 1) z.2
  if z.1 then Symp.mk 0 u else Symp.mk u 0

/-- **The outcome of a check** is the boundary of the errors. -/
theorem form_check (z : Bool × Cell 4 L) (a : Symp (Face L) F2) :
    Symp.form (check z) a = boundary (sec z.1 a) z.2 := by
  obtain ⟨b, c⟩ := z
  let u : Face L → F2 := if b then Symp.x a else Symp.z a
  have h1 : sec b a = ∑ f : Face L, Pi.single (side b f) (u f) := by
    funext c'
    rw [sum_apply']
    by_cases h : #(side b c').2 = 2
    · rw [Fintype.sum_eq_single ⟨side b c', h⟩ fun f hf => Pi.single_eq_of_ne (fun h' => hf
        (Subtype.ext (by subst h'; exact (side_side b _).symm))) _]
      simp [sec, h, u, side_side]
    · rw [sum_eq_zero fun f _ => Pi.single_eq_of_ne (fun h' => h (by
        rw [h', side_side]; exact f.property)) _]
      simp [sec, h]
  have h2 : ∀ (f : Face L) (y : F2), boundary (Pi.single (side b f) y) c =
      boundary (Pi.single (side b f) 1) c * y := fun f y => by
    rcases F2.eq_zero_or_eq_one y with rfl | rfl
    · rw [Pi.single_zero, boundary_zero]; simp
    · rw [mul_one]
  have h3 : boundary (sec b a) = ∑ f : Face L, boundary (Pi.single (side b f) (u f)) := by
    rw [h1]
    exact map_sum boundaryHom _ _
  rw [h3, sum_apply', sum_congr rfl fun f _ => h2 f _, Symp.form_apply]
  cases b
  · simp [check, u, dotProduct]
  · simp [check, u, dotProduct]

/-- The events: the clock of a cell for each sector, and the noise on a cell, with a `Z` part and an
`X` part. Only the faces matter. -/
abbrev Ev (L : ℕ) := (Bool × Cell 4 L) ⊕ (Cell 4 L × Bool × Bool)

/-- The Pauli operator of an event. -/
def evPauli : Ev L → Symp (Face L) F2
  | .inl (b, c) => lift b (Pi.single (side b c) 1)
  | .inr (c, kz, kx) => (if kz then lift false (Pi.single c 1) else 0) +
      if kx then lift true (Pi.single (side true c) 1) else 0

/-- The condition of an event: for a clock both forward edges of the face carry a syndrome. -/
noncomputable def evCond : Ev L → List (Symp (Face L) F2 × F2)
  | .inl (b, c) => if #c.2 = 2 then
      (side b c).2.toList.map fun i => (check (b, ((side b c).1, {i})), 1) else []
  | .inr _ => []

/-- The rates: `1` for the clocks, `γ` for the noise. -/
def evRate (γ : Cell 4 L → Bool × Bool → ℝ) : Ev L → ℝ
  | .inl _ => 1
  | .inr z => γ z.1 z.2

open Classical in
/-- One small step of the sector `b`. -/
noncomputable def secStep (b : Bool) (Φ : Finset (Ev L)) (E : Cell 4 L → F2) : Cell 4 L → F2 :=
  next (asyncRule fun v S => .inl (b, side b (v, S)) ∈ Φ) E
    (fun c => if #c.2 = 2 ∧ ∃ k : Bool × Bool, (if b then k.2 else k.1) ∧ .inr (side b c, k) ∈ Φ
      then 1 else 0) 0

/-- One small step. -/
noncomputable def evStep (Φ : Finset (Ev L)) (a : Symp (Face L) F2) : Symp (Face L) F2 :=
  lift false (secStep false Φ (sec false a)) + lift true (secStep true Φ (sec true a))

omit [NeZero L] in
theorem isChain_secStep (b : Bool) (Φ : Finset (Ev L)) {E : Cell 4 L → F2} (hE : IsChain 2 E) :
    IsChain 2 (secStep b Φ E) :=
  (hE.add fun c hc => by by_contra h; exact hc (ite_eq_right fun h' => h h'.1)).add
    (isChain_correction _ _)

omit [NeZero L] in
theorem sec_evStep (b : Bool) (Φ : Finset (Ev L)) (a : Symp (Face L) F2) :
    sec b (evStep Φ a) = secStep b Φ (sec b a) := by
  rw [evStep, map_add, sec_lift (isChain_secStep _ _ (isChain_sec _ a)),
    sec_lift (isChain_secStep _ _ (isChain_sec _ a))]
  cases b <;> simp

omit [NeZero L] in
theorem sec_injective {a a' : Symp (Face L) F2} (h : ∀ b, sec b a = sec b a') : a = a' := by
  rw [← lift_sec a, ← lift_sec a', h, h]

omit [NeZero L] in
theorem evStep_empty : evStep (∅ : Finset (Ev L)) = id := by
  refine funext fun a => sec_injective fun b => ?_
  rw [sec_evStep]
  funext c
  simp [secStep, next, correction, asyncRule]

omit [NeZero L] in
/-- One clock alone. -/
theorem secStep_clock (b b₀ : Bool) (c : Cell 4 L) (E : Cell 4 L → F2) :
    secStep b {.inl (b₀, c)} E = E + if b = b₀ ∧ #c.2 = 2 ∧ ∀ i ∈ (side b c).2,
      boundary E ((side b c).1, {i}) = 1 then Pi.single (side b c) 1 else 0 := by
  classical
  funext ⟨v, S⟩
  have hs : side b (v, S) = c ↔ (v, S) = side b c :=
    ⟨fun h => by rw [← h, side_side], fun h => by rw [h, side_side]⟩
  have h0 : secStep b {.inl (b₀, c)} E (v, S) = E (v, S) + if #S = 2 ∧ b = b₀ ∧ (v, S) = side b c
      then ∏ i ∈ S, boundary E (v, {i}) else 0 := by
    have h1 : ∀ c' : Cell 4 L, ¬ ∃ k : Bool × Bool, (if b then k.2 else k.1) ∧
        (.inr (side b c', k) : Ev L) ∈ ({.inl (b₀, c)} : Finset (Ev L)) := by simp
    have h2 : (fun _ : Cell 4 L => (0 : F2)) = 0 := rfl
    simp only [secStep, next, h1, and_false, ite_false, h2, add_zero]
    simp only [correction, asyncRule, toomRule, Pi.add_apply, mem_singleton, Sum.inl.injEq,
      Prod.mk.injEq, hs, ite_and]
  rw [h0, Pi.add_apply]
  congr 1
  by_cases h1 : b = b₀ ∧ (v, S) = side b c
  · have h2 : #S = 2 ↔ #c.2 = 2 := by rw [← card_side b c, ← h1.2]
    rw [← h1.2]
    by_cases h3 : #S = 2 ∧ ∀ i ∈ S, boundary E (v, {i}) = 1
    · rw [ite_eq_left ⟨h3.1, h1.1, rfl⟩, ite_eq_left ⟨h1.1, h2.1 h3.1, h3.2⟩, prod_eq_one h3.2]
      simp
    · rw [ite_eq_right (c := b = b₀ ∧ _) fun h => h3 ⟨h2.2 h.2.1, h.2.2⟩]
      split_ifs with h4
      · obtain ⟨i, hi, hne⟩ : ∃ i ∈ S, boundary E (v, {i}) ≠ 1 := by
          by_contra! h5
          exact h3 ⟨h4.1, h5⟩
        exact prod_eq_zero hi ((_root_.F2.eq_zero_or_eq_one _).resolve_right hne)
      · rfl
  · rw [ite_eq_right fun h => h1 h.2]
    split_ifs with h2
    · rw [Pi.single_eq_of_ne fun h => h1 ⟨h2.1, h⟩]
    · rfl

omit [NeZero L] in
/-- One noise event alone. -/
theorem secStep_noise (b : Bool) (c : Cell 4 L) (k : Bool × Bool) (E : Cell 4 L → F2) :
    secStep b {.inr (c, k)} E = E + if #c.2 = 2 ∧ (if b then k.2 else k.1)
      then Pi.single (side b c) 1 else 0 := by
  classical
  have h1 : ∀ s : Cell 4 L → F2, correction (asyncRule fun v S =>
      (.inl (b, side b (v, S)) : Ev L) ∈ ({.inr (c, k)} : Finset (Ev L))) s = 0 := fun s => by
    funext c'
    simp [correction, asyncRule]
  rw [secStep, next, h1, add_zero]
  congr 1
  funext c'
  simp only [mem_singleton, Sum.inr.injEq, Prod.mk.injEq]
  by_cases h : c' = side b c
  · subst h
    simp only [side_side, true_and, exists_eq_right, card_side]
    split_ifs <;> simp
  · have h2 : side b c' ≠ c := fun h' => h (by rw [← h', side_side])
    simp only [h2, false_and, and_false, exists_false, ite_false]
    split_ifs <;> first | rfl | rw [Pi.single_eq_of_ne h]

/-- **One event alone** acts as the jump operator does. -/
theorem evStep_singleton (j : Ev L) (a : Symp (Face L) F2) : evStep {j} a =
    if ∀ z ∈ evCond j, Symp.form z.1 a = z.2 then evPauli j + a else a := by
  have hsec : ∀ (b b' : Bool) (c : Cell 4 L), sec b' (lift b (Pi.single (side b c) 1)) =
      if b = b' ∧ #c.2 = 2 then Pi.single (side b c) 1 else 0 := by
    intro b b' c
    by_cases h : #c.2 = 2
    · rw [sec_lift (fun c' h' => by
        by_contra hne
        exact h' (Pi.single_eq_of_ne (fun e => hne (by rw [e]; exact (card_side b _).2 h)) _))]
      simp [h]
    · have h0 : lift b (Pi.single (side b c) 1) = 0 := by
        have : ∀ f : Face L, (Pi.single (side b c) 1 : Cell 4 L → F2) (side b f) = 0 := fun f =>
          Pi.single_eq_of_ne (fun e => h ((card_side b c).1 (by
            rw [← e]; exact (card_side b _).2 f.property))) _
        cases b <;> apply Symp.ext_xz <;> funext f <;> simp [lift, this]
      simp [h0, h]
  refine sec_injective fun b => ?_
  rw [sec_evStep]
  rcases j with ⟨b₀, c⟩ | ⟨c, kz, kx⟩
  · rw [secStep_clock, apply_ite (sec b), map_add, evPauli, hsec, add_comm]
    by_cases h1 : #c.2 = 2
    · have h2 : (∀ z ∈ evCond (.inl (b₀, c) : Ev L), Symp.form z.1 a = z.2) ↔
          ∀ i ∈ (side b₀ c).2, boundary (sec b₀ a) ((side b₀ c).1, {i}) = 1 := by
        simp [evCond, h1, form_check]
      by_cases h3 : b = b₀
      · subst h3
        simp only [h2, h1, true_and, and_true, ite_true]
        split_ifs <;> simp
      · simp [h3, Ne.symm h3]
    · simp [h1]
  · have h1 := hsec false b c
    have h2 := hsec true b c
    rw [show side false c = c from rfl] at h1
    rw [show side true c = dualCell c from rfl] at h2
    rw [secStep_noise, show (if ∀ z ∈ evCond (.inr (c, kz, kx) : Ev L), Symp.form z.1 a = z.2 then
      evPauli (.inr (c, kz, kx)) + a else a) = evPauli (.inr (c, kz, kx)) + a from
        ite_eq_left (by simp [evCond]), map_add, evPauli, map_add, add_comm]
    congr 1
    cases kz <;> cases kx <;> cases b <;> simp [h1, h2, side]

/-! ### Histories -/

variable {T : ℕ}

/-- The clocks of the sector `b`. -/
def clk (b : Bool) (l : Loc T 4 L) : Fin T × Ev L := (l.1, .inl (b, side b l.2))

open Classical in
/-- The errors of the sector `b`. -/
noncomputable def noi (b : Bool) (Ω : Finset (Fin T × (Cell 4 L × Bool × Bool))) :
    Finset (Loc T 4 L) :=
  univ.filter fun l => ∃ k : Bool × Bool, (if b then k.2 else k.1) ∧ (l.1, side b l.2, k) ∈ Ω

/-- **The chain of small steps is the asynchronous dynamics in each sector.** -/
theorem sec_run (b : Bool) (Ω : Finset (Fin T × Ev L)) (t : ℕ) :
    sec b (run evStep (slice Ω) 0 t) = open Classical in asyncErrors
      (active' (restrict (clk b) Ω))
        (newErrors (noi b (restrict (fun l => (l.1, .inr l.2)) Ω))) t := by
  classical
  induction t with
  | zero => exact map_zero _
  | succ t ih =>
    change sec b (evStep _ (SmallSteps.run evStep _ _ t)) = _
    rw [sec_evStep, ih]
    have hA : (fun v S => (.inl (b, side b (v, S)) : Ev L) ∈ slice Ω t) =
        active' (restrict (clk b) Ω) t := by
      funext v S
      simp [slice, active', mem_restrict, clk]
    have hN : (fun c : Cell 4 L => if #c.2 = 2 ∧ ∃ k : Bool × Bool, (if b then k.2 else k.1) ∧
        (.inr (side b c, k) : Ev L) ∈ slice Ω t then (1 : F2) else 0) =
          newErrors (noi b (restrict (fun l => (l.1, .inr l.2)) Ω)) t := by
      funext c
      refine if_congr (and_congr_right' ?_) rfl rfl
      simp only [slice, noi, mem_filter, mem_univ, true_and, mem_restrict]
      exact ⟨fun ⟨k, h1, h2, h3⟩ => ⟨h2, k, h1, h3⟩, fun ⟨h2, k, h1, h3⟩ => ⟨k, h1, h2, h3⟩⟩
    simp only [secStep, hN, asyncErrors, errors, next]
    congr! 3

end SweepRule.Dim
