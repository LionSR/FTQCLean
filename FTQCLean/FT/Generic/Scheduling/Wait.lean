/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Measured.Sequence
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Prep

/-!
# Gadgets with a wait location on every idle qubit (Definition 10.1)

In the basic model of Gottesman, Definition 10.1, a qubit that takes part in no gate during a time
step has a wait location in this step, with the same rate of faults as every other location. The
gadgets of a stabilizer code are given by lists of locations. This file runs such a list in time
steps, one location of the list in each step, and adds in every step a wait location for every
register of wires that the location does not touch.

A fault at a wait location acts on its register before the next location that touches the register,
so it is a fault of this location; after the last location that touches the register it is an error
of the output of the gadget. Hence a run of the list with wait locations is a run of the given list
with at most as many faults, followed by an operator on the registers of the remaining faults.

## Main definitions

* `KitWait.waits`: one wait location on every register of a set.
* `KitWait.fillT`, `KitWait.fill`: the list with wait locations, with the time steps of its
  locations or without them.
* `KitWait.num`: the number of the first location of a time step.

## Main statements

* `KitWait.fill_run`: a run of the list with wait locations is a run of the list followed by errors
  of the output.
* `KitWait.pairwise_fillT`: the locations of one time step touch different registers, and all but
  the first are wait locations.
* `KitWait.exists_mem_fillT`: every register is touched in every time step.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.10, 10.11.
-/

open Finset Matrix

namespace HilbertMB

namespace KitWait

/-! ### The lists with wait locations -/

section Fill

variable {V Bc C : Type} [DecidableEq V] [DecidableEq C] [Fintype C] (p : V → C) (rep : C → V)

/-- **A wait location** on the wire `rep c` of every register `c` in `F`. -/
noncomputable def waits (F : Finset C) : List (MLoc V Bc) :=
  F.toList.map fun c => .idle (rep c)

/-- **A time step**: a location, with its earlier outcomes at the numbers `ν`, and a wait location
on every register that it does not touch; or a wait location on every register. -/
noncomputable def step (ν : ℕ → ℕ) : Option (MLoc V Bc) → List (MLoc V Bc)
  | none => waits rep univ
  | some k => k.renum ν :: waits rep (univ \ k.wires.image p)

/-- **The number of the first location of the time step `j`** of the list `P` with wait
locations. -/
noncomputable def num (P : List (MLoc V Bc)) (j : ℕ) : ℕ :=
  ∑ i ∈ range j, (step p rep id P[i]?).length

/-- The time steps `j, …, j + n - 1`, one location of the list in each. -/
noncomputable def steps (ν : ℕ → ℕ) : ℕ → ℕ → List (MLoc V Bc) → List (ℕ × MLoc V Bc)
  | _, 0, _ => []
  | j, n + 1, P => (step p rep ν P.head?).map (Prod.mk j) ++ steps ν (j + 1) n P.tail

/-- **A list of locations in `D` time steps with a wait location on every idle register**
(Gottesman, Definition 10.1), every location with its time step. -/
noncomputable def fillT (D : ℕ) (P : List (MLoc V Bc)) : List (ℕ × MLoc V Bc) :=
  steps p rep (num p rep P) 0 D P

/-- **A list of locations in `D` time steps with a wait location on every idle register**
(Gottesman, Definition 10.1). -/
noncomputable def fill (D : ℕ) (P : List (MLoc V Bc)) : List (MLoc V Bc) :=
  (fillT p rep D P).map Prod.snd

variable {p rep}

omit [DecidableEq V] [DecidableEq C] [Fintype C] in
theorem mem_waits {F : Finset C} {k : MLoc V Bc} :
    k ∈ waits rep F ↔ ∃ c ∈ F, k = .idle (rep c) := by
  simp [waits, eq_comm]

omit [DecidableEq V] [DecidableEq C] [Fintype C] in
theorem length_waits (F : Finset C) : (waits (Bc := Bc) rep F).length = #F := by simp [waits]

/-- The number of locations of a time step does not depend on the numbers of the outcomes. -/
theorem length_step (ν : ℕ → ℕ) (k : Option (MLoc V Bc)) :
    (step p rep ν k).length = (step p rep id k).length := by
  cases k <;> simp [step, length_waits]

omit [Fintype C] in
theorem nonempty_image_wires (k : MLoc V Bc) : (k.wires.image p).Nonempty := by
  cases k <;> simp [MLoc.wires]

/-- A time step has at most one location for every register. -/
theorem length_step_le (ν : ℕ → ℕ) (k : Option (MLoc V Bc)) :
    (step p rep ν k).length ≤ Fintype.card C := by
  cases k with
  | none => simp [step, length_waits]
  | some k =>
    have h1 := card_pos.2 (nonempty_image_wires (p := p) k)
    have h2 := card_le_univ (k.wires.image p)
    simp only [step, List.length_cons, length_waits, card_univ_sdiff]
    omega

/-- A time step has a location. -/
theorem length_step_pos [Nonempty C] (ν : ℕ → ℕ) (k : Option (MLoc V Bc)) :
    0 < (step p rep ν k).length := by
  cases k with
  | none => simpa [step, length_waits] using Fintype.card_pos
  | some k => simp [step]

variable (p rep) in
theorem num_strictMono [Nonempty C] (P : List (MLoc V Bc)) : StrictMono (num p rep P) :=
  strictMono_nat_of_lt_succ fun j => by
    rw [num, num, sum_range_succ]
    exact Nat.lt_add_of_pos_right (length_step_pos _ _)

theorem length_steps_le (ν : ℕ → ℕ) : ∀ (n j : ℕ) (P : List (MLoc V Bc)),
    (steps p rep ν j n P).length ≤ n * Fintype.card C
  | 0, _, _ => by simp [steps]
  | n + 1, j, P => by
    have h1 := length_step_le (p := p) (rep := rep) ν P.head?
    have h2 := length_steps_le ν n (j + 1) P.tail
    rw [steps, List.length_append, List.length_map, Nat.succ_mul]
    omega

/-- **The number of locations of a list with wait locations** is at most the number of time steps
times the number of registers. -/
theorem length_fill_le (D : ℕ) (P : List (MLoc V Bc)) :
    (fill p rep D P).length ≤ D * Fintype.card C := by
  rw [fill, List.length_map]
  exact length_steps_le _ D 0 P

theorem le_length_steps [Nonempty C] (ν : ℕ → ℕ) : ∀ (n j : ℕ) (P : List (MLoc V Bc)),
    n ≤ (steps p rep ν j n P).length
  | 0, _, _ => Nat.zero_le _
  | n + 1, j, P => by
    have h1 := length_step_pos (p := p) (rep := rep) ν P.head?
    have h2 := le_length_steps ν n (j + 1) P.tail
    rw [steps, List.length_append, List.length_map]
    omega

/-- Every time step has a location. -/
theorem le_length_fill [Nonempty C] (D : ℕ) (P : List (MLoc V Bc)) :
    D ≤ (fill p rep D P).length := by
  rw [fill, List.length_map]
  exact le_length_steps _ D 0 P

/-! ### The locations and their time steps -/

theorem mem_step {ν : ℕ → ℕ} {o : Option (MLoc V Bc)} {k : MLoc V Bc} (h : k ∈ step p rep ν o) :
    (∃ a, k = .idle a) ∨ ∃ k₀, o = some k₀ ∧ k = k₀.renum ν := by
  cases o with
  | none =>
    obtain ⟨c, -, rfl⟩ := mem_waits.1 h
    exact .inl ⟨_, rfl⟩
  | some k₀ =>
    rcases List.mem_cons.1 h with rfl | h
    · exact .inr ⟨k₀, rfl, rfl⟩
    · obtain ⟨c, -, rfl⟩ := mem_waits.1 h
      exact .inl ⟨_, rfl⟩

/-- The locations of the time steps: the wait locations and the locations of the list. -/
theorem mem_steps {ν : ℕ → ℕ} {x : ℕ × MLoc V Bc} : ∀ {n j : ℕ} {P : List (MLoc V Bc)},
    x ∈ steps p rep ν j n P → (j ≤ x.1 ∧ x.1 < j + n) ∧
      ((∃ a, x.2 = .idle a) ∨ x.1 < j + P.length ∧ ∃ k ∈ P, x.2 = k.renum ν)
  | 0, _, _, h => absurd h (List.not_mem_nil)
  | n + 1, j, P, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
      refine ⟨⟨le_rfl, by simp only; omega⟩, (mem_step hk).imp_right ?_⟩
      rintro ⟨k₀, h₀, rfl⟩
      have h1 := List.mem_of_mem_head? h₀
      exact ⟨Nat.lt_add_of_pos_right (List.length_pos_of_mem h1), k₀, h1, rfl⟩
    · obtain ⟨⟨h1, h2⟩, h3⟩ := mem_steps h
      refine ⟨⟨by omega, by omega⟩, h3.imp_right ?_⟩
      rintro ⟨h4, k, hk, hx⟩
      refine ⟨?_, k, List.mem_of_mem_tail hk, hx⟩
      have h5 := List.length_pos_of_mem hk
      rw [List.length_tail] at h4 h5
      omega

/-- **The time steps** of the locations are smaller than `D`. -/
theorem fst_lt_of_mem_fillT {D : ℕ} {P : List (MLoc V Bc)} {x : ℕ × MLoc V Bc}
    (h : x ∈ fillT p rep D P) : x.1 < D := by
  simpa using (mem_steps h).1.2

/-- **After the last location of the list there are only wait locations.** -/
theorem idle_of_mem_fillT {D : ℕ} {P : List (MLoc V Bc)} {x : ℕ × MLoc V Bc}
    (h : x ∈ fillT p rep D P) (hx : P.length ≤ x.1) : ∃ a, x.2 = .idle a :=
  (mem_steps h).2.resolve_right fun h' => absurd h'.1 (by simpa using hx)

/-- **The locations of a list with wait locations**. -/
theorem mem_fill {D : ℕ} {P : List (MLoc V Bc)} {k : MLoc V Bc} (h : k ∈ fill p rep D P) :
    (∃ a, k = .idle a) ∨ ∃ k₀ ∈ P, k = k₀.renum (num p rep P) := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact (mem_steps hx).2.imp_right And.right

theorem pairwise_step (hrep : ∀ c, p (rep c) = c) (ν : ℕ → ℕ) (o : Option (MLoc V Bc)) :
    (step p rep ν o).Pairwise fun k k' => (∃ a, k' = .idle a) ∧
      Disjoint (k.wires.image p) (k'.wires.image p) := by
  have key : ∀ F : Finset C, (waits (Bc := Bc) rep F).Pairwise fun k k' => (∃ a, k' = .idle a) ∧
      Disjoint (k.wires.image p) (k'.wires.image p) := fun F => by
    refine List.pairwise_map.2 (F.nodup_toList.imp fun {c c'} h => ⟨⟨_, rfl⟩, ?_⟩)
    simp only [MLoc.wires, image_singleton, hrep, disjoint_singleton]
    exact h
  cases o with
  | none => exact key _
  | some k =>
    refine List.pairwise_cons.2 ⟨fun k' h => ?_, key _⟩
    obtain ⟨c, hc, rfl⟩ := mem_waits.1 h
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [MLoc.wires_renum]
    simp only [MLoc.wires, image_singleton, hrep, disjoint_singleton_right]
    exact (mem_sdiff.1 hc).2

theorem pairwise_steps (hrep : ∀ c, p (rep c) = c) (ν : ℕ → ℕ) :
    ∀ (n j : ℕ) (P : List (MLoc V Bc)), (steps p rep ν j n P).Pairwise fun x y => x.1 < y.1 ∨
      x.1 = y.1 ∧ (∃ a, y.2 = .idle a) ∧ Disjoint (x.2.wires.image p) (y.2.wires.image p)
  | 0, _, _ => .nil
  | n + 1, j, P => by
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 ((pairwise_step hrep ν _).imp fun h =>
      .inr ⟨rfl, h⟩), pairwise_steps hrep ν n (j + 1) P.tail, fun x hx y hy => .inl ?_⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    exact (mem_steps hy).1.1

/-- **The locations of one time step touch different registers**, and all but the first are wait
locations; the time steps do not decrease along the list. -/
theorem pairwise_fillT (hrep : ∀ c, p (rep c) = c) (D : ℕ) (P : List (MLoc V Bc)) :
    (fillT p rep D P).Pairwise fun x y => x.1 < y.1 ∨
      x.1 = y.1 ∧ (∃ a, y.2 = .idle a) ∧ Disjoint (x.2.wires.image p) (y.2.wires.image p) :=
  pairwise_steps hrep _ D 0 P

theorem exists_mem_step (hrep : ∀ c, p (rep c) = c) (ν : ℕ → ℕ) (o : Option (MLoc V Bc)) (c : C) :
    ∃ k ∈ step p rep ν o, c ∈ k.wires.image p := by
  have key : ∀ F : Finset C, c ∈ F → ∃ k ∈ waits (Bc := Bc) rep F, c ∈ k.wires.image p :=
    fun F hc => ⟨_, mem_waits.2 ⟨c, hc, rfl⟩, by simp [MLoc.wires, hrep]⟩
  cases o with
  | none => exact key _ (mem_univ c)
  | some k =>
    by_cases hc : c ∈ k.wires.image p
    · exact ⟨_, List.mem_cons_self, by rwa [MLoc.wires_renum]⟩
    · obtain ⟨k', h1, h2⟩ := key (univ \ k.wires.image p) (mem_sdiff.2 ⟨mem_univ c, hc⟩)
      exact ⟨k', List.mem_cons_of_mem _ h1, h2⟩

theorem exists_mem_steps (hrep : ∀ c, p (rep c) = c) (ν : ℕ → ℕ) (c : C) {s : ℕ} :
    ∀ (n j : ℕ) (P : List (MLoc V Bc)), j ≤ s → s < j + n →
      ∃ x ∈ steps p rep ν j n P, x.1 = s ∧ c ∈ x.2.wires.image p
  | 0, j, _, h, h' => absurd h' (by omega)
  | n + 1, j, P, h, h' => by
    rcases h.eq_or_lt with rfl | h
    · obtain ⟨k, hk, hc⟩ := exists_mem_step hrep ν P.head? c
      exact ⟨(j, k), List.mem_append_left _ (List.mem_map_of_mem hk), rfl, hc⟩
    · obtain ⟨x, hx, h1⟩ := exists_mem_steps hrep ν c n (j + 1) P.tail h (by omega)
      exact ⟨x, List.mem_append_right _ hx, h1⟩

/-- **Every register is touched in every time step.** -/
theorem exists_mem_fillT (hrep : ∀ c, p (rep c) = c) {D : ℕ} (P : List (MLoc V Bc)) (c : C) {s : ℕ}
    (hs : s < D) : ∃ x ∈ fillT p rep D P, x.1 = s ∧ c ∈ x.2.wires.image p :=
  exists_mem_steps hrep _ c D 0 P (Nat.zero_le _) (by omega)

/-- **At most one magic state is prepared** in a list with wait locations if at most one is
prepared in the list. -/
theorem pairwise_prepT_steps {ν : ℕ → ℕ} : ∀ (n j : ℕ) {P : List (MLoc V Bc)},
    (P.Pairwise fun k k' => ∀ a b, k = .prepT a → k' ≠ .prepT b) →
      (steps p rep ν j n P).Pairwise fun x y => ∀ a b, x.2 = .prepT a → y.2 ≠ .prepT b
  | 0, _, _, _ => .nil
  | n + 1, j, P, h => by
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 ?_, pairwise_prepT_steps n (j + 1) h.tail,
      fun x hx y hy a b hxa hyb => ?_⟩
    · have key : ∀ F : Finset C, (waits (Bc := Bc) rep F).Pairwise
          fun k k' => ∀ a b, k = .prepT a → k' ≠ .prepT b := fun F =>
        List.pairwise_map.2 (F.nodup_toList.imp fun _ _ _ h => nomatch h)
      cases P.head? with
      | none => exact key _
      | some k =>
        refine List.pairwise_cons.2 ⟨fun k' h' a b _ hb => ?_, key _⟩
        obtain ⟨c, -, rfl⟩ := mem_waits.1 h'
        cases hb
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      obtain ⟨c, hc⟩ | ⟨k₀, h₀, rfl⟩ := mem_step hk
      · exact nomatch hc.symm.trans hxa
      obtain ⟨c, hc⟩ | ⟨-, k₁, h₁, h₂⟩ := (mem_steps hy).2
      · exact nomatch hc.symm.trans hyb
      cases P with
      | nil => cases h₀
      | cons k P =>
        cases h₀
        exact List.rel_of_pairwise_cons h h₁ a b (MLoc.renum_eq_prepT hxa)
          (MLoc.renum_eq_prepT (h₂.symm.trans hyb))

theorem unique_prepT_fill {D : ℕ} {P : List (MLoc V Bc)}
    (h : ∀ {i j : ℕ} {a b : V}, P[i]? = some (.prepT a) → P[j]? = some (.prepT b) → i = j)
    {i j : ℕ} {a b : V} (hi : (fill p rep D P)[i]? = some (.prepT a))
    (hj : (fill p rep D P)[j]? = some (.prepT b)) : i = j := by
  have h1 : P.Pairwise fun k k' => ∀ a b, k = .prepT a → k' ≠ .prepT b :=
    List.pairwise_iff_getElem.2 fun i j hi hj hij a b ha hb => absurd (h
      (List.getElem?_eq_some_iff.2 ⟨hi, ha⟩) (List.getElem?_eq_some_iff.2 ⟨hj, hb⟩)) hij.ne
  have h2 := List.pairwise_iff_getElem.1 (List.pairwise_map.2 (pairwise_prepT_steps (p := p)
    (rep := rep) (ν := num p rep P) D 0 h1) : (fill p rep D P).Pairwise fun k k' =>
      ∀ a b, k = .prepT a → k' ≠ .prepT b)
  obtain ⟨hi, ha⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨hj, hb⟩ := List.getElem?_eq_some_iff.1 hj
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd hb (h2 i j hi hj hij a b ha)
  · exact hij
  · exact absurd ha (h2 j i hj hi hij b a hb)

end Fill

/-! ### Faults at wait locations -/

section Run

variable {V Bc C : Type} [Fintype V] [DecidableEq V] [DecidableEq C] {p : V → C} {rep : C → V}
  {θ : Bc → F2}

/-- The operator of a location acts on the registers of its wires. -/
theorem step_supported {k : MLoc V Bc} {l s : ℕ} {r r' : ℕ → F2} {B : Matrix (V → F2) (V → F2) ℂ}
    (h : MStep p θ l k s r r' B) :
    Matrix.IsSupportedOn (X := fun _ : V => F2) B (spread p k.wires) := by
  cases h with
  | ok h => exact (StabKit.ideal_supported h).mono (subset_spread p _)
  | fault hB _ => exact hB

/-- The outcomes after a location are those of a faulty location. -/
theorem step_outcome {k : MLoc V Bc} {l s : ℕ} {r r' : ℕ → F2} {B : Matrix (V → F2) (V → F2) ℂ}
    (h : MStep p θ l k s r r' B) :
    r' = r ∨ k.isMeas = true ∧ ∃ b, r' = Function.update r l b := by
  cases h with
  | ok h =>
    cases k with
    | meas a =>
      obtain ⟨b, rfl, -⟩ := h
      exact .inr ⟨rfl, b, rfl⟩
    | _ => exact .inl h.1
  | fault _ hr => exact hr

/-- **An error on a register is a fault of the next location that touches it.** -/
theorem run_absorb {R : List (MLoc V Bc)} {l s : ℕ} {r r' : ℕ → F2}
    {M B : Matrix (V → F2) (V → F2) ℂ} (h : MRun p θ l R s r r' M) {c : C}
    (hc : ∃ k ∈ R, c ∈ k.wires.image p)
    (hB : Matrix.IsSupportedOn (X := fun _ : V => F2) B (univ.filter fun v => p v = c)) :
    ∃ s' ≤ s + 1, MRun p θ l R s' r r' (M * B) := by
  induction h with
  | nil => exact absurd hc (by simp)
  | @cons l k L s₁ s₂ r r₁ r' B₁ B₂ h hr ih =>
    by_cases hk : c ∈ k.wires.image p
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hk
      have hB' : Matrix.IsSupportedOn (X := fun _ : V => F2) B (spread p k.wires) :=
        hB.mono fun v hv => mem_spread.2 ⟨a, ha, (mem_filter.1 hv).2.symm⟩
      refine ⟨1 + s₂, by omega, ?_⟩
      rw [Matrix.mul_assoc]
      exact .cons (.fault ((step_supported h).mul hB') (step_outcome h)) hr
    · obtain ⟨k', hk', h'⟩ := hc
      obtain ⟨s', hs', h2⟩ := ih ⟨k', (List.mem_cons.1 hk').resolve_left fun e => hk (e ▸ h'), h'⟩
      refine ⟨s₁ + s', by omega, ?_⟩
      have hcomm : B₁ * B = B * B₁ := (step_supported h).commute_of_disjoint hB <| by
        refine disjoint_left.2 fun v hv hv' => hk ?_
        obtain ⟨a, ha, hav⟩ := mem_spread.1 hv
        exact mem_image.2 ⟨a, ha, hav.trans (mem_filter.1 hv').2⟩
      rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]
      exact .cons h h2

/-- A run of wait locations does not depend on their numbers and on the outcomes. -/
theorem waits_run_move {Q : List C} {l s : ℕ} {r r' : ℕ → F2} {M : Matrix (V → F2) (V → F2) ℂ}
    (h : MRun p θ l (Q.map fun c => (.idle (rep c) : MLoc V Bc)) s r r' M) :
    r' = r ∧ ∀ l' r₀, MRun p θ l' (Q.map fun c => (.idle (rep c) : MLoc V Bc)) s r₀ r₀ M := by
  induction Q generalizing l s r M with
  | nil =>
    cases h
    exact ⟨rfl, fun l' r₀ => .nil _ _⟩
  | cons c Q ih =>
    obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, rfl, rfl⟩ := MRun.cons_inv h
    obtain rfl : r₁ = r := (step_outcome h1).resolve_right fun h => nomatch h.1
    obtain ⟨rfl, h3⟩ := ih h2
    refine ⟨rfl, fun l' r₀ => .cons ?_ (h3 _ _)⟩
    cases h1 with
    | ok h => exact .ok ⟨rfl, h.2⟩
    | fault hB _ => exact .fault hB (.inl rfl)

/-- Wait locations without faults are the identity. -/
theorem waits_run_ideal (Q : List C) (l : ℕ) (r : ℕ → F2) :
    MRun p θ l (Q.map fun c => (.idle (rep c) : MLoc V Bc)) 0 r r 1 := by
  induction Q generalizing l with
  | nil => exact .nil _ _
  | cons c Q ih =>
    have h : MStep p θ l (.idle (rep c) : MLoc V Bc) 0 r r 1 := .ok ⟨rfl, rfl⟩
    simpa using MRun.cons h (ih (l + 1))

/-- **Faults at wait locations are faults of the later locations.** -/
theorem run_absorb_waits (hrep : ∀ c, p (rep c) = c) {R : List (MLoc V Bc)}
    (hR : ∀ c, ∃ k ∈ R, c ∈ k.wires.image p) {Q : List C} {l l' s₁ s₂ : ℕ} {r r₁ r' : ℕ → F2}
    {M₁ M₂ : Matrix (V → F2) (V → F2) ℂ}
    (h₁ : MRun p θ l (Q.map fun c => (.idle (rep c) : MLoc V Bc)) s₁ r r₁ M₁)
    {r₀ : ℕ → F2} (h₂ : MRun p θ l' R s₂ r₀ r' M₂) :
    ∃ s' ≤ s₁ + s₂, MRun p θ l' R s' r₀ r' (M₂ * M₁) := by
  induction Q generalizing l s₁ r M₁ with
  | nil =>
    cases h₁
    exact ⟨s₂, by omega, by rwa [Matrix.mul_one]⟩
  | cons c Q ih =>
    obtain ⟨u₁, u₂, r₂, N₁, N₂, h1, h2, rfl, rfl⟩ := MRun.cons_inv h₁
    obtain ⟨s', hs', h3⟩ := ih h2
    rw [← Matrix.mul_assoc]
    cases h1 with
    | ok h =>
      obtain ⟨-, rfl⟩ := h
      exact ⟨s', by omega, by rwa [Matrix.mul_one]⟩
    | fault hB _ =>
      obtain ⟨s'', hs'', h4⟩ := run_absorb h3 (hR c) (hB.mono fun v hv => by
        obtain ⟨a, ha, hav⟩ := mem_spread.1 hv
        rw [mem_singleton.1 ha, hrep] at hav
        exact mem_filter.2 ⟨mem_univ _, hav.symm⟩)
      exact ⟨s'', by omega, h4⟩

/-- **A run of wait locations** is an operator on at most as many registers as there are faults. -/
theorem waits_supported (hrep : ∀ c, p (rep c) = c) {Q : List C} {l s : ℕ} {r r' : ℕ → F2}
    {M : Matrix (V → F2) (V → F2) ℂ}
    (h : MRun p θ l (Q.map fun c => (.idle (rep c) : MLoc V Bc)) s r r' M) :
    ∃ F : Finset C, #F ≤ s ∧
      Matrix.IsSupportedOn (X := fun _ : V => F2) M (univ.filter fun v => p v ∈ F) := by
  induction Q generalizing l s r M with
  | nil =>
    cases h
    exact ⟨∅, le_rfl, Matrix.isSupportedOn_one _⟩
  | cons c Q ih =>
    obtain ⟨u₁, u₂, r₂, N₁, N₂, h1, h2, rfl, rfl⟩ := MRun.cons_inv h
    obtain ⟨F, hF, h3⟩ := ih h2
    cases h1 with
    | ok h =>
      obtain ⟨-, rfl⟩ := h
      exact ⟨F, by omega, by rwa [Matrix.mul_one]⟩
    | fault hB _ =>
      refine ⟨insert c F, (card_insert_le _ _).trans (by omega), Matrix.IsSupportedOn.mul
        (h3.mono fun v hv => ?_) (hB.mono fun v hv => ?_)⟩
      · exact mem_filter.2 ⟨mem_univ _, mem_insert_of_mem (mem_filter.1 hv).2⟩
      · obtain ⟨a, ha, hav⟩ := mem_spread.1 hv
        rw [mem_singleton.1 ha, hrep] at hav
        exact mem_filter.2 ⟨mem_univ _, hav ▸ mem_insert_self _ _⟩

variable [Fintype C]

theorem steps_run (hrep : ∀ c, p (rep c) = c) {ν : ℕ → ℕ} (hν : Function.Injective ν) :
    ∀ (n j : ℕ) (P : List (MLoc V Bc)) {s : ℕ} {r r' : ℕ → F2}
      {M : Matrix (V → F2) (V → F2) ℂ}, P.length ≤ n →
      (∀ i, ν (j + i + 1) = ν (j + i) + (step p rep id P[i]?).length) →
      MRun p θ (ν j) ((steps p rep ν j n P).map Prod.snd) s r r' M →
        ∃ s' ≤ s, MRun p θ j (P ++ waits rep univ) s' (fun i => r (ν i)) (fun i => r' (ν i)) M := by
  have hR : ∀ P : List (MLoc V Bc), ∀ c, ∃ k ∈ P ++ waits rep univ, c ∈ k.wires.image p :=
    fun P c => ⟨_, List.mem_append_right _ (mem_waits.2 ⟨c, mem_univ c, rfl⟩), by
      simp [MLoc.wires, hrep]⟩
  intro n
  induction n with
  | zero =>
    intro j P s r r' M hP _ h
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hP)
    cases h
    exact ⟨0, le_rfl, waits_run_ideal _ _ _⟩
  | succ n ih =>
    intro j P s r r' M hP hstep h
    have hj := hstep 0
    rw [steps, List.map_append, List.map_map, show Prod.snd ∘ Prod.mk j = (id : MLoc V Bc → _)
      from rfl, List.map_id] at h
    obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, rfl, rfl⟩ := MRun.append_inv h
    rw [length_step] at h2
    cases P with
    | nil =>
      obtain ⟨s', hs', h3⟩ := ih (j + 1) [] (Nat.zero_le _) (fun i => by
        simpa [add_assoc, add_comm, add_left_comm] using hstep (i + 1)) (by
          simpa [hj] using h2)
      obtain ⟨rfl, -⟩ := waits_run_move h1
      obtain ⟨s'', hs'', h4⟩ := run_absorb_waits hrep (hR []) h1 h3
      obtain ⟨h5, h6⟩ := waits_run_move h4
      exact ⟨s'', by omega, h5 ▸ h6 j _⟩
    | cons k P =>
      obtain ⟨u₁, u₂, r₂, N₁, N₂, h3, h4, rfl, rfl⟩ := MRun.cons_inv h1
      obtain ⟨s', hs', h5⟩ := ih (j + 1) P (Nat.le_of_succ_le_succ hP) (fun i => by
        simpa [add_assoc, add_comm, add_left_comm] using hstep (i + 1)) (by
          simpa [hj] using h2)
      obtain ⟨rfl, -⟩ := waits_run_move h4
      obtain ⟨s'', hs'', h6⟩ := run_absorb_waits hrep (hR P) h4 h5
      refine ⟨u₁ + s'', by omega, ?_⟩
      rw [← Matrix.mul_assoc]
      exact .cons (h3.of_renum hν) h6

/-- **A run of a list with wait locations** is a run of the list with at most as many faults,
followed by an operator on the registers of the remaining faults. -/
theorem fill_run [Nonempty C] (hrep : ∀ c, p (rep c) = c) {D : ℕ} {P : List (MLoc V Bc)}
    (hD : P.length ≤ D) {s : ℕ} {r' : ℕ → F2} {M : Matrix (V → F2) (V → F2) ℂ}
    (h : MRun p θ 0 (fill p rep D P) s 0 r' M) :
    ∃ (s₁ s₂ : ℕ) (M₁ M₂ : Matrix (V → F2) (V → F2) ℂ) (F : Finset C), s₁ + s₂ ≤ s ∧
      MRun p θ 0 P s₁ 0 (fun i => r' (num p rep P i)) M₁ ∧ #F ≤ s₂ ∧
      Matrix.IsSupportedOn (X := fun _ : V => F2) M₂ (univ.filter fun v => p v ∈ F) ∧
      M = M₂ * M₁ := by
  obtain ⟨s', hs', h1⟩ := steps_run hrep (num_strictMono p rep P).injective D 0 P hD (fun i => by
    rw [zero_add, num, num, sum_range_succ]) (by rwa [num, range_zero, sum_empty])
  obtain ⟨s₁, s₂, r₁, M₁, M₂, h2, h3, rfl, rfl⟩ := MRun.append_inv h1
  obtain ⟨F, hF, h4⟩ := waits_supported hrep h3
  obtain ⟨rfl, -⟩ := waits_run_move h3
  exact ⟨s₁, s₂, M₁, M₂, F, hs', h2, hF, h4, rfl⟩

end Run

end KitWait

end HilbertMB
