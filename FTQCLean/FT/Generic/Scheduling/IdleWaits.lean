/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Scheduling.Mix
import FTQCLean.FT.Generic.Scheduling.Schedule

/-!
# A circuit with a wait location on every idle system

Gottesman, Definition 10.1, item 3: a system that takes part in no location during a time step has a
wait location in this step. The locations of a circuit `s` over an alphabet of gates are run one
after another, one in each time step. In every time step, every system that has had a location and
is not in the location of the step has a wait location (`Kit.KSpec.withWaits`). The new circuit is a
circuit in time steps with a wait location on every idle system.

## Main definitions

* `Kit.KSpec.Waits`: the wait locations, a time step and an idle system.
* `Kit.KSpec.withWaits`: the circuit with the wait locations.
* `Kit.KSpec.wcut`: the position before a time step.

## Main statements

* `Kit.KSpec.isSched_withWaits`, `Kit.KSpec.inStepsCut_withWaits`: **it is a circuit in time steps
  with a wait location on every idle system.**
* `Kit.KSpec.card_waits_le`: the number of wait locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1.
-/

open Finset

namespace HilbertMB

namespace Kit

namespace KSpec

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {Out : Type} (s : KSpec A Out)

/-- **The wait locations**: a time step and a system that had a location in an earlier step and has
none in this step. -/
abbrev Waits : Type :=
  {x : Fin (s.n + 2) × s.B // x.2 ∉ s.circ.blk x.1 ∧ ∃ i < x.1, x.2 ∈ s.circ.blk i}

/-- The time step of a location. -/
def wstep : s.Waits ⊕ Fin (s.n + 2) → ℕ :=
  Sum.elim (fun x => x.val.1.val) Fin.val

/-- The order of the locations: the wait locations of a step come after the location of the
circuit. -/
noncomputable def wkey : s.Waits ⊕ Fin (s.n + 2) → ℕ :=
  Sum.elim
    (fun x => x.val.1.val * (Fintype.card s.B + 1) + ((Fintype.equivFin s.B x.val.2).val + 1))
    fun j => j.val * (Fintype.card s.B + 1)

variable {s} in
theorem wkey_div (x : s.Waits ⊕ Fin (s.n + 2)) :
    s.wkey x / (Fintype.card s.B + 1) = s.wstep x := by
  have hN : 0 < Fintype.card s.B + 1 := Nat.succ_pos _
  cases x with
  | inl x =>
    have h := (Fintype.equivFin s.B x.val.2).isLt
    change (x.val.1.val * (Fintype.card s.B + 1) + ((Fintype.equivFin s.B x.val.2).val + 1)) / _ = _
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rfl
  | inr j => exact Nat.mul_div_cancel _ hN

variable {s} in
theorem wkey_mod_inl (x : s.Waits) : s.wkey (.inl x) % (Fintype.card s.B + 1) =
    (Fintype.equivFin s.B x.val.2).val + 1 := by
  have h := (Fintype.equivFin s.B x.val.2).isLt
  change (x.val.1.val * (Fintype.card s.B + 1) + ((Fintype.equivFin s.B x.val.2).val + 1)) % _ = _
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]

variable {s} in
theorem wkey_mod_inr (j : Fin (s.n + 2)) : s.wkey (.inr j) % (Fintype.card s.B + 1) = 0 :=
  Nat.mul_mod_left _ _

variable {s} in
theorem wstep_le {x y : s.Waits ⊕ Fin (s.n + 2)} (h : s.wkey x ≤ s.wkey y) :
    s.wstep x ≤ s.wstep y := by
  rw [← wkey_div, ← wkey_div]
  exact Nat.div_le_div_right h

variable {s} in
theorem wkey_lt {x y : s.Waits ⊕ Fin (s.n + 2)} (h : s.wstep x < s.wstep y) :
    s.wkey x < s.wkey y :=
  not_le.1 fun h' => absurd (wstep_le h') (not_le.2 h)

theorem wkey_injective : Function.Injective s.wkey := by
  intro x y h
  have h1 : s.wstep x = s.wstep y := le_antisymm (wstep_le h.le) (wstep_le h.ge)
  have h2 := congrArg (· % (Fintype.card s.B + 1)) h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      simp only [wkey_mod_inl] at h2
      exact congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext h1)
        ((Fintype.equivFin s.B).injective (Fin.ext (Nat.succ_injective h2)))))
    | inr j =>
      simp only [wkey_mod_inl, wkey_mod_inr] at h2
      exact absurd h2 (Nat.succ_ne_zero _)
  | inr i =>
    cases y with
    | inl y =>
      simp only [wkey_mod_inl, wkey_mod_inr] at h2
      exact absurd h2.symm (Nat.succ_ne_zero _)
    | inr j => exact congrArg Sum.inr (Fin.ext h1)

open Classical in
/-- The number of locations with the wait locations, less two. -/
noncomputable def wnum : ℕ := Fintype.card s.Waits + s.n

open Classical in
/-- **The locations in the order of their time steps.** -/
noncomputable def word : Fin (s.wnum + 2) ≃ s.Waits ⊕ Fin (s.n + 2) :=
  letI : LinearOrder (s.Waits ⊕ Fin (s.n + 2)) := LinearOrder.lift' s.wkey s.wkey_injective
  (Fintype.orderIsoFinOfCardEq _ (by
    rw [Fintype.card_sum, Fintype.card_fin, wnum, Nat.add_assoc])).toEquiv

theorem word_lt_iff {i j : Fin (s.wnum + 2)} : i < j ↔ s.wkey (s.word i) < s.wkey (s.word j) := by
  classical
  let : LinearOrder (s.Waits ⊕ Fin (s.n + 2)) := LinearOrder.lift' s.wkey s.wkey_injective
  exact (Fintype.orderIsoFinOfCardEq (s.Waits ⊕ Fin (s.n + 2)) (by
    rw [Fintype.card_sum, Fintype.card_fin, wnum, Nat.add_assoc])).lt_iff_lt.symm

theorem word_symm_lt_iff {x y : s.Waits ⊕ Fin (s.n + 2)} :
    s.word.symm x < s.word.symm y ↔ s.wkey x < s.wkey y := by
  rw [word_lt_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **The circuit with a wait location on every idle system** (Gottesman, Definition 10.1), where
`w b` is the wait location on the system `b`. -/
noncomputable def withWaits (w : s.B → Σ σ : A.Sh, (Fin (A.ar σ) ↪ s.B) × A.P σ) :
    KSpec A Out :=
  s.mix (fun x : s.Waits => w x.val.2) s.word

/-- **The position of the first location of the time step `k`.** -/
noncomputable def wcut (k : ℕ) : ℕ :=
  if h : k < s.n + 2 then (s.word.symm (.inr ⟨k, h⟩)).val else s.wnum + 2

variable {s} in
theorem wstep_lt (x : s.Waits ⊕ Fin (s.n + 2)) : s.wstep x < s.n + 2 := by
  cases x with
  | inl x => exact x.val.1.isLt
  | inr i => exact i.isLt

/-- **The locations before the position of the time step `k`** are those of the earlier steps. -/
theorem lt_wcut_iff (k : ℕ) (i : Fin (s.wnum + 2)) :
    i.val < s.wcut k ↔ s.wstep (s.word i) < k := by
  unfold wcut
  split_ifs with h
  · rw [← wkey_div, Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
    refine s.word_lt_iff.trans ?_
    rw [Equiv.apply_symm_apply]
    exact Iff.rfl
  · exact iff_of_true i.isLt ((wstep_lt _).trans_le (not_lt.1 h))

theorem word_symm_lt_wcut (k : ℕ) (i : Fin (s.n + 2)) :
    (s.word.symm (.inr i)).val < s.wcut k ↔ i.val < k := by
  rw [lt_wcut_iff, Equiv.apply_symm_apply]
  exact Iff.rfl

theorem wcut_zero : s.wcut 0 = 0 := by
  by_contra h
  have h1 := Nat.pos_of_ne_zero h
  have h2 : (0 : Fin (s.wnum + 2)).val < s.wcut 0 := h1
  obtain ⟨x, hx⟩ := s.word.symm.surjective 0
  cases x with
  | inl x =>
    obtain ⟨-, i, hi, -⟩ := x.property
    have h3 := s.word_symm_lt_iff.2 (wkey_lt (x := .inr i) (y := .inl x) hi)
    rw [hx] at h3
    exact absurd h3 (Fin.not_lt_zero _)
  | inr i =>
    rw [← hx, word_symm_lt_wcut] at h2
    exact absurd h2 (Nat.not_lt_zero _)

theorem wcut_le (k : ℕ) : s.wcut k ≤ s.wnum + 2 := by
  unfold wcut
  split_ifs
  · exact Fin.isLt _ |>.le
  · exact le_rfl

theorem word_symm_strictMono (i j : Fin (s.n + 2)) (h : i < j) :
    s.word.symm (.inr i) < s.word.symm (.inr j) :=
  s.word_symm_lt_iff.2 (wkey_lt h)

variable {s} {w : s.B → Σ σ : A.Sh, (Fin (A.ar σ) ↪ s.B) × A.P σ}

/-- A wait location comes after a location of the circuit on its system. -/
theorem exists_word_symm_lt (hw : ∀ b, univ.map (w b).2.1 = {b}) (x : s.Waits) :
    ∀ b ∈ univ.map (w x.val.2).2.1, ∃ i, s.word.symm (.inr i) < s.word.symm (.inl x) ∧
      b ∈ s.circ.prog.blk i := by
  intro b hb
  rw [hw, mem_singleton] at hb
  obtain ⟨-, i, hi, h⟩ := x.property
  exact ⟨i, s.word_symm_lt_iff.2 (wkey_lt hi), hb ▸ h⟩

/-- **The number of wait locations**: at most one for every time step and every system of the
circuit. -/
theorem card_waits_le [Fintype s.Waits] {T : Finset s.B} (hT : ∀ i, s.circ.blk i ⊆ T) :
    Fintype.card s.Waits ≤ (s.n + 2) * #T := by
  classical
  rw [← Finset.card_univ, ← Fintype.card_fin (s.n + 2), ← Finset.card_univ (α := Fin (s.n + 2)),
    ← card_product]
  refine card_le_card_of_injOn Subtype.val (fun x _ => ?_) fun x _ y _ h => Subtype.ext h
  obtain ⟨-, i, -, h⟩ := x.property
  exact mem_coe.2 (mem_product.2 ⟨mem_univ _, hT i h⟩)

/-- **The locations of a time step are independent, and every idle system waits in it** (Gottesman,
Definition 10.1): the time steps of the circuit with the wait locations. -/
theorem isSched_withWaits (hw : ∀ b, univ.map (w b).2.1 = {b}) :
    (s.withWaits w).circ.prog.IsSched id (fun i => s.wstep (s.word i)) ∧
      (s.withWaits w).circ.prog.IsFull fun i => s.wstep (s.word i) := by
  classical
  let D := s.circ.prog.data.before fun x : s.Waits => w x.val.2
  have hD : ∀ x : s.Waits, univ.map (D.pos (.inl x)) = {x.val.2} := fun x => hw _
  -- the locations of one step
  have key : ∀ x y, s.wkey x < s.wkey y → s.wstep y ≤ s.wstep x →
      Disjoint (univ.map (D.pos x)) (univ.map (D.pos y)) ∧
        (∀ m v, D.sel y (D.upd x m v) = D.sel y m) ∧ (∀ m v, D.sel x (D.upd y m v) = D.sel x m) ∧
          ∀ m v v', D.upd y (D.upd x m v) v' = D.upd x (D.upd y m v') v := by
    intro x y h1 h2
    have h3 : s.wstep x = s.wstep y := le_antisymm (wstep_le h1.le) h2
    cases y with
    | inl y =>
      refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
      rw [hD, disjoint_singleton_right]
      cases x with
      | inl x =>
        rw [hD, mem_singleton]
        intro h
        have h4 : x = y := Subtype.ext (Prod.ext (Fin.ext h3) h.symm)
        exact absurd h1 (h4 ▸ lt_irrefl _)
      | inr i =>
        obtain rfl : y.val.1 = i := Fin.ext h3.symm
        exact y.property.1
    | inr j =>
      cases x with
      | inl x =>
        have h4 : x.val.1.val = j.val := h3
        have h5 : x.val.1.val * (Fintype.card s.B + 1) + ((Fintype.equivFin s.B x.val.2).val + 1) <
          j.val * (Fintype.card s.B + 1) := h1
        rw [h4] at h5
        omega
      | inr i =>
        obtain rfl : i = j := Fin.ext h3
        exact absurd h1 (lt_irrefl _)
  have hused : ∀ x, ∀ b ∈ univ.map (D.pos x), ∃ i : Fin (s.n + 2), i.val ≤ s.wstep x ∧
      b ∈ s.circ.blk i := by
    rintro (x | i) b hb
    · rw [hD, mem_singleton] at hb
      obtain ⟨-, i, hi, h⟩ := x.property
      exact ⟨i, hi.le, hb ▸ h⟩
    · exact ⟨i, le_rfl, hb⟩
  refine ⟨fun i j hij hle => ?_, fun i j b hi hj hij => ?_⟩
  · rw [image_id, image_id]
    exact key _ _ (s.word_lt_iff.1 hij) hle
  · obtain ⟨i₀, h1, h2⟩ := hused _ b hi
    replace hij : s.wstep (s.word i) < s.wstep (s.word j) := hij
    have h3 := wstep_lt (s.word j)
    let u : Fin (s.n + 2) := ⟨s.wstep (s.word j) - 1, by omega⟩
    have hu : u.val + 1 = s.wstep (s.word j) := Nat.sub_add_cancel (by omega)
    by_cases hb : b ∈ s.circ.blk u
    · refine ⟨s.word.symm (.inr u), mem_blk_mix_inr.2 hb, ?_⟩
      change s.wstep (s.word (s.word.symm _)) + 1 = _
      rw [Equiv.apply_symm_apply]
      exact hu
    · have h4 : i₀ ≠ u := fun h => hb (h ▸ h2)
      have h5 : i₀.val ≠ u.val := fun h => h4 (Fin.ext h)
      refine ⟨s.word.symm (.inl ⟨(u, b), hb, i₀, show i₀.val < u.val by omega, h2⟩),
        mem_blk_mix_inl.2 ?_, ?_⟩
      · rw [hw]
        exact mem_singleton_self _
      · change s.wstep (s.word (s.word.symm _)) + 1 = _
        rw [Equiv.apply_symm_apply]
        exact hu

/-- **The circuit with the wait locations is a circuit in time steps with a wait location on every
idle system** (Gottesman, Definition 10.1), and the time step `k` begins at the position
`wcut k`. -/
theorem inStepsCut_withWaits (hw : ∀ b, univ.map (w b).2.1 = {b}) (k : ℕ) :
    (s.withWaits w).InStepsCut (s.wcut k) (s.n + 2) :=
  ⟨_, k, (isSched_withWaits hw).1, (isSched_withWaits hw).2, s.lt_wcut_iff k, fun _ => wstep_lt _⟩

end KSpec

end Kit

end HilbertMB
