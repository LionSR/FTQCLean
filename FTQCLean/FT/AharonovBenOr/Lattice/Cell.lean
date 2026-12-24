/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Lattice.Release

/-!
# The cell of a gate

The lattice is stretched by a factor `M` in the direction `0`: the site `x` becomes a segment of `M`
sites. The segments of the `n` consecutive sites of a gate form its cell, which has `n * M` sites.
SWAP gates on neighbouring sites of the cell exchange any two of its qudits, and the first segment
has room for one gate.
-/

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

namespace Lattice

open Target

variable {Q : Ports} {W : SetUp Q} {d M n : ℕ}

/-- The site number `j` of the segment that replaces `x`. -/
def stretch (M : ℕ) (x : Lattice d) (j : ℤ) : Lattice d := Function.update x 0 (M * x 0 + j)

/-- The labels of the sites of a cell. -/
abbrev Cell (n M : ℕ) : Ports := grid (.of (Fin n)) (.of (Fin M))

/-- The sites of the cell of a gate on the `n` sites from `x` in the direction `μ`. -/
def cellSite (x : Lattice d) (μ : Fin (d + 1)) (v : Cell n M) : Lattice d :=
  stretch M (x.shift μ (v.1.val : ℤ)) v.2.val

theorem shift_apply (x : Lattice d) (μ ν : Fin (d + 1)) (k : ℤ) :
    x.shift μ k ν = if ν = μ then x ν + k else x ν := by
  unfold shift
  split_ifs with h
  · subst h; exact Function.update_self ..
  · exact Function.update_of_ne h ..

theorem stretch_apply (x : Lattice d) (j : ℤ) (ν : Fin (d + 1)) :
    stretch M x j ν = if ν = 0 then M * x 0 + j else x ν := by
  unfold stretch
  split_ifs with h
  · subst h; exact Function.update_self ..
  · exact Function.update_of_ne h ..

theorem stretch_inj {x y : Lattice d} {i j : Fin M}
    (h : stretch M x i.val = stretch M y j.val) : x = y ∧ i = j := by
  have h₀ := congrFun h 0
  rw [stretch_apply, stretch_apply, ite_eq_left rfl, ite_eq_left rfl] at h₀
  have hi := i.isLt
  have hj := j.isLt
  have he : x 0 = y 0 := by
    have hM : (0 : ℤ) < M := by omega
    have h₁ : (M * x 0 + (i.val : ℤ)) / M = x 0 := by
      rw [Int.mul_add_ediv_left _ _ hM.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
    have h₂ : (M * y 0 + (j.val : ℤ)) / M = y 0 := by
      rw [Int.mul_add_ediv_left _ _ hM.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
    rw [← h₁, h₀, h₂]
  refine ⟨funext fun ν => ?_, ?_⟩
  · by_cases hν : ν = 0
    · rw [hν, he]
    have := congrFun h ν
    rwa [stretch_apply, stretch_apply, ite_eq_right hν, ite_eq_right hν] at this
  · rw [he] at h₀
    exact Fin.ext (by omega)

theorem shift_inj {x : Lattice d} {μ : Fin (d + 1)} {i j : ℤ} (h : x.shift μ i = x.shift μ j) :
    i = j := by
  have := congrFun h μ
  rw [shift_apply, shift_apply, ite_eq_left rfl, ite_eq_left rfl] at this
  omega

theorem cellSite_injective (x : Lattice d) (μ : Fin (d + 1)) :
    (cellSite x μ : Cell n M → Lattice d).Injective := by
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  obtain ⟨h₁, h₂⟩ := stretch_inj h
  exact Prod.ext (Fin.ext (by exact_mod_cast shift_inj h₁)) h₂

theorem shift_zero (x : Lattice d) (μ : Fin (d + 1)) : x.shift μ 0 = x := by
  funext ν
  rw [shift_apply]
  split_ifs <;> simp

theorem stretch_shift (x : Lattice d) (i j : ℤ) :
    (stretch M x i).shift 0 j = stretch M x (i + j) := by
  funext ν
  rw [shift_apply, stretch_apply, stretch_apply]
  split_ifs <;> ring

/-- A symbol on one wire acts at every site. -/
theorem shape_one (x : Lattice d) (μ : Fin (d + 1)) :
    (lines W d).shape (wait W μ) (fun _ => x) (fun _ => x) ∧
    (lines W d).shape (.inl (some .fresh), μ) (fun i => Empty.elim i) (fun _ => x) ∧
    (lines W d).shape (drop W μ) (fun _ => x) (fun i => Empty.elim i) := by
  refine ⟨⟨x, fun _ => ?_, fun _ => ?_⟩, ⟨x, fun i => Empty.elim i, fun _ => ?_⟩,
    ⟨x, fun _ => ?_, fun i => Empty.elim i⟩⟩ <;>
  exact (shift_zero x _).symm

/-- The first segment has room for a gate of the set-up. -/
theorem shape_line (x : Lattice d) (μ : Fin (d + 1)) (hn : 0 < n)
    (hM : Fintype.card W.arity ≤ M) :
    ∃ e : W.arity ↪ Cell n M, ∀ g,
      (lines W d).shape (.inl (some (.apply g)), 0) (cellSite x μ ∘ e) (cellSite x μ ∘ e) := by
  let e : W.arity ↪ Cell n M :=
    ⟨fun a => (⟨0, hn⟩, Fin.castLE hM (Fintype.equivFin W.arity a)), fun a b h =>
      (Fintype.equivFin W.arity).injective (Fin.castLE_injective hM (congrArg Prod.snd h))⟩
  have h (a : W.arity) : cellSite x μ (e a) =
      (stretch M x 0).shift 0 (((Fintype.equivFin W.arity) a).val : ℤ) := by
    rw [stretch_shift, zero_add]
    change stretch M (x.shift μ ((0 : ℕ) : ℤ)) _ = _
    rw [Nat.cast_zero, shift_zero]
    rfl
  exact ⟨e, fun g => ⟨stretch M x 0, h, h⟩⟩

/-- Two labels whose sites are neighbours. -/
def Next (x : Lattice d) (μ : Fin (d + 1)) (v w : Cell n M) : Prop :=
  ∃ ν, cellSite x μ w = (cellSite x μ v).shift ν 1

theorem Next.shape {x : Lattice d} {μ : Fin (d + 1)} {v w : Cell n M} (h : Next x μ v w) :
    ∃ ν, (lines W d).shape (.inr (), ν) (fun i : two => cellSite x μ (i.elim v fun _ => w))
      (fun i : two => cellSite x μ (i.elim v fun _ => w)) := by
  obtain ⟨ν, h⟩ := h
  have he : ∀ i : two, cellSite x μ (i.elim v fun _ => w) =
      (cellSite x μ v).shift ν ((double i).val : ℤ) := by
    rintro (_ | _)
    · exact (shift_zero _ _).symm
    · exact h
  exact ⟨ν, _, he, he⟩

theorem next_row (x : Lattice d) (μ : Fin (d + 1)) (i : Fin n) {j : ℕ} (hj : j + 1 < M) :
    Next (n := n) (M := M) x μ (i, ⟨j, by omega⟩) (i, ⟨j + 1, hj⟩) := by
  refine ⟨0, ?_⟩
  change stretch M _ ((j + 1 : ℕ) : ℤ) = (stretch M _ (j : ℤ)).shift 0 1
  rw [stretch_shift]
  push_cast
  rfl

theorem next_column (x : Lattice d) (μ : Fin (d + 1)) {i : ℕ} (hi : i + 1 < n) (hM : 0 < M) :
    ∃ a b : Fin M, Next (n := n) (M := M) x μ (⟨i, by omega⟩, a) (⟨i + 1, hi⟩, b) := by
  by_cases hμ : μ = 0
  · refine ⟨⟨M - 1, by omega⟩, ⟨0, hM⟩, 0, ?_⟩
    subst hμ
    change stretch M (x.shift 0 ((i + 1 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) =
      (stretch M (x.shift 0 (i : ℤ)) ((M - 1 : ℕ) : ℤ)).shift 0 1
    rw [stretch_shift]
    funext ν
    simp only [stretch_apply, shift_apply]
    split_ifs
    · push_cast [Nat.cast_sub hM]
      ring
    · rfl
  · refine ⟨⟨0, hM⟩, ⟨0, hM⟩, μ, ?_⟩
    change stretch M (x.shift μ ((i + 1 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) =
      (stretch M (x.shift μ (i : ℤ)) ((0 : ℕ) : ℤ)).shift μ 1
    funext ν
    simp only [stretch_apply, shift_apply]
    by_cases h₀ : ν = 0
    · subst h₀
      simp [Ne.symm hμ]
    · by_cases h₁ : ν = μ
      · subst h₁
        simp [h₀]
        ring
      · simp [h₀, h₁]

/-- Any two sites of a cell are joined by steps between neighbours. -/
theorem connected (x : Lattice d) (μ : Fin (d + 1)) (hM : 0 < M) (v w : Cell n M) :
    Relation.EqvGen (Next x μ) v w := by
  have row (i : Fin n) (j : ℕ) (hj : j < M) :
      Relation.EqvGen (Next (n := n) (M := M) x μ) (i, ⟨0, hM⟩) (i, ⟨j, hj⟩) := by
    induction j with
    | zero => exact .refl _
    | succ j ih => exact (ih (by omega)).trans _ _ _ (.rel _ _ (next_row x μ i hj))
  have line (i j : Fin M) (k : Fin n) :
      Relation.EqvGen (Next (n := n) (M := M) x μ) (k, i) (k, j) :=
    ((row k i.val i.isLt).symm _ _).trans _ _ _ (row k j.val j.isLt)
  have column (i : ℕ) (hi : i < n) :
      Relation.EqvGen (Next (n := n) (M := M) x μ) (⟨0, by omega⟩, ⟨0, hM⟩) (⟨i, hi⟩, ⟨0, hM⟩) := by
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      obtain ⟨a, b, h⟩ := next_column x μ hi hM
      exact (ih (by omega)).trans _ _ _
        ((line _ a _).trans _ _ _ ((Relation.EqvGen.rel _ _ h).trans _ _ _ (line b _ _)))
  have all (v : Cell n M) :
      Relation.EqvGen (Next (n := n) (M := M) x μ) (⟨0, v.1.pos⟩, ⟨0, hM⟩) v :=
    (column v.1.val v.1.isLt).trans _ _ _ (row v.1 v.2.val v.2.isLt)
  exact ((all v).symm _ _).trans _ _ _ (all w)

end Lattice

end

end FTQCLean.AharonovBenOr.LevelReduction
