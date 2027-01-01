/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.CheckClock

/-!
# Reserving sign-free data interactions in one row order

A row may offer many possible ticks to one site, as long as
each tick is reserved for at most one site. It suffices to
accept an increasing set of offers at each data site. Local
crossings then have the same direction everywhere, and global
commutation guarantees a clock without sign gates.
-/

open Finset Symp Symp.Checks.Corners

namespace PauliReadout

/-- Each row has a distinct place in the common order. -/
structure OrderedBooking (V I : Type*) (d : ℕ) where
  rank : V → ℕ
  unique : Function.Injective rank
  offer : V → I → ℕ → Prop
  exclusive : ∀ {j i k t}, offer j i t → offer j k t → i = k

namespace OrderedBooking

variable {V I : Type*} {d : ℕ} (B : OrderedBooking V I d)

/-- Accept a strictly ordered set of reservations for a single
site. The values on inactive rows are irrelevant. -/
def Ready (i : I) (P : V → Prop) : Prop :=
  ∃ f : V → ℕ, (∀ j, P j → B.offer j i (f j) ∧ f j < d) ∧
    ∀ j, P j → ∀ k, P k → B.rank j < B.rank k → f j < f k

variable {B} {i : I} {P Q : V → Prop}

theorem Ready.mono (h : B.Ready i P) (hQ : ∀ j, Q j → P j) : B.Ready i Q := by
  obtain ⟨f, hf, hs⟩ := h
  exact ⟨f, fun j hj => hf _ (hQ j hj), fun j hj k hk => hs _ (hQ j hj) _ (hQ k hk)⟩

theorem pair {a b : V} {s t : ℕ} (ha : B.offer a i s)
    (hb : B.offer b i t) (hr : B.rank a < B.rank b) (hst : s < t) (ht : t < d) :
    B.Ready i (fun v => v = a ∨ v = b) := by
  classical
  have hne : b ≠ a := fun h => (ne_of_lt hr) (by rw [h])
  refine ⟨fun v => if v = a then s else t, ?_, ?_⟩
  · rintro _ (rfl | rfl)
    · simpa using And.intro ha (hst.trans ht)
    simpa [hne] using And.intro hb ht
  rintro _ (rfl | rfl) _ (rfl | rfl) h <;> simp only [hne, ↓reduceIte] <;> omega

theorem triple {a b c : V} {s t u : ℕ} (ha : B.offer a i s)
    (hb : B.offer b i t) (hc : B.offer c i u) (hr : B.rank a < B.rank b)
    (hr' : B.rank b < B.rank c) (hst : s < t) (htu : t < u) (hu : u < d) :
    B.Ready i (fun v => v = a ∨ v = b ∨ v = c) := by
  classical
  have hba : b ≠ a := fun h => (ne_of_lt hr) (by rw [h])
  have hca : c ≠ a := fun h => (ne_of_lt (hr.trans hr')) (by rw [h])
  have hcb : c ≠ b := fun h => (ne_of_lt hr') (by rw [h])
  refine ⟨fun v => if v = a then s else if v = b then t else u, ?_, ?_⟩
  · rintro _ (rfl | rfl | rfl)
    · simpa using And.intro ha (hst.trans (htu.trans hu))
    · simpa [hba] using And.intro hb (htu.trans hu)
    simpa [hca, hcb] using And.intro hc hu
  rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) h <;>
    simp only [hba, hca, hcb, ↓reduceIte] <;> omega

variable [Fintype I] {g : V → Symp I F2}

/-- A timetable in row order has one control per check and
needs no sign correction. -/
theorem clock (B : OrderedBooking V I d) (hd : 0 < d)
    (h : ∀ i, B.Ready i (fun j => i ∈ support (g j))) (ho : ∀ j k, form (g j) (g k) = 0) :
    ∃ p : CheckClock g 0 d, ∀ j, p.a j = 1 := by
  classical
  choose f hf hs using h
  let tick (j : V) (i : I) : Fin d :=
    if hi : i ∈ support (g j) then ⟨f i j, (hf i j hi).2⟩ else ⟨0, hd⟩
  have he (j i) (hi : i ∈ support (g j)) : (tick j i).val = f i j := by
    simp only [tick, hi, ↓reduceDIte]
  have ht (j k i) (hj : i ∈ support (g j)) (hk : i ∈ support (g k))
      (hr : B.rank j < B.rank k) : tick j i < tick k i := by
    rw [Fin.lt_def, he j i hj, he k i hk]
    exact hs i j hj k hk hr
  refine ⟨⟨fun _ => 1, fun _ => le_rfl, fun _ => le_rfl, fun j i => (0, tick j i),
    ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro j i hi k hk h
    have hh : (tick j i).val = (tick j k).val := congrArg Fin.val (Prod.mk.inj h).2
    rw [he j i hi, he j k hk] at hh
    exact B.exclusive (hf i j hi).1 (hh.symm ▸ (hf k j hk).1)
  · intro i j hj k hk hh
    rcases lt_trichotomy (B.rank j) (B.rank k) with h | h | h
    · exact (ne_of_lt (ht _ _ _ hj hk h) hh).elim
    · exact B.unique h
    exact (ne_of_lt (ht _ _ _ hk hj h) hh.symm).elim
  intro j k
  have hh : (∑ i, cross g i k j) = 0 := by
    simpa only [cross, form_eq_add, dotProduct, ← sum_add_distrib, x_apply, z_apply] using ho k j
  apply Eq.trans (b := ∑ i, if B.rank j < B.rank k then cross g i k j else 0)
  · refine sum_congr rfl fun i _ => ?_
    by_cases hj : i ∈ support (g j)
    · by_cases hk : i ∈ support (g k)
      · change (if tick j i < tick k i then _ else _) = _
        rcases lt_trichotomy (B.rank j) (B.rank k) with h | h | h
        · rw [ite_eq_left h, ite_eq_left (ht _ _ _ hj hk h)]
        · simp [B.unique h]
        rw [ite_eq_right (not_lt.mpr h.le), ite_eq_right (not_lt.mpr (ht _ _ _ hk hj h).le)]
      obtain ⟨hx, hz⟩ := notMem_support.mp hk
      simp [cross, hx, hz]
    obtain ⟨hx, hz⟩ := notMem_support.mp hj
    simp [cross, hx, hz]
  by_cases h : B.rank j < B.rank k <;> simp [h, hh]

end OrderedBooking

end PauliReadout
