/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.EvenPlan
import FTQCLean.Stabilizer.CheckCost.Layouts.CheckBatches

/-!
# A circuit clock before numbering the data and check registers

The clock records the number of copies of each control wire and
the actual slot assignment. The zero crossing condition is for
all ordered pairs, so it survives arbitrary relabelings. This is
convenient for parallel composition and basis extraction.
-/

open Finset Symp StabCode

namespace PauliReadout

variable {ι κ ρ τ : Type*} [Fintype ι] [Fintype ρ]
  {g : κ → Symp ι F2} {f : τ → Symp ρ F2} {h d : ℕ}

/-- A sign-free timetable on arbitrary finite registers. -/
structure CheckClock (g : κ → Symp ι F2) (h d : ℕ) where
  a : κ → ℕ
  positive : ∀ j, 1 ≤ a j
  capacity : ∀ j, a j ≤ 2 ^ h
  link : ∀ j, ι → Fin (a j) × Fin d
  control : ∀ j, Set.InjOn (link j) ↑(support (g j))
  data : ∀ i j, i ∈ support (g j) → ∀ k, i ∈ support (g k) →
    (link j i).2 = (link k i).2 → j = k
  even : ∀ j k, (∑ i, if (link j i).2 < (link k i).2 then
    Checks.Corners.cross g i k j else 0) = 0

namespace CheckClock

/-- Total number of controls in addition to the check roots. -/
def copies [Fintype κ] (p : CheckClock g h d) := ∑ i, (p.a i - 1)

/-- A clock descends along every row embedding. -/
def relabel (p : CheckClock g h d) (s : ι ≃ ρ) (b : τ ↪ κ) :
    CheckClock (fun j => Symp.reindex s (g (b j))) h d where
  a j := p.a (b j)
  positive j := p.positive (b j)
  capacity j := p.capacity (b j)
  link j i := p.link (b j) (s.symm i)
  control := by
    intro j i hi l hl he
    apply s.symm.injective
    refine p.control (b j) ?_ ?_ he
    · simpa only [mem_coe, mem_support, reindex_apply_inl, reindex_apply_inr] using hi
    simpa only [mem_coe, mem_support, reindex_apply_inl, reindex_apply_inr] using hl
  data := by
    intro i j hj k hk he
    apply b.injective
    refine p.data _ (b j) ?_ (b k) ?_ he
    · simpa only [mem_support, reindex_apply_inl, reindex_apply_inr] using hj
    simpa only [mem_support, reindex_apply_inl, reindex_apply_inr] using hk
  even j k := (Fintype.sum_equiv s.symm _ _ (fun _ => rfl)).trans (p.even (b j) (b k))

theorem copies_relabel [Fintype κ] [Fintype τ] (p : CheckClock g h d)
    (s : ι ≃ ρ) (b : τ ↪ κ) : (p.relabel s b).copies ≤ p.copies := by
  classical
  have hh := sum_le_univ_sum_of_nonneg (s := univ.image b) fun i => Nat.zero_le (p.a i - 1)
  rw [sum_image b.injective.injOn] at hh
  exact hh

/-- All idle entries of the link function need a value. The
choice is irrelevant to the crossing test on disjoint supports. -/
private def idle {a : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) : Fin a × Fin d :=
  (⟨0, ha⟩, ⟨0, hd⟩)

/-- Place two clocks side by side. The time is shared and the
gate counts are additive. -/
def block (p : CheckClock g h d) (q : CheckClock f h d) (hd : 1 ≤ d) :
    CheckClock (Work.blockRows g f) h d where
  a := Sum.elim p.a q.a
  positive := by rintro (i | i) <;> [exact p.positive i; exact q.positive i]
  capacity := by rintro (i | i) <;> [exact p.capacity i; exact q.capacity i]
  link := by
    rintro (j | j)
    · exact Sum.elim (p.link j) (fun _ => idle (p.positive j) hd)
    exact Sum.elim (fun _ => idle (q.positive j) hd) (q.link j)
  control := by
    rintro (j | j) (i | i) hi (l | l) hl he <;>
      simp only [mem_coe, mem_support, Work.blockRows, Sum.elim_inl, Sum.elim_inr, sumElim,
        mk_inl, mk_inr, x_apply, z_apply, Pi.zero_apply, ne_eq, not_true_eq_false, or_self] at hi hl
    · exact congrArg Sum.inl (p.control j (mem_support.mpr hi) (mem_support.mpr hl) he)
    exact congrArg Sum.inr (q.control j (mem_support.mpr hi) (mem_support.mpr hl) he)
  data := by
    rintro (i | i) (j | j) hj (k | k) hk he <;>
      simp only [mem_support, Work.blockRows, Sum.elim_inl, Sum.elim_inr, sumElim,
        mk_inl, mk_inr, x_apply, z_apply, Pi.zero_apply, ne_eq, not_true_eq_false, or_self] at hj hk
    · exact congrArg Sum.inl (p.data _ j (mem_support.mpr hj) k (mem_support.mpr hk) he)
    exact congrArg Sum.inr (q.data _ j (mem_support.mpr hj) k (mem_support.mpr hk) he)
  even := by
    rintro (j | j) (k | k) <;> rw [Fintype.sum_sum_type]
    · simpa [Checks.Corners.cross, Work.blockRows, sumElim] using p.even j k
    · simp [Checks.Corners.cross, Work.blockRows, sumElim]
    · simp [Checks.Corners.cross, Work.blockRows, sumElim]
    simpa [Checks.Corners.cross, Work.blockRows, sumElim] using q.even j k

theorem copies_block [Fintype κ] [Fintype τ] (p : CheckClock g h d)
    (q : CheckClock f h d) (hd : 1 ≤ d) :
    (p.block q hd).copies = p.copies + q.copies := by
  rw [copies, Fintype.sum_sum_type]
  rfl

variable [DecidableEq ι] {r : ℕ} {M : Fin r → Pauli ι}

/-- The certificate is an ordinary schedule for the actual Pauli family. -/
def schedule (p : CheckClock (fun j => (M j).toSymp) h d) : Schedule M p.a d where
  link := p.link
  control := p.control
  data i := fun j hj k hk he => p.data i j (mem_rows.mp hj) k (mem_rows.mp hk) he

theorem schedule_even (p : CheckClock (fun j => (M j).toSymp) h d) : p.schedule.Even := by
  intro j k _
  unfold Schedule.crossing
  refine (sum_congr rfl fun i _ => ?_).trans (p.even j k)
  simp [Schedule.tick, schedule, Checks.Corners.cross, GenPauli.toSymp, mul_comm]

end CheckClock

end PauliReadout
