/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.Letters

/-!
# Work bounds for pipelined repetition and direct extraction

At a tick, each available copy can control a data gate or activate
one fresh copy. Allow arbitrary choices, including leaving wires idle.
Summing the growth inequality up to a cut gives a lower bound even
when preparation and extraction overlap. No phase restrictions are
used in this converse.
-/

open Finset

namespace PauliReadout

/-- A necessary condition on the number of direct interactions `u t`
at each tick for a row starting from one bit. Even discarding copies
and leaving them idle are allowed by these inequalities. -/
def CanGrow (u : ℕ → ℕ) : Prop :=
  ∃ live : ℕ → ℕ, live 0 ≤ 1 ∧ (∀ t, u t ≤ live t) ∧
    ∀ t, u t + live (t + 1) ≤ 2 * live t

/-- Work done so far also consumed opportunities to make copies. -/
theorem CanGrow.first {u : ℕ → ℕ} (hu : CanGrow u) (q : ℕ) :
    ∑ t ∈ range (q + 1), u t ≤ 2 ^ q := by
  obtain ⟨live, h₀, h₁, h₂⟩ := hu
  have hh (n : ℕ) : (∑ t ∈ range n, u t) + live n ≤ 2 ^ n := by
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      have := h₂ n
      omega
  rw [sum_range_succ]
  exact (Nat.add_le_add_left (h₁ _) _).trans (hh _)

namespace Schedule

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {M : κ → Pauli ι} {a : κ → ℕ} {d o : ℕ}

/-- Data sites reached by a row at absolute time `t`. The first
possible data interaction takes place at time `o`, counting from zero. -/
def slice (s : Schedule M a d) (o : ℕ) (j : κ) (t : ℕ) : Finset ι :=
  (M j).support.filter fun i => o + (s.tick (j, i)).val = t

def uses (s : Schedule M a d) (o : ℕ) (j : κ) (t : ℕ) := #(s.slice o j t)

/-- Satisfies the relaxed growth constraints for each input row. -/
def Pipelined (s : Schedule M a d) (o : ℕ) : Prop :=
  ∀ j, CanGrow (s.uses o j)

theorem uses_before (s : Schedule M a d) (j : κ) {t : ℕ} (ht : t < o) :
    s.uses o j t = 0 := by
  have h (i : ι) : o + (s.tick (j, i)).val ≠ t := by omega
  simp [uses, slice, h]

theorem uses_sum (s : Schedule M a d) (o : ℕ) (j : κ) :
    ∑ t ∈ range (o + d), s.uses o j t = (M j).weight := by
  simp only [uses, slice, card_filter]
  rw [sum_comm, GenPauli.weight_eq_card_support]
  have hi (i : ι) : o + (s.tick (j, i)).val < o + d := Nat.add_lt_add_left (Fin.isLt _) _
  simp [sum_ite_eq, hi]

theorem uses_le_ports (s : Schedule M a d) (o : ℕ) (j : κ) (t : ℕ)
    {F : Finset (Fin (a j))}
    (hf : ∀ i ∈ s.slice o j t, (s.link j i).1 ∈ F) :
    s.uses o j t ≤ #F := by
  apply card_le_card_of_injOn (fun i => (s.link j i).1) hf
  intro i hi k hk he
  obtain ⟨hi, hi'⟩ := mem_filter.mp hi
  obtain ⟨hk, hk'⟩ := mem_filter.mp hk
  exact s.control j hi hk (Prod.ext he (Fin.ext (Nat.add_left_cancel (hi'.trans hk'.symm))))

theorem uses_le (s : Schedule M a d) (o : ℕ) (j : κ) (t : ℕ) :
    s.uses o j t ≤ a j := by
  simpa using s.uses_le_ports o j t (F := univ) (fun _ _ => mem_univ _)

theorem uses_data (s : Schedule M a d) (o t : ℕ) :
    ∑ j, s.uses o j t ≤ Fintype.card ι := by
  have hp : (Set.univ : Set κ).PairwiseDisjoint (fun j => s.slice o j t) := by
    intro j _ k _ hne
    rw [Function.onFun, disjoint_left]
    intro i hi hk
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    obtain ⟨hk, hk'⟩ := mem_filter.mp hk
    exact hne (s.data i (mem_rows.mpr hi) (mem_rows.mpr hk)
      (Fin.ext (Nat.add_left_cancel (hi'.trans hk'.symm))))
  simp only [uses]
  rw [← card_biUnion (s := univ) (t := fun j => s.slice o j t) (by simpa using hp)]
  exact card_le_univ _

/-- Keep any subfamily of rows along with all their gate assignments. -/
def restrict {τ : Type*} [Fintype τ] (s : Schedule M a d) (e : τ ↪ κ) :
    Schedule (M ∘ e) (a ∘ e) d where
  link j := s.link (e j)
  control j := s.control (e j)
  data := by
    intro i j hj k hk he
    have hj' := (mem_rows (M := M ∘ e)).mp hj
    have hk' := (mem_rows (M := M ∘ e)).mp hk
    exact e.injective (s.data i (mem_rows.mpr hj') (mem_rows.mpr hk') he)

theorem Pipelined.restrict {τ : Type*} [Fintype τ] {s : Schedule M a d}
    (hs : s.Pipelined o) (e : τ ↪ κ) : (s.restrict e).Pipelined o := fun j => hs (e j)

/-- **Work across any time cut.** At most `2^q` data gates per
input bit in the first `q+1` ticks. In the tail each data wire and
each control can be touched only once per tick. -/
theorem Pipelined.cut {s : Schedule M a d} (hs : s.Pipelined o) (q : ℕ) :
    ∑ j, (M j).weight ≤ Fintype.card κ * 2 ^ q +
      (o + d - (q + 1)) * min (Fintype.card ι) (∑ j, a j) := by
  let u := fun t => ∑ j, s.uses o j t
  let b := min (Fintype.card ι) (∑ j, a j)
  let h := o + d - (q + 1)
  have h₁ : (∑ t ∈ range (q + 1), u t) ≤ Fintype.card κ * 2 ^ q := by
    unfold u
    rw [sum_comm]
    have hh := sum_le_card_nsmul univ (fun j => ∑ t ∈ range (q + 1), s.uses o j t)
      (2 ^ q) (fun j _ => (hs j).first q)
    rwa [card_univ, smul_eq_mul] at hh
  have h₂ : (∑ t ∈ range h, u (q + 1 + t)) ≤ h * b := by
    have hh : ∀ t, u t ≤ b := fun t => le_min (s.uses_data _ _)
      (sum_le_sum fun j _ => s.uses_le _ j _)
    simpa only [card_range, smul_eq_mul] using
      sum_le_card_nsmul (range h) (fun t => u (q + 1 + t)) b (fun _ _ => hh _)
  calc
    _ = ∑ t ∈ range (o + d), u t := by
      unfold u
      rw [sum_comm]
      exact sum_congr rfl fun j _ => (s.uses_sum o j).symm
    _ ≤ ∑ t ∈ range (q + 1 + h), u t := sum_le_sum_of_subset
      (range_mono (by dsimp only [h]; omega))
    _ ≤ _ := by rw [sum_range_add]; exact Nat.add_le_add h₁ h₂

end Schedule
end PauliReadout
