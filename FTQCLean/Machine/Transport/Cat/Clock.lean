/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Cat.Budget

/-!
# Gate and exposure budgets for array rounds

A nonempty emitted moment costs a gate allowance. All moments, including
those spent on movement or waiting, contribute to the exposure. A local
bound of this form suffices for the integrated budgets on decoder tags.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome
  AmplitudeMasks

namespace AtomArray.Transport.Cat.Timeline.Plan

noncomputable section

open Contacts
open Cat.Cells
open Perturbations (charge address bankIndex)

variable {J K Q V : Type} {s nx nz : ℕ}
  [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]
  {C : CSSCode Q} {D : Quantum.Design C J K V (s + 1)}
  {τ : Perm (Fin s)} {cx : Ports D.Aᵀ (Fin nx)} {cz : Ports D.Bᵀ (Fin nz)}
  (L : Plan D τ cx cz)

/-- At a Bell cut the second slot of each pair has no system wires.
At all other cuts the two slots have distinct charge labels. -/
theorem active_injective (v₀ : V) (d : L.Tick) :
    Set.InjOn (fun i => L.tag v₀ (d,i)) {i | (locations D d.1 i).Nonempty} := by
  have empty (u : Tips J K V) (h : cut d.1 = none) :
      locations D d.1 (.inl (true, u)) = ∅ := by
    generalize d.1 = t at h ⊢
    cases t using Fin.lastCases with
    | last => simp [cut] at h
    | cast t =>
      rw [cut, Fin.snoc_castSucc] at h
      rw [locations, Fin.snoc_castSucc, h, pre]
      have he (x : W (Tips J K V) s) :
          owner (Batch.parallel (J ⊕ K) D.p) none x ≠ (true, u) := by
        rcases x with _ | _ | _ <;> simp [owner]
      simp [he]
  rintro (⟨b,m | n,v⟩ | q) hx (⟨b',m' | n',v'⟩ | q') hy he
  all_goals
    cases h : cut d.1 <;> try cases b
  all_goals try cases b'
  all_goals
    simp only [tag, h, charge, address, bankIndex] at he
  all_goals
    first
    | (simp [empty _ h] at hx; done)
    | (simp [empty _ h] at hy; done)
    | grind

/-- One uniform envelope for each tick is enough. Empty cells can use
a zero allowance because they only act on the environment. -/
theorem budget_of_profile (v₀ : V) (w : L.Rates) (r : L.Tick → ℝ)
    (hr : ∀ d, 0 ≤ r d) (hw : ∀ d i, w d i ≤ r d)
    (h₀ : ∀ d i, locations D d.1 i = ∅ → w d i = 0) :
    L.Budget v₀ w (∑ d, r d) := by
  intro a
  rw [Grouped.load, Fintype.sum_prod_type]
  refine sum_le_sum fun d _ => ?_
  by_cases h : ∃ i, (locations D d.1 i).Nonempty ∧ L.tag v₀ (d,i) = a
  · obtain ⟨i,hi,he⟩ := h
    rw [Finset.sum_eq_single_of_mem i (mem_univ _) ?_, ite_eq_left he]
    · exact hw d i
    · intro j _ hj
      split
      next h =>
        exact h₀ d j (not_nonempty_iff_eq_empty.mp fun hy =>
          hj (L.active_injective v₀ d hy hi (h.trans he.symm)))
      next => rfl
  · refine (Finset.sum_eq_zero fun i _ => ?_).trans_le (hr d)
    split
    next he => exact h₀ d i (not_nonempty_iff_eq_empty.mp fun hi => h ⟨i,hi,he⟩)
    next => rfl

/-- A nonempty gate moment. This excludes the final readout, whose
noise is charged separately. -/
def active (d : L.Tick) : Bool := !((L.step d.1).get d.2).isEmpty

def pulses : ℕ := ∑ d : L.Tick, if L.active d then 1 else 0

private theorem sum_length {I : Type} (m : List (FlatCircuit I)) :
    (∑ i, if !(m.get i).isEmpty then 1 else 0 : ℕ) = (MomentCircuit.eraseEmpty m).length := by
  induction m with
  | nil => simp
  | cons x m ih =>
    change (∑ i : Fin (m.length + 1), if !((x :: m).get i).isEmpty then 1 else 0 : ℕ) = _
    rw [Fin.sum_univ_succ, MomentCircuit.eraseEmpty_cons]
    cases x with
    | nil => exact (Nat.zero_add _).trans ih
    | cons => exact (Nat.add_comm _ _).trans (congrArg Nat.succ ih)

theorem pulses_eq :
    L.pulses = ∑ t, (MomentCircuit.eraseEmpty (L.step t)).length := by
  rw [pulses, Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => sum_length _

/-- A time cost `γ`, a per-pulse cost `ε`, and an extra allowance
`a` for selected boundary events such as detector errors. -/
def profile (γ ε : ℝ) (a : L.Tick → ℝ) (d : L.Tick) :=
  γ + (if L.active d then ε else 0) + a d

theorem sum_profile (γ ε : ℝ) (a : L.Tick → ℝ) :
    (∑ d, L.profile γ ε a d) = (L.ticks : ℝ) * γ + (L.pulses : ℝ) * ε + ∑ d, a d := by
  simp only [profile, sum_add_distrib, sum_const, card_univ, L.card_tick, nsmul_eq_mul,
    pulses, Nat.cast_sum, Finset.sum_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ite_mul, one_mul, zero_mul]

theorem budget (v₀ : V) (w : L.Rates) {γ ε η : ℝ} (a : L.Tick → ℝ)
    (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (ha : ∀ d, 0 ≤ a d)
    (hw : ∀ d i, w d i ≤ L.profile γ ε a d)
    (h₀ : ∀ d i, locations D d.1 i = ∅ → w d i = 0)
    (h : (L.ticks : ℝ) * γ + (L.pulses : ℝ) * ε + ∑ d, a d ≤ η) :
    L.Budget v₀ w η := by
  have hn (d : L.Tick) : 0 ≤ L.profile γ ε a d :=
    add_nonneg (add_nonneg hγ (by split <;> first | exact hε | exact le_rfl)) (ha d)
  rw [← L.sum_profile] at h
  exact fun i => (L.budget_of_profile v₀ w _ hn hw h₀ i).trans h

end

end AtomArray.Transport.Cat.Timeline.Plan
