/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.RG.CubicZhao

/-!
# Temme's generalized energy barrier, and its logarithmic lower bound for the cubic code

K. Temme, *Thermalization time bounds for Pauli stabilizer Hamiltonians*, arXiv:1412.2858,
Definition 13, eqs. (78)–(79). For a Pauli error `η`, the generalized barrier `ε(η)` is the least
`e` such that some walk of Pauli errors from the identity to `η`, changing one qubit per step, keeps
at most `e` checks that anticommute with the current error but commute with `η` (`relEnergy`). The
generalized barrier of the code is the maximum over all `η` (`genBarrierMax`). Temme weights each
check by `2|J_k|`; with unit couplings his `ε` is twice ours. His Theorem 15 bounds the spectral gap
of the Davies generator from below by a constant times `exp(-2βε)`, so an upper bound on `ε` bounds
the mixing time.

## Main results

* `EnergyBarrier.genBarrierLE_univ`: every Pauli error is reached by some walk, so `genBarrier` is
  attained.
* `EnergyBarrier.pauliBarrier_le_genBarrierMax`: for a `Z` logical operator, checks that commute
  with it are all checks, so `ε` is at least the barrier of the `Z` logical operators
  (`pauliBarrier`, Zhao's Definition 1).
* `RGDecoder.Cubic.logb_lt_genBarrierMax`, **the lower bound for the cubic code**: if some
  nontrivial `Z` logical operator is reachable, the generalized barrier of the cubic code is more
  than `log₂₀ L - 1` for `L ≥ 100`. This is Bravyi–Haah's Theorem 1 (arXiv:1105.4159), through
  `logb_lt_pauliBarrier`.

## Not proved here

Any upper bound on `ε` for the cubic code. Stengele, Caha, Capel and Warzel (arXiv:2609.39959) state
that no non-trivial upper bound is known. Numerical evidence for `ε = Θ(log L)` and a plan are in
`docs/research/qldpc/cubic_generalized_barrier.md`.
-/

open Finset

namespace EnergyBarrier

section Gen

variable {Q ι κ : Type*} [DecidableEq Q] [Fintype ι] [Fintype κ]

/-- The checks that anticommute with the Pauli error `P` (X part `P.1`, Z part `P.2`) but commute
with `η`: Temme's energy of `P` relative to `η` (arXiv:1412.2858, eq. (78)), with unit couplings. -/
def relEnergy (HX : ι → Finset Q) (HZ : κ → Finset Q) (η P : Finset Q × Finset Q) : ℕ :=
  (univ.filter fun i => Odd (HX i ∩ P.2).card ∧ ¬ Odd (HX i ∩ η.2).card).card +
    (univ.filter fun k => Odd (HZ k ∩ P.1).card ∧ ¬ Odd (HZ k ∩ η.1).card).card

/-- Some walk of Pauli errors from the identity to `η`, changing at most one qubit per step, keeps
the relative energy at most `e`. -/
def GenBarrierLE (HX : ι → Finset Q) (HZ : κ → Finset Q) (η : Finset Q × Finset Q) (e : ℕ) :
    Prop :=
  ∃ (p : ℕ → Finset Q × Finset Q) (N : ℕ), p 0 = (∅, ∅) ∧
    (∀ t < N, (symmDiff (p t).1 (p (t + 1)).1 ∪ symmDiff (p t).2 (p (t + 1)).2).card ≤ 1) ∧
    p N = η ∧ ∀ t ≤ N, relEnergy HX HZ η (p t) ≤ e

/-- **Temme's generalized energy barrier of `η`** (arXiv:1412.2858, eq. (78)). -/
noncomputable def genBarrier (HX : ι → Finset Q) (HZ : κ → Finset Q) (η : Finset Q × Finset Q) :
    ℕ :=
  sInf {e | GenBarrierLE HX HZ η e}

/-- **Temme's generalized energy barrier of the code** (arXiv:1412.2858, eq. (79)): the maximum of
`genBarrier` over all Pauli errors. -/
noncomputable def genBarrierMax [Fintype Q] (HX : ι → Finset Q) (HZ : κ → Finset Q) : ℕ :=
  univ.sup fun η : Finset Q × Finset Q => genBarrier HX HZ η

theorem relEnergy_le (HX : ι → Finset Q) (HZ : κ → Finset Q) (η P : Finset Q × Finset Q) :
    relEnergy HX HZ η P ≤ Fintype.card ι + Fintype.card κ :=
  add_le_add (card_filter_le _ _) (card_filter_le _ _)

/-- The walk that adds the elements of a list one at a time. -/
theorem card_symmDiff_take_le (l : List Q) (t : ℕ) :
    (symmDiff (l.take t).toFinset (l.take (t + 1)).toFinset).card ≤ 1 := by
  rcases Nat.lt_or_ge t l.length with h | h
  · rw [List.take_add_one, List.getElem?_eq_getElem h]
    simp only [Option.toList_some, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq]
    calc (symmDiff (l.take t).toFinset ((l.take t).toFinset ∪ {l[t]})).card
        ≤ ({l[t]} : Finset Q).card := by
          apply card_le_card
          intro x hx
          rw [Finset.mem_symmDiff] at hx
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (mem_union_left _ h1) h2
          · rcases mem_union.1 h1 with h3 | h3
            · exact absurd h3 h2
            · exact h3
      _ = 1 := card_singleton _
  · rw [List.take_of_length_le h, List.take_of_length_le (by omega), symmDiff_self]
    simp

/-- **Every Pauli error is reached by some walk**: add the qubits of its X part, then those of its
Z part, one at a time. -/
theorem genBarrierLE_univ (HX : ι → Finset Q) (HZ : κ → Finset Q) (η : Finset Q × Finset Q) :
    GenBarrierLE HX HZ η (Fintype.card ι + Fintype.card κ) := by
  set l₁ := η.1.toList
  set l₂ := η.2.toList
  set n := l₁.length
  refine ⟨fun t => if t ≤ n then ((l₁.take t).toFinset, ∅)
      else (η.1, (l₂.take (t - n)).toFinset), n + l₂.length, by simp, fun t ht => ?_, ?_,
    fun t _ => relEnergy_le HX HZ η _⟩
  · dsimp only
    by_cases h1 : t + 1 ≤ n
    · rw [ite_eq_left (show t ≤ n by omega), ite_eq_left h1]
      simpa using card_symmDiff_take_le l₁ t
    · by_cases h2 : t ≤ n
      · have htn : t = n := by omega
        subst htn
        rw [ite_eq_left le_rfl, ite_eq_right (show ¬ n + 1 ≤ n by omega)]
        have e1 : (l₁.take n).toFinset = η.1 := by
          rw [List.take_of_length_le le_rfl]; simp [l₁]
        rw [e1, symmDiff_self, show n + 1 - n = 1 by omega, List.take_one]
        rcases l₂.head? with _ | a <;> simp [symmDiff]
      · rw [ite_eq_right h2, ite_eq_right h1]
        simp only [symmDiff_self, bot_eq_empty, empty_union]
        rw [show t + 1 - n = t - n + 1 by omega]
        exact card_symmDiff_take_le l₂ (t - n)
  · dsimp only
    by_cases h : n + l₂.length ≤ n
    · have hl : l₂.length = 0 := by omega
      have h2 : η.2 = ∅ := by
        rw [← Finset.toList_eq_nil, ← List.length_eq_zero_iff]; exact hl
      rw [ite_eq_left h, List.take_of_length_le (by omega)]
      ext <;> simp [h2, l₁]
    · rw [ite_eq_right h, Nat.add_sub_cancel_left, List.take_of_length_le le_rfl]
      ext <;> simp [l₂]

theorem genBarrier_mem (HX : ι → Finset Q) (HZ : κ → Finset Q) (η : Finset Q × Finset Q) :
    GenBarrierLE HX HZ η (genBarrier HX HZ η) :=
  Nat.sInf_mem (s := {e | GenBarrierLE HX HZ η e}) ⟨_, genBarrierLE_univ HX HZ η⟩

/-- For a `Z` logical operator `(∅, T)`, the relative energy is the energy. -/
theorem relEnergy_of_codeword {HX : ι → Finset Q} {HZ : κ → Finset Q} {T : Finset Q}
    (hT : IsCodeword HX T) (P : Finset Q × Finset Q) :
    relEnergy HX HZ (∅, T) P = pauliEnergy HX HZ P := by
  have h1 : ∀ i, ¬ Odd (HX i ∩ T).card := fun i => Nat.not_odd_iff_even.2 (hT i)
  simp [relEnergy, pauliEnergy, energy, h1]

/-- A walk to a nontrivial `Z` logical operator certifies Zhao's barrier. -/
theorem pauliBarrierLE_of_genBarrierLE {HX : ι → Finset Q} {HZ : κ → Finset Q} {T : Finset Q}
    (hT : IsCodeword HX T) (hns : ¬ IsZStabilizer HZ T) {e : ℕ}
    (h : GenBarrierLE HX HZ (∅, T) e) : PauliBarrierLE HX HZ e := by
  obtain ⟨p, N, h0, hw, hN, hen⟩ := h
  refine ⟨p, N, h0, hw, by rw [hN], by rw [hN]; exact hT, by rw [hN]; exact hns, fun t ht => ?_⟩
  rw [← relEnergy_of_codeword hT]
  exact hen t ht

/-- **The generalized barrier is at least the barrier of the `Z` logical operators.** -/
theorem pauliBarrier_le_genBarrierMax [Fintype Q] {HX : ι → Finset Q} {HZ : κ → Finset Q}
    {T : Finset Q} (hT : IsCodeword HX T) (hns : ¬ IsZStabilizer HZ T) :
    pauliBarrier HX HZ ≤ genBarrierMax HX HZ :=
  (Nat.sInf_le (pauliBarrierLE_of_genBarrierLE hT hns (genBarrier_mem HX HZ (∅, T)))).trans
    (le_sup (f := fun η : Finset Q × Finset Q => genBarrier HX HZ η) (mem_univ (∅, T)))

end Gen

end EnergyBarrier

namespace RGDecoder

namespace Cubic

open CubicCore

variable {L : ℕ} [NeZero L]

/-- **The generalized energy barrier of the cubic code is more than `log₂₀ L - 1`** (Temme,
arXiv:1412.2858, eq. (79), with unit couplings), for `L ≥ 100`, if some nontrivial `Z` logical
operator exists. This is the lower bound of Bravyi–Haah's Theorem 1 (arXiv:1105.4159); no upper
bound is proved. -/
theorem logb_lt_genBarrierMax (hL : 100 ≤ L) {T : Finset (Q L)}
    (hT : EnergyBarrier.IsCodeword (xChecks (L := L)) T)
    (hns : ¬ EnergyBarrier.IsZStabilizer zChecks T) :
    Real.logb 20 L - 1 < EnergyBarrier.genBarrierMax (xChecks (L := L)) zChecks := by
  have hne : ∃ e, EnergyBarrier.PauliBarrierLE (xChecks (L := L)) zChecks e :=
    ⟨_, EnergyBarrier.pauliBarrierLE_of_genBarrierLE hT hns
      (EnergyBarrier.genBarrier_mem _ _ (∅, T))⟩
  have h := logb_lt_pauliBarrier hL hne
  have h2 := EnergyBarrier.pauliBarrier_le_genBarrierMax (HX := xChecks (L := L)) (HZ := zChecks)
    hT hns
  have h3 : ((EnergyBarrier.pauliBarrier (xChecks (L := L)) zChecks : ℕ) : ℝ) ≤
      (EnergyBarrier.genBarrierMax (xChecks (L := L)) zChecks : ℝ) := by exact_mod_cast h2
  linarith

end Cubic

end RGDecoder
