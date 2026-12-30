/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.UnitaryRecycling

/-!
# A finite lifetime guarantee from one active clean qubit

Use a distance 2t+1 code on the active sites. The gauge may start
arbitrarily. Only the single clean qubit and the initial restriction
of the idle register to a small ball are needed. Both kinds of sites
are subject to faults in every round.
-/

open Matrix OperatorQEC
open scoped Kronecker

namespace Reliability.ExactMemory.LocalFaults

open Harper

variable {ι η : Type} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  {t w g r p : ℕ}

/-- The active code doubles its gauge at most, for every allowed
assignment of errors. -/
theorem clean_carries (hc : Majority.OneClean ι (2 * t + 1)) (hι : 2 ≤ Fintype.card ι) :
    ∃ (W : Matrix (Word ι) (F2 × Majority.Rest ι) ℂ)
      (V : Matrix (Word ι) (F2 × F2 × Majority.Rest ι) ℂ),
      Wᴴ * W = 1 ∧ Vᴴ * V = 1 ∧ Carries W V t := by
  obtain ⟨U, hu, hdist, he⟩ := hc.unitary hι (Nat.lt_succ_self (2 * t))
  let W := U * ((1 : Matrix F2 F2 ℂ) ⊗ₖ basisInclusion (Majority.start ι))
  have h : Carries W U t := by
    intro E hE
    obtain ⟨B, hB⟩ := he E hE
    refine ⟨B, ?_⟩
    change Uᴴ * E * W = _ at hB
    rw [← hB, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U, hu.2, Matrix.one_mul]
  exact ⟨W, U, hdist.1, hu.1, h⟩

/-- A distance 2t+1 code with one clean auxiliary qubit suffices
whenever the growing ball on the idle sites has room. -/
theorem clean_groups (hc : Majority.OneClean ι (2 * t + 1)) (hι : 2 ≤ Fintype.card ι)
    (hw : 0 < w) (groups : List (List ℕ)) (ht : ∀ l ∈ groups, l.sum ≤ t)
    (hg : 0 < g) (hi : g ≤ Fintype.card (Majority.Rest ι) *
      hammingBallCard 2 (Fintype.card η) r)
    (hb : (r + groups.length * (t + w)) * (2 * w + 1) ≤ w * Fintype.card η) :
    Reliable F2 (ι ⊕ η) g groups.flatten := by
  obtain ⟨W, U, hw', hu, h⟩ := clean_carries hc hι
  exact h.groups hw' hu (by simp [F2, ZMod.card]) hw groups ht hg hi hb

private theorem flatten_constant (p t : ℕ) :
    (List.replicate p (List.replicate t (1 : ℕ))).flatten =
      List.replicate (p * t) 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm,
      List.replicate_add]

/-- Groups of equal size starting with an arbitrary gauge that fits
in the product of the active gauge and the initial idle ball. -/
theorem clean_steps_at (hc : Majority.OneClean ι (2 * t + 1)) (hι : 2 ≤ Fintype.card ι)
    (hw : 0 < w) (hg : 0 < g) (hi : g ≤ Fintype.card (Majority.Rest ι) *
      hammingBallCard 2 (Fintype.card η) r)
    (hb : (r + p * (t + w)) * (2 * w + 1) ≤ w * Fintype.card η) :
    Reliable F2 (ι ⊕ η) g (List.replicate (p * t) 1) := by
  rw [← flatten_constant]
  refine clean_groups hc hι hw _ ?_ hg hi (by simpa using hb)
  intro l hl
  have he := (List.mem_replicate.mp hl).2
  simp [he]

/-- With one unknown faulty site per round, p groups of t rounds need
an idle ball of radius at most p(t+w). -/
theorem clean_steps (hc : Majority.OneClean ι (2 * t + 1)) (hι : 2 ≤ Fintype.card ι)
    (hw : 0 < w) (hb : p * (t + w) * (2 * w + 1) ≤ w * Fintype.card η) :
    Reliable F2 (ι ⊕ η) 1 (List.replicate (p * t) 1) := by
  refine clean_steps_at (r := 0) hc hι hw Nat.one_pos ?_ (by simpa using hb)
  rw [hammingBallCard_zero, Nat.mul_one]
  exact Fintype.card_pos

/-- Feasibility at a given width and duration with a fully initialized
auxiliary register and one protected qubit. Site names are immaterial. -/
def Feasible (n T : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I), Fintype.card I = n ∧
    Reliable F2 I 1 (List.replicate T 1)

/-- Even with arbitrary unitaries between rounds, a single logical qubit
cannot survive n/2 or more rounds on n sites. -/
theorem Feasible.upper {n T : ℕ} (h : Feasible n T) : 2 * T < n := by
  obtain ⟨I, _, _, rfl, hs⟩ := h
  simpa using hs.lifetime

/-- Size of the active square in the majority construction. -/
def activeSize (t : ℕ) : ℕ := 256 * (2 * t + 1) ^ 4

/-- An active block of the declared size exists for every budget. -/
theorem active_square (t : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I), Fintype.card I = activeSize t ∧
      2 ≤ Fintype.card I ∧ Majority.OneClean I (2 * t + 1) := by
  obtain ⟨I, _, _, hi, U, _, hd, _⟩ := Majority.arbitrary_distance (d := 2 * t + 1) (by omega)
  change Fintype.card I = activeSize t at hi
  have hc : Majority.OneClean I (2 * t + 1) := ⟨_, hd⟩
  have hp : 2 ≤ Fintype.card I := by
    rw [hi, activeSize]
    have h : 0 < (2 * t + 1) ^ 4 := by positivity
    omega
  exact ⟨I, inferInstance, inferInstance, hi, hp, hc⟩

/-- Finite achievability bound for the majority construction. The
auxiliary sites in the active code are included in n. -/
theorem feasible_groups {n : ℕ} (hw : 0 < w) (ha : activeSize t ≤ n)
    (hb : p * (t + w) * (2 * w + 1) ≤ w * (n - activeSize t)) :
    Feasible n (p * t) := by
  obtain ⟨I, _, _, hi, hp, hc⟩ := active_square t
  refine ⟨I ⊕ Fin (n - activeSize t), inferInstance, inferInstance, ?_, clean_steps hc hp hw ?_⟩
  · rw [Fintype.card_sum, Fintype.card_fin, hi, Nat.add_sub_of_le ha]
  · rwa [Fintype.card_fin]

end Reliability.ExactMemory.LocalFaults
