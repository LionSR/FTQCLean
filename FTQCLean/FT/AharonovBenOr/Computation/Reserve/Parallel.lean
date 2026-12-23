/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Reset
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.GuardedBudget

/-!
# Disjoint reservations read every block and keep the total outgoing radius
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

variable {W : SetUp Q}

namespace Definition20

variable (h : Definition20 (alphabet W) W S q ℓ) [Nonempty S]

theorem reserved_parallel_at (A : Ports) [Nonempty A] (hl : 1 < ℓ) (hq : ℓ ≤ q) (hk : k ≤ ℓ)
    (hc : n = 0 ∨ (k + 1) * ℓ ≤ q)
    (hn : n ≤ 1) {M : Act Q (grid A S) (grid A S)}
    (hm : Branch (parallelRecovery h.reserved A) n M) :
    ∃ (w : A → ℕ) (L : A → Act Q one S) (T : A → Act Q S one),
      (∑ i, w i) = n * ℓ ∧ (∀ i, Reads h.code k (L i)) ∧ (∀ i, T i ∈ sector h.code (w i)) ∧
      blocks M = bank (fun i => outputBlock (T i)) * bank (fun i => inputBlock (L i)) := by
  obtain ⟨w, H, rfl, hh, he⟩ := (parallel_runs _ A).split hm
  have lt : ∀ i, w i ≤ ∑ j, w j :=
    fun i => single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)
  choose L T hl ht e using fun i => h.reserve_at hl hq hk
    (hc.imp_left (fun h => by have := lt i; omega)) ((lt i).trans hn) (hh i)
  refine ⟨fun i => w i * ℓ, L, T, (sum_mul _ _ _).symm, hl, ht, ?_⟩
  rw [he, bank_mul, funext e]
  exact congrArg (bank (A := A) (Q := words S Q) (X := words S Q))
    (funext fun i => (block_product _ _).symm)

theorem reserved_parallel (A : Ports) [Nonempty A] (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q)
    (hn : n ≤ 1) {M : Act Q (grid A S) (grid A S)}
    (hm : Branch (parallelRecovery h.reserved A) n M) :
    ∃ (w : A → ℕ) (L : A → Act Q one S) (T : A → Act Q S one),
      (∑ i, w i) = n * ℓ ∧ (∀ i, Reads h.code ℓ (L i)) ∧ (∀ i, T i ∈ sector h.code (w i)) ∧
      blocks M = bank (fun i => outputBlock (T i)) * bank (fun i => inputBlock (L i)) :=
  h.reserved_parallel_at A hl ((Nat.le_mul_of_pos_left ℓ (Nat.succ_pos ℓ)).trans hq)
    le_rfl (Or.inr hq) hn hm

local instance holdOne : Nonempty one.Carrier := ⟨()⟩

def hold := parallelRecovery h.reserved one

theorem hold_timed : h.hold.Timed := parallel_timed h.reserved_timed one

theorem hold_step_at (hl : 1 < ℓ) (hq : ℓ ≤ q) (hk : k ≤ ℓ)
    (hc : n = 0 ∨ (k + 1) * ℓ ≤ q)
    {Y : Space Q one one} (hg : 1 ∈ Y) (hn : n ≤ 1)
    {M : Act Q (grid one S) (grid one S)} (hm : Branch h.hold n M) :
    blocks M ∈ rectangleSpace h.code k (n * ℓ) Y := by
  obtain ⟨w, L, T, he, hL, ht, hv⟩ := h.reserved_parallel_at one hl hq hk hc hn hm
  refine Submodule.subset_span ⟨L, T, 1, hL, ?_, hg, ?_⟩
  · intro i
    have hi := (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans he.le
    exact sector_mono _ hi (ht i)
  rw [Matrix.mul_one, hv]

theorem hold_step (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q)
    {Y : Space Q one one} (hg : 1 ∈ Y) (hn : n ≤ 1)
    {M : Act Q (grid one S) (grid one S)} (hm : Branch h.hold n M) :
    blocks M ∈ rectangleSpace h.code ℓ (n * ℓ) Y :=
  h.hold_step_at hl ((Nat.le_mul_of_pos_left ℓ (Nat.succ_pos ℓ)).trans hq)
    le_rfl (Or.inr hq) hg hn hm

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
