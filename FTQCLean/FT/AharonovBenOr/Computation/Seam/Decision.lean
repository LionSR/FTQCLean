/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Lamp

/-!
# The gate spends two faults on a mark or passes one fault along a single wire
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {W : Target.SetUp Q} {c : Code Q S}

def Signal.mark (s : Signal B) (n : ℕ) : Bool :=
  match s with
  | .failed => true
  | .early => decide (0 < n)
  | _ => false

theorem Signal.charge (s : Signal B) (n : ℕ) :
    2 * (s.mark n).toNat + (∑ i, (s.sends i).toNat) ≤ s.cost + n := by
  cases s with
  | early =>
    by_cases hn : 0 < n
    · simp [mark, sends, cost, hn]
      omega
    simp [mark, sends, cost, hn]
  | late i => simp [mark, sends, cost, Bool.toNat, Finset.sum_ite_eq]
  | _ => simp [mark, sends, cost]

theorem Signal.accept {f : A → Rule J m 1} {a : Record J m}
    (hl : 1 < ℓ) {s : Signal B} (h : s.mark (heat f a) = false) :
    s.cost < 2 ∧ ∀ i, level ℓ f a i ≤ s.demand ℓ := by
  have h₀ : ∀ i, ((f i).run a).toNat ≤ heat f a :=
    fun i => single_le_sum (f := fun t => ((f t).run a).toNat)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  cases s with
  | failed => cases h
  | early =>
    simp [mark] at h
    refine ⟨by change 1 < 2; decide, fun i => ?_⟩
    have := h₀ i
    cases he : (f i).run a <;> simp [he, level, demand] at *
    omega
  | _ =>
    refine ⟨by simp [cost], fun i => ?_⟩
    simp [level, demand]
    split <;> omega

def decision [DecidableEq J] (j : J) (p : (Fin m → Bool) → Signal B) (f : A → Rule J m 1)
    (hw : Fintype.card A + 1 ≤ w) : Rule J m w where
  run a := (p (slot a j)).mark (heat f a)
  rows := insert j (univ.biUnion fun i => (f i).rows)
  bound := by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1 |>.trans hw)
    refine card_biUnion_le.trans ?_
    simpa using sum_le_sum (s := univ) (f := fun i => (f i).rows.card) (g := fun _ => 1)
      (fun i _ => (f i).bound)
  localizes a b h := by
    have hf : heat f a = heat f b := by
      refine sum_congr rfl fun i _ => congrArg Bool.toNat ((f i).localizes a b ?_)
      exact fun t ht => h t (mem_insert_of_mem (mem_biUnion.mpr ⟨i, mem_univ _, ht⟩))
    rw [hf, h j (mem_insert_self _ _)]

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
