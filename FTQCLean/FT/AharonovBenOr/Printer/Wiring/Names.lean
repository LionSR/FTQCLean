/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Stack

/-!
# Names used by the reader coincide with one interval of gate positions
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def interval (b n : ℕ) : Multiset ℕ := ↑(List.range' b n)

theorem interval_join (b m n : ℕ) :
    interval b m + interval (b + m) n = interval b (m + n) := by
  unfold interval
  rw [Multiset.coe_add]
  exact congrArg ((↑) : List ℕ → Multiset ℕ)
    (by simpa only [one_mul] using (List.range'_append (s := b) (m := m) (n := n) (step := 1)))

theorem interval_panels (b n m : ℕ) :
    ∑ i ∈ range m, interval (b + i * n) n = interval b (m * n) := by
  induction m with
  | zero => simp [interval]
  | succ m ih =>
    rw [sum_range_succ, ih, interval_join, Nat.succ_mul]

theorem Numbering.sum {z : X → ℕ} (h : Numbering (A := X) z)
    {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i, f (z i) = ∑ i ∈ range (Fintype.card X), f i := by
  refine sum_bij (fun i _ => z i) (fun i _ => mem_range.mpr (h.lt i))
    (fun _ _ _ _ e => h.inj e) ?_ (fun _ _ => rfl)
  intro j hj
  let k := (⟨j, mem_range.mp hj⟩ : Fin (Fintype.card X))
  exact ⟨h.rank.symm k, mem_univ _, congrArg Fin.val (h.rank.apply_symm_apply k)⟩

abbrev Names (J : Type) := Multiset (J × ℕ)

def Assigns (e : Names J) (f : J → ℕ) := ∀ p ∈ e, f p.1 = p.2

variable {e d : Names J} {f : J → ℕ}

theorem Assigns.left (h : Assigns (e + d) f) : Assigns e f :=
  fun p hp => h p (Multiset.mem_add.mpr (Or.inl hp))

theorem Assigns.right (h : Assigns (e + d) f) : Assigns d f :=
  fun p hp => h p (Multiset.mem_add.mpr (Or.inr hp))

theorem Assigns.rename (e : Names I) (a : I → J)
    (h : Assigns (e.map (Prod.map a id)) f) : Assigns e (f ∘ a) :=
  fun p hp => h _ (Multiset.mem_map.mpr ⟨p, hp, rfl⟩)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
