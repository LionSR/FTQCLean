/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.Products
import FTQCLean.Stabilizer.CheckCost.Layouts.CheckTriples

/-!
# Turning tri-colored matchings into distance-four syndrome columns

Spend two tag bits to distinguish the three nonidentity Pauli
letters. A tri-colored matching on the remaining bits then
excludes every double versus single collision. Orthogonality
is kept separate so that it can be supplied by many constructions.
-/

open Function

namespace Symp.Checks

variable {ι ρ : Type*}

/-- The two distinguishing bits, followed by the two free columns. -/
def tagged (x y : ι → ρ → F2) : Bool ⊕ ρ → Symp ι F2 :=
  rows (fun i => Sum.elim (fun b => if b then 0 else 1) (x i))
    (fun i => Sum.elim (fun b => if b then 1 else 0) (y i))

namespace Tagged

def tag : Fin 3 → Bool → F2 :=
  triple (fun b => if b then 0 else 1) (fun b => if b then 1 else 0)

theorem tag_injective : Injective tag := by
  change ∀ i j, tag i = tag j → i = j
  decide +kernel

theorem tag_ne : ∀ a, tag a ≠ 0 := by decide +kernel

theorem permutations : ∀ a b c, tag a + tag b = tag c →
    a = 0 ∧ b = 1 ∧ c = 2 ∨ a = 1 ∧ b = 0 ∧ c = 2 ∨
    a = 0 ∧ b = 2 ∧ c = 1 ∨ a = 2 ∧ b = 0 ∧ c = 1 ∨
    a = 1 ∧ b = 2 ∧ c = 0 ∨ a = 2 ∧ b = 1 ∧ c = 0 := by decide +kernel

variable {x y z : ι → ρ → F2}

theorem tag_proj (x y : ι → ρ → F2) (p : ι × Fin 3) :
    (fun j => columns (tagged x y) p (.inl j)) = tag p.2 := by
  obtain ⟨i, a⟩ := p
  fin_cases a <;> rfl

def color (x y z : ι → ρ → F2) (i : ι) (a : Fin 3) := ![x i, y i, z i] a

theorem suffix (h : ∀ i, x i + y i = z i) (p : ι × Fin 3) :
    (fun j => columns (tagged x y) p (.inr j)) = color x y z p.1 p.2 := by
  obtain ⟨i, a⟩ := p
  fin_cases a
  · rfl
  · rfl
  exact h i

theorem separate (h : ∀ i, x i + y i = z i)
    (hx : Injective x) (hy : Injective y) (hz : Injective z) : Separate (tagged x y) := by
  constructor
  · intro p he
    exact tag_ne p.2 (by rw [← tag_proj x y p, he]; rfl)
  rintro ⟨i, a⟩ ⟨j, b⟩ he
  have ht : a = b := tag_injective (by
    rw [← show _ = tag a from tag_proj x y (i, a),
      ← show _ = tag b from tag_proj x y (j, b), he])
  subst b
  have hs : color x y z i a = color x y z j a :=
    (suffix h (i, a)).symm.trans ((congrArg (fun f j => f (Sum.inr j)) he).trans
      (suffix h (j, a)))
  have : i = j := by
    fin_cases a <;> first | exact hx hs | exact hy hs | exact hz hs
  rw [this]

private theorem rotate {u v w : ρ → F2} (h : u + v = w) : u + w = v := by
  rw [← h, ← add_assoc, F2.vec_add_self, zero_add]

/-- Every collision is one of the six permutations of a
solution of the original matching equation. -/
theorem collision {i j k : ι} {a b c : Fin 3} (h : ∀ i, x i + y i = z i)
    (he : columns (tagged x y) (i, a) + columns (tagged x y) (j, b) =
      columns (tagged x y) (k, c)) :
    x i + y j = z k ∨ x j + y i = z k ∨ x i + y k = z j ∨
      x j + y k = z i ∨ x k + y i = z j ∨ x k + y j = z i := by
  have ht : tag a + tag b = tag c := by
    have hh := congrArg (fun f d => f (Sum.inl d)) he
    rw [← show _ = tag a from tag_proj x y (i, a), ← show _ = tag b from tag_proj x y (j, b),
      ← show _ = tag c from tag_proj x y (k, c)]
    exact hh
  have hs : color x y z i a + color x y z j b = color x y z k c := by
    rw [← show _ = color x y z i a from suffix h (i, a),
      ← show _ = color x y z j b from suffix h (j, b),
      ← show _ = color x y z k c from suffix h (k, c)]
    exact congrArg (fun f d => f (Sum.inr d)) he
  rcases permutations a b c ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact .inl hs
  · exact .inr (.inl ((add_comm _ _).trans hs))
  · exact .inr (.inr (.inl (rotate hs)))
  · exact .inr (.inr (.inr (.inl (rotate ((add_comm _ _).trans hs)))))
  · exact .inr (.inr (.inr (.inr (.inl ((add_comm _ _).trans (rotate hs))))))
  exact .inr (.inr (.inr (.inr (.inr ((add_comm _ _).trans (rotate ((add_comm _ _).trans hs)))))))

theorem noTriangle (h : F2.Tricolor x y z) : NoTriangle (tagged x y) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩ he
  have hh := collision h.add he
  unfold F2.Tricolor at h
  simp only [h] at hh
  rcases hh with h' | h' | h' | h' | h' | h' <;> obtain ⟨rfl, rfl⟩ := h' <;> rfl

variable [Fintype ι] [Fintype ρ]

/-- A commuting tagged matching gives a genuine stabilizer code
and a generating list with no low-weight nonzero kernel word. -/
theorem code (h : F2.Tricolor x y z)
    (ho : ∀ j k, form (tagged x y j) (tagged x y k) = 0) :
    ∃ S : StabCode ι, S.rank ≤ Fintype.card ρ + 2 ∧ S.DistGE 4 := by
  obtain ⟨S, M, hm, he⟩ := exists_generated ho
  have hs := separate h.add h.left_injective h.right_injective h.sum_injective
  refine ⟨S, hm.rank_le_card.trans_eq (by simp [add_comm]), ?_⟩
  rw [StabCode.distGE_iff_symp, hm.hat_eq]
  simp_rw [he]
  intro v hv hw
  rw [noTriangle_iff.mp ⟨hs, noTriangle h⟩ v hv hw]
  exact zero_mem _

end Tagged

end Symp.Checks
