/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.DistanceFour.TaggedTriples

/-!
# Orthogonal packets for arbitrary binary tri-colored matchings

Choose three matchings of even size and pair up the labels
in each. Use any selection of complete `2 × 2 × 2` boxes. Any
two check coordinates ignore a common axis, so their contribution
to the commutator vanishes on each box. We can retain any multiple
of eight up to the product of the three sizes with no extra bits
beyond the two Pauli tags.
-/

open Function F2.Tricolor Finset

namespace Symp.Checks.Boxes

abbrev Cube := Bool × Bool × Bool

variable {A B C ρ σ τ D ι : Type*}

def point (p : D ↪ A × B × C) (i : D × Cube) :
    (A × Bool) × (B × Bool) × (C × Bool) :=
  (((p i.1).1, i.2.1), ((p i.1).2.1, i.2.2.1), ((p i.1).2.2, i.2.2.2))

theorem point_injective (p : D ↪ A × B × C) : Injective (point p) := by
  intro i j he
  apply Prod.ext
  · apply p.injective
    exact congrArg (fun u => (u.1.1, u.2.1.1, u.2.2.1)) he
  exact congrArg (fun u => (u.1.2, u.2.1.2, u.2.2.2)) he

def word (x : A × Bool → ρ → F2) (y : B × Bool → σ → F2) (z : C × Bool → τ → F2)
    (p : D ↪ A × B × C) : D × Cube → ρ ⊕ σ ⊕ τ → F2 :=
  pair x (pair y z) ∘ point p

variable [Finite D] [Fintype ι]

theorem commute (x x' : A × Bool → ρ → F2) (y y' : B × Bool → σ → F2)
    (z z' : C × Bool → τ → F2) (p : D ↪ A × B × C) (e : ι ≃ D × Cube) :
    let g := tagged (word x y z p ∘ e) (word x' y' z' p ∘ e)
    ∀ j k, form (g j) (g k) = 0 := by
  let := Fintype.ofFinite D
  let g := tagged (word x y z p) (word x' y' z' p)
  intro m j k
  rw [form_eq_add, dotProduct, dotProduct, ← sum_add_distrib]
  refine Eq.trans (e.sum_comp (fun i => Symp.x (g j) i * Symp.z (g k) i +
    Symp.x (g k) i * Symp.z (g j) i)) ?_
  rw [Fintype.sum_prod_type]
  apply sum_eq_zero
  intro a _
  rcases j with j | j | j | j <;> rcases k with k | k | k | k <;>
    simp only [g, tagged, rows, word, pair, point, Fintype.sum_prod_type, Fintype.sum_bool,
      F2.add_self, Sum.elim_inl, Sum.elim_inr, x_mk, z_mk, comp_apply]

end Symp.Checks.Boxes

namespace F2.Tricolor

variable {n m r : ℕ}

/-- Pair the letters of a matching. -/
theorem Size.paired (h : Size (2 * n) r) :
    ∃ x y z : Fin n × Bool → Fin r → F2, Tricolor x y z := by
  obtain ⟨x, y, z, hx⟩ := h
  let e : Fin n × Bool ≃ Fin (2 * n) := Fintype.equivOfCardEq (by simp [mul_comm])
  exact ⟨_, _, _, hx.restrict e.injective⟩

end F2.Tricolor

namespace StabCode

open Symp.Checks Symp.Checks.Boxes

variable {a b c r s t n : ℕ}

/-- **Synthesis from three binary matchings.** The resulting code
is a Pauli stabilizer, with the indicated bound on independent checks. -/
theorem four_boxes (ha : Size (2 * a) r) (hb : Size (2 * b) s) (hc : Size (2 * c) t)
    (hn : n ≤ 2 * a * (2 * b) * (2 * c)) (hd : 8 ∣ n) :
    ∃ S : StabCode (Fin n), S.rank ≤ r + s + t + 2 ∧ S.DistGE 4 := by
  let d := n / 8
  have he : d * 8 = n := Nat.div_mul_cancel hd
  have hl : d ≤ a * (b * c) := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 8)
    rw [he]
    convert hn using 1
    ring
  let e : Fin n ≃ Fin d × Cube := Fintype.equivOfCardEq (by norm_num [Cube, he])
  let p : Fin d ↪ Fin a × Fin b × Fin c :=
    Classical.choice (Embedding.nonempty_of_card_le (by simpa using hl))
  obtain ⟨x, x', x'', hx⟩ := ha.paired
  obtain ⟨y, y', y'', hy⟩ := hb.paired
  obtain ⟨z, z', z'', hz⟩ := hc.paired
  have hh : F2.Tricolor (word x y z p ∘ e) (word x' y' z' p ∘ e) (word x'' y'' z'' p ∘ e) :=
    ((hx.prod (hy.prod hz)).restrict (point_injective p)).restrict e.injective
  obtain ⟨S, hs, ht⟩ := Tagged.code hh (Boxes.commute _ _ _ _ _ _ p e)
  exact ⟨S, by simpa [add_assoc] using hs, ht⟩

end StabCode
