/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Syndrome
import FTQCLean.Pauli.Weight

/-!
# Local error walks within a set of syndromes

An edge is labelled by the Pauli error that implements it. A walk
records the ordered product, with the latest error on the left.
Closed walks at a fixed syndrome form a subgroup of the normalizer.
Its binary image records exactly which Pauli classes can be implemented
without leaving the prescribed set of syndromes.

For the role of closed syndrome paths in protecting a logical subsystem
see Wei, Han, Li and Liu, arXiv:2609.40220, Lemma 20. Here each starting
syndrome has its own subgroup and the set may be disconnected.
-/

namespace Pauli

variable {ι κ : Type*} [Fintype ι] {G : κ → Pauli ι} {A : Finset (κ → F2)}
    {q : ℕ} {s t u : κ → F2} {E P Q : Pauli ι}

/-- A sequence of weight-at-most-`q` errors. Both endpoints of each
transition must be accepted. The empty walk is always allowed. -/
inductive SyndromeWalk (G : κ → Pauli ι) (A : Finset (κ → F2)) (q : ℕ) (s : κ → F2) :
    Pauli ι → (κ → F2) → Prop where
  | refl : SyndromeWalk G A q s 1 s
  | step {P : Pauli ι} {t : κ → F2} (h : SyndromeWalk G A q s P t)
      (ht : t ∈ A) (E : Pauli ι) (hE : E.weight ≤ q) (he : t + syndrome G E ∈ A) :
      SyndromeWalk G A q s (E * P) (t + syndrome G E)

namespace SyndromeWalk

theorem single (hs : s ∈ A) (hE : E.weight ≤ q) (ht : s + syndrome G E ∈ A) :
    SyndromeWalk G A q s E (s + syndrome G E) := by
  simpa only [mul_one] using step refl hs E hE ht

theorem endpoint (h : SyndromeWalk G A q s P t) : s + syndrome G P = t := by
  induction h with
  | refl => rw [syndrome_one, add_zero]
  | step _ _ E _ _ ih => rw [syndrome_mul, add_comm (syndrome G E), ← add_assoc, ih]

theorem trans (h : SyndromeWalk G A q s P t) (k : SyndromeWalk G A q t Q u) :
    SyndromeWalk G A q s (Q * P) u := by
  induction k with
  | refl => rwa [one_mul]
  | step _ ht E hE he ih => rw [mul_assoc]; exact ih.step ht E hE he

theorem reverse (h : SyndromeWalk G A q s P t) : SyndromeWalk G A q t P⁻¹ s := by
  induction h with
  | refl => rw [inv_one]; exact refl
  | @step P t _ ht E hE he ih =>
    have hback : t + syndrome G E + syndrome G E⁻¹ = t := by
      rw [syndrome_inv, add_assoc, F2.vec_add_self, add_zero]
    have hrev : SyndromeWalk G A q (t + syndrome G E) E⁻¹ t := by
      have hh := single (G := G) (E := E⁻¹) he ((GenPauli.weight_inv _).trans_le hE)
        (hback.symm ▸ ht)
      rwa [hback] at hh
    rw [mul_inv_rev]
    exact hrev.trans ih

/-- Two routes to a common syndrome differ by a closed walk. -/
theorem loop (h : SyndromeWalk G A q s P t) (k : SyndromeWalk G A q s Q t) :
    SyndromeWalk G A q s (Q⁻¹ * P) s :=
  h.trans k.reverse

theorem syndrome_eq_zero (h : SyndromeWalk G A q s P s) : syndrome G P = 0 :=
  add_left_cancel (h.endpoint.trans (add_zero _).symm)

end SyndromeWalk

/-- The ordered products of the closed walks at `s`. -/
def loopGroup (G : κ → Pauli ι) (A : Finset (κ → F2)) (q : ℕ) (s : κ → F2) :
    Subgroup (Pauli ι) where
  carrier := {P | SyndromeWalk G A q s P s}
  mul_mem' := fun h k => SyndromeWalk.trans k h
  one_mem' := .refl
  inv_mem' := fun h => SyndromeWalk.reverse h

/-- Pauli classes reachable by a closed walk, with global phases forgotten. -/
def loopSpace (G : κ → Pauli ι) (A : Finset (κ → F2)) (q : ℕ) (s : κ → F2) :
    Submodule F2 (Symp ι F2) :=
  toSympSubmodule (loopGroup G A q s)

theorem mem_loopSpace {v : Symp ι F2} :
    v ∈ loopSpace G A q s ↔ ∃ P : Pauli ι, SyndromeWalk G A q s P s ∧ P.toSymp = v :=
  Iff.rfl

theorem SyndromeWalk.mem_loopSpace (h : SyndromeWalk G A q s P s) :
    P.toSymp ∈ loopSpace G A q s :=
  ⟨P, h, rfl⟩

theorem mem_dual_loopSpace :
    P.toSymp ∈ Symp.dual (loopSpace G A q s) ↔
      ∀ E : Pauli ι, SyndromeWalk G A q s E s → Commute P E := by
  rw [Symp.mem_dual']
  constructor
  · exact fun h E hE => commute_iff.2 (h _ hE.mem_loopSpace)
  · rintro h _ ⟨E, hE, rfl⟩
    exact commute_iff.1 (h E hE)

/-- Once the step budget covers check weight, every check is a one-step loop. -/
theorem check_mem_loopSpace (hc : ∀ i j, Commute (G i) (G j)) (hs : s ∈ A)
    (i : κ) (hi : (G i).weight ≤ q) : (G i).toSymp ∈ loopSpace G A q s := by
  have h0 : syndrome G (G i) = 0 := syndrome_eq_zero_iff.2 fun j => hc j i
  have hh := SyndromeWalk.single (G := G) hs hi (by rwa [h0, add_zero])
  rw [h0, add_zero] at hh
  exact hh.mem_loopSpace

end Pauli
