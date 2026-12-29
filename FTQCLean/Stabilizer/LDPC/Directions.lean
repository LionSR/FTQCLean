/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.SparseColumns
import FTQCLean.Stabilizer.LDPC.LocalSyndrome

/-!
# Local families of Pauli directions

At most two distinct nonzero directions per site give independent vectors.
When their syndromes are sparse and have no short relations we can apply
the binary Moore bound.
-/

open Finset Module Submodule

namespace CheckWeight

variable {ι κ E : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

section Local

variable (site : E → ι) (axis : E → Letter)

private theorem support_sum (A : Finset E) :
    Symp.support (∑ e ∈ A, atSite (site e) (axis e)) ⊆ A.image site := by
  intro i hi
  by_contra hn
  refine (letter_ne_iff _ _).2 hi ?_
  rw [map_sum]
  exact sum_eq_zero fun e he => letter_atSite_of_ne
    (fun h => hn (mem_image.2 ⟨e, he, h.symm⟩)) _

omit [Fintype ι] in
/-- A nonempty sum of distinct local directions cannot vanish if we use at most two
nonzero directions per qubit. -/
private theorem independent_sum {A : Finset E}
    (hn : ∀ e, axis e ≠ 0)
    (hi : ∀ e f, site e = site f → axis e = axis f → e = f)
    (hc : ∀ i, (A.filter fun e => site e = i).card ≤ 2)
    (hz : ∑ e ∈ A, atSite (site e) (axis e) = 0) : A = ∅ := by
  classical
  by_contra! h
  obtain ⟨e, he⟩ := h
  let B := A.filter fun f => site f = site e
  have hB : B.Nonempty := ⟨e, mem_filter.2 ⟨he, rfl⟩⟩
  have hsum : ∑ f ∈ B, axis f = 0 := by
    have h₁ := congrArg (letter (site e)) hz
    rw [map_zero, map_sum] at h₁
    unfold B
    rw [← h₁, sum_filter]
    refine sum_congr rfl fun f _ => ?_
    by_cases hfe : site f = site e
    · rw [ite_eq_left hfe, hfe, letter_atSite]
    · rw [ite_eq_right hfe, letter_atSite_of_ne (Ne.symm hfe)]
  have hcard : B.card = 1 ∨ B.card = 2 := by
    have h₁ := card_pos.2 hB
    have h₂ : B.card ≤ 2 := hc _
    omega
  rcases hcard with h₁ | h₂
  · obtain ⟨f, hf⟩ := card_eq_one.1 h₁
    rw [hf, sum_singleton] at hsum
    exact hn f hsum
  · obtain ⟨f, g, hfg, hb⟩ := card_eq_two.1 h₂
    have hf : f ∈ B := by simp [hb]
    have hg : g ∈ B := by simp [hb]
    rw [hb, sum_insert (by simp [hfg]), sum_singleton] at hsum
    have heq : ∀ a b : Letter, a + b = 0 → a = b := by decide
    exact hfg (hi f g ((mem_filter.1 hf).2.trans (mem_filter.1 hg).2.symm) (heq _ _ hsum))

variable [Fintype E]

omit [Fintype ι] in
private theorem combination_eq (x : E → F2) :
    Fintype.linearCombination F2 (fun e => atSite (site e) (axis e)) x =
      ∑ e ∈ univ.filter (fun e => x e ≠ 0), atSite (site e) (axis e) := by
  rw [Fintype.linearCombination_apply, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : x e = 0
  · simp [h]
  · simp [F2.eq_one_of_ne_zero h]

omit [Fintype ι] [Fintype E] in
theorem independent_local [Finite E] (hn : ∀ e, axis e ≠ 0)
    (hi : ∀ e f, site e = site f → axis e = axis f → e = f)
    (hc : ∀ A : Finset E, ∀ i, (A.filter fun e => site e = i).card ≤ 2) :
    LinearIndependent F2 (fun e => atSite (site e) (axis e)) := by
  let := Fintype.ofFinite E
  refine Fintype.linearIndependent_iff.2 fun x hx => ?_
  have h : Fintype.linearCombination F2 (fun e => atSite (site e) (axis e)) x = 0 := hx
  rw [combination_eq] at h
  have hz := independent_sum site axis hn hi (hc _) h
  exact fun e => congrFun (hammingNorm_eq_zero.1 (card_eq_zero.2 hz) : x = 0) e

/-- A sparse syndrome count on an arbitrary family of independent local directions. -/
theorem local_card_le {g : κ → Symp ι F2} {q m : ℕ}
    (hn : ∀ e, axis e ≠ 0)
    (hi : ∀ e f, site e = site f → axis e = axis f → e = f)
    (hc : ∀ A : Finset E, ∀ i, (A.filter fun e => site e = i).card ≤ 2)
    (hw : ∀ e, hammingNorm (column g (site e) (axis e)) ≤ 2)
    (hd : ∀ A : Finset E, Symp.weight (∑ e ∈ A, atSite (site e) (axis e)) ≤ 2 * m + 1 →
      syndrome g (∑ e ∈ A, atSite (site e) (axis e)) = 0 →
        ∑ e ∈ A, atSite (site e) (axis e) = 0)
    (hm : q ^ m * (Fintype.card κ + 1) < (q + 1) ^ m) :
    q * Fintype.card E ≤ (q + 1) * (Fintype.card κ + 1) := by
  classical
  let f (e : E) := atSite (site e) (axis e)
  let H := (syndrome g).comp (Fintype.linearCombination F2 f)
  refine SparseColumns.card_le H ?_ ?_ hm
  · intro e
    have hs : H (Pi.single e 1) = column g (site e) (axis e) := by
      simp [H, Fintype.linearCombination_apply, Pi.single_apply, ite_smul, column, f]
    rw [hs]
    exact hw e
  · intro x hx hz
    let A := univ.filter fun e => x e ≠ 0
    change syndrome g (Fintype.linearCombination F2 (fun e => atSite (site e) (axis e)) x) = 0 at hz
    rw [combination_eq] at hz
    have ht : Symp.weight (∑ e ∈ A, atSite (site e) (axis e)) ≤ 2 * m + 1 :=
      (card_le_card (support_sum site axis A)).trans (card_image_le.trans hx)
    have hA := independent_sum site axis hn hi (hc A) (hd A ht hz)
    exact hammingNorm_eq_zero.1 (card_eq_zero.2 hA)

end Local

variable {g : κ → Symp ι F2} {G : Finset ι}

/-- Any nontrivial logical error supported on `G` has weight strictly larger than `l`. -/
def Protected (g : κ → Symp ι F2) (G : Finset ι) (l : ℕ) : Prop :=
  ∀ v, Symp.support v ⊆ G → Symp.weight v ≤ l → syndrome g v = 0 →
    v ∈ span F2 (Set.range g)

end CheckWeight
