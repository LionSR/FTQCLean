/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.CriticalNeighborhoods
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.Neighborhoods
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.BendGraph

/-!
# Finite-rate lower bound for arbitrary binary hypergraph products

For a bounded-degree family whose two ingredient sizes are comparable
to the quantum distance, the leading term already lower-bounds the
exact robust loss through rates proportional to the inverse distance.
The constant depends on degree and geometry alone.
-/

open Finset Matrix CSSCode Edmonds

namespace HGP

variable {R I S J : Type}
variable [Fintype I] [Fintype J] [Fintype R] [Fintype S]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq S]
  {H : Matrix R I F2} {K : Matrix S J F2} {d t : ℕ} {p : ℝ}

private theorem table_near (H : Matrix R I F2) (K : Matrix S J F2) (t : ℕ)
    (i : LineIndex H K) (q) (hq : q ∈ (tables H K t i).sites) :
    (tables H K t i).sites ⊆ neighborhood H K q := by
  intro u hu
  rw [mem_neighborhood]
  rcases i with i | i | i | i <;>
    simp only [tables, Sum.elim_inl, Sum.elim_inr, Lines.mem_sites] at hq hu
  all_goals
    obtain ⟨a, rfl⟩ := hq
    obtain ⟨b, rfl⟩ := hu
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)

variable {X Y : Finset ((I × J) ⊕ (R × S))}

private theorem bend_near {A B U V : Type}
    [Fintype A] [Fintype B] [Fintype U] [Fintype V]
    [DecidableEq A] [DecidableEq B] [DecidableEq U]
    {L : Matrix A U F2} {M : Matrix B V F2}
    {e : ((U × V) ⊕ (A × B)) ≃ ((I × J) ⊕ (R × S))}
    (ht : 2 * t ≤ d + 1) (ha : Across X Y t)
    (h : BendIn L M d e (X ∪ Y))
    (he : ∀ x y, Touch L M x y → Touch H K (e x) (e y))
    (q) (hq : q ∈ X) : X ⊆ neighborhood H K q := by
  obtain ⟨D, hd⟩ := h
  obtain ⟨_, _, _, _, hp⟩ := D.partition ht ha.1.le ha.2.1.le (D.path_subset_iff.mpr hd)
  have shape (z) (hz : z ∈ X) :
      e (.inr (D.r, D.s)) = z ∨ ∃ i j, e (.inl (i, j)) = z ∧ L D.r i ≠ 0 := by
    have hh : z ∈ D.path e := hp.symm ▸ mem_union_left Y hz
    rcases D.mem_path.mp hh with h | ⟨j, h, _⟩ | ⟨j, h, _⟩
    · exact .inl h.symm
    · exact .inr ⟨D.a, j, h, (D.edge _).mpr (.inl rfl)⟩
    · exact .inr ⟨D.b, j, h, (D.edge _).mpr (.inr rfl)⟩
  intro u hu
  apply mem_neighborhood.mpr
  rcases shape q hq with rfl | ⟨i, j, rfl, hi⟩ <;>
    rcases shape u hu with rfl | ⟨k, l, rfl, hk⟩
  · exact he _ _ (.inl (.inl rfl))
  · exact he _ _ (.inl hk)
  · exact he _ _ (.inl hi)
  · exact he _ _ (.inl (.inr ⟨D.r, hi, hk, D.two⟩))

theorem critical_near (hd : (hgp H K).toStabCode.DistGE d) (ht : 2 * t ≤ d + 1)
    (h : X ∈ cover (bendGraph (hgp H K).toStabCode t)) (q) (hq : q ∈ X) :
    X ⊆ neighborhood H K q := by
  obtain ⟨f, hf, hx⟩ := mem_cover.mp h
  obtain ⟨Y, rfl⟩ := Sym2.mem_iff_exists.mp hx
  obtain ⟨ha, hb⟩ := (edge_iff hd ht).mp hf
  rcases hb with (h | h) | (h | h)
  · exact bend_near ht ha h (fun _ _ he => he) q hq
  · exact bend_near ht ha h (fun _ _ he => he.exchange.swap) q hq
  · exact bend_near ht ha h (fun _ _ he => he.swap) q hq
  · exact bend_near ht ha h (fun _ _ he => he.exchange) q hq

/-- **Polynomial-rate validity of the leading lower bound.** The
factor size bound `L` can be the larger of the two sums of the
numbers of rows and of columns. -/
theorem finite_lower {L Δ : ℕ} (hd : (hgp H K).toStabCode.DistGE d)
    (ht : 2 * t ≤ d + 1) (ht₀ : 3 ≤ t)
    (hi : Fintype.card I + Fintype.card J ≤ L) (hr : Fintype.card R + Fintype.card S ≤ L)
    (hh : H.ColWeightLe Δ) (hk : K.ColWeightLe Δ) (hH : H.RowWeightLe Δ) (hK : K.RowWeightLe Δ)
    (hp : 0 ≤ p) (hN : (((1 + 2 * Δ) * L : ℕ) : ℝ) * p ≤ 1)
    (hnp : Fintype.card ((I × J) ⊕ (R × S)) * p ≤ ((t - 1 : ℕ) : ℝ)) :
    p ^ t * (hgp H K).toStabCode.leadingRisk t ≤ (hgp H K).toStabCode.localRisk p := by
  refine lower_of_neighborhoods hd ht ht₀ hp hnp (neighborhood H K) ?_
    (table_near H K t) (fun _ h => critical_near hd ht h)
  exact fun a => (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_neighborhood hi hr hh hk hH hK a)) hp).trans hN

end HGP
