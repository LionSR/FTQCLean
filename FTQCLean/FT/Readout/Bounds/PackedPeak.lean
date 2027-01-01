/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.PackedPrice
import FTQCLean.FT.Readout.Bounds.LayerCost

/-!
# The price of a heavily loaded site

Even unlimited width cannot remove all delay from a doubling tree.
A full layer of binary syndromes forces a site touched by many basis
rows. When those checks are individually heavy, every one of them
must make many copies, delaying *all* interactions at that site.
This converse uses the actual tree in `Plan`.
-/

open Finset StabCode Symp.Checks

namespace PauliReadout

variable {n r d w T A G q : ℕ} {M : Fin r → Pauli (Fin n)} {S : StabCode (Fin n)}

/-- The row degree dominates the weight of every syndrome at
the site. -/
theorem norm_le_rows (M : Fin r → Pauli (Fin n)) (u : Fin n × Fin 3) :
    hammingNorm (columns (fun j => (M j).toSymp) u) ≤ #(rows M u.1) := by
  refine card_le_card fun j hj => mem_rows.mpr ?_
  have he := (mem_filter.mp hj).2
  by_contra hn
  simp only [GenPauli.mem_support, not_or, not_not] at hn
  rcases u with ⟨i, t⟩
  fin_cases t <;> simp [columns, triple, GenPauli.toSymp, hn] at he

/-- If there are fewer holes than labels of weight `d`, at least
one data qubit must be touched by `d` distinct checks. -/
theorem degree_of_layer (hs : Separate (fun j => (M j).toSymp)) (hd : 0 < d)
    (hl : 2 ^ r < 3 * n + 1 + r.choose d) : ∃ i, d ≤ #(rows M i) := by
  classical
  let g := fun j => (M j).toSymp
  let A := univ.filter fun x : Fin r → F2 => hammingNorm x = d
  have hc : #A = r.choose d := by simp [A, card_hammingNorm_eq, F2, ZMod.card]
  obtain ⟨x, hx, hu⟩ : ∃ x ∈ A, x ∈ syndromes g := by
    by_contra! ha
    have he := card_le_card (show A ⊆ (syndromes g)ᶜ from
      fun x hx => mem_compl.mpr (ha x hx))
    rw [hc, card_compl, show #(syndromes g) = _ from hs.card, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, ZMod.card] at he
    have hv := card_le_univ (syndromes g)
    rw [show #(syndromes g) = _ from hs.card, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ZMod.card] at hv
    omega
  have hh := (mem_filter.mp hx).2
  rcases mem_insert.mp hu with rfl | hu
  · rw [hammingNorm_zero] at hh
    omega
  obtain ⟨u, _, rfl⟩ := mem_image.mp hu
  exact ⟨u.1, hh.ge.trans (norm_le_rows M u)⟩

/-- Exact row peak and an interval for the site peak. At perfect
lengths one can take `d=r`, giving equality in both. -/
theorem packed_peaks (h : PackedWeight n r w) (hd : 0 < d)
    (hl : 2 ^ r < 3 * n + 1 + r.choose d) :
    leastWeight n (n - r) = w ∧ d ≤ leastDegree n (n - r) ∧ leastDegree n (n - r) ≤ r := by
  obtain ⟨S, N, hm, he, hk, hw⟩ := h.exists_basis
  have ht : Caps n (n - r) r w :=
    ⟨r, S, N, hm.isGeneratedBy, he, hk,
      fun i => (card_le_univ _).trans (by simp), fun j => (hw j).le⟩
  obtain ⟨⟨_, m, S', M', hm', he', hk', _, hw'⟩, hu⟩ := ht.weight
  obtain ⟨e, hb, _⟩ := hm'.exists_basis_embedding
  have hr := h.rank_eq he' hk'
  have hj : 0 < S'.rank := by rw [hr]; have := h.rank_ge; omega
  refine ⟨hu.antisymm ((h.row he' hk' hb ⟨0, hj⟩).trans (hw' _)), ?_, ht.degree.2⟩
  obtain ⟨_, m, S', M', hm', he', hk', hi, _⟩ := ht.degree.1
  obtain ⟨e, hb, _⟩ := hm'.exists_basis_embedding
  have hr := h.rank_eq he' hk'
  obtain ⟨i, hh⟩ := degree_of_layer (hb.isGeneratedBy.separate he' (h.pure he' hk')) hd
    (by rwa [hr])
  refine hh.trans (le_trans ?_ (hi i))
  exact card_le_card_of_injOn e (fun _ hj => mem_rows.mpr ((mem_rows (M := M' ∘ e)).mp hj))
    e.injective.injOn

/-- No port can be free earlier than `q` if the group grows
past `2^q`. This conclusion is specific to the doubling tree. -/
theorem Schedule.DuringTree.after {a : Fin r → ℕ} {s : Schedule M a T}
    (hs : s.DuringTree) {j : Fin r} {i : Fin n} (hi : i ∈ (M j).support)
    (ha : 2 ^ q < a j) : q ≤ (s.tick (j, i)).val := by
  by_contra! hh
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  have hl := card_pos.mpr ⟨_, hs j i hi⟩
  rw [card_available, slots, Nat.sub_eq_zero_of_le (hp.trans ha.le)] at hl
  omega

/-- The degree of a single site after the forced initial delay. -/
theorem Schedule.late_degree {a : Fin r → ℕ} (s : Schedule M a T)
    {i : Fin n} (hh : ∀ j ∈ rows M i, q ≤ (s.tick (j, i)).val) :
    #(rows M i) ≤ T - q := by
  let f := fun j => (s.tick (j, i)).val - q
  refine le_trans (b := #(range (T - q))) (card_le_card_of_injOn f ?_ ?_) (card_range _).le
  · intro j hj
    have := hh j hj
    exact mem_range.mpr (by unfold f; omega)
  intro j hj k hk he
  have := hh j hj
  have := hh k hk
  unfold f at he
  exact s.data i hj hk (show s.tick (j, i) = s.tick (k, i) from Fin.ext (by omega))

/-- **Unlimited width converse.** A rate near saturation forces
the slowest data site to wait for the growth of every incident row.
The depth lower bound adds the two costs. -/
theorem Direct.packed_delay (hx : Direct n (n - r) A G T) (h : PackedWeight n r w)
    (hd : 2 ≤ d) (hl : 2 ^ r < 3 * n + 1 + r.choose d)
    (hw : (d - 1) * 2 ^ q < w) : q + d ≤ T := by
  by_contra! ht
  obtain ⟨P, hk, _, _, hp⟩ := hx
  have he := h.rank_eq P.distance hk
  obtain ⟨e, hb, _⟩ := P.generates.exists_basis_embedding
  obtain ⟨i, hh⟩ := degree_of_layer (hb.isGeneratedBy.separate P.distance (h.pure P.distance hk))
    (show 0 < d by omega) (by rwa [he])
  have hc : Requires w (2 ^ q + 1) T := by
    right
    refine ⟨q, lt_of_le_of_lt ?_ hw⟩
    rw [Nat.add_sub_cancel, ← one_add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have ht' : 0 + P.t ≤ T := by simpa using (Nat.le_add_right P.t P.b).trans hp
  have hh' := hh.trans ((P.data.restrict e).late_degree (q := q) (by
    intro j hj
    have ha := hc.le P.during.pipelined ht' (P.positive (e j)) (h.row P.distance hk hb j)
    exact P.during.after ((mem_rows (M := P.M ∘ e)).mp hj) ha))
  omega

end PauliReadout
