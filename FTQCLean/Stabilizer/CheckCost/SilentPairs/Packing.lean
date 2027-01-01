/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.SilentPairs.Bound
import FTQCLean.Stabilizer.CheckCost.SilentPairs.Rank

/-!
# A second converse for densely occupied syndrome spaces

Fix the first site of a safe double. All nine label sums for
each safe partner occupy different syndromes outside the single
ball, even across partners. Otherwise adding two of the first
site's labels would exhibit a single versus double collision.
This elementary bound complements the entropy estimate and is
particularly effective near full occupancy.
-/

open Finset Function

namespace Symp.Checks

variable {ι κ α : Type*} {g : κ → Symp ι F2}

private def slot (g : κ → Symp ι F2) (w : (ι × ι) × (Fin 3 × Fin 3)) :=
  (w.1.1, columns g (w.1.1, w.2.1) + columns g (w.1.2, w.2.2))

variable [Fintype ι] [Fintype κ]

/-- Nine distinct unused syndromes per safe partner of a
fixed site. No commutation assumption is required. -/
theorem Separate.slots (hs : Separate g) {G : Finset (ι × ι)}
    (hn : ∀ p ∈ G, p.1 ≠ p.2)
    (hg : ∀ p ∈ G, ∀ a b r, columns g (p.1, a) + columns g (p.2, b) ≠ columns g r) :
    #G * 9 + Fintype.card ι * (3 * Fintype.card ι + 1) ≤
      Fintype.card ι * 2 ^ Fintype.card κ := by
  classical
  let E := G ×ˢ (univ : Finset (Fin 3 × Fin 3))
  have h : #E ≤ #((univ : Finset ι) ×ˢ (syndromes g)ᶜ) := by
    apply card_le_card_of_injOn (slot g)
    · rintro ⟨⟨i, j⟩, a, b⟩ he
      have hp := (mem_product.mp he).1
      refine mem_product.mpr ⟨mem_univ _, mem_compl.mpr ?_⟩
      intro hh
      rcases mem_insert.mp hh with hz | hx
      · exact hn _ hp (Prod.mk.inj (hs.2 (F2.vec_add_eq_zero_iff.mp hz))).1
      obtain ⟨r, _, hr⟩ := mem_image.mp hx
      exact hg _ hp _ _ r hr.symm
    rintro ⟨⟨i, j⟩, a, b⟩ he ⟨⟨k, l⟩, c, d⟩ _ hh
    obtain ⟨rfl, hh⟩ := Prod.mk.inj hh
    change columns g (i, a) + columns g (j, b) =
      columns g (i, c) + columns g (l, d) at hh
    by_cases ha : a = c
    · subst c
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hs.2 (add_left_cancel hh))
      rfl
    obtain ⟨e, he'⟩ := column_pair g i a c ha
    apply False.elim
    apply hg _ (mem_product.mp he).1 e b (l, d)
    change columns g (i, e) + columns g (j, b) = _
    rw [← he', add_right_comm, hh, add_right_comm, F2.vec_add_self, zero_add]
  have ht := card_compl_add_card (syndromes g)
  rw [hs.card, Fintype.card_fun, show Fintype.card F2 = 2 from ZMod.card _] at ht
  rw [← ht, mul_add _ #(syndromes g)ᶜ]
  exact Nat.add_le_add_right (by
    simpa only [E, card_product, card_univ, Fintype.card_prod, Fintype.card_fin,
      show 3 * 3 = 9 from rfl] using h) _

/-- Count both orientations of the marked supports. -/
theorem Separate.dense [DecidableEq α] (hs : Separate g)
    (f : ι ↪ α) {B : Finset (Finset α)} (hc : ∀ U ∈ B, #U = 2)
    (hb : ∀ p q r, columns g p + columns g q = columns g r →
      p.1 ≠ q.1 → {f p.1, f q.1} ∈ B) :
    12 * Fintype.card ι ^ 2 ≤ Fintype.card ι * (2 ^ Fintype.card κ + 8) + 18 * #B := by
  classical
  let D := (univ : Finset ι).offDiag
  let A := D.filter fun p => {f p.1, f p.2} ∈ B
  let G := D \ A
  have ha : #A ≤ #B * 2 := by
    rw [← oriented_card hc]
    apply card_le_card_of_injOn (fun p => (f p.1, f p.2))
    · intro p hp
      obtain ⟨he, hh⟩ := mem_filter.mp hp
      exact mem_biUnion.mpr ⟨_, hh, mem_offDiag.mpr
        ⟨by simp, by simp, f.injective.ne (mem_offDiag.mp he).2.2⟩⟩
    intro p _ q _ he
    exact Prod.ext (f.injective (Prod.mk.inj he).1) (f.injective (Prod.mk.inj he).2)
  have hn (p) (hp : p ∈ G) : p.1 ≠ p.2 := (mem_offDiag.mp (mem_sdiff.mp hp).1).2.2
  have hh := hs.slots hn (by
    intro p hp a b r he
    obtain ⟨he', ht⟩ := mem_sdiff.mp hp
    exact ht (mem_filter.mpr ⟨he', hb _ _ _ he (hn _ hp)⟩))
  have he : #G + #A = Fintype.card ι * Fintype.card ι - Fintype.card ι := by
    rw [show #G + #A = #D from card_sdiff_add_card_eq_card (filter_subset _ _)]
    simp [D, offDiag_card]
  have hi : Fintype.card ι * Fintype.card ι ≤ #G + #A + Fintype.card ι := by omega
  linarith only [hh, hi, ha]

end Symp.Checks

namespace StabCode

open Symp.Checks

variable {ι : Type*} [Fintype ι] {S : StabCode ι} {n r b : ℕ}

/-- Dense-regime bound for arbitrary stabilizers, including
degenerate ones. -/
theorem DistGE.silent_dense (hd : S.DistGE 3) :
    12 * S.numLogical ^ 2 ≤ S.numLogical * (2 ^ S.rank + 8) + 18 * #S.silentPairs := by
  classical
  obtain ⟨f, hf⟩ := S.exists_free_embedding
  obtain ⟨M, hm⟩ := S.exists_isBasis
  have hs := separate_iff.mpr (hm.isGeneratedBy.free_restriction hd f hf)
  simpa only [Fintype.card_fin] using hs.dense f silentPairs_card
    (collision_forced hd hm.isGeneratedBy f hf)

theorem silentRank_more_dense
    (h : n * (2 ^ r + 8) + 18 * b < 12 * (n - r) ^ 2) :
    r < silentRank n b := by
  by_contra! hr
  obtain ⟨S, hs, hd, hb⟩ := silentRank_iff.mp hr
  have he := S.rank_add_numLogical
  rw [Fintype.card_fin] at he
  apply h.not_ge
  refine (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left
    (show n - r ≤ S.numLogical by omega) 2)).trans (hd.silent_dense.trans ?_)
  exact Nat.add_le_add (Nat.mul_le_mul (by omega)
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hs) _)) (Nat.mul_le_mul_left _ hb)

end StabCode
