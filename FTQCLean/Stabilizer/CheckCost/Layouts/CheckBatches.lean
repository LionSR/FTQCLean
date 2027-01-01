/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.LatinSquare.ReadoutWork
import FTQCLean.Stabilizer.CheckCost.Corners.LocalCorners

/-!
# Batches of locally commuting checks

Assign a batch to each check. Within a batch, all checks commute
site by site. The number of time slots needed is bounded by the
larger of the two incidence degrees in the batch. Independent
blocks reuse the same slots, and basis extraction can only help.
-/

open Finset Symp.Checks.Corners

namespace Symp.Checks

variable {ι κ ρ τ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype τ]
  [DecidableEq ι] [DecidableEq ρ] {g : κ → Symp ι F2} {h : τ → Symp ρ F2}
  {c w v : ℕ}

/-- A certificate for measuring in `c` batches of `w` slots each. -/
def Batches (g : κ → Symp ι F2) (c w : ℕ) : Prop :=
  ∃ t : κ → Fin c, (∀ j, weight (g j) ≤ w) ∧
    (∀ i d, #(univ.filter fun j => t j = d ∧ i ∈ support (g j)) ≤ w) ∧
    ∀ i j k, t j = t k → cross g i j k = 0

theorem Batches.mono (hg : Batches g c w) (hv : w ≤ v) : Batches g c v := by
  obtain ⟨t, hj, hi, hc⟩ := hg
  exact ⟨t, fun j => (hj j).trans hv, fun i d => (hi i d).trans hv, hc⟩

/-- Pick a subset of the rows and freely relabel all sites. -/
theorem Batches.sublist (hg : Batches g c w) (p : ι ≃ ρ) (a : τ ↪ κ) :
    Batches (fun j => reindex p (g (a j))) c w := by
  classical
  obtain ⟨t, hj, hi, hc⟩ := hg
  refine ⟨t ∘ a, fun j => (weight_reindex _ _).le.trans (hj _), fun i d => ?_,
    fun i j k ht => hc (p.symm i) (a j) (a k) ht⟩
  apply le_trans _ (hi (p.symm i) d)
  apply card_le_card_of_injOn a _ a.injective.injOn
  intro j h
  simpa only [mem_coe, mem_filter, mem_univ, Function.comp_apply,
    mem_support, reindex_apply_inl, reindex_apply_inr] using h

/-- Parallel composition reuses all batch indices. -/
theorem Batches.block (hg : Batches g c w) (hh : Batches h c w) :
    Batches (StabCode.Work.blockRows g h) c w := by
  obtain ⟨t, ht, hi, hc⟩ := hg
  obtain ⟨u, hu, ha, hb⟩ := hh
  refine ⟨Sum.elim t u, ?_, ?_, ?_⟩
  · rintro (j | j)
    · simpa only [StabCode.Work.blockRows, Sum.elim_inl, weight_sumElim, weight_zero,
        add_zero] using ht j
    simpa only [StabCode.Work.blockRows, Sum.elim_inr, weight_sumElim, weight_zero,
      zero_add] using hu j
  · rintro (i | i) d
    · classical
      refine le_trans ?_ (hi i d)
      apply le_trans (card_le_card ?_) (card_image_le (f := Sum.inl (β := τ)))
      rintro (j | j) hj
      · refine mem_image.mpr ⟨j, ?_, rfl⟩
        simpa [StabCode.Work.blockRows, sumElim] using hj
      simp [StabCode.Work.blockRows, sumElim] at hj
    classical
    refine le_trans ?_ (ha i d)
    apply le_trans (card_le_card ?_) (card_image_le (f := Sum.inr (α := κ)))
    rintro (j | j) hj
    · simp [StabCode.Work.blockRows, sumElim] at hj
    refine mem_image.mpr ⟨j, ?_, rfl⟩
    simpa [StabCode.Work.blockRows, sumElim] using hj
  rintro (i | i) (j | j) (k | k) he
  · exact hc i j k he
  all_goals first
    | exact hb i j k he
    | simp [cross, StabCode.Work.blockRows, sumElim]

end Symp.Checks

open Symp Symp.Checks

namespace StabCode

/-- A working basis with a batch certificate. -/
def Batched (n k c w G : ℕ) : Prop :=
  ∃ (S : StabCode (Fin n)) (M : Fin S.rank → Pauli (Fin n)), S.IsBasis M ∧
    S.DistGE 3 ∧ k ≤ S.numLogical ∧ (∑ j, (M j).weight) ≤ G ∧
    Batches (fun j => (M j).toSymp) c w

namespace Batched

variable {n m k l G H c w v : ℕ}

theorem of_span {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {S : StabCode ι} {g : κ → Symp ι F2} (hn : Fintype.card ι = n)
    (hs : S.hat = Submodule.span F2 (Set.range g))
    (hd : S.DistGE 3) (hk : k ≤ S.numLogical)
    (hg : ∑ j, weight (g j) ≤ G) (hb : Batches g c w) : Batched n k c w G := by
  obtain ⟨T, M, hm, hd, hk, hg, p, a, ha⟩ := Work.numbered_basis hn hs hd hk hg
  refine ⟨T, M, hm, hd, hk, hg, ?_⟩
  simp only [ha]
  exact hb.sublist p a

theorem mono (h : Batched n k c w G) (hl : l ≤ k) (hv : w ≤ v) (hh : G ≤ H) :
    Batched n l c v H := by
  obtain ⟨S, M, hm, hd, hk, hg, hb⟩ := h
  exact ⟨S, M, hm, hd, hl.trans hk, hg.trans hh, hb.mono hv⟩

theorem add (h : Batched n k c w G) (h' : Batched m l c w H) :
    Batched (n + m) (k + l) c w (G + H) := by
  obtain ⟨S, M, hm, hd, hk, hg, hb⟩ := h
  obtain ⟨T, N, hu, he, hl, hh, ha⟩ := h'
  obtain ⟨hs, hp⟩ := Work.block_span hm.isGeneratedBy hu.isGeneratedBy hg hh
  exact of_span (by simp) hs (by simpa using distGE_directSum hd he)
    (by rw [numLogical_directSum]; omega) hp (hb.block ha)

theorem fixed (hc : 0 < c) (hw : 0 < w) : Batched 1 0 c w 1 := by
  let g := fun _ : Unit => (Symp.mk 0 1 : Symp Unit F2)
  have hg (i : Unit) : weight (g i) ≤ 1 := (card_le_univ _).trans_eq rfl
  refine of_span (S := zeroCode) (g := g) rfl ?_
    (distGE_zeroCode 3) (Nat.zero_le _) ?_ ?_
  · rw [zeroCode, hat_ofHat, zLine, show g = (fun _ : Unit => Symp.mk 0 1) from rfl,
      Set.range_const]
  · rw [Fintype.sum_unique]
    exact hg ()
  exact ⟨fun _ => ⟨0, hc⟩, fun i => (hg i).trans hw, fun _ _ =>
    (card_le_univ _).trans hw, fun _ _ _ _ => by simp [cross, g]⟩

theorem extend (h : Batched n k c w G) (hc : 0 < c) (hw : 0 < w) (m : ℕ) :
    Batched (n + m) k c w (G + m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih.add (fixed hc hw)

end Batched

end StabCode
