/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.ColumnBank

/-!
# The outgoing support of a bank of one-block corrections

A single joint mark lies in at most one arm. A quiet correction
restores its input exactly on code, up to the scalar of the record.
All other arms therefore cost zero outgoing columns.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {S : Ports} {G : Alphabet Q} {m ℓ : ℕ} {c : Coding Q S}

def Leaves (c : Coding Q S) (u : Stage G m S A A) (h : Fin m → Bool) (n : ℕ) :=
  ∀ d i, blocks ((u.run h d).op i) * cleanBank c.encode A ∈ columnErrors c.encode A n

theorem clean_columns {T : Act (words S Q) A A}
    (ht : T ∈ onBlocks (Reset c.cut c.encode) A) :
    T * cleanBank c.encode A ∈ columnErrors c.encode A 0 := by
  let W := columnErrors c.encode A 0
  let L := cleanBank c.encode A
  refine Submodule.span_induction (p := fun M _ => M * L ∈ W) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨R, hr, rfl⟩
    choose a ha using fun i => (hr i).2 _ c.writes
    have he : bank R * L = (∏ i, a i) • L := by
      unfold L cleanBank
      rw [bank_mul, funext ha]
      ext x y
      simp only [bank, Matrix.piKron_apply, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib]
    rw [he]
    exact W.smul_mem _ (cleanBank_mem _ _ _)
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.add_mul]
    exact W.add_mem hm hn
  · intro a M _ hm
    rw [Matrix.smul_mul]
    exact W.smul_mem a hm

theorem Repair.zero {u : Stage G m S A A} {h : Fin m → Bool}
    (hu : Repair c u) (hh : u.Clear h) : Leaves c u h 0 := by
  intro d i
  have hi := blocks_mem (u.run_mem h d i)
  rw [u.path_clear hh] at hi
  exact clean_columns (hu.quiet hi)

theorem Repair.one_column_set {u : Stage G m S one one}
    (hu : Repair c u) (hc : SiteCode c ℓ) (h : Fin m → Bool) (ht : tally h ≤ 1) :
    Leaves c u h ℓ := by
  intro d i
  let W := columnErrors c.encode one ℓ
  let L := cleanBank c.encode one
  refine Submodule.span_induction (p := fun M _ => M * L ∈ W) ?_ ?_ ?_ ?_
    (hu.noisy h ht (blocks_mem (u.run_mem h d i)))
  · rintro _ ⟨R, hr, rfl⟩
    unfold L cleanBank
    rw [bank_mul]
    exact one_errors ((hc _).mp (hr () _ c.writes))
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.add_mul]
    exact W.add_mem hm hn
  · intro a M _ hm
    rw [Matrix.smul_mul]
    exact W.smul_mem a hm

theorem Leaves.pair {u : Stage G m S A A} {v : Stage G m S B B}
    {h : Fin m → Bool} {a b : ℕ} (hu : Leaves c u h a) (hv : Leaves c v h b) :
    Leaves c (pairStages u v) h (a + b) := by
  intro d i
  have hh := combine_errors (hu d i.1) (hv d i.2)
  rw [← beside_mul] at hh
  unfold cleanBank at hh
  rw [beside_bank] at hh
  have he : (Sum.elim (fun _ : A => c.encode) (fun _ : B => c.encode)) =
      fun _ => c.encode := by funext j; cases j <;> rfl
  rw [he] at hh
  exact hh

theorem Leaves.move {u : Stage G m S A A}
    {h : Fin m → Bool} (e : B ≃ A) (hu : Leaves c u h ℓ) :
    Leaves c (moveStage e u) h ℓ := by
  intro d i
  have hh := move_errors e (hu d i)
  unfold cleanBank at hh
  rw [← rename_mul e e e, rename_bank] at hh
  exact hh

end

end FTQCLean.AharonovBenOr.LevelReduction
