/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Banked
import FTQCLean.FT.AharonovBenOr.Network.Induction.ColumnSpread

/-!
# Protected transversal gates with a charged primitive in every column

A mark in the last gate leaves both earlier passes clean. A mark
in the immediately preceding recovery leaves all gates clean.
Disjointness follows from the actual event lists. The additional
leading pass handles arbitrary incoming blocks.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {S : Ports} {G : Alphabet Q} {m ℓ : ℕ} {c : Coding Q S}
    {j : S ↪ Fin m} {L : S → Act Q B A} {V : Act Q B A} {U : Space Q B A}
    {u : Stage G m S A B}

namespace Transverse

def marked (j : S ↪ Fin m) (h : Fin m → Bool) : Finset S :=
  univ.filter fun i => h (j i) = true

theorem mark_count (j : S ↪ Fin m) (h : Fin m → Bool) :
    (marked j h).card ≤ tally h := by
  rw [← Finset.card_map j, tally_eq_filter_card]
  refine card_le_card ?_
  intro i hi
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩

theorem quiet (hu : Transverse j L u) (h : Fin m → Bool) (he : u.Clear h)
    (d : Hardware G (Fin m)) (i : (u.run h d).Index) :
    (u.run h d).op i = weave L := by
  obtain ⟨M, hm, he'⟩ := hu.matrices h d i
  have heq : M = L := funext fun s => hm s (he _ ((hu.used _).mpr ⟨s, rfl⟩))
  rwa [heq] at he'

theorem ideal (hu : Transverse j L u) (h : Encodes c L V) (hv : V ∈ U) :
    Stage.spread c u (fun _ => false) U := by
  intro d i
  rw [hu.quiet _ (fun _ _ => rfl)]
  exact Submodule.subset_span ⟨_, _, fun _ => c.writes, hv, h.clean⟩

theorem rectangle (hu : Transverse j L u) (h : Encodes c L V) (hv : V ∈ U)
    (hc : SiteCode c ℓ) (hℓ : 1 ≤ ℓ) {y : Stage G m S A A}
    (hy : Banked c y) (hd : (y.events ++ u.events).Nodup)
    (a : Fin m → Bool) (ht : tally a ≤ 1) :
    Stage.spread c (y.thenDo u) a U := by
  intro d i
  change blocks ((u.run a d).op i.1 * (y.run a d).op i.2) * cleanBank c.encode A ∈ _
  rw [blocks_mul, Matrix.mul_assoc]
  rcases Net.one_window_clear y u hd a ht with he | he
  · obtain ⟨M, hm, heq⟩ := hu.matrices a d i.1
    rw [heq]
    refine h.spread hc hv M (s := marked j a) ?_ ?_ (hy.repair.zero he d i.2)
    · intro k hk
      exact hm k (Bool.eq_false_iff.mpr fun h => hk (mem_filter.mpr ⟨mem_univ _, h⟩))
    exact (mark_count j a).trans (ht.trans hℓ)
  rw [hu.quiet _ he]
  exact h.spread hc hv L (s := ∅) (fun _ _ => rfl) (by simp)
    (hy.columns hc (List.nodup_append.mp hd).1 a ht d i.2)

theorem procedure (hu : Transverse j L u) (h : Encodes c L V) (hv : V ∈ U)
    (hc : SiteCode c ℓ) (hℓ : 1 ≤ ℓ) {x y : Stage G m S A A}
    (hx : Repair c x) (hy : Banked c y) (hd : (y.events ++ u.events).Nodup) :
    Procedure c U (x.thenDo (y.thenDo u)) :=
  .of_repaired hx hy.repair hd (hu.ideal h hv) (hu.rectangle h hv hc hℓ hy hd)

end Transverse

end

end FTQCLean.AharonovBenOr.LevelReduction
