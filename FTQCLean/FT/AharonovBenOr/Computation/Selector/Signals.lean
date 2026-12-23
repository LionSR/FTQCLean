/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Names

/-!
# Incident flags certify both the stored control and its final use
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

variable (z : Relay x t) (S : Ports) (J : Type) [DecidableEq J]
    {F : Finset (Names z S J)} {h : Names z S J → Bool}

open Classical in
def alarm (F : Finset (Names z S J)) (i : S) :=
  decide (z.alarm (Stored.cut (row z S J i) F))

theorem memory_clear (i : S) (hi : alarm z S J F i = false) :
    i ∉ z.flags S (Stored.cut (cell z S J) F) := by
  classical
  have he := (z.clear (of_decide_eq_false hi)).1
  rw [row_left] at he
  exact mt (z.flag _ _ _).mp he

theorem tip_clear (hd : Hits F h) (i : S) (hi : alarm z S J F i = false) :
    h (tip z S J (i, ())) = false := by
  classical
  exact Bool.eq_false_iff.mpr fun hj =>
    (z.clear (of_decide_eq_false hi)).2 ((row_right z S J F i).mpr (hd _ hj))

variable [Nonempty S]

theorem stored (hd : Hits F h) (G : Alphabet Q) (b : Wire S Q) :
    Signal (z.coding S b) b (alarm z S J F) ((wireIn z S J G).path h) := by
  rw [wireIn, Net.path_index, stored_path]
  have hc : Hits (Stored.cut (cell z S J) F) (h ∘ cell z S J) :=
    fun j hj => mem_filter.mpr ⟨mem_univ _, hd _ hj⟩
  intro M hm c he i hi
  exact z.delivers S b hc hm he i (memory_clear z S J i hi)

theorem switch (hd : Hits F h) (G : Alphabet Q) (b : Wire S Q) :
    Acts x b (alarm z S J F) ((wireOut z S J G).path h) := by
  rw [wireOut, Net.path_index]
  refine acts_of_bunch ?_ ((spread (picker G x) S).paths (h ∘ tip z S J))
  intro i hi
  change (picker G x).path (fun j => h (tip z S J (i, j))) ≤ _
  erw [picker, Net.path, ite_eq_right (Bool.eq_false_iff.mp (tip_clear z S J hd i hi))]
  exact le_rfl

theorem board_full (hd : Hits F h) (b : Wire S Q) (u : Net G J C (grid Q S))
    (k : J → Bool) (hc : ∀ i, k i = false → Sum.inl i ∉ F)
    (hp : ∀ i, u.struck k i = false → alarm z S J F i.2 = false) :
    (board z S J u).full ((menu G x).intact _) h ≤
      ((selected x b u).full (G.intact J) k).comap (cascade (atWords C (z.coding S b)
        (z.coding S b))) := by
  refine junction_full (stored z S J hd G b) (switch z S J hd G b) hp ?_
  rw [Net.full_index (embed x u) (left z S J) h (h ∘ left z S J) (fun _ _ => rfl),
    embed_full]
  exact Net.full_widen (fun i hi => Bool.eq_false_iff.mpr fun hj => hc i hi (hd _ hj))
    (fun _ _ _ => rfl) _

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
