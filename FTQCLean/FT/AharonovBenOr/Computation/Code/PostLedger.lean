/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Post.Branches
import FTQCLean.FT.AharonovBenOr.Computation.Code.Spread

/-!
# Every branch with n faults arises in the span of physical runs

The same n live slots are marked throughout the expansion. A change
of Kraus presentation or parenthesization introduces no extra charge.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C D E F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem marks_ledger [DecidableEq J] (u : Rows G J A B) (hn : u.net.events.Nodup)
    (h : J → Bool) : ∃ F : Finset u.net.Live, F.card = u.net.fired h ∧
      ∀ j ∈ u.net.events, u.flags F j = h j := by
  let F : Finset u.net.Live := univ.filter (fun x => h x.val = true)
  have he : F.map u.ledger = (u.net.events.filter h).toFinset := by
    ext j
    rw [mem_map, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨List.mem_toFinset.mp x.property, (mem_filter.mp hx).2⟩
    rintro ⟨hj, hh⟩
    exact ⟨⟨j, List.mem_toFinset.mpr hj⟩, mem_filter.mpr ⟨mem_univ _, hh⟩, rfl⟩
  refine ⟨F, ?_, fun j hj => ?_⟩
  · rw [← card_map (f := u.ledger), he, List.toFinset_card_of_nodup (hn.filter h)]
    rfl
  simp [Rows.flags, he, hj]

theorem scheduled_branch {u : Script G A B} (ht : u.Timed)
    {M : Act Q B A} (h : Branch u n M) :
    let z := schedule u ht
    ∃ F : Finset z.net.Live, F.card = n ∧ M ∈ Submodule.span ℂ (played z (z.flags F)) := by
  let z := schedule u ht
  let v := Script.place u le_rfl
  have hv : v.forget = u := Script.place_forget _ _
  have ho : v.events.Nodup := Script.place_once _ _
  have e : Reorders v z.net := Net.timeline_spec _ _
  obtain ⟨a, ha, hm⟩ := branch_marks v ho (show Branch v.forget n M by rwa [hv])
  obtain ⟨F, hf, he⟩ := marks_ledger z (schedule_once u ht) a
  have hlen : v.fired a = z.net.fired a := (e.events.filter a).length_eq
  refine ⟨F, hf.trans (hlen.symm.trans ha), played_spans z _ ?_⟩
  rw [path_agrees z.net he]
  exact clock_path a e ho hm

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
