/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.MaskPath

/-!
# From jointly operated rows back to numbered branches
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem operated_path (z : Rows G J A B) (h : J → Bool) (d : z.Noise h) :
    ∀ j, (z.operate h d).op j ∈ z.net.path h := by
  induction z with
  | last u ht => exact fun j => joint_tick u ht h d j.1 j.2
  | cons u ht z ih =>
    exact fun j => serial_mem (ih d.2 j.1) (joint_tick u ht h d.1 j.2.1 j.2.2)

theorem ledger_count [DecidableEq J] (z : Rows G J A B) (hn : z.net.events.Nodup)
    (F : Finset z.net.Live) : z.net.fired (z.flags F) = F.card := by
  have he : (z.net.events.filter (z.flags F)).toFinset = F.map z.ledger := by
    ext j
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨fun a => of_decide_eq_true a.2, fun a => ⟨?_, decide_eq_true a⟩⟩
    obtain ⟨x, _, rfl⟩ := mem_map.mp a
    exact List.mem_toFinset.mp x.property
  unfold Net.fired
  rw [← List.toFinset_card_of_nodup (hn.filter _), he, card_map]

def histories (u : Script G A B) (n : ℕ) : Space Q B A :=
  Submodule.span ℂ {M | Branch u n M}

theorem operated_branch (u : Script G A B) (ht : u.Timed) :
    let z := schedule u ht
    ∀ (F : Finset z.net.Live) (d : z.Fault F) (i : (z.operate (z.flags F) d).Index),
    (z.operate (z.flags F) d).op i ∈ histories u F.card := by
  intro z F d i
  let v := Script.place u le_rfl
  have e : Reorders v z.net := Net.timeline_spec _ _
  let h := z.flags F
  have hk := operated_path z h d i
  rw [Net.path_eq_span_histories _ _ (schedule_once u ht)] at hk
  refine Submodule.span_induction (p := fun M _ => M ∈ histories u F.card)
    ?_ (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _)
    (fun _ _ _ => Submodule.smul_mem _ _) hk
  rintro _ ⟨N, j, rfl⟩
  have he := e.run (switch h N)
  rw [switch_run, switch_run] at he
  refine channel_span he (fun a => Submodule.subset_span ?_) j
  have hlen : v.fired h = F.card :=
    (e.events.filter h).length_eq.trans (ledger_count z (schedule_once u ht) F)
  have ha := v.run_branch h N a
  rw [hlen, show v.forget = u from Script.place_forget _ _] at ha
  exact ha

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
