/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.CheckBudget.Supports
import FTQCLean.Stabilizer.CheckCost.SilentPairs

/-!
# Exact silent failures of bounded-distance decoding with a flag

A decoder must correct through weight `t` and may flag on all
other syndromes. Every detector has to let certain errors pass
silently. One decoder attains this lower bound simultaneously
for every support and labeling, even for a degenerate code with
redundant generators. A flag only reports failure. This does
not assume a free retry or a method to restore the input state.
-/

open Finset Symp

namespace StabCode.Memory

/-- A non-answer raises a flag. -/
abbrev Detector (ι κ : Type*) := (κ → F2) → Option (Symp ι F2)

variable {ι κ : Type*} [Fintype ι] {S : StabCode ι} {M : κ → Pauli ι}
  {q : Detector ι κ} {t u d : ℕ} {a b : Symp ι F2} {U V : Finset ι}

/-- On the mandatory ball a flag is also a failure. -/
def Accepts (S : StabCode ι) (M : κ → Pauli ι) (t : ℕ) (q : Detector ι κ) : Prop :=
  ∀ a, weight a ≤ t → ∃ c, q (sympSyndrome M a) = some c ∧ a - c ∈ S.hat

/-- Wrong correction with no flag for this particular Pauli. -/
def Silent (S : StabCode ι) (M : κ → Pauli ι) (q : Detector ι κ) (a : Symp ι F2) : Prop :=
  ∃ c, q (sympSyndrome M a) = some c ∧ a - c ∉ S.hat

/-- Some adversarial labeling on a subset of `U` can go wrong silently. -/
def SilentOn (S : StabCode ι) (M : κ → Pauli ι) (q : Detector ι κ) (U : Finset ι) : Prop :=
  ∃ a, a.support ⊆ U ∧ Silent S M q a

/-- A support capable of mimicking a mandatory correction. -/
def Forced (S : StabCode ι) (t : ℕ) (U : Finset ι) : Prop :=
  ∃ a b, a.support ⊆ U ∧ weight b ≤ t ∧ S.Confused a b

theorem Forced.mono (h : Forced S t U) (hs : U ⊆ V) : Forced S t V := by
  obtain ⟨a, b, ha, hb, hc⟩ := h
  exact ⟨a, b, ha.trans hs, hb, hc⟩

theorem Forced.size (h : Forced S t U) (hd : S.DistGE d) : d ≤ #U + t := by
  obtain ⟨a, b, ha, hb, hc⟩ := h
  exact (hc.cost hd).trans (Nat.add_le_add (card_le_card ha) hb)

theorem forced_pair_iff (hd : S.DistGE 3) (hu : #U = 2) :
    Forced S 1 U ↔ U ∈ S.silentPairs := by
  constructor
  · rintro ⟨a, b, ha, hb, hc⟩
    exact hc.pair hd ha hu hb
  intro h
  obtain ⟨a, b, ha, hb, hc⟩ := (mem_silentPairs.mp h).2
  exact ⟨a, b, ha.le, hb, hc⟩

theorem forced_iff [DecidableEq ι] :
    Forced S t U ↔ ∃ V, #V ≤ t ∧ ¬S.CorrectsErasure (U ∪ V) := by
  constructor
  · rintro ⟨a, b, ha, hb, hv, hn⟩
    refine ⟨b.support, hb, fun he => hn (correctsErasure_iff_symp.mp he
      ⟨hv, mem_supported_iff.mpr (coe_subset.mpr ?_)⟩)⟩
    rw [sub_eq_add_neg]
    exact (support_add_subset _ _).trans (union_subset_union ha (support_neg b).le)
  rintro ⟨V, hv, hn⟩
  rw [correctsErasure_iff_symp] at hn
  by_contra he
  apply hn
  intro v hm
  obtain ⟨a, b, ha, hb, rfl⟩ := split_union (U := U) (V := V)
    (coe_subset.mp (mem_supported_iff.mp hm.2))
  exact by_contra fun h => he ⟨a, b, ha, (card_le_card hb).trans hv, hm.1, h⟩

theorem no_forced_iff :
    (∀ U : Finset ι, #U ≤ u → ¬Forced S t U) ↔ S.DistGE (u + t + 1) := by
  classical
  refine ⟨fun h => distGE_iff_symp.mpr ?_, fun hd _ hu hf => ?_⟩
  · intro v hv hw
    obtain ⟨U, hu, hc⟩ := exists_subset_card_eq (s := v.support) (min_le_right u _)
    have he := mt (forced_iff (t := t) (U := U)).mpr (h _ (hc.trans_le (min_le_left _ _)))
    have ha : S.CorrectsErasure (U ∪ (v.support \ U)) := by
      apply of_not_not
      intro hn
      refine he ⟨_, ?_, hn⟩
      rw [card_sdiff_of_subset hu, hc]
      change #v.support < _ at hw
      omega
    rw [union_sdiff_of_subset hu] at ha
    exact correctsErasure_iff_symp.mp ha ⟨hv, mem_supported_iff.mpr Set.Subset.rfl⟩
  have := hf.size hd
  omega

theorem Accepts.not_silent (hq : Accepts S M t q) (hw : weight a ≤ t) :
    ¬Silent S M q a := by
  obtain ⟨c, hc, he⟩ := hq _ hw
  rintro ⟨b, hb, hn⟩
  obtain rfl := Option.some.inj (hb.symm.trans hc)
  exact hn he

theorem Accepts.silent (hq : Accepts S M t q) (hm : S.IsGeneratedBy M)
    (hb : weight b ≤ t) (h : S.Confused a b) : Silent S M q a := by
  obtain ⟨c, hc, he⟩ := hq _ hb
  refine ⟨c, by rw [(hm.sympSyndrome_eq_iff _ _).mpr h.1, hc], fun h' => ?_⟩
  exact h.2 (by simpa only [sub_sub_sub_cancel_right] using S.hat.sub_mem h' he)

theorem Accepts.forced (hq : Accepts S M t q) (hm : S.IsGeneratedBy M)
    (h : Forced S t U) : SilentOn S M q U := by
  obtain ⟨a, b, ha, hb, hc⟩ := h
  exact ⟨a, ha, hq.silent hm hb hc⟩

theorem Accepts.distance (hq : Accepts S M t q) (hm : S.IsGeneratedBy M) :
    S.DistGE (2 * t + 1) := by
  rw [two_mul, ← no_forced_iff]
  intro U hu hf
  obtain ⟨a, ha, he⟩ := hq.forced hm hf
  exact hq.not_silent ((card_le_card ha).trans hu) he

/-- Correct only when a small error accounts for the syndrome.
This single decoder minimizes silent failure pointwise. -/
theorem detector (hm : S.IsGeneratedBy M) (hd : S.DistGE (2 * t + 1)) :
    ∃ q, Accepts S M t q ∧
      (∀ a, Silent S M q a ↔ ∃ b, weight b ≤ t ∧ S.Confused a b) ∧
      (∀ a, q (sympSyndrome M a) = none ↔
        ¬∃ b, weight b ≤ t ∧ sympSyndrome M b = sympSyndrome M a) := by
  classical
  let F (s) (b : Symp ι F2) := weight b ≤ t ∧ sympSyndrome M b = s
  let q : Detector ι κ := fun s => if h : ∃ b, F s b then some h.choose else none
  have spec {s c} (h : q s = some c) : F s c := by
    unfold q at h
    split at h
    · rename_i hh
      obtain rfl := Option.some.inj h
      exact hh.choose_spec
    contradiction
  have ha : Accepts S M t q := by
    intro a hw
    have he : ∃ b, F (sympSyndrome M a) b := ⟨a, hw, rfl⟩
    refine ⟨he.choose, dite_eq_left he, ?_⟩
    by_contra hn
    have hh : S.Confused a he.choose :=
      ⟨(hm.sympSyndrome_eq_iff _ _).mp he.choose_spec.2.symm, hn⟩
    have := hh.cost hd
    have := he.choose_spec.1
    omega
  refine ⟨q, ha, fun a => ⟨?_, ?_⟩, fun a => ?_⟩
  · rintro ⟨c, hc, hn⟩
    exact ⟨c, (spec hc).1, (hm.sympSyndrome_eq_iff _ _).mp (spec hc).2.symm, hn⟩
  · rintro ⟨b, hb, hc⟩
    exact ha.silent hm hb hc
  simp [q, F]

/-- Optimality formulated on supports, the sample space of
local-stochastic noise. The same decoder works for all laws. -/
theorem optimal_detector (hm : S.IsGeneratedBy M) (hd : S.DistGE (2 * t + 1)) :
    ∃ q, Accepts S M t q ∧ ∀ U, SilentOn S M q U ↔ Forced S t U := by
  obtain ⟨q, ha, hs, _⟩ := detector hm hd
  refine ⟨q, ha, fun U => ⟨?_, ha.forced hm⟩⟩
  rintro ⟨a, hh, he⟩
  obtain ⟨b, hb, hc⟩ := (hs _).mp he
  exact ⟨a, b, hh, hb, hc⟩

/-- Exact budget criterion for the number of double-error
supports on which a silent error is possible. -/
theorem silent_budget_iff (hm : S.IsGeneratedBy M) {B : ℕ} :
    (∃ q H, Accepts S M 1 q ∧ #(H : Finset (Finset ι)) ≤ B ∧
      ∀ U, #U = 2 → SilentOn S M q U → U ∈ H) ↔
      S.DistGE 3 ∧ #S.silentPairs ≤ B := by
  constructor
  · rintro ⟨q, H, ha, hh, he⟩
    have hd := ha.distance hm
    refine ⟨hd, (card_le_card ?_).trans hh⟩
    intro U hu
    have hc := silentPairs_card U hu
    exact he U hc (ha.forced hm ((forced_pair_iff hd hc).mpr hu))
  rintro ⟨hd, hb⟩
  obtain ⟨q, ha, hs⟩ := optimal_detector hm (t := 1) hd
  exact ⟨q, S.silentPairs, ha, hb, fun U hu he => (forced_pair_iff hd hu).mp ((hs U).mp he)⟩

/-- Mandatory correction through `t` and detection or correction
through `u ≥ t` is equivalent to distance at least `t + u + 1`. -/
theorem detector_iff (hm : S.IsGeneratedBy M) (hu : t ≤ u) :
    (∃ q, Accepts S M t q ∧ ∀ a, weight a ≤ u → ¬Silent S M q a) ↔
      S.DistGE (u + t + 1) := by
  constructor
  · rintro ⟨q, ha, hs⟩
    apply no_forced_iff.mp
    intro U hU hf
    obtain ⟨a, hh, he⟩ := ha.forced hm hf
    exact hs a ((card_le_card hh).trans hU) he
  intro hd
  obtain ⟨q, ha, hs, _⟩ := detector hm (t := t) (distGE_iff_symp.mpr
    (fun v hv hw => distGE_iff_symp.mp hd v hv (by omega)))
  refine ⟨q, ha, fun a h he => ?_⟩
  obtain ⟨b, hb, hc⟩ := (hs _).mp he
  have := hc.cost hd
  omega

end StabCode.Memory
