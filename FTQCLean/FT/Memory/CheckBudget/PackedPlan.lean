/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.MandatoryAnswer.NearPrice
import FTQCLean.FT.Readout.Clocks.InverseClock

/-!
# Joint memory and readout provisioning at saturation

New result in the ideal-syndrome memory model. The code and
measured Pauli generators of the direct circuit are precisely
the ones used to define decoder failure. Faults are on stored
data. The theorem does not model faults in extraction gates,
the decoder or the preparation of the control register.
-/

open Finset IsLocalStochastic PauliReadout

namespace StabCode.Memory

variable {J B : Type*} [Fintype J] [DecidableEq J] [DecidableEq B]
  {n r w A G T : ℕ} {block : J → B} {p ε : ℝ}

/-- A single physical plan with at most `n` sites, per-extraction
hardware caps, and the required whole-schedule reliability. -/
def StoresDirect (n k A G T : ℕ) (block : J → B) (p ε : ℝ) : Prop :=
  ∃ m ≤ n, ∃ P : Plan m, k ≤ P.S.numLogical ∧ P.controls ≤ A ∧
    P.gates ≤ G ∧ P.depth ≤ T ∧ Reliable P.S P.M block p ε

variable [Nonempty J]

/-- Any choice of maximum-payload code and measured generators
in these families attains the best possible memory performance. -/
theorem reliable_packed_iff {κ : Type*} {S : StabCode (Fin n)} {M : κ → Pauli (Fin n)}
    (h : PackedWeight n r w) (hn : 40 ≤ n) (hm : S.IsGeneratedBy M)
    (hd : S.DistGE 3) (hk : n - r ≤ S.numLogical)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : 0 ≤ ε) :
    Reliable S M block p ε ↔ min 1 (Fintype.card J * pairPrice n p) ≤ ε := by
  constructor
  · intro hh
    rcases lt_or_ge ε 1 with hx | hx
    · obtain ⟨N, hb⟩ := S.exists_isBasis
      exact (near_schedule_iff block hn h.size hp hp' he).mp
        ⟨S, N, (h.rank_eq hd hk).le, hb,
          (reliable_iff_generators hm hb.isGeneratedBy hx).mp hh⟩
    exact (min_le_left _ _).trans hx
  rw [min_le_iff]
  rintro (hh | hh)
  · exact ⟨fun _ _ => 0, fun _ hw _ _ =>
      (sum_le_univ_sum_of_nonneg hw.nonneg).trans (hw.sum_eq_one.le.trans hh)⟩
  have ht : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have hu := reliable_of_distance hm block hp hp' ht hd
  rw [Fintype.card_fin] at hu
  exact hu.mono ((mul_le_mul_of_nonneg_left (Count.sharp_two_le (by omega) hp hp')
    (Nat.cast_nonneg _)).trans hh)

/-- At this payload, optimizing length, readout and reliability
separately produces a jointly feasible solution. In particular
shorter lengths and redundant measurements are allowed competitors. -/
theorem storesDirect_iff (h : PackedWeight n r w) (hn : 40 ≤ n)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : 0 ≤ ε) :
    StoresDirect n (n - r) A G T block p ε ↔
      Direct n (n - r) A G T ∧ ∃ m ≤ n, Stores m (n - r) block p ε := by
  rw [within_near_iff hn h.size (Nat.sub_add_cancel h.rank_le) hp hp' he]
  constructor
  · rintro ⟨m, hl, P, hk, ha, hg, ht, hd⟩
    have hh := P.distance.singleSize_le hk
    rw [h.shortest] at hh
    obtain rfl := hl.antisymm hh
    exact ⟨⟨P, hk, ha, hg, ht⟩,
      (reliable_packed_iff h hn P.generates P.distance hk hp hp' he).mp hd⟩
  rintro ⟨⟨P, hk, ha, hg, ht⟩, hd⟩
  exact ⟨_, le_rfl, P, hk, ha, hg, ht,
    (reliable_packed_iff h hn P.generates P.distance hk hp hp' he).mpr hd⟩

private theorem forty (h : PackedWeight n r w) (hr : 16 ≤ r) : 40 ≤ n := by
  have := h.size
  have : 65536 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  omega

/-- **Complete real-valued budget law.** Every one of the
four thresholds can be met with equality on the same plan. -/
theorem direct_memory_iff (h : PackedWeight n r w) (hr : 16 ≤ r)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : 0 ≤ ε) :
    StoresDirect n (n - r) A G T block p ε ↔
      firstClock r ≤ T ∧ (rowPrice r w T).1 ≤ A ∧ (rowPrice r w T).2 ≤ G ∧
      min 1 (Fintype.card J * pairPrice n p) ≤ ε := by
  have hn := forty h hr
  rw [storesDirect_iff h hn hp hp' he, exact_budgets h hr,
    within_near_iff hn h.size (Nat.sub_add_cancel h.rank_le) hp hp' he, and_assoc, and_assoc]

/-- **Executable inversion in both time variables.** One deadline
is per readout and the other counts block-rounds over the whole
memory schedule. The schedule itself can be arbitrary. -/
theorem direct_lifetime_iff {q δ : ℚ} (h : PackedWeight n r w) (hr : 16 ≤ r)
    (hp : 0 < q) (hp' : q ≤ 1) (he : 0 ≤ δ) (he' : δ < 1) :
    StoresDirect n (n - r) A G T block q δ ↔
      (∃ L, fastestWith r w A G = some L ∧ L ≤ T) ∧
        Fintype.card J ≤ nearLifetime n q δ := by
  have hn := forty h hr
  rw [storesDirect_iff h hn (by exact_mod_cast hp.le) (by exact_mod_cast hp')
    (by exact_mod_cast he), fastestWith_spec h hr, nearLifetime_spec hn h.size
      (Nat.sub_add_cancel h.rank_le) hp hp' he he']

end StabCode.Memory
