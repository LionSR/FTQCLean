/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.ExactControl

/-!
# The least feasible gauge

For exact storage it is optimal at each stage to minimize the support of
the register. The reason is that a code with a larger input gauge can
always accommodate a smaller one. Thus one integer suffices to describe
the effect of a prefix on *all* future storage problems.

We use zero for impossibility. The functions below are noncomputable.
Evaluating the one-channel minimum requires a separate code optimization.
-/

open Matrix OperatorQEC
open scoped Kronecker

namespace Reliability.ExactMemory

variable {X A Y : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  [Fintype Y] [DecidableEq Y] [Nonempty A] {g h m b : ℕ} {r : Round X}
  {rs : List (Round X)}

/-- Restricting a correctable subsystem to a smaller input gauge
preserves correctability and cannot increase its output rank. -/
theorem restrict_gauge {N : KrausFamily X Y} {W : Matrix X (A × Fin g) ℂ}
    (hn : N.IsTP) (hw : Wᴴ * W = 1) (hc : Correctable N W) (hh : 0 < h) (hle : h ≤ g) :
    ∃ V : Matrix X (A × Fin h) ℂ, Vᴴ * V = 1 ∧ Correctable N V ∧
      outputRank V N ≤ outputRank W N := by
  let : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  let : Nonempty (Fin g) := ⟨⟨0, hh.trans_le hle⟩⟩
  let B := basisInclusion (Fin.castLEEmb hle)
  let V := W * ((1 : Matrix A A ℂ) ⊗ₖ B)
  have hv : Vᴴ * V = 1 := IsIsometry.mul _ _ hw
    (IsIsometry.kronecker _ _ (by simp [IsIsometry]) (basisInclusion_isIsometry _))
  exact ⟨V, hv, (correctable_iff_oqec hv hn).mpr
    (((correctable_iff_oqec hw hn).mp hc).restrict B), outputRank_restrict N W B⟩

theorem Stores.restrict (s : Stores A g rs b) (hh : 0 < h) (hle : h ≤ g) :
    Stores A h rs b := by
  obtain ⟨_, W, R, hw, run, hc, hr⟩ := s
  obtain ⟨V, hv, hc', hr'⟩ := restrict_gauge run.tp hw hc hh hle
  exact ⟨hh, V, R, hv, run, hc', hr'.trans hr⟩

theorem Step.restrict (s : Step A g r m) (hh : 0 < h) (hle : h ≤ g) :
    Step A h r m := by
  obtain ⟨_, hm, hy, W, hw, hc, hr⟩ := s
  obtain ⟨V, hv, hc', hr'⟩ := restrict_gauge r.tp hw hc hh hle
  exact ⟨hh, hm, hy, V, hv, hc', hr'.trans hr⟩

variable (A) in
/-- Least outgoing gauge dimension. Zero denotes failure. -/
noncomputable def advance (g : ℕ) (r : Round X) : ℕ :=
  sInf {m | Step A g r m}

variable (A) in
/-- Iterate the one-round minima, in chronological order. -/
noncomputable def evolve (g : ℕ) (rs : List (Round X)) : ℕ :=
  rs.foldl (advance A) g

omit [Nonempty A] in
theorem Step.minimum (s : Step A g r m) : Step A g r (advance A g r) :=
  Nat.sInf_mem (s := {n | Step A g r n}) ⟨m, s⟩

omit [Nonempty A] in
theorem Step.advance_le (s : Step A g r m) : advance A g r ≤ m :=
  Nat.sInf_le s

omit [Nonempty A] in
theorem step_of_advance_pos (hp : 0 < advance A g r) : Step A g r (advance A g r) := by
  by_cases he : ∃ n, Step A g r n
  · obtain ⟨_, h⟩ := he
    exact h.minimum
  · have h : {n | Step A g r n} = ∅ := Set.eq_empty_of_forall_notMem fun n hn ↦ he ⟨n, hn⟩
    rw [advance, h, Nat.sInf_empty] at hp
    exact False.elim (Nat.lt_irrefl _ hp)

/-- Greedy choice at a single cut. The minimizing dimension does not
depend on the remaining noise, the remaining budgets or the target b. -/
theorem stores_cons_minimum :
    Stores A g (r :: rs) b ↔ Stores A (advance A g r) rs b := by
  rw [stores_cons]
  refine ⟨?_, fun s ↦ ⟨_, step_of_advance_pos s.1, s⟩⟩
  rintro ⟨m, hs, hstore⟩
  exact hstore.restrict hs.minimum.2.1.1 hs.advance_le

/-- All terminal support bounds are decided by the same scalar recursion. -/
theorem stores_iff_evolve :
    Stores A g rs b ↔ Fits A X (evolve A g rs) ∧ evolve A g rs ≤ b := by
  induction rs generalizing g with
  | nil => exact stores_nil
  | cons r rs ih => exact stores_cons_minimum.trans ih

/-- Two prefixes with the same minimum are interchangeable for every
subsequent schedule and support bound. -/
theorem stores_append {tail : List (Round X)} :
    Stores A g (rs ++ tail) b ↔ Stores A (evolve A g rs) tail b := by
  rw [stores_iff_evolve, stores_iff_evolve]
  simp only [evolve, List.foldl_append]

omit [Nonempty A] in
theorem fits_of_evolve_pos (hg : Fits A X g) (hp : 0 < evolve A g rs) :
    Fits A X (evolve A g rs) := by
  induction rs using List.reverseRecOn with
  | nil => exact hg
  | append_singleton rs r _ =>
    simp only [evolve, List.foldl_append, List.foldl] at hp ⊢
    exact (step_of_advance_pos hp).2.1

/-- This integer is a complete invariant for future storage. To
distinguish unequal values it suffices to vary the final support bound,
without adding any further rounds. -/
theorem same_future_iff {ss : List (Round X)} (hg : Fits A X g) (hh : Fits A X h) :
    (∀ (tail : List (Round X)) (b : ℕ),
      Stores A g (rs ++ tail) b ↔ Stores A h (ss ++ tail) b) ↔
      evolve A g rs = evolve A h ss := by
  refine ⟨fun he ↦ ?_, fun he tail b ↦ by rw [stores_append, stores_append, he]⟩
  have he' (b : ℕ) := he [] b
  simp only [List.append_nil, stores_iff_evolve] at he'
  apply le_antisymm
  · by_cases hp : 0 < evolve A h ss
    · exact ((he' _).mpr ⟨fits_of_evolve_pos hh hp, le_rfl⟩).2
    · by_contra! hlt
      exact hp ((he' _).mp ⟨fits_of_evolve_pos hg (Nat.zero_lt_of_lt hlt), le_rfl⟩).1.1
  · by_cases hp : 0 < evolve A g rs
    · exact ((he' _).mp ⟨fits_of_evolve_pos hg hp, le_rfl⟩).2
    · by_contra! hlt
      exact hp ((he' _).mpr ⟨fits_of_evolve_pos hh (Nat.zero_lt_of_lt hlt), le_rfl⟩).1.1

end Reliability.ExactMemory
