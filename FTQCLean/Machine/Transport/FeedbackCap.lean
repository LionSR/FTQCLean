/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.AdaptivePulse

/-!
# Gate caps only on accepted histories

A controller can abandon an attempt as soon as its next gate would
exceed a limit. For a heralded score vanishing on all such histories,
this leaves the score exactly unchanged, including in the presence of
measurement feedback. The original protocol need not implement the cap.
-/

open Finset

namespace AtomArray.Transport.PhaseNoise.Feedback

variable {A Ω δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ]
  {params : Params} {c : Conf A} {κ : SiteLaw A} {ν : Conf A → PhaseNoise A}
  {K : κ.Split ν params} {prog : Feedback A Ω} {ok : Ω → Prop}
  {f : Ω → δ ↪ A} {C : StabCode δ} {G : I → Pauli δ}
  {u B t w d : ℕ} {H : ℕ → ℕ} {q y D T₂ : ℝ}

/-- Abort with result `z` before a pulse would exceed the remaining CZ allowance. -/
def cap (z : Ω) : ℕ → Feedback A Ω → Feedback A Ω
  | _, .stop ω => .stop ω
  | b, .act o next =>
    if czCount o ≤ b then .act o (fun j r => cap z (b - czCount o) (next j r)) else .stop z

theorem Legal.cap (h : Legal K u H c prog) (z : Ω) (B : ℕ) :
    Legal K u H c (Feedback.cap z B prog) := by
  induction h generalizing B with
  | stop => exact .stop ..
  | act hv hm _ ih =>
    rw [Feedback.cap]
    split
    · exact .act hv hm fun j a => ih j a _
    exact .stop ..

theorem cap_path {z ω : Ω} {σ : List (Op A)} {R : List (MaskedLayer A)} {r : List F2}
    (h : Path K c (cap z B prog) ω σ R r) :
    (σ.map czCount).sum ≤ B ∧ (ω ≠ z → Path K c prog ω σ R r) := by
  induction prog generalizing B c σ R r with
  | stop =>
    rw [cap] at h
    cases h
    exact ⟨Nat.zero_le _, fun _ => .stop ..⟩
  | act o next ih =>
    rw [cap] at h
    split at h
    · cases h with
      | act j a tail =>
        obtain ⟨hb, hp⟩ := ih j _ tail
        refine ⟨?_, fun hne => .act j a (hp hne)⟩
        rw [List.map_cons, List.sum_cons]
        omega
    cases h
    exact ⟨Nat.zero_le _, fun hne => (hne rfl).elim⟩

private theorem collect_vanish (T : Statistic A Ω)
    (hT : ∀ ω σ R r, Path K c prog ω σ R r → T ω σ R r = 0) :
    collect K c prog T = 0 := by
  have hz : collect K c prog (fun _ _ _ _ => 0) = 0 := by
    simpa using collect_mul K c prog 0 (fun _ _ _ _ => 0)
  refine Eq.trans (le_antisymm ?_ ?_) hz
  · exact collect_le _ _ _ _ _ fun _ _ _ _ hp => (hT _ _ _ _ hp).le
  exact collect_le _ _ _ _ _ fun _ _ _ _ hp => (hT _ _ _ _ hp).ge

theorem collect_cap (z : Ω) (B : ℕ) (T : Statistic A Ω)
    (hz : ∀ σ R r, T z σ R r = 0)
    (hT : ∀ ω σ R r, Path K c prog ω σ R r → B < (σ.map czCount).sum → T ω σ R r = 0) :
    collect K c (cap z B prog) T = collect K c prog T := by
  induction prog generalizing B c T with
  | stop => rfl
  | act o next ih =>
    rw [cap]
    split
    · rw [collect, collect]
      refine sum_congr rfl fun j _ => congrArg (κ.masks c o j * ·) (sum_congr rfl fun a _ => ?_)
      refine ih j _ _ _ (fun _ _ _ => hz _ _ _) ?_
      intro ω σ R r hp hb
      apply hT _ _ _ _ (.act j a hp)
      rw [List.map_cons, List.sum_cons]
      omega
    rw [collect, hz]
    symm
    apply collect_vanish
    intro ω σ R r hp
    apply hT _ _ _ _ hp
    cases hp
    rw [List.map_cons, List.sum_cons]
    omega

/-- **Adaptive placement converse with a herald.** Both bounds refer only
to histories producing an accepted output. -/
theorem placement_deficit (hl : Legal K u H c prog)
    (hk : κ.OnMovers T₂) (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ j : ℕ, H j * Real.exp (-(j / T₂)) ≤ u * D) (hD' : 0 ≤ D)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (hk' : 0 < C.numLogical)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w)
    (hB : ∀ ω σ R r, Path K c prog ω σ R r → ok ω → (σ.map czCount).sum ≤ B)
    (hbudget : ∀ ω σ R r, Path K c prog ω σ R r → ok ω →
      4 * transportRange params D * weightedLaunches (Fintype.card δ) d t σ ≤ y) :
    Deficit K c prog ok C f
      (placementDeficit params D (Fintype.card δ) C.numLogical d w B t y) := by
  classical
  by_cases h : ∃ z, ¬ok z
  · obtain ⟨z, hz⟩ := h
    have hc := bounded_placement (ok := ok) (f := f) (hl.cap z B) hk hu hH hD hD' hp hsep
      hd hd' hk' hG hw (fun _ _ _ _ hp' => (cap_path hp').1)
      (fun ω σ R r hp' hok => hbudget ω σ R r ((cap_path hp').2 (by rintro rfl; contradiction)) hok)
    intro η b hη hη' x T ht
    have he := hc hη hη' x T ht
    unfold accepted at he ⊢
    rw [collect_cap] at he
    · exact he
    · simp [hz]
    intro ω σ R r hp' hq
    exact ite_eq_right fun hok => (not_lt.mpr (hB ω σ R r hp' hok)) hq
  push Not at h
  exact bounded_placement hl hk hu hH hD hD' hp hsep hd hd' hk' hG hw
    (fun ω σ R r hp' => hB ω σ R r hp' (h ω)) hbudget

end AtomArray.Transport.PhaseNoise.Feedback
