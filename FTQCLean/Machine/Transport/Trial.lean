/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.HistoryLaw

/-!
# A causal experiment with private outcomes

An operation is chosen before its independent flags are drawn. Between
operations one may sample any finite distribution, conditional on the
whole past, including the latest flags. This covers classical randomness
and the conditional Born probabilities of arbitrary private instruments.
The leaf relation can certify a pure trajectory, including outcomes never
made public.

For a fixed scalar objective some deterministic choice of the private
outcomes does at least as well. This lets us transfer uniform controller
bounds without imposing the reference circuit's measurement probabilities
on the experiment. The auxiliary controller only needs the flag history.
-/

open Finset AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport.PhaseNoise

variable {A Ω : Type} [Fintype A] [DecidableEq A] {params : Params}
  {κ : SiteLaw A} {ν : Conf A → PhaseNoise A}

/-- An admissibility test on a complete flagged history and its result. -/
abbrev LeafRule (A Ω : Type) [Fintype A] [DecidableEq A] :=
  Ω → List (Op A) → List (MaskedLayer A) → Prop

/-- Finite adaptive experiments with leaf score `V`, admissibility
relation `P` and total expected score `v`. The masks may be public.
The probability law in `sample` is completely unrestricted. -/
inductive Trial (K : κ.Split ν params) (u : ℕ) (H : ℕ → ℕ) (V : Ω → ℝ) :
    Conf A → LeafRule A Ω → ℝ → Prop where
  | stop {c : Conf A} {P : LeafRule A Ω} (ω : Ω) (hp : P ω [] []) :
      Trial K u H V c P (V ω)
  | sample {c : Conf A} {P : LeafRule A Ω} {I : Type} [Fintype I] (p : I → ℝ)
      (hn : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
      {v : I → ℝ} (next : ∀ i, Trial K u H V c P (v i)) :
      Trial K u H V c P (∑ i, p i * v i)
  | act {c : Conf A} {P : LeafRule A Ω} {o : Op A}
      (hv : (Machine params A).valid c o = true) (hm : MoveLimit u H c o)
      {v : (A → F2) → ℝ}
      (next : ∀ j, Trial K u H V ((Machine params A).next c o)
        (fun ω σ R => P ω (o :: σ) (K.layer c o j :: R)) (v j)) :
      Trial K u H V c P (∑ j, κ.masks c o j * v j)

namespace Trial

open Feedback

variable {K : κ.Split ν params} {u : ℕ} {H : ℕ → ℕ} {V : Ω → ℝ}
  {c : Conf A} {P : LeafRule A Ω} {v : ℝ}

private theorem select_outcome {I : Type} [Fintype I] {p : I → ℝ}
    (hn : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (v : I → ℝ) :
    ∃ j, ∑ i, p i * v i ≤ v j := by
  classical
  have hh : (univ : Finset I).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at ht
    exact zero_ne_one ht
  obtain ⟨j, _, hj⟩ := exists_max_image univ v hh
  exact ⟨j, (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hj i hi) (hn i)).trans_eq
    (by rw [← sum_mul, ht, one_mul])⟩

private theorem strategy (h : Trial K u H V c P v) :
    ∃ prog : Feedback A Ω, Legal K u H c prog ∧
      (∀ ω σ R s, Path K c prog ω σ R s → P ω σ R) ∧
      ∀ x L r, v * recordMass L x r ≤
        collect K c prog (fun ω _ R s => V ω * recordMass (L ++ R) x (r ++ s)) := by
  induction h with
  | stop ω hp =>
    refine ⟨.stop ω, .stop .., ?_, ?_⟩
    · intro _ _ _ _ h
      cases h
      exact hp
    simp [collect]
  | @sample c P I inst p hn ht v _ ih =>
    obtain ⟨j, hj⟩ := select_outcome hn ht v
    obtain ⟨prog, hl, hp, he⟩ := ih j
    exact ⟨prog, hl, hp, fun x L r =>
      (mul_le_mul_of_nonneg_right hj (recordMass_nonneg ..)).trans (he x L r)⟩
  | @act c P o hv hm v _ ih =>
    choose prog hl hp he using ih
    refine ⟨.act o (fun j _ => prog j), .act hv hm (fun j _ => hl j), ?_, ?_⟩
    · intro _ _ _ _ h
      cases h with
      | act j _ ht => exact hp j _ _ _ _ ht
    intro x L r
    rw [collect, sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [mul_assoc, ← recordMass_snoc L (K.layer c o j) x r, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (κ.masks_nonneg ..)
    simpa only [List.append_assoc, List.singleton_append] using
      he j x (L ++ [K.layer c o j]) (r ++ List.ofFn a)

/-- A single controller dominates this objective for every choice of
the reference input. No statement about reproducing the whole output
distribution is needed. -/
theorem control (h : Trial K u H V c P v) :
    ∃ prog : Feedback A Ω, Legal K u H c prog ∧
      (∀ ω σ R s, Path K c prog ω σ R s → P ω σ R) ∧
      ∀ x, v ≤ mean K c prog x (fun ω _ _ _ => V ω) := by
  obtain ⟨prog, hl, hp, he⟩ := h.strategy
  refine ⟨prog, hl, hp, fun x => ?_⟩
  change v ≤ collect K c prog (fun ω _ R s => V ω * recordMass R x s)
  simpa using he x [] []

end Trial

end AtomArray.Transport.PhaseNoise
