/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.ControlThreshold

/-!
# Coherent fault histories with bounded control channels

Fix a list of noise channels and upper bounds on the Kraus counts of
the controls. Allow the error at each time to be an arbitrary linear
combination of Kraus operators of the noise. For each such choice,
follow every branch of every control. One decoder is to work for all
channels whose Kraus operators lie in the span of the resulting products.

This requirement gives exactly the same storage problem as applying
the prescribed noise channels independently. In particular every
criterion for `Protects` applies without an independence hypothesis on
the histories. The statement concerns the span of products. It does
not assert that every channel in that span is a physical way to couple
the noise while leaving the controls intact.
-/

open Matrix OperatorQEC

namespace Reliability.ExactMemory

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A single choice of admissible controls determines a set of histories.
At a given step E ranges over the entire error space and j labels the
Kraus operators of the chosen control D. -/
inductive HistorySet : List (Round X) → Set (Matrix X X ℂ) → Prop where
  | nil : HistorySet [] {1}
  | cons {r : Round X} {rs : List (Round X)} {D : KrausFamily r.Y X}
      {S : Set (Matrix X X ℂ)} (hd : D.IsTP) (hk : Fintype.card D.Index ≤ r.budget)
      (tail : HistorySet rs S) :
      HistorySet (r :: rs) {M | ∃ E ∈ Submodule.span ℂ (Set.range r.noise.op),
        ∃ j, ∃ F ∈ S, M = F * (D.op j * E)}

variable {rs : List (Round X)} {S : Set (Matrix X X ℂ)} {R : KrausFamily X X}

/-- The product of the test channels and chosen controls uses only
operators among the allowed histories. -/
theorem HistorySet.run (h : HistorySet rs S) :
    ∃ R : KrausFamily X X, Run rs R ∧ ∀ i, R.op i ∈ S := by
  induction h with
  | nil => exact ⟨_, .nil, fun _ ↦ rfl⟩
  | @cons r rs D S hd hk _ ih =>
    obtain ⟨R, hr, hm⟩ := ih
    refine ⟨_, .cons hd hk hr, ?_⟩
    rintro ⟨l, j, i⟩
    exact ⟨_, Submodule.subset_span (Set.mem_range_self i), j, _, hm l, rfl⟩

private theorem product_mem {r : Round X} {D : KrausFamily r.Y X}
    {E : Matrix r.Y X ℂ} (hE : E ∈ Submodule.span ℂ (Set.range r.noise.op))
    (j : D.Index) {F : Matrix X X ℂ} (hF : F ∈ Submodule.span ℂ (Set.range R.op)) :
    F * (D.op j * E) ∈ Submodule.span ℂ (Set.range (R.comp (D.comp r.noise)).op) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨l, rfl⟩ := hF
    induction hE using Submodule.span_induction with
    | mem E hE =>
      obtain ⟨i, rfl⟩ := hE
      exact Submodule.subset_span ⟨(l, j, i), rfl⟩
    | zero => simp
    | add _ _ _ _ hl hr =>
      simp only [Matrix.mul_add]
      exact Submodule.add_mem _ hl hr
    | smul a _ _ hl =>
      simp only [Matrix.mul_smul]
      exact Submodule.smul_mem _ a hl
  | zero => simp
  | add _ _ _ _ hl hr => rw [Matrix.add_mul]; exact Submodule.add_mem _ hl hr
  | smul a _ _ hl => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ a hl

/-- Each controlled test already spans every allowed history for its
choice of controls. -/
theorem Run.historySet (h : Run rs R) :
    ∃ S, HistorySet rs S ∧ Submodule.span ℂ S ≤ Submodule.span ℂ (Set.range R.op) := by
  induction h with
  | nil =>
    refine ⟨_, .nil, Submodule.span_mono ?_⟩
    rintro _ rfl
    exact ⟨(), rfl⟩
  | @cons r rs D R hd hk _ ih =>
    obtain ⟨S, hs, hm⟩ := ih
    refine ⟨_, .cons hd hk hs, Submodule.span_le.mpr ?_⟩
    rintro _ ⟨E, hE, j, F, hF, rfl⟩
    exact product_mem (D := D) hE j (hm (Submodule.subset_span hF))

variable {A : Type} [Fintype A] [DecidableEq A] {g : ℕ}

/-- A common encoder, choice of controls and decoder for every channel
formed from the span of admissible histories. -/
def Defends (A : Type) [Fintype A] [DecidableEq A] (g : ℕ) (rs : List (Round X)) : Prop :=
  0 < g ∧ ∃ (W : Matrix X (A × Fin g) ℂ) (S : Set (Matrix X X ℂ)) (D : KrausFamily X A),
    Wᴴ * W = 1 ∧ HistorySet rs S ∧ D.IsTP ∧
    ∀ R : KrausFamily X X, R.IsTP → (∀ i, R.op i ∈ Submodule.span ℂ S) →
      ∀ ρ : Matrix (A × Fin g) (A × Fin g) ℂ,
        D.map (R.map (W * ρ * Wᴴ)) = traceGauge ρ

/-- The test channel criterion is exact, with the control budgets
unchanged and the final decoder free. -/
theorem defends_iff [Nonempty A] : Defends A g rs ↔ Protects A g rs := by
  constructor
  · rintro ⟨hg, W, S, D, hw, hs, hd, he⟩
    obtain ⟨R, hr, hm⟩ := hs.run
    exact ⟨hg, W, R, hw, hr, D, hd, he R hr.tp fun i ↦ Submodule.subset_span (hm i)⟩
  rintro ⟨hg, W, R, hw, hr, hc⟩
  let : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  obtain ⟨S, hs, hm⟩ := hr.historySet
  obtain ⟨D, hd⟩ := ((correctable_iff_oqec hw hr.tp).mp hc).isSubsystemQECC hw
  exact ⟨hg, W, S, D, hw, hs, hd.1,
    fun _ hn hh ↦ hd.map_map_eq_traceGauge hw hn fun i ↦ hm (hh i)⟩

end Reliability.ExactMemory
