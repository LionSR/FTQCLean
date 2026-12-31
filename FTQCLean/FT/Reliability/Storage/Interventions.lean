/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.BurstDuration

/-!
# Counting interventions in a controlled quantum memory

An identity operation between two fault times has no effect on the
span of possible histories. Absorbing the last unitary into the free
decoder, only the nonidentity unitaries between fault times count.
A bound for bursts now gives a lower bound on their number.
-/

open Matrix OperatorQEC

namespace Reliability.ExactMemory.LocalFaults

open Harper

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ts us : List ℕ}
  {t u : ℕ} {U : Matrix (Word ι) (Word ι) ℂ}

namespace Controls

open scoped Classical in
/-- Count the nonidentity unitaries strictly before the final decoder. -/
noncomputable def interventions : {ts : List ℕ} → Controls ι ts → ℕ
  | [], .nil => 0
  | _ :: ts, .cons U _ s =>
    if ts = [] ∨ U = 1 then s.interventions else s.interventions + 1

private theorem prepend {s : Controls ι ts} {r : Controls ι us}
    (h : Submodule.span ℂ (histories r) ≤ Submodule.span ℂ (histories s))
    (t : ℕ) (hu : Uᴴ * U = 1) :
    Submodule.span ℂ (histories (.cons (t := t) U hu r)) ≤
      Submodule.span ℂ (histories (.cons (t := t) U hu s)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨E, hE, F, hF, rfl⟩
  have hh := h (Submodule.subset_span hF)
  clear hF
  induction hh using Submodule.span_induction with
  | mem F hF => exact Submodule.subset_span ⟨E, hE, F, hF, rfl⟩
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ hl hr => rw [Matrix.add_mul]; exact Submodule.add_mem _ hl hr
  | smul a _ _ hl => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ a hl

/-- Two consecutive bursts separated by an identity give precisely
the same operator space as the single burst of the combined weight. -/
theorem merge (t u : ℕ) (hu : Uᴴ * U = 1) (s : Controls ι ts) :
    Submodule.span ℂ (histories (.cons (t := t + u) U hu s)) =
      Submodule.span ℂ (histories (.cons (t := t) 1 (by simp) (.cons (t := u) U hu s))) := by
  apply le_antisymm <;> refine Submodule.span_le.mpr ?_
  · rintro _ ⟨E, hE, F, hF, rfl⟩
    rw [Nat.add_comm] at hE
    have hh := siteErrors_add_le_span_mul u t hE
    clear hE
    induction hh using Submodule.span_induction with
    | mem E hE =>
      obtain ⟨B, hB, C, hC, rfl⟩ := hE
      exact Submodule.subset_span ⟨C, hC, F * (U * Bᴴ),
        ⟨Bᴴ, conjTranspose_mem_siteErrors hB, F, hF, rfl⟩, by
          simp only [Matrix.mul_assoc, Matrix.one_mul]⟩
    | zero => simp
    | add _ _ _ _ hl hr =>
      simp only [Matrix.mul_add]
      exact Submodule.add_mem _ hl hr
    | smul a _ _ hl =>
      simp only [Matrix.mul_smul]
      exact Submodule.smul_mem _ a hl
  rintro _ ⟨E, hE, _, ⟨B, hB, F, hF, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨B * E, by rw [Nat.add_comm]; exact mul_mem_siteErrors hB hE,
    F, hF, by simp only [Matrix.mul_assoc, Matrix.one_mul]⟩

/-- The fault times can be grouped into at most one more burst than
there are intervening nonidentity unitaries, preserving the whole span. -/
theorem compress (s : Controls ι ts) :
    ∃ (bs : List ℕ) (r : Controls ι bs), bs.sum = ts.sum ∧ (bs = [] ↔ ts = []) ∧
      bs.length ≤ s.interventions + 1 ∧
      Submodule.span ℂ (histories r) = Submodule.span ℂ (histories s) := by
  induction s with
  | nil => exact ⟨[], .nil, rfl, Iff.rfl, Nat.zero_le _, rfl⟩
  | @cons t ts U hu s ih =>
    obtain ⟨bs, r, hsum, hempty, hlength, hspan⟩ := ih
    have he := le_antisymm (prepend hspan.le t hu) (prepend hspan.ge t hu)
    by_cases h : ts ≠ [] ∧ U = 1
    · obtain ⟨ht, rfl⟩ := h
      cases r with
      | nil => exact (ht (hempty.mp rfl)).elim
      | @cons u us V hv r =>
        refine ⟨(t + u) :: us, .cons V hv r, ?_, by simp, ?_, (merge t u hv r).trans he⟩
        · rw [List.sum_cons] at hsum
          rw [List.sum_cons, List.sum_cons, Nat.add_assoc, hsum]
        · simpa only [List.length_cons, interventions, or_true, ite_true] using hlength
    refine ⟨t :: bs, .cons U hu r, by simp [hsum], by simp, ?_, he⟩
    rw [List.length_cons, interventions]
    split
    · rename_i h'
      have ht : ts = [] := by
        by_contra ht
        exact h ⟨ht, h'.resolve_left ht⟩
      simp [hempty.mpr ht]
    exact Nat.succ_le_succ hlength

end Controls

variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {g : ℕ}

/-- If a protocol makes J interventions, the gap between n and twice
the total number of correctable faults is at least n/(J+2)³ whenever
n ≥ 512 (J+1)⁶. In particular J must grow to approach half the width. -/
theorem DecodesHistories.duration {W : Matrix (Word ι) (A × Fin g) ℂ}
    {s : Controls ι ts} (h : DecodesHistories W s) (hg : 0 < g)
    (hw : 512 * (s.interventions + 1) ^ 6 ≤ Fintype.card ι) :
    Fintype.card ι ≤ (s.interventions + 2) ^ 3 * (Fintype.card ι - 2 * ts.sum) := by
  obtain ⟨bs, r, he, _, hl, hs⟩ := s.compress
  have hh : Reliable A ι g bs := by
    refine ⟨hg, W, r, ?_⟩
    unfold DecodesHistories
    rwa [hs]
  have hb := hh.duration (le_trans (by gcongr) hw)
  rw [he] at hb
  refine hb.trans ?_
  gcongr 1
  exact Nat.pow_le_pow_left (by omega) _

end Reliability.ExactMemory.LocalFaults
