/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.LeastGauge

/-!
# A finite test for indefinite exact storage

Consider a fixed finite schedule of noise channels and control budgets,
repeated periodically. Suppose the input gauge has dimension g and the
permitted final gauge has dimension b ≥ g. If storage is possible through
b + 1 − g periods, the same code and controls can be used repeatedly,
with the code restored at the end of each period. The original protocol
may have used different controls in each period and decoded only once.

Taking b equal to the register dimension divided by the logical dimension
makes the terminal support constraint automatic.
-/

open Matrix OperatorQEC

namespace Reliability.ExactMemory

variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  {g m b n : ℕ} {p : List (Round X)}

/-- Concatenation of n copies of a finite schedule. -/
def periods (p : List (Round X)) : ℕ → List (Round X)
  | 0 => []
  | n + 1 => p ++ periods p n

/-- One fixed encoder and one choice of controls which return the
protected factor to that same code after a period. -/
def Returns (A : Type) [Fintype A] [DecidableEq A] (m : ℕ) (p : List (Round X)) : Prop :=
  0 < m ∧ ∃ (W : Matrix X (A × Fin m) ℂ) (R : KrausFamily X X),
    Wᴴ * W = 1 ∧ Run p R ∧ Transmits R W W

/-- A final unitary can be absorbed into the last control without
increasing the number of Kraus operators. -/
theorem Run.finish {R : KrausFamily X X} (run : Run p R) (hp : p ≠ [])
    {U : Matrix X X ℂ} (hu : Uᴴ * U = 1) :
    ∃ S : KrausFamily X X, Run p S ∧ ∀ ρ, S.map ρ = U * R.map ρ * Uᴴ := by
  induction run with
  | nil => exact False.elim (hp rfl)
  | @cons r rs D R hd hk tail ih =>
    by_cases h : rs = []
    · subst rs
      cases tail
      have hk' : Fintype.card ((KrausFamily.single U).comp D).Index ≤ r.budget := by
        change Fintype.card (Unit × D.Index) ≤ r.budget
        simpa using hk
      refine ⟨_, .cons ((single_tp hu).comp hd) hk' .nil, fun ρ ↦ ?_⟩
      simp [KrausFamily.map_comp, KrausFamily.map_single]
    · obtain ⟨S, hS, he⟩ := ih h
      refine ⟨_, .cons hd hk hS, fun ρ ↦ ?_⟩
      simp only [KrausFamily.map_comp, he]

variable [Nonempty A]

theorem returns_iff : Returns A m p ↔ Stores A m p m := by
  constructor
  · rintro ⟨hm, W, R, hw, run, ht⟩
    let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact ⟨hm, W, R, hw, run, ht.correctable hw, by simpa using ht.outputRank_le⟩
  · rintro ⟨hm, W, R, hw, run, hc, hr⟩
    let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    by_cases hp : p = []
    · subst p
      refine ⟨hm, W, _, hw, .nil, ?_⟩
      apply transmits_of_kraus hw hw (single_tp (by simp))
      intro i
      exact ⟨1, by simp⟩
    obtain ⟨U, hu, F, hf, he⟩ := (unitaryRecovery_iff hw run.tp hw).mpr
      ⟨hc, by simpa using hr⟩
    obtain ⟨S, hS, hs⟩ := run.finish hp hu.1
    refine ⟨hm, W, S, hw, hS, F, hf, fun ρ ↦ ?_⟩
    rw [hs, ← he, KrausFamily.map_comp, KrausFamily.map_single]

omit [Nonempty A] in
theorem Stores.relax (s : Stores A g p m) (hm : m ≤ b) : Stores A g p b := by
  obtain ⟨hg, W, R, hw, run, hc, hr⟩ := s
  exact ⟨hg, W, R, hw, run, hc, hr.trans (Nat.mul_le_mul_left _ hm)⟩

/-- A support bound at a cut suffices to concatenate two protocols. -/
theorem Stores.append {q : List (Round X)} (s : Stores A g p m) (t : Stores A m q b) :
    Stores A g (p ++ q) b := by
  rw [stores_append]
  obtain ⟨hf, hl⟩ := stores_iff_evolve.mp s
  exact t.restrict hf.1 hl

theorem Returns.periods (h : Returns A m p) : ∀ n, Stores A m (periods p n) m := by
  intro n
  have hs := returns_iff.mp h
  induction n with
  | zero => exact stores_nil.mpr ⟨hs.fits, le_rfl⟩
  | succ n ih => exact hs.append ih

/-- A sufficiently long protocol contains enough information to choose
a gauge dimension on which a single period can be repeated. -/
theorem Stores.returns (s : Stores A g (periods p n) b) (hg : g ≤ b) (hn : b < g + n) :
    ∃ m, g ≤ m ∧ m ≤ b ∧ Returns A m p := by
  induction n generalizing g with
  | zero =>
    have h := (stores_nil.mp s).2
    omega
  | succ n ih =>
    rw [periods, stores_append] at s
    let t := evolve A g p
    have hs : Stores A g p t := stores_iff_evolve.mpr ⟨s.fits, le_rfl⟩
    by_cases hle : t ≤ g
    · exact ⟨g, le_rfl, hg, returns_iff.mpr (hs.relax hle)⟩
    by_cases ht : t ≤ b
    · obtain ⟨m, hm, hb, hr⟩ := ih s ht (by omega)
      exact ⟨m, by omega, hb, hr⟩
    have hpos : 0 < n := by
      by_contra! h
      have hzero := Nat.eq_zero_of_le_zero h
      subst n
      exact ht (stores_nil.mp s).2
    obtain ⟨m, hm, hb, hr⟩ :=
      ih (s.restrict (hs.1.trans_le hg) (le_of_not_ge ht)) le_rfl (by omega)
    exact ⟨m, hg.trans hm, hb, hr⟩

/-- The finite test, including an optional restriction on the terminal
support. No hypothesis is made about intermediate decoding. -/
theorem finite_test (hg : 0 < g) (hb : g ≤ b) (hn : b < g + n) :
    Stores A g (periods p n) b ↔ ∃ m, g ≤ m ∧ m ≤ b ∧ Returns A m p := by
  refine ⟨fun s ↦ s.returns hb hn, ?_⟩
  rintro ⟨m, hgm, hmb, h⟩
  exact ((h.periods n).restrict hg hgm).relax hmb

/-- Arbitrarily long storage needs only one period of controls. -/
theorem all_periods_iff (hg : 0 < g) (hb : g ≤ b) :
    (∀ n, Stores A g (periods p n) b) ↔ ∃ m, g ≤ m ∧ m ≤ b ∧ Returns A m p := by
  refine ⟨fun h ↦ (h b).returns hb (by omega), ?_⟩
  rintro ⟨m, hgm, hmb, h⟩ n
  exact ((h.periods n).restrict hg hgm).relax hmb

end Reliability.ExactMemory
