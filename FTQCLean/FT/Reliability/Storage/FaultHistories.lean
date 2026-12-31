/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.LocalFaults

/-!
# One decoder for all fault histories

The controls below are a fixed list of unitaries. The adversary can use
any channel whose Kraus operators belong to the span of the allowed
histories. This permits coherent superpositions of fault locations and
correlations between different times. The final decoder must be common
to all these channels, and must preserve the logical system on every
input operator, including the off-diagonal gauge blocks.

The single test channel of `LocalFaults` gives exactly this criterion.
The proof also gives codes at the cuts without measuring the register.
-/

open Matrix OperatorQEC
open scoped Kronecker

namespace Reliability.ExactMemory.LocalFaults

open Harper

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ts : List ℕ}

/-- One unitary on the original register after each noise step.
The list index records the successive fault budgets. -/
inductive Controls (ι : Type) [Fintype ι] [DecidableEq ι] : List ℕ → Type where
  | nil : Controls ι []
  | cons {t : ℕ} {ts : List ℕ} (U : Matrix (Word ι) (Word ι) ℂ)
      (hu : Uᴴ * U = 1) (tail : Controls ι ts) : Controls ι (t :: ts)

/-- Operators from all assignments of errors to the given controls. -/
def histories : {ts : List ℕ} → Controls ι ts → Set (Matrix (Word ι) (Word ι) ℂ)
  | [], .nil => {1}
  | t :: _, .cons U _ tail =>
    {M | ∃ E ∈ siteErrors (fun _ : ι ↦ F2) t, ∃ F ∈ histories tail, M = F * (U * E)}

/-- A realization of the test noise for any list of controls. -/
theorem Controls.realize (s : Controls ι ts) :
    ∃ R : KrausFamily (Word ι) (Word ι), Run (ts.map (round ι)) R ∧
      ∀ i, R.op i ∈ histories s := by
  induction s with
  | nil => exact ⟨_, .nil, fun _ ↦ rfl⟩
  | @cons t ts U hu tail ih =>
    obtain ⟨R, hr, hm⟩ := ih
    refine ⟨_, .cons (r := round ι t) (single_tp hu) (by exact le_rfl) hr, ?_⟩
    rintro ⟨j, _, i⟩
    exact ⟨_, test_mem ι t i, _, hm j, rfl⟩

/-- All unitaries equal to the identity. -/
def wait (ι : Type) [Fintype ι] [DecidableEq ι] : (ts : List ℕ) → Controls ι ts
  | [] => .nil
  | _ :: ts => .cons 1 (by simp) (wait ι ts)

/-- During a stretch without any interventions, weights add. -/
theorem waiting {E : Matrix (Word ι) (Word ι) ℂ} (h : E ∈ histories (wait ι ts)) :
    E ∈ siteErrors (fun _ : ι ↦ F2) ts.sum := by
  induction ts generalizing E with
  | nil =>
    have he : E = 1 := h
    exact he.symm ▸ one_mem_siteErrors _
  | cons t ts ih =>
    obtain ⟨F, hf, B, hb, rfl⟩ := h
    rw [Matrix.one_mul, List.sum_cons, Nat.add_comm]
    exact mul_mem_siteErrors (ih hb) hf

variable {A : Type} [Fintype A] [DecidableEq A] {g b : ℕ}

/-- One decoder for all fault channels for the chosen encoder and controls. -/
def DecodesHistories (W : Matrix (Word ι) (A × Fin g) ℂ) (s : Controls ι ts) : Prop :=
  ∃ D : KrausFamily (Word ι) A, Wᴴ * W = 1 ∧ D.IsTP ∧
      ∀ R : KrausFamily (Word ι) (Word ι), R.IsTP →
        (∀ i, R.op i ∈ Submodule.span ℂ (histories s)) →
        ∀ ρ : Matrix (A × Fin g) (A × Fin g) ℂ,
          D.map (R.map (W * ρ * Wᴴ)) = traceGauge ρ

/-- Exact correction of all allowed channels by one encoder, one control
schedule and one decoder. -/
def Reliable (A ι : Type) [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]
    (g : ℕ) (ts : List ℕ) : Prop :=
  0 < g ∧ ∃ (W : Matrix (Word ι) (A × Fin g) ℂ) (s : Controls ι ts),
    DecodesHistories W s

/-- Correcting every history in particular corrects the test channel. -/
theorem Reliable.protects (h : Reliable A ι g ts) : Protects A g (ts.map (round ι)) := by
  obtain ⟨hg, W, s, D, hw, hd, he⟩ := h
  obtain ⟨R, hr, hh⟩ := s.realize
  exact ⟨hg, W, R, hw, hr, D, hd, he R hr.tp fun i ↦ Submodule.subset_span (hh i)⟩

variable [Nonempty A]

/-- At the end of the protocol the logical action is the identity
on each history. Its gauge map is allowed to depend on the history. -/
theorem common_output (h : Stores A g (ts.map (round ι)) b) :
    ∃ (W : Matrix (Word ι) (A × Fin g) ℂ) (s : Controls ι ts)
      (m : ℕ) (V : Matrix (Word ι) (A × Fin m) ℂ),
      Wᴴ * W = 1 ∧ Vᴴ * V = 1 ∧ m ≤ b ∧
        ∀ E ∈ histories s, ∃ B : Matrix (Fin m) (Fin g) ℂ,
          E * W = V * ((1 : Matrix A A ℂ) ⊗ₖ B) := by
  induction ts generalizing g with
  | nil =>
    have hb := (stores_nil.mp h).2
    obtain ⟨_, W, _, hw, _⟩ := h
    refine ⟨W, .nil, g, W, hw, hw, hb, fun E he ↦ ?_⟩
    have hE : E = 1 := he
    exact ⟨1, by simp [hE]⟩
  | cons t ts ih =>
    obtain ⟨j, hs, ht⟩ := stores_cons.mp h
    obtain ⟨W', s, m, V, hw', hv, hm, he⟩ := ih ht
    obtain ⟨_, _, _, W, hw, hc, hr⟩ := hs
    change Correctable (test ι t) W at hc
    change outputRank W (test ι t) ≤ Fintype.card A * j * 1 at hr
    let : Nonempty (Fin g) := ⟨⟨0, h.1⟩⟩
    obtain ⟨U, hu, hU⟩ :=
      ((correctable_iff_oqec hw (tp ι t)).mp hc).fit hw' le_rfl (by simpa using hr)
    refine ⟨W, .cons U hu s, m, V, hw, hv, hm, ?_⟩
    rintro _ ⟨E, hE, F, hF, rfl⟩
    obtain ⟨B, hB⟩ := factor_span hU ((span_test ι t).ge hE)
    obtain ⟨C, hC⟩ := he F hF
    refine ⟨C * B, ?_⟩
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hC, Matrix.mul_assoc,
      ← mul_kronecker_mul, Matrix.one_mul]

/-- Universal coherent fault correction is equivalent to exact
correction of a single full-span test at each round. -/
theorem reliable_iff : Reliable A ι g ts ↔ Protects A g (ts.map (round ι)) := by
  refine ⟨Reliable.protects, fun h ↦ ?_⟩
  obtain ⟨W, s, _, V, hw, hv, _, he⟩ := common_output (protects_iff.mp h)
  let : Nonempty (Fin g) := ⟨⟨0, h.1⟩⟩
  have hc : OQECCondition W (histories s) := by
    intro E hE F hF
    obtain ⟨B, hB⟩ := he E hE
    obtain ⟨C, hC⟩ := he F hF
    refine ⟨Bᴴ * C, ?_⟩
    rw [← Matrix.mul_assoc Wᴴ Eᴴ, Matrix.mul_assoc, ← conjTranspose_mul, hB, hC,
      conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hv, Matrix.one_mul,
      conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  obtain ⟨D, hd⟩ := hc.isSubsystemQECC hw
  exact ⟨h.1, W, s, D, hw, hd.1, fun _ hn hm ↦ hd.map_map_eq_traceGauge hw hn hm⟩

theorem Reliable.lifetime [Nontrivial A] (h : Reliable A ι g ts) :
    2 * ts.sum < Fintype.card ι :=
  LocalFaults.lifetime h.protects

end Reliability.ExactMemory.LocalFaults
