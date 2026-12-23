/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Occurrences
import FTQCLean.FT.AharonovBenOr.Network.Induction.ProcedureTests

/-!
# The stochastic threshold with physical marginal tests

This two-pass variant of §7 uses one permitted faulty location
per rectangle and a direct classical block label. The threshold is
fixed before the source, target error and physical noise are chosen.
All occurrences, including preparations and delays, are in the same
finite fault law.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

open PhysicalClock

variable {G : Alphabet Q} {S : Ports} {m ℓ k w p r : ℕ}
    {P : Book G S m} {c : Coding Q S}

/-- The hypotheses are tests on single-level circuits. The same
alphabet occurs on both sides of every substitution. -/
structure TwoPassCode (P : Book G S m) (z : Probes c ℓ) (w p : ℕ) : Prop where
  slots : 1 ≤ m
  time : 1 ≤ w
  space : 1 ≤ p
  schedule : P.Schedule w p
  physical : ∀ g, PhysicalProcedure z (G.gate g) (P.recipe g)

variable {z : Probes c ℓ}

theorem TwoPassCode.procedures (h : TwoPassCode P z w p) : Procedures P c :=
  fun g => (h.physical g).procedure (h.schedule.once g)

theorem TwoPassCode.reduction (h : TwoPassCode P z w p) : P.LocalRule c.full.cut 1 :=
  h.procedures.local_rule h.schedule

theorem Coding.full_outcome (c : Coding Q S) (r : ℕ) (B : Ports) :
    c.full.outcome r B = c.outcome r B := by
  induction r generalizing B with
  | zero => rfl
  | succ r ih =>
    rw [Coding.outcome, Coding.outcome, ih]
    rfl

variable {J O : Type} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]

/-- Direct statement about the distribution from the compiled circuit.
No noise rate, event estimate or correctness statement is required of
the simulation above level zero. -/
def Book.Accurate (P : Book G S m) (c : Coding Q S) (r : ℕ) (u : Net G J start B)
    (f : Wire B Q → O) (η ε : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw (P.Occurrence r u) Ω),
    (∀ a, law.rates a ≤ η) →
    ∀ d : Finset (P.Occurrence r u) × Ω → Hardware G (sites m r J),
      IsProbDist (P.measured c r u f law d) ∧
        statDist (P.measured c r u f law d) (u.expected f) ≤ ε

theorem Book.LocalRule.physical_threshold (h : P.LocalRule c.cut k) (hs : P.Schedule w p)
    (hw : 1 ≤ w) (hp : 1 ≤ p) (hm : 1 ≤ m) (hk : 0 < k)
    (u : Net G J start B) (hu : u.Simple) (hn : u.Numbered) (ht : u.Timed)
    (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth k u.events.length ε
    P.Overhead w p k ε r u ∧
    Fintype.card (P.Occurrence r u) = (P.compile r u).events.length ∧
    P.Accurate c r u f (cap m k) ε := by
  obtain ⟨_, ho, ha⟩ := h.stochastic_threshold hs hw hp hm hk u hu hn ht f hε 1
  refine ⟨ho, P.occurrence_count ho.once, ?_⟩
  intro Ω _ law hr d
  rw [P.measured_eq]
  exact ha _ Ω _ (P.locate_once _ _) law (by simpa only [pow_one] using hr) d

omit [Fintype J] in
theorem Book.accurate_full {u : Net G J start B} {f : Wire B Q → O} {η ε : ℝ} :
    P.Accurate c.full r u f η ε ↔ P.Accurate c r u f η ε := by
  unfold Book.Accurate Book.measured
  simp only [Coding.full_outcome]

theorem TwoPassCode.threshold (h : TwoPassCode P z w p) :
    0 < cap m 1 ∧ ∀ (ε : ℝ), 0 < ε →
    ∀ u : Net G J start B, u.Simple → u.Numbered → u.Timed →
    ∀ f : Wire B Q → O,
      let r := depth 1 u.events.length ε
      P.Overhead w p 1 ε r u ∧
      Fintype.card (P.Occurrence r u) = (P.compile r u).events.length ∧
      P.Accurate c r u f (cap m 1) ε := by
  refine ⟨cap_pos _ _, fun _ he u hu hn ht f => ?_⟩
  have hv := h.reduction.physical_threshold h.schedule h.time h.space h.slots
    (by decide) u hu hn ht f he
  exact ⟨hv.1, hv.2.1, Book.accurate_full.mp hv.2.2⟩

/-- Every classical input in a source family uses the same depth
and threshold. Loading different computational letters is paid as
part of the respective source circuit. -/
theorem TwoPassCode.uniform {Input : Type} (h : TwoPassCode P z w p)
    (u : Input → Net G J start B) (hu : ∀ x, (u x).Simple) (hn : ∀ x, (u x).Numbered)
    (ht : ∀ x, (u x).Timed) (f : Wire B Q → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Fintype.card J) ε
    ∀ x, P.Overhead w p 1 ε r (u x) ∧ P.Accurate c r (u x) f (cap m 1) ε := by
  intro r x
  have h' := (h.threshold (J := J) (B := B) (O := O)).2 _ hε (u x) (hu x) (hn x) (ht x) f
  dsimp only at h'
  rw [(hn x).count] at h'
  exact ⟨h'.1, h'.2.2⟩

end

end FTQCLean.AharonovBenOr.LevelReduction
