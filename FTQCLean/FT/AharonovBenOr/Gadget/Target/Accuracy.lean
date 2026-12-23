/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.Measured

/-!
# Absolute error with the factory clocks included

Each rectangle has a joint marks test, each actual source a double-hit
test and each detector bank its own marks test. The windows are read on
one law and can overlap. A union bound suffices. For radius one the
extra source tests are redundant, and a smaller bound is available.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  (f : PolynomialFrame I p) {w : Waits I p} {G : Bool → Type} [∀ b, Fintype (G b)]
  {A : Type} [DecidableEq A] {R : Type} {t : ℕ}

local notation "Q" => (ZMod p × ZMod p)

/-- A canonical distinct occurrence for every charged location,
including the separately prepared sources and both readout stages. -/
abbrev SuppliedLedger (w : Waits I p) (G : Bool → Type) (t : ℕ) :=
  (Fin t × f.SuppliedClock w G) ⊕ Sensor I p ⊕ I

def workClock (w : Waits I p) (G : Bool → Type) (t : ℕ) (i : Fin t) :
    f.SuppliedClock w G ↪ f.SuppliedLedger w G t :=
  ⟨fun u => .inl (i, u), fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)⟩

def workRead (w : Waits I p) (G : Bool → Type) (t : ℕ) :
    ReadClock I p (f.SuppliedLedger w G t) where
  quantum := ⟨fun u => .inr (.inl u), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  classical := ⟨fun u => .inr (.inr u), fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩

theorem work_card (w : Waits I p) (G : Bool → Type) [∀ b, Fintype (G b)] (t : ℕ) :
    Fintype.card (f.SuppliedLedger w G t) =
      t * Fintype.card (f.SuppliedClock w G) + 3 * Fintype.card I := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    show Fintype.card (Sensor I p ⊕ I) = Fintype.card (Sensor I p) + Fintype.card I from
      Fintype.card_sum, sensor_count]
  omega

variable (c : Fin t → f.SuppliedClock w G ↪ A) (s : ReadClock I p A)

def Certified (F : Finset A) : Prop :=
  f.Within c F ∧ (hits s.quantum F).card ≤ f.budget ∧ (hits s.classical F).card ≤ f.budget

/-- Include source windows only at budgets where two marks can fit
inside the same otherwise admissible rectangle. -/
abbrev Tests (I : Type) (t : ℕ) :=
  (Fin t ⊕ Bool) ⊕ (Fin t × Bool × Bool × I)

def checks : Tests I t → Finset A
  | .inl (.inl u) => univ.map (c u)
  | .inl (.inr false) => univ.map s.quantum
  | .inl (.inr true) => univ.map s.classical
  | .inr (u, j, b, i) => if f.budget ≤ 1 then ∅ else univ.map (sourcePart (c u) j b i)

def allowance : Tests I t → ℕ
  | .inl _ => f.budget
  | .inr _ => 1

theorem certified_of_windows (F : Finset A)
    (h : ∀ i, (F ∩ f.checks c s i).card ≤ f.allowance i) : f.Certified c s F := by
  have ha (u : Fin t) : (hits (c u) F).card ≤ f.budget :=
    (hits_card _ _).le.trans (h (.inl (.inl u)))
  refine ⟨fun u => ⟨ha u, ?_⟩, (hits_card _ _).le.trans (h (.inl (.inr false))),
    (hits_card _ _).le.trans (h (.inl (.inr true)))⟩
  intro j b i
  by_cases hk : f.budget ≤ 1
  · exact (source_le _ _ _ _ _).trans ((ha u).trans hk)
  · have hb := h (.inr (u, j, b, i))
    rw [checks, ite_eq_right hk] at hb
    exact (hits_card _ _).le.trans hb

/-- At one level these are explicit finite sums of binomial bounds. -/
def loss (η : ℝ) : ℝ :=
  ∑ i, ((f.checks c s i).card.choose (f.allowance i + 1) : ℝ) * η ^ (f.allowance i + 1)

omit [DecidableEq A] in
theorem loss_one (hk : f.budget = 1) (η : ℝ) :
    f.loss c s η =
      (t * ((Fintype.card (f.SuppliedClock w G)).choose 2 : ℝ) +
        (((Fintype.card I).choose 2 : ℝ) + ((2 * Fintype.card I).choose 2 : ℝ))) * η ^ 2 := by
  rw [loss, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [checks, allowance, hk, le_refl, ↓reduceIte, card_empty, Nat.choose_zero_succ,
    Nat.cast_zero, zero_mul, sum_const_zero, add_zero, card_map, card_univ,
    sensor_count, sum_const, Fintype.card_fin t, nsmul_eq_mul]
  ring

variable {Ω : Type} [Fintype A] [Fintype Ω]

theorem checked_bad_mass (law : FaultRecordLaw A Ω) (η : ℝ)
    (hr : ∀ l a, a ∈ f.checks c s l → law.rates a ≤ η) :
    law.jointEventMass (fun F _ => ¬ f.Certified c s F) ≤ f.loss c s η := by
  classical
  let P (i : Tests I t) (F : Finset A) := f.allowance i < (F ∩ f.checks c s i).card
  let v (F : Finset A) := ∑ o, law.joint F o
  have he : ∀ F, ¬ f.Certified c s F → ∃ i, P i F := by
    intro F h
    by_contra hn
    exact h (f.certified_of_windows c s F fun i => le_of_not_gt (fun hi => hn ⟨i, hi⟩))
  apply (law.jointEventMass_le_marginal _ (fun F => ∃ i, P i F)
    (fun F _ _ h => he F h)).trans
  apply (sum_filter_exists_le (M := ℝ) univ P v law.stochastic.nonneg).trans
  exact sum_le_sum fun i _ =>
    law.stochastic.sum_card_inter_le (f.checks c s i) (f.allowance i) (hr i)

theorem supplied_bad_mass (law : FaultRecordLaw A Ω) (η : ℝ) (hr : ∀ a, law.rates a ≤ η) :
    law.jointEventMass (fun F _ => ¬ f.Certified c s F) ≤ f.loss c s η :=
  f.checked_bad_mass c s law η (fun _ a _ => hr a)

structure TestRun (F : Finset A) where
  physical : f.Program t c F
  read : ReadDevices s F

variable [Fintype R] {n : ℕ}

/-- A single encoding, t adaptive issued SUMs on the same pair of
blocks, both physical detector stages and reference-sensitive readout.
All fault records, including failed verifications, enter the average. -/
theorem checked_accuracy (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω)
    (η : ℝ) (hr : ∀ l a, a ∈ f.checks c s l → law.rates a ≤ η)
    (d : ∀ x : Finset A × Ω, f.TestRun c s x.1)
    (ψ : R × Q → ℂ) (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    let actual (x : Finset A × Ω) :=
      readoutCQ i (f.outputBlocks s x.1 (d x).read c (d x).physical ψ)
    let ideal := readoutCQ i (fun q => idealOutput (fun r => (sumLabels^[t] ψ) (r, q)))
    traceNorm ((∑ x, (law.pairWeight x : ℂ) • actual x) - ideal) ≤ 2 * f.loss c s η := by
  intro actual ideal
  have ht (x : Finset A × Ω) : (actual x).trace = 1 := by
    dsimp only [actual]
    rw [readoutCQ_trace, outputBlocks_trace, hψ]
  have hp (x : Finset A × Ω) : (actual x).PosSemidef :=
    readoutCQ_posSemidef i _ (f.outputBlocks_positive s x.1 (d x).read c (d x).physical ψ)
  have hi : ideal.PosSemidef := readoutCQ_posSemidef _ _ fun _ =>
    posSemidef_vecMulVec_self_star _
  have hi' : ideal.trace = 1 := by
    dsimp only [ideal]
    rw [idealReadoutCQ_trace, logical_mass, hψ]
  refine (readoutCQ_traceNorm_le_event law actual ideal hp ht hi hi'
    (fun F _ => f.Certified c s F) ?_).trans
      (mul_le_mul_of_nonneg_left (f.checked_bad_mass c s law η hr) (by norm_num))
  intro x hx
  exact congrArg (readoutCQ i) (funext fun q => f.outputBlocks_good s x.1 (d x).read
    c (d x).physical hx.1 hx.2.1 hx.2.2 ψ q)

theorem supplied_accuracy (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω)
    (η : ℝ) (hr : ∀ a, law.rates a ≤ η) (d : ∀ x : Finset A × Ω, f.TestRun c s x.1)
    (ψ : R × Q → ℂ) (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    let actual (x : Finset A × Ω) :=
      readoutCQ i (f.outputBlocks s x.1 (d x).read c (d x).physical ψ)
    let ideal := readoutCQ i (fun q => idealOutput (fun r => (sumLabels^[t] ψ) (r, q)))
    traceNorm ((∑ x, (law.pairWeight x : ℂ) • actual x) - ideal) ≤ 2 * f.loss c s η :=
  f.checked_accuracy c s i law η (fun _ a _ => hr a) d ψ hψ

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
