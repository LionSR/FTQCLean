/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.MeasuredSequence

/-!
# Unconditional accuracy of the measured polynomial SUM sequence

The estimate charges the binomial tail on the small clock of each
rectangle and each output stage, with a linear dependence on time.
It allows arbitrary correlations of the physical marks and arbitrary
record-dependent replacement families. The estimate is for a single
coding level, with ideal initial encoding, syndrome targets and changes
of Fourier frame. It is not a concatenated quantum threshold.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  (f : PolynomialFrame I p) {w : Waits I p} {A : Type} [DecidableEq A] {R : Type}
  {t : ℕ}

local notation "Q" => (ZMod p × ZMod p)

/-- A concrete disjoint ledger. General embeddings below can also
describe common sources of flags in several clock windows. -/
abbrev Ledger (w : Waits I p) (t : ℕ) := (Fin t × f.Clock w) ⊕ Sensor I p ⊕ I

def bodyClock (w : Waits I p) (t : ℕ) (i : Fin t) : f.Clock w ↪ f.Ledger w t :=
  ⟨fun a => .inl (i, a), fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)⟩

def outputClock (w : Waits I p) (t : ℕ) : ReadClock I p (f.Ledger w t) where
  quantum := ⟨fun a => .inr (.inl a), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  classical := ⟨fun a => .inr (.inr a), fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩

theorem ledger_card (w : Waits I p) (t : ℕ) :
    Fintype.card (f.Ledger w t) =
      t * Fintype.card (f.Clock w) + 3 * Fintype.card I := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    show Fintype.card (Sensor I p ⊕ I) = Fintype.card (Sensor I p) + Fintype.card I from
      Fintype.card_sum, sensor_count]
  omega

variable (c : Fin t → f.Clock w ↪ A) (s : ReadClock I p A)

/-- A good draw includes both types of measurement location. -/
def Safe (F : Finset A) : Prop :=
  f.Good c F ∧ (hits s.quantum F).card ≤ f.budget ∧ (hits s.classical F).card ≤ f.budget

def window : Fin t ⊕ Bool → Finset A
  | .inl i => univ.map (c i)
  | .inr false => univ.map s.quantum
  | .inr true => univ.map s.classical

theorem hits_card {L : Type} [Fintype L] (e : L ↪ A) (F : Finset A) :
    (hits e F).card = (F ∩ univ.map e).card := by
  rw [← card_map e]
  congr 1
  ext a
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := mem_map.mp h
    exact mem_inter.mpr ⟨(mem_filter.mp hi).2, mem_map.mpr ⟨i, mem_univ _, rfl⟩⟩
  · intro h
    obtain ⟨ha, he⟩ := mem_inter.mp h
    obtain ⟨i, hi, rfl⟩ := mem_map.mp he
    exact mem_map.mpr ⟨i, mem_filter.mpr ⟨hi, ha⟩, rfl⟩

theorem safe_of_windows (F : Finset A)
    (h : ∀ i, (F ∩ f.window c s i).card ≤ f.budget) : f.Safe c s F := by
  refine ⟨fun i => (hits_card (c i) F).le.trans (h (.inl i)), ?_, ?_⟩
  · exact (hits_card s.quantum F).le.trans (h (.inr false))
  · exact (hits_card s.classical F).le.trans (h (.inr true))

/-- The three binomial terms, with t copies of the body count. -/
def failure (w : Waits I p) (t : ℕ) (η : ℝ) : ℝ :=
  (t * ((Fintype.card (f.Clock w)).choose (f.budget + 1) : ℝ) +
    (((Fintype.card I).choose (f.budget + 1) : ℝ) +
      ((2 * Fintype.card I).choose (f.budget + 1) : ℝ))) * η ^ (f.budget + 1)

variable {Ω : Type} [Fintype A] [Fintype Ω]

/-- The same event is evaluated on the original joint fault law.
There is no multiplication of marginal success probabilities. -/
theorem unsafe_mass (law : FaultRecordLaw A Ω) (η : ℝ) (hr : ∀ a, law.rates a ≤ η) :
    law.jointEventMass (fun F _ => ¬ f.Safe c s F) ≤ f.failure w t η := by
  classical
  let P (i : Fin t ⊕ Bool) (F : Finset A) := f.budget < (F ∩ f.window c s i).card
  let v (F : Finset A) := ∑ o, law.joint F o
  have he : ∀ F, ¬ f.Safe c s F → ∃ i, P i F := by
    intro F h
    by_contra hn
    exact h (f.safe_of_windows c s F fun i => le_of_not_gt (fun hi => hn ⟨i, hi⟩))
  apply (law.jointEventMass_le_marginal _ (fun F => ∃ i, P i F)
    (fun F _ _ h => he F h)).trans
  apply (sum_filter_exists_le (M := ℝ) univ P v law.stochastic.nonneg).trans
  calc
    _ ≤ ∑ i, ((f.window c s i).card.choose (f.budget + 1) : ℝ) * η ^ (f.budget + 1) :=
      sum_le_sum fun i _ =>
        law.stochastic.sum_card_inter_le (f.window c s i) f.budget (fun a _ => hr a)
    _ = _ := by
      rw [← sum_mul, Fintype.sum_sum_type, Fintype.sum_bool]
      simp only [window, card_map, card_univ, sensor_count, sum_const, Fintype.card_fin t,
        nsmul_eq_mul, failure]

/-- Concrete inputs of a noisy run, including a controller selected by
the side record and the actual measured-output channel. -/
structure Trial (F : Finset A) where
  control : f.Controller t c F
  read : ReadDevices s F

variable [Fintype R] {n : ℕ}

omit [Fintype A] [Fintype R] in
/-- Accuracy before averaging over the ledger. -/
theorem good_cq (i : Fin n ≃ R × Q) (F : Finset A) (l : f.Trial c s F)
    (h : f.Safe c s F) (ψ : R × Q → ℂ) :
    readoutCQ i (f.blocks c F l.control s l.read ψ) =
      readoutCQ i (fun q => idealOutput (fun r => (sumLabels^[t] ψ) (r, q))) := by
  exact congrArg (readoutCQ i) (funext fun q =>
    f.blocks_good c F l.control s l.read h.1 h.2.1 h.2.2 ψ q)

/-- Strong output estimate with an arbitrary untouched external reference.
The only analytic input is normalization of the initial state. All
operators, support tests and good-history equalities are derived. -/
theorem accuracy (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω)
    (η : ℝ) (hr : ∀ a, law.rates a ≤ η) (d : ∀ x : Finset A × Ω, f.Trial c s x.1)
    (ψ : R × Q → ℂ) (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    let actual (x : Finset A × Ω) :=
      readoutCQ i (f.blocks c x.1 (d x).control s (d x).read ψ)
    let ideal := readoutCQ i (fun q => idealOutput (fun r => (sumLabels^[t] ψ) (r, q)))
    traceNorm ((∑ x, (law.pairWeight x : ℂ) • actual x) - ideal) ≤ 2 * f.failure w t η := by
  intro actual ideal
  have ht (x : Finset A × Ω) : (actual x).trace = 1 := by
    dsimp only [actual]
    rw [readoutCQ_trace, blocks_trace, hψ]
  have hp (x : Finset A × Ω) : (actual x).PosSemidef :=
    readoutCQ_posSemidef i _ (f.blocks_positive c x.1 (d x).control s (d x).read ψ)
  have hi : ideal.PosSemidef := readoutCQ_posSemidef _ _ fun _ =>
    posSemidef_vecMulVec_self_star _
  have hi' : ideal.trace = 1 := by
    dsimp only [ideal]
    rw [idealReadoutCQ_trace, logical_mass, hψ]
  exact (readoutCQ_traceNorm_le_event law actual ideal hp ht hi hi' (fun F _ => f.Safe c s F)
    (fun x hx => f.good_cq c s i x.1 (d x) hx ψ)).trans
      (mul_le_mul_of_nonneg_left (f.unsafe_mass c s law η hr) (by norm_num))

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
