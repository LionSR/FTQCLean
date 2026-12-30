/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.RateDual

/-!
# An optimal periodic supply of pure qubits

Suppose a single application of the noise admits a correctable encoding
of the logical system. The best mean consumption of fresh qubits is
attained by a finite period of codes and controls, with a matching
lower bound valid for all protocols. The period is at most the register
dimension divided by the logical dimension. Its starting phase can be
chosen so that the mean is never exceeded on an initial segment.
-/

open Matrix OperatorQEC

namespace Reliability.ExactMemory

open CyclePrice

variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  {N : KrausFamily X X} {g b n : ℕ} {ks : List ℕ}

/-- An attainable period with a matching potential. The prefix inequality
selects a phase at which the controller can start with no credit. -/
structure OptimalPeriod (A : Type) [Fintype A] [DecidableEq A] (hn : N.IsTP)
    (g : ℕ) (ks : List ℕ) : Prop where
  positive : 0 < ks.length
  short : ks.length ≤ Fintype.card X / Fintype.card A
  returns : Returns A g (ks.map (fresh hn))
  initial : ∀ t, ks.length * (ks.take t).sum ≤ ks.sum * t
  dual : ∃ φ : Gauge A N → ℕ, RateDual ks.sum ks.length φ

private theorem take_charges {V : Type*} (w : V → V → ℕ) (i : V) (l : List V) (t : ℕ) :
    (charges w i l).take t = charges w i (l.take t) := by
  induction l generalizing i t with
  | nil => simp [charges]
  | cons j l ih => cases t <;> simp [charges, ih]

variable [Nonempty A] {hn : N.IsTP}

/-- A walk gives a physical protocol with exactly the indicated budgets. -/
theorem stores_charges (hn : N.IsTP) (i : Gauge A N) (l : List (Gauge A N)) :
    Stores A i.val ((charges edge i l).map (fresh hn)) (dest i l).val := by
  induction l generalizing i with
  | nil => exact stores_nil.mpr ⟨(imageSize_of_pos i.property).fits, le_rfl⟩
  | cons j l ih =>
    exact stores_cons.mpr ⟨j.val, fresh_step_iff_charge.mpr
      ⟨(imageSize_of_pos j.property).fits, i.property, le_rfl⟩, ih j⟩

/-- Existence of an attaining cycle and a matching certificate. -/
theorem optimal_period (hn : N.IsTP) (hg : 0 < profile A N g) :
    ∃ (m : ℕ) (l : List ℕ), OptimalPeriod A hn m l := by
  let : Nonempty (Gauge A N) := ⟨⟨g, hg⟩⟩
  let : Fintype (Gauge A N) := Fintype.ofInjective _ gaugeIndex_injective
  have hc : Fintype.card (Gauge A N) ≤ Fintype.card X / Fintype.card A := by
    simpa using Fintype.card_le_of_injective (gaugeIndex (A := A) (N := N)) gaugeIndex_injective
  obtain ⟨i, l, hd, hp, hb, φ, _, hφ⟩ := CyclePrice.minimum (edge (A := A) (N := N))
  obtain ⟨j, r, hr, he, hl, hmin⟩ := hφ.start hd rfl rfl
  have hlen : (charges edge j r).length = l.length := (length_charges _ _ _).trans hl
  have hcost : (charges edge j r).sum = cost edge i l := he
  refine ⟨j.val, charges edge j r, hlen.symm ▸ hp, hlen.symm ▸ hb.trans hc, ?_, ?_, ?_⟩
  · have hs := stores_charges hn j r
    rw [hr] at hs
    exact returns_iff.mpr hs
  · intro t
    rw [hlen, hcost, take_charges]
    exact (hmin (r.take t) (r.drop t) (List.take_append_drop t r).symm).trans
      (Nat.mul_le_mul_left _ (List.length_take_le t r))
  · rw [hlen, hcost]
    exact ⟨φ, hφ⟩

/-- One complete period minimizes mean cost even among return protocols
of unbounded length. -/
theorem OptimalPeriod.compare (h : OptimalPeriod A hn g ks) {r : List ℕ}
    (s : Returns A b (r.map (fresh hn))) : ks.sum * r.length ≤ ks.length * r.sum := by
  obtain ⟨_, hφ⟩ := h.dual
  exact hφ.returns s

/-- The extra saving allowed by free decoding is at most the number
of bits in the ratio of terminal to initial gauge dimensions. -/
theorem OptimalPeriod.converse (h : OptimalPeriod A hn g ks) {r : List ℕ}
    (s : Protects A b (r.map (fresh hn))) :
    ks.sum * r.length ≤ ks.length * (r.sum +
      Nat.clog 2 ((Fintype.card X / Fintype.card A) ⌈/⌉ b)) := by
  obtain ⟨_, hφ⟩ := h.dual
  exact hφ.protects s

/-- A prefix can be decoded on its own even if the original protocol
has no decoder at this cut. -/
theorem Stores.protects_prefix {r t : List (Round X)} (h : Stores A g (r ++ t) b) :
    Protects A g r := by
  have hf := (stores_append.mp h).fits
  exact protects_iff.mpr (stores_iff_evolve.mpr ⟨hf, hf.le_capacity⟩)

theorem periods_map {α β : Type*} (f : α → β) (l : List α) (m : ℕ) :
    (periods l m).map f = periods (l.map f) m := by
  induction m <;> simp_all [periods]

theorem length_periods {α : Type*} (l : List α) (m : ℕ) :
    (periods l m).length = l.length * m := by
  induction m <;> simp_all [periods, Nat.mul_succ, Nat.add_comm]

theorem sum_periods (l : List ℕ) (m : ℕ) : (periods l m).sum = l.sum * m := by
  induction m <;> simp_all [periods, Nat.mul_succ, Nat.add_comm]

/-- Initial segment of length n of the periodic budget with period ks.
For the empty period this gives an empty list. -/
def schedule (ks : List ℕ) (n : ℕ) : List ℕ :=
  periods ks (n / ks.length) ++ ks.take (n % ks.length)

theorem length_schedule (h : 0 < ks.length) (n : ℕ) : (schedule ks n).length = n := by
  rw [schedule, List.length_append, length_periods, List.length_take,
    min_eq_left (Nat.mod_lt n h).le, Nat.div_add_mod]

theorem Returns.schedule_valid (h : Returns A g (ks.map (fresh hn))) (n : ℕ) :
    Protects A g ((schedule ks n).map (fresh hn)) := by
  have ht := (h.periods (n / ks.length)).append (returns_iff.mp h)
  apply Stores.protects_prefix (b := g) (t := (ks.drop (n % ks.length)).map (fresh hn))
  rw [schedule, List.map_append, periods_map, List.append_assoc, ← List.map_append,
    List.take_append_drop]
  exact ht

/-- A single periodic budget works at every horizon. It spends at most
the mean multiplied by elapsed time, with no additive term. -/
theorem OptimalPeriod.attains (h : OptimalPeriod A hn g ks) (n : ℕ) :
    (schedule ks n).length = n ∧ ks.length * (schedule ks n).sum ≤ ks.sum * n ∧
      Protects A g ((schedule ks n).map (fresh hn)) := by
  refine ⟨length_schedule h.positive n, ?_, h.returns.schedule_valid n⟩
  rw [schedule, List.sum_append, sum_periods, Nat.mul_add,
    Nat.mul_left_comm ks.length ks.sum]
  apply (Nat.add_le_add_left (h.initial (n % ks.length)) _).trans_eq
  rw [← Nat.mul_add, Nat.div_add_mod]

/-- A single lower bound and a matching protocol at each finite horizon.
A one-dimensional input gauge amounts to an ordinary subspace encoding. -/
theorem OptimalPeriod.subspace (h : OptimalPeriod A hn g ks) (n : ℕ) :
    (schedule ks n).length = n ∧ ks.length * (schedule ks n).sum ≤ ks.sum * n ∧
      Protects A 1 ((schedule ks n).map (fresh hn)) ∧
      ∀ r : List ℕ, r.length = n → Protects A 1 (r.map (fresh hn)) →
        ks.sum * n ≤ ks.length * (r.sum + Nat.clog 2 (Fintype.card X / Fintype.card A)) := by
  obtain ⟨hl, hc, hp⟩ := h.attains n
  refine ⟨hl, hc, protects_iff.mpr ((protects_iff.mp hp).restrict Nat.one_pos hp.1), ?_⟩
  rintro r rfl hr
  simpa using h.converse hr

end Reliability.ExactMemory
