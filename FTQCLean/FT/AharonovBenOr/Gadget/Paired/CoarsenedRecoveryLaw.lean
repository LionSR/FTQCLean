/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.CoarsenedRecoveryDraw
import FTQCLean.FT.AharonovBenOr.Foundation.PhysicalClock
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.OwnedRecoveryOutput

/-!
# A stochastic law for the very same child clocks used by live recovery

Padding never faults. Reused leaves are charged globally, including a
child that lies in more than one boundary window. The lifted record
retains the *entire* original physical draw and its side information.
-/

open Finset

namespace FTQCLean.AharonovBenOr.ChildClock

open PhysicalClock

variable {m r k : ℕ} {A B Ω : Type}

def flatten : {r : ℕ} → ChildClock m A r → Address m r → Option A
  | 0, t, _ => t
  | _ + 1, t, (i, a) => flatten (t i) a

def forest (t : B → ChildClock m A r) (x : B × Address m r) : Option A :=
  flatten (t x.1) x.2

variable [DecidableEq A]

theorem get_read (F : Finset A) (t : ChildClock m A r) (a : Address m r) :
    Address.get (read F t) a = (flatten t a).any (fun b => decide (b ∈ F)) := by
  induction r with
  | zero => cases t <;> rfl
  | succ r ih =>
    obtain ⟨i, a⟩ := a
    exact ih (t i) a

variable [Fintype B] [DecidableEq B]

theorem labels (t : B → ChildClock m A r) (F : Finset A) (i : B) :
    Address.faultLabels (slot m r i) (pull (forest t) F) = read F (t i) := by
  apply (Address.basisEquiv m r).injective
  funext a
  change Address.get (Address.label _) a = Address.get (read F (t i)) a
  rw [Address.get_label, get_read]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, pull, mem_filter]
  exact and_iff_right (mem_univ _)

/-- Every bad coarse location reads exactly the realized native tree. -/
theorem mem_forest (t : B → ChildClock m A r) (F : Finset A) (i : B) :
    i ∈ coarse (forest t) k F ↔ Labels.bad k (read F (t i)) = true := by
  simp [coarse, classify, labels]

omit [Fintype B] [DecidableEq B] in
theorem coarseDraw_eq {n : ℕ} (addr : Fin n ↪ B) (k : ℕ)
    (t : Fin n → ChildClock m A r) (F : Finset A) :
    coarseDraw addr k t F = (coarse (forest t) k F).map addr := by
  unfold coarseDraw
  congr 1
  ext i
  simp [mem_forest]

/-- A window in a single global clock can be reindexed, including a
proper subwindow. It always reads physical flags from the same draw. -/
theorem restrict_eq {n : ℕ} (addr : Fin n ↪ B) (k : ℕ)
    (t : B → ChildClock m A r) (F : Finset A) :
    coarseDraw addr k (t ∘ addr) F =
      (coarse (forest t) k F).filter fun b => b ∈ univ.map addr := by
  ext b
  simp only [coarseDraw, mem_map, mem_filter, mem_univ, true_and, mem_forest, Function.comp_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, i, rfl⟩
  · rintro ⟨hb, i, rfl⟩
    exact ⟨i, hb, rfl⟩

variable [Fintype A] [Fintype Ω]

noncomputable section

/-- A retained law is concentrated on the graph of the coarse mark. -/
def retain (law : FaultRecordLaw A Ω) (mark : Finset A → Finset B) (rate : B → ℝ)
    (h : IsLocalStochastic (fun S => ∑ o, law.pushJoint (fun F _ => mark F) S o) rate) :
    FaultRecordLaw B (Finset A × Ω) where
  joint S x := if mark x.1 = S then law.pairWeight x else 0
  rates := rate
  joint_nonneg S x := by split <;> [exact law.pairWeight_nonneg x; exact le_rfl]
  stochastic := by
    have he (S : Finset B) : (∑ x : Finset A × Ω,
        if mark x.1 = S then law.pairWeight x else 0) =
        ∑ o, law.pushJoint (fun F _ => mark F) S o := by
      rw [Fintype.sum_prod_type, sum_comm]
      simp only [FaultRecordLaw.pushJoint, sum_filter, FaultRecordLaw.pairWeight]
    simpa only [he] using h

/-- Matrix-valued tests, with no restriction on dependence on the original
microscopic draw, are averaged exactly, including zero-weight fibers. -/
theorem retain_sum {V : Type} [AddCommMonoid V] [Module ℂ V]
    (law : FaultRecordLaw A Ω) (mark : Finset A → Finset B) (rate : B → ℝ)
    (h : IsLocalStochastic (fun S => ∑ o, law.pushJoint (fun F _ => mark F) S o) rate)
    (g : Finset B × (Finset A × Ω) → V) :
    (∑ y, ((retain law mark rate h).pairWeight y : ℂ) • g y) =
      ∑ x, (law.pairWeight x : ℂ) • g (mark x.1, x) := by
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (mark x.1)]
  · simp [retain, FaultRecordLaw.pairWeight]
  · intro S _ hs
    simp [retain, FaultRecordLaw.pairWeight, Ne.symm hs]
  · simp

def joint (law : FaultRecordLaw A Ω) (t : B → ChildClock m A r) (k : ℕ)
    {μ : ℕ} (hm : ReuseLE (forest t) μ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hr : ∀ a, law.rates a ≤ q ^ μ) : FaultRecordLaw B (Finset A × Ω) :=
  retain law (coarse (forest t) k) (fun _ => bound m k q r)
    (coarse_stochastic law (forest t) k hm hq hq1 hr)

theorem joint_sum {V : Type} [AddCommMonoid V] [Module ℂ V]
    (law : FaultRecordLaw A Ω) (t : B → ChildClock m A r) (k : ℕ)
    {μ : ℕ} (hm : ReuseLE (forest t) μ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hr : ∀ a, law.rates a ≤ q ^ μ) (g : Finset B × (Finset A × Ω) → V) :
    (∑ y, ((joint law t k hm hq hq1 hr).pairWeight y : ℂ) • g y) =
      ∑ x, (law.pairWeight x : ℂ) • g (coarse (forest t) k x.1, x) :=
  retain_sum _ _ _ _ g

end

end FTQCLean.AharonovBenOr.ChildClock
