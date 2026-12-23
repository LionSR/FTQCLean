/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.ProgramResponse
import FTQCLean.FT.AharonovBenOr.Foundation.SignedOutput

/-!
# Local signed perturbations on an actual physical clock

At each leaf, the superoperator difference between the physical
and clean primitive equals a scalar times the difference of two
other channels at the same ports. This permits coherent errors.
A single signed expansion is formed from outputs of the executed
circuit. It does not interpret the coefficients as probabilities.
-/

open Matrix Finset Function
open scoped ComplexOrder

namespace FTQCLean.AharonovBenOr.Repetition

open SignedClock PhysicalClock

noncomputable section

def flag (u : Mode) : Bool := decide (u ≠ .ideal)

def marked {A : Type} [Fintype A] (x : A → Mode) : Finset A :=
  univ.filter fun i => flag (x i) = true

theorem marked_mask {A : Type} [DecidableEq A] [Fintype A] (F : Finset A) :
    marked (mask (fun _ => .actual) F) = F := by
  ext i
  by_cases hi : i ∈ F <;> simp [marked, flag, mask, hi]

def Compare (δ : ℝ) (d : Mode → Local) : Prop :=
  ∀ {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] (g : Gate I O),
    Response True δ fun u => (d u g (flag u)).channel

/-- The comparison data are local and may differ between occurrences. -/
structure Perturbation (n m t r : ℕ) where
  scale : Clock n m t r → ℝ
  nonneg : ∀ i, 0 ≤ scale i
  device : Mode → Plant n m t r
  start : ∀ i a, Compare (scale (.inl i, a)) (fun u => (device u).start i a)
  body : ∀ v i a, Compare (scale (.inr (.inl (v, i)), a)) (fun u => (device u).body v i a)
  stop : ∀ i a, Response True (scale (.inr (.inr i), a))
    (fun u => ((device u).stop i a (flag u)).channel)

variable {n m t r k : ℕ}

theorem flagged (x : Clock n m t r → Mode) (i : Root n m t) (a : Address (width m) r) :
    Address.get (flags (marked x) i) a = flag (x (i, a)) := by
  rw [flags, Address.faultLabels, Address.get_label]
  simp [marked]
  rfl

theorem one_change {A X Y : Type} [DecidableEq A] [DecidableEq X] [Fintype X]
    (x : A → Mode) (i j : A) (δ : A → ℝ) (K : Mode → KrausFamily X Y)
    (h : Response True (δ j) K) :
    Response (j = i) (δ i) (fun u => K (update x i u j)) := by
  by_cases he : j = i
  · subst j
    simpa only [update_self] using h.extend (fun _ => (rfl : i = i))
  · simp only [update_of_ne he]
    exact Response.const _ _ _

theorem one_change_flag {A X Y : Type} [DecidableEq A] [DecidableEq X] [Fintype X]
    (x : A → Mode) (i j : A) (δ : A → ℝ) (K : Mode → Bool → KrausFamily X Y)
    (h : Response True (δ j) (fun u => K u (flag u))) (f : Mode → Bool)
    (he : ∀ u, f u = flag (update x i u j)) :
    Response (j = i) (δ i) (fun u => K (update x i u j) (f u)) := by
  rw [funext he]
  exact one_change x i j δ _ h

namespace Perturbation

variable (b : Perturbation n m t r)

def install (x : Clock n m t r → Mode) : Plant n m t r where
  start i a := (b.device (x (.inl i, a))).start i a
  body v i a := (b.device (x (.inr (.inl (v, i)), a))).body v i a
  stop i a := (b.device (x (.inr (.inr i), a))).stop i a

theorem single (x : Clock n m t r → Mode) (j : Clock n m t r) :
    PlantResponse (fun i => i = j) (b.scale j)
      (fun u => marked (update x j u)) (fun u => b.install (update x j u)) := by
  constructor
  · intro i a I O _ _ _ _ g
    exact one_change_flag x j (.inl i, a) b.scale
      (fun u f => ((b.device u).start i a g f).channel) (b.start i a g)
      (fun u => Address.get (flags (marked (update x j u)) (.inl i)) a)
      (fun u => flagged _ _ a)
  · intro v i a I O _ _ _ _ g
    exact one_change_flag x j (.inr (.inl (v, i)), a) b.scale
      (fun u f => ((b.device u).body v i a g f).channel) (b.body v i a g)
      (fun u => Address.get (flags (marked (update x j u)) (.inr (.inl (v, i)))) a)
      (fun u => flagged _ _ a)
  · intro i a
    exact one_change_flag x j (.inr (.inr i), a) b.scale
      (fun u f => ((b.device u).stop i a f).channel) (b.stop i a)
      (fun u => Address.get (flags (marked (update x j u)) (.inr (.inr i))) a)
      (fun u => flagged _ _ a)

variable (p : Program n m t) (z : Data n m) (ρ : Matrix (State n m r) (State n m r) ℂ)

def observe (x : Clock n m t r → Mode) : Data n m → ℝ :=
  observed p z (marked x) (b.install x) ρ

theorem difference : Difference (b.observe p z ρ) b.scale := by
  intro i x
  have he := simulate_response p z (fun a => a = i) _ _
    (fun _ _ h h' => h.trans h'.symm) (b.single x i)
  exact he.readout ρ decode

theorem output_dist (hρ : ρ.PosSemidef) (ht : ρ.trace.re = 1) (x : Clock n m t r → Mode) :
    IsProbDist (b.observe p z ρ x) :=
  (simulate p z (marked x) (b.install x)).output_dist decode hρ ht

theorem clean (hm : 4 * k < m) (ht : ρ.trace.re = 1) (F : Finset (Clock n m t r))
    (hf : classify k F = ∅) :
    b.observe p z ρ (mask (fun _ => .actual) F) = point (computeProgram p z) := by
  rw [observe, marked_mask]
  exact observed_good hm _ _ _ hf ht

theorem empty (n m t r k : ℕ) : classify k (∅ : Finset (Clock n m t r)) = ∅ := by
  apply (sparse_roots _).mpr
  intro i
  have he : flags (∅ : Finset (Clock n m t r)) i = Labels.constant false r := by
    have h (u : ℕ) : Address.label (fun _ : Address (width m) u => false) =
        Labels.constant false u := by
      induction u with
      | zero => rfl
      | succ u ih => exact funext fun _ => ih
    simp [flags, Address.faultLabels, h]
  rw [he]
  exact Labels.sparse_empty

/-- Signed error for a fixed number of levels, before the final
choice of accuracy and circuit resources. -/
theorem error (hk : 0 < k) (hm : 4 * k < m)
    (hd : ∀ i, 2 * b.scale i ≤ limit (width m)) (hρ : ρ.PosSemidef) (ht : ρ.trace.re = 1) :
    statDist (b.observe p z ρ (fun _ => .actual)) (point (computeProgram p z)) ≤
      (1 / 2) * ((1 + rate (width m) k (limit (width m)) r) ^ roots n m t - 1) := by
  rw [← card_root]
  exact readout_le _ hk (b.difference p z ρ) b.nonneg hd (b.output_dist p z ρ hρ ht)
    (empty _ _ _ _ _) _ (b.clean p z ρ hm ht)

end Perturbation

end

end FTQCLean.AharonovBenOr.Repetition
