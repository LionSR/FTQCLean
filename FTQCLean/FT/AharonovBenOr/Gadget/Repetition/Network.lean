/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.Compiler

/-!
# Parallel layers, input preparation and independent readout ports

The program has n banks of m wires. At each step a permutation can route
wires between banks, followed by arbitrary m-input, m-output basis gates.
This includes idle banks. Every time step has its own recovery. The input
layer loads a prescribed string from an *arbitrary* initial workspace.
Terminal readout has its own fault locations at every physical site.
-/

open Finset

namespace FTQCLean.AharonovBenOr.Repetition

noncomputable section

open SupportedChannel

abbrev Port (n m : ℕ) := Fin n × Fin m
abbrev Data (n m : ℕ) := Port n m → Bool
abbrev State (n m r : ℕ) := Bundle m r (Port n m)
abbrev Marks (n m r : ℕ) := Fin n → Labels (width m) r
abbrev Hardware (n m r : ℕ) := Fin n → Devices m r

structure Layer (n m : ℕ) where
  route : Equiv.Perm (Port n m)
  gate : Fin n → Gate (Fin m) (Fin m)

abbrev Program (n m t : ℕ) := Fin t → Layer n m

variable {m n t r k : ℕ}

def Layer.eval (s : Layer n m) (x : Data n m) : Data n m :=
  fun ij => s.gate ij.1 (fun j => x (s.route (ij.1, j))) ij.2

def load (z : Data n m) : Layer n m :=
  ⟨Equiv.refl _, fun i _ j => z (i, j)⟩

def computeProgram {n m : ℕ} : {t : ℕ} → Program n m t → Data n m → Data n m
  | 0, _, x => x
  | _ + 1, p, x => computeProgram (fun t => p t.succ) ((p 0).eval x)

def Near (k : ℕ) (x : State n m r) (z : Data n m) : Prop :=
  ∀ ij, Labels.SparseDisagreement k (x ij) (z ij)

def LayerRun (s : Layer n m) (F : Marks n m r) (x y : State n m r) : Prop :=
  ∀ i, Run m r (Function.Embedding.refl _) (s.gate i) (F i)
    (fun j => x (s.route (i, j))) (fun j => y (i, j))

def banks (e : Equiv.Perm (Port n m)) (r : ℕ) :
    State n m r ≃ (Fin n → Bundle m r (Fin m)) where
  toFun x i j := x (e (i, j))
  invFun v ij := v (e.symm ij).1 (e.symm ij).2
  left_inv x := by funext ij; simp
  right_inv v := by funext i j; simp

def layer (s : Layer n m) (F : Marks n m r) (d : Hardware n m r) :
    SupportedChannel (LayerRun s F) :=
  (parallel fun i => compile m r (Function.Embedding.refl _) (s.gate i) (F i) (d i)).rewire
    (banks s.route r) (banks (Equiv.refl _) r)

theorem LayerRun.near {s : Layer n m} {F : Marks n m r} {x y : State n m r}
    (h : LayerRun s F x y) (hm : 4 * k < m) (hf : ∀ i, Labels.Sparse k (F i))
    {z : Data n m} (hx : Near k x z) : Near k y (s.eval z) := by
  rintro ⟨i, j⟩
  exact (h i).close hm (hf i) (z := fun a => z (s.route (i, a)))
    (fun a => hx (s.route (i, a))) j

/-- In particular, initialization does not presuppose a clean encoded
state, a product input, or a functioning preparation at each site. -/
theorem loaded {z : Data n m} {F : Marks n m r} {x y : State n m r}
    (h : LayerRun (load z) F x y) (hm : 4 * k < m) (hf : ∀ i, Labels.Sparse k (F i)) :
    Near k y z := by
  rintro ⟨i, j⟩
  exact (h i).forced hm (hf i) j _ fun _ _ => rfl

def Steps {n m r : ℕ} : {t : ℕ} → Program n m t → (Fin t → Marks n m r) →
    State n m r → State n m r → Prop
  | 0, _, _, x, y => y = x
  | _ + 1, p, F, x, y =>
    ∃ z, LayerRun (p 0) (F 0) x z ∧ Steps (fun t => p t.succ) (fun t => F t.succ) z y

def execute {n m r : ℕ} : {t : ℕ} → (p : Program n m t) → (F : Fin t → Marks n m r) →
    (Fin t → Hardware n m r) → SupportedChannel (Steps p F)
  | 0, _, _, _ => embed (Function.Embedding.refl _)
  | _ + 1, p, F, d => (layer (p 0) (F 0) (d 0)).thenDo
      (execute (fun t => p t.succ) (fun t => F t.succ) (fun t => d t.succ))

theorem Steps.near {p : Program n m t} {F : Fin t → Marks n m r} {x y : State n m r}
    (h : Steps p F x y) (hm : 4 * k < m) (hf : ∀ t i, Labels.Sparse k (F t i))
    {z : Data n m} (hx : Near k x z) : Near k y (computeProgram p z) := by
  induction t generalizing x z with
  | zero =>
    have hy : y = x := h
    rw [hy]
    exact hx
  | succ t ih =>
    obtain ⟨v, hv, hw⟩ := h
    exact ih hw (fun t => hf t.succ) (hv.near hm (hf 0) hx)

/-- One actual single-bit terminal port. The channel can be chosen
adversarially on a marked site, even conditional on the global record. -/
abbrev Detector :=
  (f : Bool) → SupportedChannel (fun (x y : Bool) => f = false → y = x)

def cleanDetector : Detector :=
  fun _ => (compute (id : Bool → Bool)).weaken fun _ _ h _ => h

abbrev Detectors (m r : ℕ) := Address (width m) r → Detector

/-- A terminal readout uses just the last m of the padded child slots. -/
def Read {m : ℕ} : {r : ℕ} → Labels (width m) r → Labels m r → Labels m r → Prop
  | 0, F, x, y => F = false → y = x
  | _ + 1, F, x, y => ∀ j, Read (F (index m (.inr (.inr j)))) (x j) (y j)

def detector (m : ℕ) : (r : ℕ) → (F : Labels (width m) r) → Detectors m r →
    SupportedChannel (Read F)
  | 0, F, d => d () F
  | r + 1, F, d => parallel fun j : Fin m =>
      detector m r (F (index m (.inr (.inr j)))) (fun a => d (index m (.inr (.inr j)), a))

/-- The measured string is close with the sum of incoming and outgoing
budgets. The terminal ports do not require a fictitious perfect clock. -/
theorem Read.near {F : Labels (width m) r} {x y : Labels m r} {b : Bool}
    (h : Read F x y) (hf : Labels.Sparse k F) (hx : Labels.SparseDisagreement k x b) :
    Labels.SparseDisagreement (k + k) y b := by
  induction r with
  | zero =>
    have hy : y = x := h hf
    exact close_leaf.mpr (hy.trans (close_leaf.mp hx))
  | succ r ih =>
    rw [close_succ]
    apply le_trans _ ((card_union_le (erased k x b) (affected k F)).trans
      (Nat.add_le_add (close_succ.mp hx) (affected_le hf)))
    apply card_le_card
    intro j hj
    by_contra hb
    rw [mem_union, not_or] at hb
    exact mem_erased.mp hj (ih (h j) (sparse_at (.inr (.inr j)) hb.2)
      (by simpa only [mem_erased, not_not] using hb.1))

def decode (y : State n m r) : Data n m := fun ij => Labels.majority (y ij)

theorem decode_read {x y : State n m r} {z : Data n m}
    {F : Port n m → Labels (width m) r} (hm : 4 * k < m)
    (h : ∀ ij, Read (F ij) (x ij) (y ij)) (hf : ∀ ij, Labels.Sparse k (F ij))
    (hx : Near k x z) : decode y = z :=
  Labels.majority_array (k := k + k) (by omega) y z fun ij =>
    (h ij).near (hf ij) (hx ij)

end

end FTQCLean.AharonovBenOr.Repetition
