/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.ReturnChannel
import FTQCLean.Machine.Transport.Cat.Clock

/-!
# Joint fault budget before and after readout

A single decoder tag pays for errors affecting a data qubit both
before and after the classical record has been made. The return
dynamics may depend on that record. The detector report and the
discarded state of the measured atoms have separate output indices.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome
  AmplitudeMasks
open PermutationCat.Quantum (MassBound)
open PersistentEnv (Joint envBlock envBlockLM)
open scoped MatrixOrder Kronecker ComplexOrder

namespace AtomArray.Transport.Cat.Timeline

noncomputable section

open Contacts
open Cat.Cells
open Perturbations (Raw read)

variable {J K Q V E : Type} {s T n nx nz : ℕ} {η : ℝ}
  [Fintype J] [Fintype K] [Fintype Q] [Fintype V] [Fintype E]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V] [DecidableEq E]
  {C : CSSCode Q} {D : Quantum.Design C J K V (s + 1)}
  {τ : Perm (Fin s)} {cx : Ports D.Aᵀ (Fin nx)} {cz : Ports D.Bᵀ (Fin nz)}

set_option synthInstance.maxSize 1024

abbrev Result (J K V : Type) (s : ℕ) := Raw J K V s × Raw J K V s

def reports (y : Fin T → Result J K V s) := read fun t => (y t).1

/-- The return noise can depend on the record. The projected state
is retained as part of the joint quantum system up to final discard. -/
structure Device (L : Plan D τ cx cz) (E : Type) [Fintype E] [DecidableEq E] (n : ℕ) where
  w : L.Rates
  w' : Fin n → Q → ℝ
  before : L.Noise E w
  after : Raw J K V s → ∀ k, Return.Pulse (W (Tips J K V) s) E (w' k)

namespace Device

variable (L : Plan D τ cx cz)

abbrev Slot (n : ℕ) := L.Location ⊕ (Fin n × Q)

/-- Return events share the data tag already used in preparation
and contacts. -/
def tag (v₀ : V) : Slot L n → Tag J K Q V s
  | .inl l => L.tag v₀ l
  | .inr (_,q) => (.inr (.inl q), .inl v₀)

variable {L} (P : Device L E n)

def rates : Slot L n → ℝ := Sum.elim (Function.uncurry P.w) (Function.uncurry P.w')

theorem nonneg (l : Slot L n) : 0 ≤ P.rates l := by
  cases l with
  | inl l => exact L.nonneg P.before l
  | inr l => exact (P.after 0 l.1).live.nonneg l.2

def row (a : Slot L n → Mode) (x : Result J K V s) : Joint Q E :=
  returning (L.unitary P.before (a ∘ Sum.inl)) (Return.execute (P.after x.1) (a ∘ Sum.inr)) x

theorem probability (hτ : ∀ j, τ j ≠ j) (a : Slot L n → Mode) (v : (Q → F2) × E → ℂ) :
    MassBound (a = fun _ => .actual) (mass fun x => P.row a x *ᵥ v) (star v ⬝ᵥ v) := by
  rw [mass, Fintype.sum_prod_type]
  simp only [row, returning, ← mulVec_mulVec]
  obtain ⟨hu,hf⟩ := L.gram P.before hτ (a ∘ Sum.inl)
  refine (MassBound.sum fun y => tail_bound (Return.gram (P.after y) (a ∘ Sum.inr)).1
    ?_ y (shot y (L.unitary P.before (a ∘ Sum.inl)) *ᵥ v)).trans (shot_bound hu ?_ v)
  · intro h
    exact (Return.gram _ _).2 (by rw [h]; rfl)
  · intro h
    exact hf (by rw [h]; rfl)

theorem varying : Grouped.Varying P.row P.rates := by
  intro l a ha
  unfold Split
  funext x
  change P.row (a .actual) x = P.row (a .ideal) x + (P.rates l : ℂ) • P.row (a .fault) x
  cases l with
  | inl l =>
    have h (m : Mode) : a m ∘ Sum.inr = a .actual ∘ Sum.inr :=
      funext fun j => ha.away _ (by simp) _
    have hs := L.varies P.before l (fun m => a m ∘ Sum.inl)
      ⟨ha.here, fun j hj => ha.away _ (by simpa using hj)⟩
    rw [row, row, row, h .ideal, h .fault]
    exact ((hs.map (shot x.1)).left _)
  | inr l =>
    have h (m : Mode) : a m ∘ Sum.inl = a .actual ∘ Sum.inl :=
      funext fun j => ha.away _ (by simp) _
    have hs := Return.varies (P.after x.1) l (fun m => a m ∘ Sum.inr)
      ⟨ha.here, fun j hj => ha.away _ (by simpa using hj)⟩
    rw [row, row, row, h .ideal, h .fault]
    rw [Split] at hs
    simp only [returning, tailBlock, hs, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    rfl

variable (v₀ : V)

/-- Integrated amplitude bound at each tag. -/
def Budget (η : ℝ) : Prop := ∀ i, Grouped.load (tag L v₀) P.rates i ≤ η

theorem budget_of_profile (r : L.Tick → ℝ) (r' : Fin n → ℝ)
    (hr : ∀ d, 0 ≤ r d) (hr' : ∀ k, 0 ≤ r' k)
    (hw : ∀ d i, P.w d i ≤ r d)
    (h₀ : ∀ d i, locations D d.1 i = ∅ → P.w d i = 0)
    (hw' : ∀ k q, P.w' k q ≤ r' k) :
    P.Budget v₀ ((∑ d, r d) + ∑ k, r' k) := by
  intro i
  rw [Grouped.load, Fintype.sum_sum_type]
  refine add_le_add (L.budget_of_profile v₀ _ _ hr hw h₀ i) ?_
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun k _ => ?_
  by_cases h : ∃ q, tag L v₀ (.inr (k,q)) = i
  · obtain ⟨q,rfl⟩ := h
    rw [sum_eq_single_of_mem q (mem_univ _) ?_, ite_eq_left rfl]
    · exact hw' k q
    · intro j _ hj
      simp [tag, hj]
  · refine (sum_eq_zero fun q _ => ?_).trans_le (hr' k)
    exact ite_eq_right (fun he => h ⟨q,he⟩)

def grouped (η : ℝ) (a : Tag J K Q V s → Mode) :=
  Grouped.group (tag L v₀) P.rates P.row η a

theorem actual :
    P.grouped v₀ η (fun _ => .actual) = P.row (fun _ => .actual) :=
  Grouped.actual _ _ _

theorem split (h : P.Budget v₀ η) (x : Result J K V s) :
    Expands (fun a => P.grouped v₀ η a x) η := by
  intro i a ha
  exact congrFun (Grouped.expands _ _ _ P.varying P.nonneg h i a ha) x

theorem total (hτ : ∀ j, τ j ≠ j) (hη : 0 ≤ η) (h : P.Budget v₀ η)
    (a : Tag J K Q V s → Mode) (v : (Q → F2) × E → ℂ) :
    MassBound (a = fun _ => .actual) (mass fun x => P.grouped v₀ η a x *ᵥ v)
      (star v ⬝ᵥ v) := by
  refine ⟨Grouped.instrument _ _ _ (fun b w => (P.probability hτ b w).le)
    hη P.nonneg h a v, ?_⟩
  rintro rfl
  rw [actual]
  exact (P.probability hτ _ v).eq rfl

theorem allowed (hτ : ∀ j, τ j ≠ j)
    (F : Finset (Site J K Q V (s + 1) T)) (y : Fin T → Result J K V s) (t : Fin T)
    (a : Slot L n → Mode) (h : ∀ l, a l ≠ .ideal → label (t, tag L v₀ l) ∈ F) (i j : E) :
    ((reports y).round F t).allows D.p D.a D.b (envBlock (P.row a (y t)) i j) := by
  refine returning_allowed _ _ ?_ ?_ i j
  · refine L.allowed_marks P.before hτ v₀ F (fun t => (y t).1) t _ ?_
    intro l hl
    rw [← L.label_tag]
    exact h (.inl l) hl
  · refine Return.support _ ?_
    intro k q hq
    rw [mem_damaged]
    intro hok
    have ha : Sum.inl v₀ ∈ localSet F (t, Sum.inr (Sum.inl q)) :=
      mem_localSet.mpr (h (.inr (k,q)) hq)
    exact notMem_empty _ (hok ▸ ha)

theorem valid (hτ : ∀ j, τ j ≠ j)
    (F : Finset (Fin T × Tag J K Q V s)) (y : Fin T → Result J K V s)
    (t : Fin T) (i j : E) :
    ((reports y).round (F.image label) t).allows D.p D.a D.b
      (envBlock (P.grouped v₀ η (fun u => pattern univ F (t,u)) (y t)) i j) := by
  change envBlockLM i j _ ∈ Submodule.span ℂ _
  simp only [grouped, Grouped.group, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul]
  refine Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ ?_
  refine P.allowed v₀ hτ _ y t _ ?_ i j
  intro l hl
  refine mem_image_of_mem _ ?_
  by_contra he
  exact hl (by simp [Grouped.expand, Grouped.assign, pattern, he])

section Memory

variable (P : Fin T → Device L E n) (ξ : E → ℂ)
  (hξ : star ξ ⬝ᵥ ξ = 1) (hτ : ∀ j, τ j ≠ j) (v₀ : V)
  (hη : 0 ≤ η) (hw : ∀ t, (P t).Budget v₀ η)

/-- Repeated extraction with a persistent bath. Classical processing
only receives the detector outputs. -/
def process : Quantum.Process D T (Fin T × Tag J K Q V s)
    ((Fin T → Result J K V s) × E) η :=
  Quantum.Process.ofMemory ξ hξ label reports (fun t => (P t).grouped v₀ η)
    (fun t => (P t).split v₀ (hw t))
    (fun t => (P t).total v₀ hτ hη (hw t))
    (fun F y t => (P t).valid v₀ hτ F y t)

theorem branch (y : (Fin T → Result J K V s) × E) :
    (process P ξ hξ hτ v₀ hη hw).branch (fun _ => .actual) y =
      PersistentEnv.exit ξ y.2
        (Quantum.evolve fun t => (P t).row (fun _ => .actual) (y.1 t)) := by
  simp only [process, Quantum.Process.ofMemory, actual]

end Memory

end Device

end

end AtomArray.Transport.Cat.Timeline
