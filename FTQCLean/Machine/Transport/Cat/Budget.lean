/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Cat.Timeline

/-!
# Fault tolerance for an array with a nonuniform noise budget

Group the interactions by the decoder tag they consume. For example,
all data errors of one atom in a round share a tag, from the first
preparation step through the waits before readout. The sum of local
error amplitudes at a tag is charged once. No bath reset is used.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome
  AmplitudeMasks
open PermutationCat.Quantum (MassBound evolve)
open PersistentEnv (Joint envBlock envBlockLM)
open scoped MatrixOrder

namespace AtomArray.Transport.Cat.Timeline

noncomputable section

open Contacts
open Cat.Cells
open Perturbations (Cut address charge bankIndex Raw read)

variable {J K Q V E A : Type} {s T nx nz : ℕ} {η : ℝ}

/-- All the decoder tags within a round. -/
abbrev Tag (J K Q V : Type) (s : ℕ) := (J ⊕ Q ⊕ K) × Loc V (s + 1)

def label : Fin T × Tag J K Q V s → Site J K Q V (s + 1) T
  | (t,i,j) => ((t,i),j)

variable [Fintype J] [Fintype K] [Fintype Q] [Fintype V] [Fintype E]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V] [DecidableEq E]
  {C : CSSCode Q} {D : Quantum.Design C J K V (s + 1)}
  {τ : Perm (Fin s)} {cx : Ports D.Aᵀ (Fin nx)} {cz : Ports D.Bᵀ (Fin nz)}

omit [DecidableEq V] in
theorem label_size (i : Node J K Q T) :
    #(Quantum.near (label (s := s) (V := V)) i) ≤ (s + 2) * Fintype.card V := by
  have hi : Set.InjOn (fun l : Fin T × Tag J K Q V s => l.2.2)
      ↑(Quantum.near (label (s := s) (V := V)) i) := by
    rintro ⟨t,m,a⟩ hx ⟨t',m',a'⟩ hy he
    have hh := ((Quantum.mem_near _).mp hx).trans ((Quantum.mem_near _).mp hy).symm
    simp only [label, Prod.mk.injEq] at hh he ⊢
    exact ⟨hh.1, hh.2, he⟩
  have h := card_le_card_of_injOn _ (fun _ _ => mem_univ _) hi
  rw [card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  exact h.trans_eq (by ring)

-- Matrices on the entire register include both banks and their flags.
set_option synthInstance.maxSize 1024

namespace Plan

variable (L : Plan D τ cx cz)

/-- Tag of one microscopic coupling. -/
def tag (v₀ : V) : L.Location → Tag J K Q V s
  | (d, .inl i) =>
    let x := address (charge (cut d.1) i)
    (bankIndex Q x.1, x.2)
  | (_, .inr q) => (.inr (.inl q), .inl v₀)

theorem label_tag (v₀ : V) (t : Fin T) (l : L.Location) :
    label (t, L.tag v₀ l) = L.mark v₀ (t,l) := by
  rcases l with ⟨d,i | q⟩ <;> rfl

abbrev Rates := L.Tick → Index Q (Tips J K V) → ℝ

/-- The total strength allowed at one charge. -/
def Budget (v₀ : V) (w : L.Rates) (η : ℝ) : Prop :=
  ∀ i, Grouped.load (L.tag v₀) (Function.uncurry w) i ≤ η

variable {w : L.Rates} (P : L.Noise E w) (v₀ : V)

include P in
theorem nonneg (l : L.Location) : 0 ≤ Function.uncurry w l :=
  (P l.1).nonneg l.2

def grouped (η : ℝ) (a : Tag J K Q V s → Mode) (y : Raw J K V s) :=
  shot y (Grouped.group (L.tag v₀) (Function.uncurry w) (L.unitary P) η a)

theorem grouped_split (h : L.Budget v₀ w η) (y : Raw J K V s) :
    Expands (fun a => L.grouped P v₀ η a y) η := by
  intro i a ha
  exact (Grouped.expands _ _ _ (L.varies P) (L.nonneg P) h i a ha).map (shot y)

theorem actual (y : Raw J K V s) :
    L.grouped P v₀ η (fun _ => .actual) y = L.row P (fun _ => .actual) y := by
  rw [grouped, Grouped.actual, row]

theorem grouped_probability (hτ : ∀ j, τ j ≠ j) (hη : 0 ≤ η) (h : L.Budget v₀ w η)
    (a : Tag J K Q V s → Mode) (v : (Q → F2) × E → ℂ) :
    MassBound (a = fun _ => .actual) (mass fun y => L.grouped P v₀ η a y *ᵥ v)
      (star v ⬝ᵥ v) := by
  refine shot_bound (Grouped.gram _ _ _ (fun b => (L.gram P hτ b).1)
    hη (L.nonneg P) h a) ?_ v
  intro ha
  rw [ha, Grouped.actual]
  exact (L.gram P hτ _).2 rfl

theorem grouped_valid (hτ : ∀ j, τ j ≠ j)
    (F : Finset (Fin T × Tag J K Q V s)) (y : Fin T → Raw J K V s)
    (t : Fin T) (i j : E) :
    ((read y).round (F.image label) t).allows D.p D.a D.b
      (envBlock (L.grouped P v₀ η (fun u => pattern univ F (t,u)) (y t)) i j) := by
  change envBlockLM i j _ ∈ Submodule.span ℂ _
  simp only [grouped, Grouped.group, map_sum, map_smul]
  refine Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ ?_
  refine L.allowed_marks P hτ v₀ _ y t _ ?_ i j
  intro l hl
  rw [← L.label_tag]
  refine mem_image_of_mem _ ?_
  by_contra he
  exact hl (by simp [Grouped.expand, Grouped.assign, pattern, he])

end Plan

namespace Plan

variable (L : Plan D τ cx cz) {w : Fin T → L.Rates}
  (P : ∀ t, L.Noise E (w t)) (ξ : E → ℂ)

/-- The real sequence of readouts. The same bath is carried through all
the rounds and traced only at the end. -/
def run (y : (Fin T → Raw J K V s) × E) :=
  PersistentEnv.exit ξ y.2 (evolve fun t => L.row (P t) (fun _ => .actual) (y.1 t))

def corrected (y : Quantum.Process.Outcome J K ((Fin T → Raw J K V s) × E)) :=
  D.recovery (read y.1.1) y.2 * L.run P ξ y.1

variable [Fintype A] [DecidableEq A]

/-- Physical state after the final ideal recovery, with a reference. -/
def output (ψ : (Q → F2) × A → ℂ) :=
  ∑ y, vecMulVec (ClusterChannels.act (L.corrected P ξ y) ψ)
    (star (ClusterChannels.act (L.corrected P ξ y) ψ))

/-- Destructive readout of the physical data and classical decoding
with no final ideal check round. -/
def destructive (ψ : (Q → F2) × A → ℂ) :=
  ∑ y : (Fin T → Raw J K V s) × E, Quantum.observe (D.readZ (read y.1))
    (ClusterChannels.act (L.run P ξ y) ψ)

variable (hξ : star ξ ⬝ᵥ ξ = 1) (hτ : ∀ j, τ j ≠ j) (v₀ : V)
  (hη : 0 ≤ η) (hw : ∀ t, L.Budget v₀ (w t) η)

/-- Compress the fault expansion without changing the implementation. -/
def groupedProcess : Quantum.Process D T (Fin T × Tag J K Q V s)
    ((Fin T → Raw J K V s) × E) η :=
  Quantum.Process.ofMemory ξ hξ label read (fun t => L.grouped (P t) v₀ η)
    (fun t => L.grouped_split (P t) v₀ (hw t))
    (fun t => L.grouped_probability (P t) v₀ hτ hη (hw t))
    (fun F y t => L.grouped_valid (P t) v₀ hτ F y t)

theorem branch (y : (Fin T → Raw J K V s) × E) :
    (L.groupedProcess P ξ hξ hτ v₀ hη hw).branch (fun _ => .actual) y =
      L.run P ξ y := by
  simp only [groupedProcess, Quantum.Process.ofMemory, run, actual]

theorem output_eq (ψ : (Q → F2) × A → ℂ) :
    (L.groupedProcess P ξ hξ hτ v₀ hη hw).output ψ = L.output P ξ ψ := by
  simp only [Quantum.Process.output, Quantum.Process.vectors, Quantum.Process.corrected,
    branch, output, corrected]
  rfl

theorem destructive_eq (ψ : (Q → F2) × A → ℂ) :
    (L.groupedProcess P ξ hξ hτ v₀ hη hw).destructive ψ = L.destructive P ξ ψ := by
  simp only [Quantum.Process.destructive, Quantum.Process.raw, branch, destructive]
  rfl

include hξ hτ hη hw in
/-- An arbitrary reference and a common quantum bath. The bound uses
the sum of the elementary perturbation strengths at each decoder tag. -/
theorem traceDistance_le_sectors
    {ψ : (Q → F2) × A → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hc : ClusterChannels.act C.toStabCode.projector ψ = ψ)
    {r c d : ℕ} {u z b : ℝ} (hd : C.toStabCode.DistGE d)
    (hwA : ∀ j, hammingNorm (D.A j) ≤ r) (hwB : ∀ j, hammingNorm (D.B j) ≤ r)
    (hcA : ∀ q, hammingNorm (D.A.col q) ≤ c) (hcB : ∀ q, hammingNorm (D.B.col q) ≤ c)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (ha : η ≤ SyndromeTransfer.budget (degree r r c c) ((s + 2) * Fintype.card V)
      1 u b * z) :
    traceDistance (vecMulVec ψ (star ψ)) (L.output P ξ ψ) ≤
      3 * (Real.exp (z ^ d * (Fintype.card (Node J K Q T) * u)) - 1) := by
  rw [← L.output_eq P ξ hξ hτ v₀ hη hw]
  exact (L.groupedProcess P ξ hξ hτ v₀ hη hw).traceDistance_le_sectors hd hwA hwB hcA hcB
    label_size hψ hc hu hu' hb hz hz' hη ha

include hξ hτ hη hw in
/-- Destructive readout with a nonuniform noise profile. Only the X
distance enters. -/
theorem destructive_distance
    {ψ : (Q → F2) × A → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hc : ClusterChannels.act C.toStabCode.projector ψ = ψ)
    {r r' c c' d : ℕ} {u z b : ℝ} (hd : C.XDistGE d)
    (hwA : ∀ j, hammingNorm (D.A j) ≤ r) (hwB : ∀ j, hammingNorm (D.B j) ≤ r')
    (hcA : ∀ q, hammingNorm (D.A.col q) ≤ c) (hcB : ∀ q, hammingNorm (D.B.col q) ≤ c')
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (ha : η ≤ SyndromeTransfer.budget (degree r r' c c') ((s + 2) * Fintype.card V)
      1 u b * z) :
    traceDistance (L.destructive P ξ ψ) (Quantum.observe (Quantum.label C) ψ) ≤
      Real.exp (z ^ d * (Fintype.card (Node J K Q T) * u)) - 1 := by
  rw [← L.destructive_eq P ξ hξ hτ v₀ hη hw]
  exact (L.groupedProcess P ξ hξ hτ v₀ hη hw).destructive_distance hd hwA hwB hcA hcB
    label_size hψ hc hu hu' hb hz hz' hη ha

end Plan

end

end AtomArray.Transport.Cat.Timeline
