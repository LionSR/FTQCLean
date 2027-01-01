/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/

import FTQCLean.Machine.Transport.Rail.FieldBath
import FTQCLean.Machine.Transport.Rail.Stencil

/-!
# How many field residuals reach one charge

A primary at a contact is billed to the data qubit it touches.
Every other primary is billed to its current factory cell or its
own data charge. The bound depends on column incidence and the
number of comparison pulses.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome
  AmplitudeMasks
open PermutationCat.Quantum (MassBound evolve)
open PersistentEnv (Joint envBlock envBlockLM)
open scoped MatrixOrder Kronecker ComplexOrder

namespace AtomArray.Transport.Rail

noncomputable section

open Cat Cat.Contacts Cat.Cells
open Cat.Timeline (Tag label charges shot)
open Cat.Perturbations (Raw read)

variable {J K Q V : Type} {s nx nz : ℕ}
  [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]
  {C : CSSCode Q}
  (D : Quantum.Design C J K V (s + 1)) (v₀ : V) (t : Fin (s + 3))

set_option synthInstance.maxSize 2048

local notation "A" => Register J K Q V s

local notation "I" => Tag J K Q V s
local notation "Tip" => Tips J K V

namespace Exposure

open Cat.Perturbations (address bankIndex charge neighbors)

omit [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V] in
private theorem tip {a b : Bool × Tip} (h : bill (Q := Q) v₀ t (.inl a) = bill v₀ t (.inl b)) :
    a.2 = b.2 := by
  rcases a with ⟨ha,j | k,v⟩ <;> rcases b with ⟨hb,j' | k',v'⟩ <;>
    simp only [bill] at h <;> cases hc : cut t <;> cases ha <;> cases hb <;>
      simp [hc, charge, address, bankIndex] at h ⊢ <;> grind

omit [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V] in
private theorem distinct (a : Bool × Tip) (q : Q) :
    bill v₀ t (.inl a) ≠ bill v₀ t (.inr q) := by
  rcases a with ⟨b,j | k,v⟩ <;> cases hc : cut t <;> cases b <;>
    simp [bill, hc, address, charge, bankIndex]

private def kind : W Tip s → Unit ⊕ Unit ⊕ Fin s
  | .inl _ => .inl ()
  | .inr (.inl _) => .inr (.inl ())
  | .inr (.inr (i,_)) => .inr (.inr i)

omit [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V] in
private theorem recover (p : Fin (s + 1) → Perm Tip) {x y : W Tip s}
    (he : kind x = kind y)
    (ho : (owner p (cut t) x).2 = (owner p (cut t) y).2) : x = y := by
  rcases x with x | x | ⟨i,x⟩ <;> rcases y with y | y | ⟨j,y⟩ <;>
    cases h : cut t <;> simp [kind, owner, h] at he ho ⊢ <;> simp_all

private theorem ancilla {a : Bool × Tip} {w : A} (h : w ∈ locations D t (.inl a)) :
    ∃ x, w = .inr x ∧ owner (Batch.parallel (J ⊕ K) D.p) (cut t) x = a := by
  cases t using Fin.lastCases with
  | cast => rcases w with q | w <;> simp [locations, pre, cut] at h ⊢; grind
  | last => rcases w with q | w <;> simp [locations, post, cut] at h ⊢; grind

private theorem on_data (q : Q) :
    locations D t (.inr q) ⊆ neighbors D q := by
  cases t using Fin.lastCases with
  | cast =>
    rintro (q' | w) h <;> simp [locations, pre, neighbors] at h ⊢
    grind
  | last => rw [locations, Fin.snoc_last, post]

variable (cx : Ports D.Aᵀ (Fin nx)) (cz : Ports D.Bᵀ (Fin nz))

private def port (q : Q) : A → Option (Fin nx ⊕ Fin nz)
  | .inr (.inl (.inl j, _)) => some (.inl (cx.arm q j))
  | .inr (.inl (.inr k, _)) => some (.inr (cz.arm q k))
  | _ => none

omit [DecidableEq J] [DecidableEq K] [DecidableEq Q] in
private theorem ports (q : Q) :
    Set.InjOn (port D cx cz q) (neighbors D q : Set A) := by
  classical
  simp only [Set.InjOn, mem_coe, neighbors]
  rintro (u | ⟨j | k,v⟩ | r) hu (w | ⟨j' | k',v'⟩ | r') hw he <;>
    simp only [mem_data, mem_x, mem_z, flag_notMem, Affected, ne_eq, not_not, ← and_assoc,
      exists_eq_right, port, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq] at hu hw he ⊢
  · exact hu.trans hw.symm
  · obtain ⟨hj,rfl⟩ := hu
    obtain ⟨hj',rfl⟩ := hw
    obtain rfl := cx.inj q _ _ hj hj' he
    simp
  · obtain ⟨hk,rfl⟩ := hu
    obtain ⟨hk',rfl⟩ := hw
    obtain rfl := cz.inj q _ _ hk hk' he
    simp

include cx cz in
theorem live_card (l : I) :
    (live D v₀ t l).card ≤ max (s + 2) (1 + nx + nz) := by
  by_cases hd : ∃ q : Q, bill v₀ t (.inr q) = l
  · obtain ⟨q,rfl⟩ := hd
    have hs : live D v₀ t (bill v₀ t (.inr q)) ⊆ neighbors D q := by
      intro w hw
      obtain ⟨a,ha,h⟩ := mem_biUnion.mp hw
      have he := (mem_filter.mp ha).2
      rcases a with i | u
      · exact (distinct v₀ t i q he).elim
      · have hu : u = q := by simpa [bill] using he
        exact hu ▸ on_data D t u h
    have he := card_le_card_of_injOn (port D cx cz q) (fun _ _ => mem_univ _) (ports D cx cz q)
    refine (card_le_card hs).trans (he.trans ?_)
    simp only [card_univ, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  · let g : A → Unit ⊕ Unit ⊕ Fin s := Sum.elim (fun _ => .inl ()) kind
    have hc (w) (h : w ∈ live D v₀ t l) :
        ∃ x, w = .inr x ∧ bill (Q := Q) v₀ t
          (.inl (owner (Batch.parallel (J ⊕ K) D.p) (cut t) x)) = l := by
      obtain ⟨a,ha,hw⟩ := mem_biUnion.mp h
      have he := (mem_filter.mp ha).2
      rcases a with i | u
      · obtain ⟨x,rfl,rfl⟩ := ancilla D t hw
        exact ⟨_,rfl,he⟩
      · exact (hd ⟨u,he⟩).elim
    have hi : Set.InjOn g ↑(live D v₀ t l) := by
      intro w hw v hv he
      obtain ⟨x,rfl,hx⟩ := hc w hw
      obtain ⟨y,rfl,hy⟩ := hc v hv
      exact congrArg Sum.inr (recover t _ he (tip v₀ t (hx.trans hy.symm)))
    refine (card_le_card_of_injOn g (fun _ _ => mem_univ _) hi).trans ?_
    simp only [card_univ, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    omega

def tag (a : A) : I := Classical.choose (live_cover D v₀ t a)

variable (σ : Supply Q (Tips J K V) s)

theorem placed (a : A) : Sum.inl a ∈ cell σ D v₀ t (tag D v₀ t a) :=
  inl_mem_disjSum.mpr (Classical.choose_spec (live_cover D v₀ t a))

include cx cz in
theorem load (l : I) :
    (univ.filter fun a => tag D v₀ t a = l).card ≤ max (s + 2) (1 + nx + nz) := by
  refine (card_le_card ?_).trans (live_card D v₀ t cx cz l)
  intro a ha
  rw [← (mem_filter.mp ha).2]
  exact Classical.choose_spec (live_cover D v₀ t a)

variable {E : Type} [Fintype E] [DecidableEq E] {ε : ℝ}

def collect {θ : E → Register J K Q V s → ℝ} (he : 0 ≤ ε) (h : ∀ i a, ‖θ i a‖ ≤ ε) :
    PersistentEnv.Burst (cell σ D v₀ t) E (fun _ => (max (s + 2) (1 + nx + nz) : ℕ) * ε) :=
  FieldBath.grouped (tag D v₀ t) (placed D v₀ t σ) (load D v₀ t cx cz) he h

theorem actual {θ : E → Register J K Q V s → ℝ} (he : 0 ≤ ε) (h : ∀ i a, ‖θ i a‖ ≤ ε) :
    (collect D v₀ t cx cz σ he h).eval (fun _ => .actual) =
      FieldBath.field (FieldBath.primary σ.Atom θ) :=
  FieldBath.grouped_actual (tag D v₀ t) (placed D v₀ t σ) (load D v₀ t cx cz) he h

end Exposure

namespace Stencil

variable {P M E : Type} [Fintype M] [DecidableEq M] [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E] {k : ℕ} (S : Stencil M (s + 3) k)

local notation "R" => Stack.Atoms Q P s M

/-- The balanced part of a field controlled coherently by a bath register. -/
def response (θ : E → R → ℝ) :
    Collective.Response (Stack.shield (allocate t : Q ⊕ W P s ↪ Stock Q P s) S.word) E where
  U := FieldBath.field fun i => Stack.profile (allocate t) S.word (θ i ∘ Sum.inr)
  unitary := FieldBath.gram _
  blocks i j := by
    rw [FieldBath.block]
    split
    · rw [Stack.diagonal_wave, Stack.wave_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · exact Submodule.zero_mem _

theorem factor_field (θ : E → R → ℝ) :
    FieldBath.field θ = FieldBath.field (FieldBath.primary (M × Stock Q P s)
      fun e => S.defect t (θ e)) * (S.response t θ).U := by
  rw [response, ← FieldBath.field_add]
  exact congrArg FieldBath.field (funext fun i => S.split t (θ i))

end Stencil

end

end AtomArray.Transport.Rail
