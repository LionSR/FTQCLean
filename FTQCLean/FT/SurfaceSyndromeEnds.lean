/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeLayer

/-!
# Native ancilla preparation and recorded readout

The targets are prepared in zero and measured in the computational basis.
Every outcome is kept, including the outcomes with zero probability. The data
have one onsite slot at each end, used for an idle or a basis change.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

namespace Scan

variable {P C : Type} [Fintype P] [Fintype C] [DecidableEq P] [DecidableEq C]

def Boundary (P C : Type) : C ⊕ P → Type := Sum.elim (fun _ => Unit) (fun _ => F2)
instance (w : C ⊕ P) : Fintype (Boundary P C w) := by
  cases w <;> dsimp [Boundary] <;> infer_instance
instance (w : C ⊕ P) : DecidableEq (Boundary P C w) := by
  cases w <;> dsimp [Boundary] <;> infer_instance

def label (x : P → F2) : Config (Boundary P C)
  | .inl _ => ()
  | .inr q => x q

private def prepSite : (w : C ⊕ P) → KrausFamily (Boundary P C w) F2
  | .inl _ => .single fun a _ => if a = 0 then 1 else 0
  | .inr _ => .single (1 : Matrix F2 F2 ℂ)

private def endSite : (w : C ⊕ P) → KrausFamily F2 (Boundary P C w)
  | .inl _ => ⟨F2, fun b _ a => if b = a then 1 else 0⟩
  | .inr _ => .single (1 : Matrix F2 F2 ℂ)

variable (S : Scan P C)

def prepare : Layer S.grid KrausGate (Boundary P C) (Live P C) := .ofOnsite prepSite
def readout : Layer S.grid KrausGate (Live P C) (Boundary P C) := .ofOnsite endSite

def ready : S.prepare.Index :=
  ⟨fun b => False.elim (notMem_empty _ b.property), fun w => by rcases w with ⟨_|_, _⟩ <;> exact ()⟩

def atRead (s : C → F2) : S.readout.Index :=
  ⟨fun b => False.elim (notMem_empty _ b.property), fun w => by
    rcases w with ⟨r|q, _⟩
    · exact s r
    · exact ()⟩

def outcome (i : S.readout.Index) (j : C) : F2 :=
  i.2 ⟨.inl j, by simp [readout, Layer.ofOnsite]⟩

omit [Fintype P] [Fintype C] [DecidableEq P] [DecidableEq C] in
theorem pack_eq (a : C → F2) (x : P → F2) (w : C ⊕ P → F2) :
    Sum.elim a x = w ↔ (∀ r, a r = w (.inl r)) ∧ (∀ q, x q = w (.inr q)) := by
  constructor
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rintro ⟨h, k⟩
    funext v
    cases v <;> solve | apply h | apply k

theorem prepare_apply (i : S.prepare.Index) (x : P → F2) (w : C ⊕ P → F2) :
    S.prepare.kraus KrausGate.ev i w (label x) =
      if w = Sum.elim (0 : C → F2) x then 1 else 0 := by
  erw [Layer.kraus_ofOnsite (Γ := S.grid) (G := KrausGate) KrausGate.ev prepSite,
    piKronecker_apply, Fintype.prod_sum_type]
  change (∏ j, if w (.inl j) = 0 then (1 : ℂ) else 0) *
    (∏ q, (1 : Matrix F2 F2 ℂ) (w (.inr q)) (x q)) = _
  simp only [Matrix.one_apply, Fintype.prod_boole]
  have h : (w = Sum.elim (0 : C → F2) x) ↔
      (∀ j, w (.inl j) = 0) ∧ (∀ q, w (.inr q) = x q) := by
    rw [eq_comm, pack_eq]
    exact and_congr (forall_congr' fun _ => eq_comm) (forall_congr' fun _ => eq_comm)
  simp only [h]
  split_ifs <;> simp_all

theorem read_apply (i : S.readout.Index) (y : P → F2) (w : C ⊕ P → F2) :
    S.readout.kraus KrausGate.ev i (label y) w = if Sum.elim (S.outcome i) y = w then 1 else 0 := by
  erw [Layer.kraus_ofOnsite (Γ := S.grid) (G := KrausGate) KrausGate.ev endSite,
    piKronecker_apply, Fintype.prod_sum_type]
  change (∏ j, if S.outcome i j = w (.inl j) then (1 : ℂ) else 0) *
    (∏ q, (1 : Matrix F2 F2 ℂ) (y q) (w (.inr q))) = _
  simp only [Matrix.one_apply, Fintype.prod_boole, pack_eq]
  split_ifs <;> simp_all


/-- The readout index contains exactly the recorded bits. -/
def readEquiv : S.readout.Index ≃ (C → F2) where
  toFun := S.outcome
  invFun := S.atRead
  right_inv _ := rfl
  left_inv i := by
    apply Prod.ext
    · exact funext fun b => False.elim (notMem_empty _ b.property)
    · funext w
      rcases w with ⟨_|_, _⟩ <;> rfl

noncomputable def start : Matrix (C ⊕ P → F2) (P → F2) ℂ :=
  (S.prepare.kraus KrausGate.ev S.ready).submatrix id label

noncomputable def finish (s : C → F2) : Matrix (P → F2) (C ⊕ P → F2) ℂ :=
  (S.readout.kraus KrausGate.ev (S.atRead s)).submatrix label id

theorem start_apply (w : C ⊕ P → F2) (x : P → F2) :
    S.start w x = if w = Sum.elim (0 : C → F2) x then 1 else 0 :=
  S.prepare_apply S.ready x w

theorem finish_apply (s : C → F2) (y : P → F2) (w : C ⊕ P → F2) :
    S.finish s y w = if Sum.elim s y = w then 1 else 0 :=
  S.read_apply (S.atRead s) y w

end Scan

end LatticeSurgery.Seam.Parallel.Memory.Extraction
