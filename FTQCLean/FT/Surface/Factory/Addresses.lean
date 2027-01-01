/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Threshold

/-!
# Static physical addresses for the register and the factory

A data location is shared by the X and Z fault components of one
memory or growth step. Their syndrome reports have distinct addresses.
A tree has one branch per reserved candidate and fifteen disjoint
child regions. The layout is independent of the fault and measurement
records. The distance-two primitive has `B + 1` locations.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal
open HGP.OpenPatch (Qubit)

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


namespace Layout

open SurfaceGrowth

variable {X Y Z P : Type} {T B K r m k s : ℕ}

abbrev Frames (P X Z : Type) (T : ℕ) :=
  (Fin (T + 2) × P) ⊕ (Fin (T + 1) × Z) ⊕ (Fin (T + 1) × X)

def left (X Y : Type) : X ↪ X ⊕ Y := ⟨Sum.inl, Sum.inl_injective⟩
def right (X Y : Type) : Y ↪ X ⊕ Y := ⟨Sum.inr, Sum.inr_injective⟩

def fix (x : X) : Y ↪ X × Y := ⟨fun y => (x, y), fun _ _ h => congrArg Prod.snd h⟩

def frameX : FrameDem.Fault P Z T ↪ Frames P X Z T where
  toFun := Sum.elim Sum.inl (fun x => .inr (.inl x))
  inj' := by intro a b h; cases a <;> cases b <;> simp_all

def frameZ : FrameDem.Fault P X T ↪ Frames P X Z T where
  toFun := Sum.elim Sum.inl (fun x => .inr (.inr x))
  inj' := by intro a b h; cases a <;> cases b <;> simp_all

theorem shared_data (i : Fin (T + 2)) (q : P) :
    frameX (X := X) (Z := Z) (.inl (i, q)) = frameZ (.inl (i, q)) := rfl

abbrev Instruction (m : ℕ) :=
  Operation m m ⊕ Frames (Patches m) (SurfaceMergeXCheck m) (OldZ m) m ⊕ SurfaceQubit m

abbrev Area (a b T : ℕ) := Frames (Qubit a b) (RX a b) (RZ a b) T

abbrev Increase (i : ℕ) :=
  Area (i + 2) (i + 1) (i + 1) ⊕ Area (i + 2) (i + 2) (i + 1)

abbrev SourceAddr (B K : ℕ) := Fin (B + 1) ⊕ (Σ i : Fin K, Increase i.val)

def Tree (B K : ℕ) : ℕ → Type
  | 0 => SourceAddr B K
  | r + 1 => Retry × ((Addr × Instruction (K + 1)) ⊕ (QRM15Point × Tree B K r))

abbrev SiteAddr (B K r : ℕ) := Instruction (K + 1) ⊕ Tree B K r
abbrev Locations (B K r k s : ℕ) := (Fin k × Fin s) × SiteAddr B K r

noncomputable instance treeFintype (B K r : ℕ) : Fintype (Tree B K r) := by
  induction r with
  | zero =>
    change Fintype (SourceAddr B K)
    infer_instance
  | succ r ih =>
    change Fintype (Retry × ((Addr × Instruction (K + 1)) ⊕ (QRM15Point × Tree B K r)))
    infer_instance

def firstOf (B K r : ℕ) (c : Retry) : (Addr × Instruction (K + 1)) ↪ Tree B K (r + 1) :=
  (left _ (QRM15Point × Tree B K r)).trans (fix c)

def child (B K r : ℕ) (c : Retry) (u : QRM15Point) : Tree B K r ↪ Tree B K (r + 1) :=
  ((fix u).trans (right (Addr × Instruction (K + 1)) _)).trans (fix c)

def attemptAddr (B K r : ℕ) (c : Retry) :
    ((Addr × Instruction (K + 1)) ⊕ (QRM15Point × Tree B K r)) ↪ Tree B K (r + 1) :=
  fix c

def stageAddr (B K : ℕ) (i : Fin K) : Increase i.val ↪ SourceAddr B K :=
  (⟨fun x => ⟨i, x⟩, by intro a b h; simpa using h⟩ :
    Increase i.val ↪ (Σ j : Fin K, Increase j.val))
    |>.trans (right _ _)

variable {Loc : Type}

/-- Every used address belongs to a specified embedding. -/
def Within (e : X ↪ Loc) (R : Finset Loc) : Prop := ∀ l ∈ R, ∃ a, e a = l

namespace Within

variable {e : X ↪ Loc} {S R : Finset Loc}

theorem trans {f : Y ↪ X} (h : Within (f.trans e) R) : Within e R := by
  intro l hl
  obtain ⟨a, rfl⟩ := h l hl
  exact ⟨f a, rfl⟩

theorem part [Fintype Y] (f : Y ↪ X) (e : X ↪ Loc) : Within e (univ.map (f.trans e)) := by
  intro l hl
  obtain ⟨a, _, rfl⟩ := mem_map.mp hl
  exact ⟨f a, rfl⟩

theorem apart {f : Y ↪ Loc} (h : Within e R) (g : Within f S)
    (ne : ∀ x y, e x ≠ f y) : Disjoint R S := by
  apply Finset.disjoint_left.mpr
  intro l hl hs
  obtain ⟨x, rfl⟩ := h l hl
  obtain ⟨y, he⟩ := g _ hs
  exact ne x y he.symm

variable [DecidableEq Loc]

theorem union (h : Within e R) (g : Within e S) : Within e (R ∪ S) :=
  fun l hl => (mem_union.mp hl).elim (h l) (g l)

theorem all [Fintype Y] {A : Y → Finset Loc} (h : ∀ i, Within e (A i)) :
    Within e (univ.biUnion A) := by
  intro l hl
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hl
  exact h i l hi

end Within

end Layout

end LatticeSurgery.Seam.Parallel.Register.Factory
