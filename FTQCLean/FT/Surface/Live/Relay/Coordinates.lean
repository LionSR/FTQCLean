/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Rows

/-!
# Contact routes at factory growth boundaries

Two disjoint rectangles per stage are embedded in the two halves
of a terminal row. A terminal can enter the earlier strip at its
end or the following strip at its start. The cyclic predecessor
overcounts one route into the first strip, whose input has no
inherited release. That extra edge is only a witness cover.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal
open HGP.OpenPatch (Qubit)

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

open SurfaceGrowth Layout
open Expansion.Lines (addZeros addPluses)

namespace Ledger.Growth

def box {a b m : ℕ} (ha : a ≤ m) (hb : b ≤ m) : Qubit a b ↪ SurfaceQubit m where
  toFun := Sum.map
    (Prod.map (Fin.castLE (Nat.succ_le_succ ha)) (Fin.castLE (Nat.succ_le_succ hb)))
    (Prod.map (Fin.castLE ha) (Fin.castLE hb))
  inj' := ((Fin.castLE_injective _).prodMap (Fin.castLE_injective _)).sumMap
    ((Fin.castLE_injective _).prodMap (Fin.castLE_injective _))

theorem box_full {m : ℕ} (u : Qubit m m) : box le_rfl le_rfl u = u := by cases u <;> rfl

abbrev Site (K : ℕ) := SourceAddr 24 K

def prev (K : ℕ) : Fin K ↪ Fin K where
  toFun i := ⟨if i.val = 0 then K - 1 else i.val - 1, by split <;> omega⟩
  inj' := by
    intro i j h
    have e := congrArg Fin.val h
    dsimp only at e
    apply Fin.ext
    split_ifs at e <;> omega

variable {K : ℕ} {P : Fin K → Type}

def fromSites (f : Fin K ↪ Fin K) (e : ∀ i, P i ↪ Patches (K + 1)) :
    (Σ i, P i) ↪ Fin K × Patches (K + 1) where
  toFun x := (f x.1, e x.1 x.2)
  inj' := by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    obtain ⟨a, b⟩ := Prod.mk.inj h
    have eq : i = j := f.injective a
    subst j
    exact congrArg (Sigma.mk i) ((e i).injective b)

def toSites (g : ∀ i, P i ↪ Increase i.val) : (Σ i, P i) ↪ Site K where
  toFun x := stageAddr 24 K x.1 (g x.1 x.2)
  inj' := by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    have eq : i = j := congrArg Sigma.fst (Sum.inr.inj h)
    subst j
    exact congrArg (Sigma.mk i) ((g i).injective ((stageAddr 24 K i).injective h))

def route (f : Fin K ↪ Fin K) (e : ∀ i, P i ↪ Patches (K + 1))
    (g : ∀ i, P i ↪ Increase i.val) :=
  Contact.wire (fromSites f e) (toSites g)

abbrev First (k : ℕ) := Qubit (k + 2) (k + 1)
abbrev Second (k : ℕ) := Qubit (k + 2) (k + 2)
abbrev Before (k : ℕ) := Qubit (k + 1) (k + 1)

def first (i : Fin K) : First i.val ↪ Patches (K + 1) :=
  (box (by omega) (by omega)).trans (left _ _)

def second (i : Fin K) : Second i.val ↪ Patches (K + 1) :=
  (box (by omega) (by omega)).trans (right _ _)

def before (i : Fin K) : Before i.val ↪ Patches (K + 1) :=
  (box (by omega) (by omega)).trans (right _ _)

def entry₁ {k : ℕ} (j : Fin (k + 3)) : First k ↪ Increase k where
  toFun u := .inl (.inl (j, u))
  inj' _ _ h := (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h))).2

def entry₂ {k : ℕ} (j : Fin (k + 3)) : Second k ↪ Increase k where
  toFun u := .inr (.inl (j, u))
  inj' _ _ h := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2

def contacts (K : ℕ) : Contact (Endpoint (Fin K) (K + 1)) (Site K) (4 * Fintype.card Pulse) 4 :=
  let a := route (P := fun i => First i.val) (.refl (Fin K)) first
    (fun i => entry₁ (Fin.last (i.val + 2)))
  let b := route (P := fun i => Second i.val) (.refl (Fin K)) second
    (fun i => entry₂ (Fin.last (i.val + 2)))
  let c := route (P := fun i => First i.val) (.refl (Fin K)) first
    (fun i => (addPluses i.val).trans (entry₂ 0))
  let d := route (P := fun i => Before i.val) (prev K) before
    (fun i => (addZeros i.val).trans (entry₁ 0))
  ((a.union b).union (c.union d)).repeatSource Pulse

variable (i : Fin K) (t : Pulse)

theorem last₁ (u : First i.val) :
    (contacts K).toRel ((i, first i u), t)
      (stageAddr 24 K i (entry₁ (Fin.last (i.val + 2)) u)) :=
  Or.inl (Or.inl ⟨⟨i, u⟩, rfl, rfl⟩)

theorem last₂ (u : Second i.val) :
    (contacts K).toRel ((i, second i u), t)
      (stageAddr 24 K i (entry₂ (Fin.last (i.val + 2)) u)) :=
  Or.inl (Or.inr ⟨⟨i, u⟩, rfl, rfl⟩)

theorem incoming₂ (u : First i.val) :
    (contacts K).toRel ((i, first i u), t) (stageAddr 24 K i (entry₂ 0 (addPluses i.val u))) :=
  Or.inr (Or.inl ⟨⟨i, u⟩, rfl, rfl⟩)

theorem incoming₁ (u : Before i.val) :
    (contacts K).toRel ((prev K i, before i u), t)
      (stageAddr 24 K i (entry₁ 0 (addZeros i.val u))) :=
  Or.inr (Or.inr ⟨⟨i, u⟩, rfl, rfl⟩)

end Ledger.Growth

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
