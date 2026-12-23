/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Comparison

/-!
# Iterated circuit substitution on the original tree of locations

The recursive grouping order matches the physical expansion order.
The same label controls every use of its location, including all
hidden Kraus indices. No new sample is taken when a level is removed.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {S : Ports} {G : Alphabet Q} {m k r : ℕ} {J : Type}

/-- The input and output wires of the executed simulation. -/
def region (S : Ports) : ℕ → Ports → Ports
  | 0, A => A
  | r + 1, A => region S r (grid A S)

/-- The nested pairing is the order in which symbols are replaced. -/
def sites (m : ℕ) : ℕ → Type → Type
  | 0, J => J
  | r + 1, J => sites m r (J × Fin m)

def descendants (h : J → Labels m (r + 1)) (x : J × Fin m) : Labels m r :=
  h x.1 x.2

def flatten (m : ℕ) : (r : ℕ) → {J : Type} → (J → Labels m r) → sites m r J → Bool
  | 0, _, h => h
  | r + 1, _, h => flatten m r (descendants h)

theorem promote_descendants (k : ℕ) (h : J → Labels m (r + 1)) :
    Book.promote k (fun x => Labels.bad k (descendants h x)) =
      fun j => Labels.bad k (h j) := rfl

def Book.compile (P : Book G S m) :
    (r : ℕ) → {A B : Ports} → {J : Type} → Net G J A B →
      Net G (sites m r J) (region S r A) (region S r B)
  | 0, _, _, _, u => u
  | r + 1, _, _, _, u => compile P r (P.grow u)

namespace Coding

variable (c : Coding Q S)

def load : (r : ℕ) → (A : Ports) → KrausFamily (Wire A Q) (Wire (region S r A) Q)
  | 0, A => KrausFamily.single (1 : Act Q A A)
  | r + 1, A => (load r (grid A S)).comp (c.write A)

def unpack : (r : ℕ) → (A : Ports) → KrausFamily (Wire (region S r A) Q) (Wire A Q)
  | 0, A => KrausFamily.single (1 : Act Q A A)
  | r + 1, A => (c.read A).comp (unpack r (grid A S))

def outcome : (r : ℕ) → (A : Ports) → Wire (region S r A) Q → Wire A Q
  | 0, _ => id
  | r + 1, A => c.classicalRead A ∘ outcome r (grid A S)

theorem identity_tp (Q A : Ports) : (KrausFamily.single (1 : Act Q A A)).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
  simp

theorem load_tp (r : ℕ) (A : Ports) : (c.load r A).IsTP := by
  induction r generalizing A with
  | zero => exact identity_tp Q A
  | succ r ih => exact (ih _).comp (c.write_tp A)

theorem unpack_tp (r : ℕ) (A : Ports) : (c.unpack r A).IsTP := by
  induction r generalizing A with
  | zero => exact identity_tp Q A
  | succ r ih => exact (c.read_tp A).comp (ih _)

theorem unpack_support (r : ℕ) (A : Ports) :
    ∀ i x y, (c.unpack r A).op i y x ≠ 0 → c.outcome r A x = y := by
  induction r generalizing A with
  | zero =>
    rw [unpack, outcome]
    intro i x y h
    change (1 : Act Q A A) y x ≠ 0 at h
    by_contra he
    exact h (Matrix.one_apply_ne (Ne.symm he))
  | succ r ih =>
    let R : SupportedChannel (fun x y => c.outcome r (grid A S) x = y) :=
      ⟨c.unpack r (grid A S), c.unpack_tp _ _, ih _⟩
    let D : SupportedChannel (fun x y => c.classicalRead A x = y) :=
      ⟨c.read A, c.read_tp _, c.read_support _⟩
    intro i x y h
    obtain ⟨z, hz, he⟩ := (R.thenDo D).support i x y h
    exact (congrArg (c.classicalRead A) hz).trans he

def measurement (r : ℕ) (A : Ports) : SupportedChannel (fun x y => c.outcome r A x = y) :=
  ⟨c.unpack r A, c.unpack_tp r A, c.unpack_support r A⟩

theorem born_unpack (r : ℕ) (A : Ports) {O : Type} [DecidableEq O] (f : Wire A Q → O)
    (ρ : Act Q (region S r A) (region S r A)) :
    SupportedChannel.born f ((c.unpack r A).map ρ) =
      SupportedChannel.born (f ∘ c.outcome r A) ρ :=
  (c.measurement r A).born_map _ _ (fun _ _ h => congrArg f h.symm) ρ

end Coding

end

end FTQCLean.AharonovBenOr.LevelReduction
