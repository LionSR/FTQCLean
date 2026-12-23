/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Program

/-!
# Permutations of register layouts

Only a bijection of individual physical wires is free. The induced
basis equivalence must agree on every letter.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

variable {L : Layout Q X} {M : Layout Q Y} {N : Layout Q Z}
    {U : Layout Q T} {V : Layout Q W}

structure Wiring (L : Layout Q X) (M : Layout Q Y) where
  ports : M.ports ≃ L.ports
  basis : X ≃ Y
  law : ∀ x i, L.unpack.symm x (ports i) = M.unpack.symm (basis x) i

namespace Wiring

def refl (L : Layout Q X) : Wiring L L := ⟨Equiv.refl _, Equiv.refl _, fun _ _ => rfl⟩

def symm (u : Wiring L M) : Wiring M L where
  ports := u.ports.symm
  basis := u.basis.symm
  law y i := by
    have h := u.law (u.basis.symm y) (u.ports.symm i)
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply, eq_comm] at h

def trans (u : Wiring L M) (v : Wiring M N) : Wiring L N where
  ports := v.ports.trans u.ports
  basis := u.basis.trans v.basis
  law x i := (u.law x (v.ports i)).trans (v.law (u.basis x) i)

def pair (u : Wiring L M) (v : Wiring U V) : Wiring (L.pair U) (M.pair V) where
  ports := u.ports.sumCongr v.ports
  basis := u.basis.prodCongr v.basis
  law x i := by
    cases i with
    | inl i => exact u.law x.1 i
    | inr i => exact v.law x.2 i

def many [Fintype I] [DecidableEq I] (u : Wiring L M) :
    Wiring (L.many I) (M.many I) where
  ports := u.ports.prodCongr (Equiv.refl I)
  basis := Equiv.piCongrRight fun _ => u.basis
  law x i := u.law (x i.2) i.1

theorem move_eq (u : Wiring L M) (x : X) :
    move Q u.ports.symm (L.unpack.symm x) = M.unpack.symm (u.basis x) :=
  funext (u.law x)

end Wiring

namespace Program

def route (P : Program G L M) (i : Wiring U L) (o : Wiring V M) : Program G U V :=
  ⟨P.net.wires i.ports.symm o.ports.symm, P.timed⟩

theorem route_time (P : Program G L M) (i : Wiring U L) (o : Wiring V M) :
    (P.route i o).time = P.time := rfl

theorem route_act {P : Program G L M} {i : Wiring U L} {o : Wiring V M}
    {n : ℕ} {F : Matrix W T ℂ} (h : (P.route i o).act n F) :
    ∃ A, P.act n A ∧ F = A.submatrix o.basis i.basis := by
  obtain ⟨t, ht, rfl⟩ := h
  change Branch (P.net.wires _ _) _ _ at ht
  rw [Branch] at ht
  obtain ⟨a, ha, rfl⟩ := ht
  refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
  ext x y
  simp only [rename, Matrix.submatrix_apply, Wiring.move_eq]

theorem Exact.route {P : Program G L M} {A : Matrix Y X ℂ} (h : P.Exact A)
    (i : Wiring U L) (o : Wiring V M) :
    (P.route i o).Exact (A.submatrix o.basis i.basis) := by
  intro F hF
  obtain ⟨B, hb, rfl⟩ := route_act hF
  rw [h _ hb]

theorem Line.route {P : Program G L M} {A : Matrix Y X ℂ} (h : P.Line A)
    (i : Wiring U L) (o : Wiring V M) :
    (P.route i o).Line (A.submatrix o.basis i.basis) := by
  intro F hF
  obtain ⟨B, hb, rfl⟩ := route_act hF
  obtain ⟨z, rfl⟩ := h _ hb
  exact ⟨z, rfl⟩

end Program

end

end FTQCLean.AharonovBenOr.LevelReduction
