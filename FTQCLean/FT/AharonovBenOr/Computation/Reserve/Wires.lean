/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.PadSupport
import FTQCLean.FT.AharonovBenOr.Network.Induction.BatchSpread
import FTQCLean.FT.AharonovBenOr.Network.Induction.Layouts

/-!
# Routing one data block and the remaining work blocks
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

namespace Reserve

variable {W : SetUp Q} {c : Code Q S} {D : Type}

def blocksPort (Q A S : Ports) : LevelReduction.Layout Q (Wire A (words S Q)) :=
  ⟨grid A S, collect A S Q⟩

def block (Q S : Ports) : LevelReduction.Layout Q (Wire S Q) := ⟨S, Equiv.refl _⟩

def turnRows (Q A S : Ports) :
    Wiring (blocksPort Q A S) ((block Q S).many A) where
  ports := Equiv.prodComm _ _
  basis := Equiv.refl _
  law _ _ := rfl

variable [Fintype D] [DecidableEq D]

def vacancies (Q : Ports) (D : Type) [Fintype D] [DecidableEq D] :
    Wiring (LevelReduction.Layout.nil Q) ((LevelReduction.Layout.nil Q).many D) where
  ports := ⟨Prod.fst, fun i => Empty.elim i, fun i => Empty.elim i.1, fun i => Empty.elim i⟩
  basis := ⟨fun _ _ => (), fun _ => (), fun _ => rfl, fun _ => rfl⟩
  law _ i := Empty.elim i.1

def free (Q S : Ports) (D : Type) [Fintype D] [DecidableEq D] :
    Wiring (block Q S) ((block Q S).pair ((LevelReduction.Layout.nil Q).many D)) :=
  (Wiring.addRight (block Q S)).trans ((Wiring.refl _).pair (vacancies Q D))

def grouped (Q S : Ports) (e : A ≃ Unit ⊕ D) :
    Wiring (blocksPort Q A S) ((block Q S).pair ((block Q S).many D)) :=
  (turnRows Q A S).trans ((Wiring.reindex e (block Q S)).trans
    ((Wiring.append Unit D (block Q S)).trans
      ((Wiring.only (block Q S)).pair (Wiring.refl _))))

end Reserve

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
