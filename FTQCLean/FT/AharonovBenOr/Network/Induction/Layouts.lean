/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.ProgramWires

/-!
# Register identities used by the physical compiler

These changes of presentation implement coordinate permutations
without synthesizing an additional gate. Empty bundles carry exactly
one computational basis value.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

namespace Wiring

def flip (L : Layout Q X) (M : Layout Q Y) : Wiring (L.pair M) (M.pair L) where
  ports := Equiv.sumComm _ _
  basis := Equiv.prodComm _ _
  law _ i := by cases i <;> rfl

def assoc (L : Layout Q X) (M : Layout Q Y) (N : Layout Q Z) :
    Wiring ((L.pair M).pair N) (L.pair (M.pair N)) where
  ports := (Equiv.sumAssoc _ _ _).symm
  basis := Equiv.prodAssoc _ _ _
  law x i := by rcases i with _ | _ | _ <;> rfl

def addRight (L : Layout Q X) : Wiring L (L.pair (Layout.nil Q)) where
  ports := ⟨Sum.elim id Empty.elim, Sum.inl,
    (by rintro (x | x) <;> first | rfl | cases x), fun _ => rfl⟩
  basis := ⟨fun x => (x, ()), Prod.fst, fun _ => rfl, fun _ => rfl⟩
  law x i := by rcases i with i | i <;> first | rfl | cases i

def addLeft (L : Layout Q X) : Wiring L ((Layout.nil Q).pair L) :=
  (addRight L).trans (flip L _)

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def flatten (Q : Ports) (I : Type) [Fintype I] [DecidableEq I] :
    Wiring (Layout.word Q I) ((Layout.atom Q).many I) where
  ports := ⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩
  basis := Equiv.refl _
  law _ _ := rfl

def merge (Q : Ports) (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] :
    Wiring (Layout.word Q (I ⊕ J)) ((Layout.word Q I).pair (Layout.word Q J)) where
  ports := Equiv.refl _
  basis := split (Ports.of I) (Ports.of J) Q
  law x i := by cases i <;> rfl

def only (L : Layout Q X) : Wiring (L.many Unit) L where
  ports := (loneColumn L.ports).symm
  basis := Equiv.funUnique _ _
  law _ _ := rfl

def reindex (e : I ≃ J) (L : Layout Q X) : Wiring (L.many I) (L.many J) where
  ports := (Equiv.refl L.ports).prodCongr e.symm
  basis := ⟨fun x j => x (e.symm j), fun y i => y (e i),
    fun x => funext fun i => congrArg x (e.symm_apply_apply i),
    fun y => funext fun j => congrArg y (e.apply_symm_apply j)⟩
  law _ _ := rfl

def append (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (L : Layout Q X) : Wiring (L.many (I ⊕ J)) ((L.many I).pair (L.many J)) where
  ports := (across L.ports (Ports.of I) (Ports.of J)).symm
  basis := ⟨fun x => (fun i => x (.inl i), fun j => x (.inr j)),
    fun x => Sum.elim x.1 x.2, fun _ => by funext i; cases i <;> rfl, fun _ => rfl⟩
  law _ i := by cases i <;> rfl

def separate (L : Layout Q X) (M : Layout Q Y) (I : Type) [Fintype I] [DecidableEq I] :
    Wiring ((L.pair M).many I) ((L.many I).pair (M.many I)) where
  ports := (splitGrid L.ports M.ports (Ports.of I)).symm
  basis := ⟨fun x => (fun i => (x i).1, fun i => (x i).2),
    fun x i => (x.1 i, x.2 i), fun _ => rfl, fun _ => rfl⟩
  law _ i := by cases i <;> rfl

def noWires (Q : Ports) (I : Type) [Fintype I] [DecidableEq I] :
    Wiring (Layout.nil Q) ((Layout.nil Q).many I) where
  ports := ⟨fun x => Empty.elim x.1, fun i => Empty.elim i,
    fun x => Empty.elim x.1, fun x => Empty.elim x⟩
  basis := ⟨fun _ _ => (), fun _ => (), fun _ => rfl, fun _ => rfl⟩
  law _ i := Empty.elim i.1

end Wiring

end

end FTQCLean.AharonovBenOr.LevelReduction
