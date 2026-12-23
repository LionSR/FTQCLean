/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Interface
import FTQCLean.FT.AharonovBenOr.Compiler.Program.EnvironmentSize

/-!
# A fixed dilation register for all source channels on these ports

There is room for every Kraus index after Gram reduction. One active
bus and a nonempty complement remain available for gate placement.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {I J O X Y Z : Type}

open PolynomialDensity

namespace Target

variable (T : SetUp Q)

local notation "T₁" => alphabet T
local notation "Cell" => Layout.atom Q
local notation "Vacuum" => Layout.nil Q
local notation "Active" => Script.bus Q T.arity

def slide (A B C : Type) : (A ⊕ (B ⊕ C)) ≃ B ⊕ (A ⊕ C) :=
  (Equiv.sumAssoc A B C).symm.trans
    (((Equiv.sumComm A B).sumCongr (Equiv.refl C)).trans (Equiv.sumAssoc B A C))

def expose (A B C D : Type) : (A ⊕ (B ⊕ (C ⊕ D))) ≃ C ⊕ (A ⊕ (B ⊕ D)) :=
  ((Equiv.refl A).sumCongr (slide B C D)).trans (slide A C (B ⊕ D))

def environment (I : Type) [Fintype I] [DecidableEq I] :=
  (Script.bus Q T.arity).pair (Layout.word Q (Option I))

theorem environment_code (h : T.Valid) (L : Layout Q X) (I : Type) :
    Nonempty (I ↪ X × (Wire T.arity Q × (Option I → Q))) := by
  classical
  let := h.alphabet_size
  obtain ⟨a, ha⟩ := exists_ne T.blank
  refine ⟨⟨fun i => (origin T L, (fun _ => T.blank), fun j =>
    if j = some i then a else T.blank), ?_⟩⟩
  intro x y he
  have hv := congrFun (Prod.mk.inj (Prod.mk.inj he).2).2 (some x)
  by_contra hn
  simp [hn, ha] at hv

variable (L : Layout Q X) (M : Layout Q Y) (W : Layout Q Z) [Nonempty W.ports]

abbrev occupied : Nonempty (L.pair W).ports.Carrier :=
  (inferInstance : Nonempty W.ports).map Sum.inr

def interchange : Wiring (M.pair (L.pair W)) (L.pair (M.pair W)) :=
  (Wiring.assoc M L W).symm.trans
    (((Wiring.flip M L).pair (Wiring.refl W)).trans (Wiring.assoc L M W))

def enter : Program T₁ L (M.pair (L.pair W)) :=
  letI := occupied M W
  (reserve T L (M.pair W)).route (Wiring.refl L) (interchange L M W)

def inset : X ↪ Y × (X × Z) :=
  (Function.Embedding.sectL X (origin T (M.pair W))).trans
    (interchange L M W).basis.symm.toEmbedding

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

theorem enter_exact : (enter T L M W).Exact (basisInclusion (inset T L M W)) := by
  let := occupied M W
  intro A ha
  unfold enter at ha
  rw [(reserve_exact T L (M.pair W)).route _ _ _ ha]
  ext x y
  rw [Matrix.submatrix_apply, PolynomialMachine.columnsOf, Matrix.of_apply, basisInclusion,
    Matrix.submatrix_apply, Matrix.one_apply]
  change (if (interchange L M W).basis x = (y, origin T (M.pair W)) then (1 : ℂ) else 0) =
    if x = (interchange L M W).basis.symm (y, origin T (M.pair W)) then 1 else 0
  simp only [Equiv.eq_symm_apply]

end Target

end

end FTQCLean.AharonovBenOr.LevelReduction
