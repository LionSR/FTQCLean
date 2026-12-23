/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Packed
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Moves

/-!
# Transversal encodings on packed columns

The layout may group two or three qudits at a time. Off the marked
columns one uses the clean isometry, and all letters within each
marked column can be replaced together.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {L : Layout Q X} {c : Coding Q (Ports.of I)}

theorem Layout.read_gram {D : Act Q L.ports L.ports} (h : Dᴴ * D = 1) :
    (L.readGate L D)ᴴ * L.readGate L D = 1 := by
  rw [Layout.readGate, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    h, Matrix.submatrix_one_equiv]

omit [DecidableEq X] in
theorem Encodes.packed {D : Ports.of I → Act Q L.ports L.ports} {V : Act Q L.ports L.ports}
    (h : Encodes c D V) :
    Matrix.piKron (fun i : I => L.readGate L (D i)) * L.encoded c.encode =
      L.encoded c.encode * L.readGate L V := by
  have he : Matrix.piKron (fun i : I => L.readGate L (D i)) =
      Layout.readStage I L L (weave D) := (Layout.read_weave (L := L) (I := I) D).symm
  rw [Layout.encoded_mul, he, Layout.encoded,
    Layout.readStage_mul, h.clean]

section

open PolynomialMachine TwoBlockSumBoundary.PolynomialFrame

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {H : Layout (fieldPorts p) X}
  {d : Coding (fieldPorts p) (Ports.of I)}

theorem Encodes.moves {D : Ports.of I → Act (fieldPorts p) H.ports H.ports}
    {V : Act (fieldPorts p) H.ports H.ports}
    (h : Encodes d D V) {P : I → Program (polynomialAlphabet p) H H}
    (b : Program.Batch P n) (hp : ∀ i, (P i).Line (H.readGate H (D i))) :
    Moves b.program 1 (H.encoded d.encode) (H.encoded d.encode * H.readGate H V) := by
  rw [← Encodes.packed (L := H) h]
  exact batch_moves b (fun i => Layout.read_gram (L := H) (h.gram i)) hp _

end

end

end FTQCLean.AharonovBenOr.LevelReduction
