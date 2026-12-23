/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Packed
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Window

/-!
# Errors in physical columns at the grouped boundary

An arbitrary matrix on multiple outgoing qudits in one column may
be entangling. The expansion into products at the cut uses no
assumption that replacement channels factor by site.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

open PolynomialMachine

variable [Fintype I] [DecidableEq I] {L : Layout Q X} {M : Layout Q Y}

local notation "Γi" => Ports.of I
local notation "Ωb" => words Γi Q
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

namespace Layout

theorem read_insert (E : Mat Ωb Q) (R : L.ports → Γi → Mat Q Q)
    {s : Finset I} (hr : ∀ a i, i ∉ s → R a i = 1) :
    (insertErrors E R).submatrix (L.byColumn I).symm L.unpack.symm ∈ Window s (L.encoded E) := by
  rw [weave_before R E, ← readStage_mul (L := L) (M := L), read_weave]
  refine Submodule.subset_span ⟨_, ?_, rfl⟩
  intro i hi
  rw [show (fun a => R a i) = fun _ => 1 from funext (fun a => hr a i hi)]
  rw [bank, Matrix.piKron_one, read_one]

omit [Fintype X] [DecidableEq X] in
theorem leave_window {c : Coding Q Γi} {ℓ : ℕ} (hc : SiteCode c ℓ)
    {U : Space Q M.ports L.ports} {V : Act Q M.ports L.ports} (hv : V ∈ U)
    {s : Finset I} (hs : s.card ≤ ℓ)
    {T : Matrix (I → Y) X ℂ} (h : T ∈ Window s (M.encoded c.encode * readGate M L V)) :
    T.submatrix (M.byColumn I) L.unpack ∈ c.cut.sent U := by
  let W := c.cut.sent U
  refine Submodule.span_induction (p := fun N _ =>
    N.submatrix (M.byColumn I) L.unpack ∈ W) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨D, hd, rfl⟩
    let F : Γi → Act Q M.ports M.ports := fun i => (D i).submatrix M.unpack M.unpack
    have he : Matrix.piKron D = readStage I M M (weave F) := by
      rw [read_weave F]
      apply congrArg Matrix.piKron
      funext i
      ext a b
      change D i a b = D i (M.unpack (M.unpack.symm a)) (M.unpack (M.unpack.symm b))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [he, encoded_mul, readStage_eq, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_submatrix,
      Equiv.symm_comp_self, Equiv.symm_comp_self, Matrix.submatrix_id_id,
      ← Matrix.mul_assoc]
    apply hc.sent hv
    refine weave_after _ hs F (fun i hi => ?_)
    rw [show F i = _ from congrArg (fun A : Matrix Y Y ℂ => A.submatrix M.unpack M.unpack)
      (hd i hi), Matrix.submatrix_one_equiv]
  · exact W.zero_mem
  · intro a b _ _ ha hb
    exact W.add_mem ha hb
  · intro a b _ hb
    exact W.smul_mem a hb

end Layout

end

end FTQCLean.AharonovBenOr.LevelReduction
