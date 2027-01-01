/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.UnknownClusters
import FTQCLean.Stabilizer.LDPC.Copies
import FTQCLean.Quantum.Channel.Recovery.CodeRecovery

/-!
# One decoder for arbitrary unflagged block errors

Each row is a register of qubits, one from each independent copy of
an outer stabilizer. A faulty row can undergo a joint quantum operation
on all its qubits. A single decoder works simultaneously on every
allowed support, including coherent superpositions of their errors.
-/

open Matrix Finset

namespace StabCode

variable {ι κ k : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype k] [DecidableEq k] {S : StabCode ι} {F : BadFamily ι}

/-- Operators confined to rows avoiding a forbidden family. -/
def rowErrors (κ : Type) [Fintype κ] (F : BadFamily ι) :
    Set (Matrix (ι × κ → F2) (ι × κ → F2) ℂ) :=
  {M | ∃ A : Finset ι, F.Avoiding A ∧
    IsSupportedOn (X := fun _ : ι × κ => F2) M (A ×ˢ univ)}

theorem CorrectsAvoiding.copies (h : S.CorrectsAvoiding F) (κ : Type) [Fintype κ]
    [DecidableEq κ] :
    QCode.Corrects (S.copies κ).codeSpace (rowErrors κ F) := by
  rintro M ⟨A, ha, hm⟩ N ⟨B, hb, hn⟩
  have hc : (S.copies κ).CorrectsErasure ((A ∪ B) ×ˢ univ) :=
    (h A B ha hb).copies (fun _ _ h' => (mem_product.mp h').1)
  have hd := QCode.corrects_erasureOp_iff.mp (correctsErasure_iff_codeSpace.mpr hc)
  exact hd ((hm.mono (product_subset_product subset_union_left Subset.rfl)).conjTranspose.mul
    (hn.mono (product_subset_product subset_union_right Subset.rfl)))

/-- The decoder is chosen before the error channel. It receives no
flag identifying the affected rows. -/
theorem CorrectsAvoiding.exists_decoder [Nonempty k] (h : S.CorrectsAvoiding F)
    (U : Encoder (S.copies κ).codeSpace k) :
    ∃ D : KrausFamily (ι × κ → F2) k, D.IsTP ∧
      ∀ K : KrausFamily (ι × κ → F2) (ι × κ → F2), K.IsTP →
      (∀ i, K.op i ∈ Submodule.span ℂ (rowErrors κ F)) →
      D.map ∘ₗ K.map ∘ₗ (KrausFamily.single U.toMatrix).map = LinearMap.id := by
  obtain ⟨D, hd⟩ := U.isQECC_iff.mpr (h.copies κ)
  refine ⟨D, hd.1, fun K hk hh => LinearMap.ext fun ρ => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, KrausFamily.map_single, LinearMap.id_apply]
  exact hd.map_map_eq U.isometry hk hh ρ

end StabCode
