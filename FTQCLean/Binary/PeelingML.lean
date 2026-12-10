/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Peeling
import FTQCLean.Binary.ErasureML

/-!
# The peeling decoder is a maximum-likelihood erasure decoder

Theorems 1 and 2 of Delfosse–Zémor (arXiv:1703.01517v1) say that applying the peeling decoder
(Algorithms 1 and 2) to the graph gives a maximum-likelihood decoder over the erasure channel.
Their proof combines the correctness of peeling (`Peeling.peeling_decoder`) with Lemma 1
(`ErasureML.success_le_success`); this file is that composition.

The `Z` errors are vectors `E → F2`; the syndrome is the relative boundary; the errors allowed by
the erasure `ε` are those supported in `ε`, all equally likely (the `Z` part of a uniformly
random Pauli on the erased qubits). `S` is any subspace of relative cycles: for a surface code,
the boundaries of faces (the `Z` stabilizers), and in general the `Z` stabilizers of a CSS code
whose `X` checks are the vertex stars. The `X` part is decoded in the same way on the dual
graph.

## Main results

* `peeling_isML`: a decoder that, for each realised syndrome, returns the output of a complete
  run of the peeling loop on a spanning relative forest of `ε`, succeeds on at least as many
  errors supported in `ε` as any decoder whatever. `exists_peeling_decoder`: such a decoder
  exists.

Source: N. Delfosse and G. Zémor, arXiv:1703.01517v1, Theorems 1 and 2 (maximum likelihood
part), Lemma 1.
-/

namespace Peeling

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]

/-- **Theorems 1 and 2 of Delfosse–Zémor, maximum-likelihood part.** Let `F` be a spanning
relative forest of the erasure `ε` and `S` a subspace of relative cycles. A decoder `D₀` that
returns on every syndrome realised in `ε` the result of a complete run of the peeling loop on
`F` succeeds on at least as many errors supported in `ε` as any decoder `D`. -/
theorem peeling_isML {ε F : Finset E} (hF : IsForest ends O F) (hs : Spans ends O ε F)
    {S : Submodule F2 (E → F2)} (hS : S ≤ LinearMap.ker (relBd ends O))
    {D₀ : (V → F2) → (E → F2)}
    (hD₀ : ∀ σ ∈ ErasureML.realised (supp ε).toAddSubgroup (relBd ends O).toAddMonoidHom,
      ∃ σ', Run ends O (F, σ, 0) (∅, σ', D₀ σ))
    (D : (V → F2) → (E → F2)) :
    ErasureML.success (supp ε).toAddSubgroup S.toAddSubgroup (relBd ends O).toAddMonoidHom D ≤
    ErasureML.success (supp ε).toAddSubgroup S.toAddSubgroup (relBd ends O).toAddMonoidHom D₀ := by
  refine ErasureML.success_le_success (fun x hx => hS hx) (fun σ hσ => ?_) D
  obtain ⟨σ', hrun⟩ := hD₀ σ hσ
  unfold ErasureML.realised at hσ
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hσ
  have hz : z ∈ supp ε := by simpa using hz
  obtain ⟨-, hA, hAσ⟩ := (peeling_decoder hF hs hz).2.1 σ' _ hrun
  exact ⟨hA, hAσ⟩

omit [Fintype V] in
/-- A decoder running the peeling loop on every realised syndrome exists. -/
theorem exists_peeling_decoder [Finite V] {F : Finset E} (hF : IsForest ends O F) :
    ∃ D₀ : (V → F2) → (E → F2), ∀ σ, ∃ σ', Run ends O (F, σ, 0) (∅, σ', D₀ σ) := by
  choose σ' D₀ h using fun σ => exists_run hF σ (0 : E → F2)
  exact ⟨D₀, fun σ => ⟨σ' σ, h σ⟩⟩

end Peeling
