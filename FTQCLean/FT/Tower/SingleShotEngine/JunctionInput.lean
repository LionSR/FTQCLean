/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SingleShotEngine.JunctionCirc
import FTQCLean.FT.Tower.CSS.Inputs.TowerOutCoef
import FTQCLean.FT.ConstantOverhead.HGP.Overhead.PhysLaw

/-!
# The physical circuit as the engine on its pairs: the point of the pairs

`FTQCLean.FT.Tower.SingleShotEngine.JunctionCirc` shows that the record of the physical circuit
`SingleShotBlocks.Phys.Spec.circ` of one run of the single-shot engine is the record of the
engine with the pairs as inputs (`Spec.circJ`), run from the point of the pairs. This file puts
that point in the form used to compare the circuit with the outputs
of the unencoding towers (Gottesman `arXiv:1310.2984v3`, Sections 6–7):

* the qubits of the pairs are the inputs of `Spec.circJ` (`Spec.pairIn`), and every other qubit
  is prepared before it is used (`Spec.prepFirst_circProgJ`);
* for the fault pattern `Spec.faultOf Fe a` (faults `Fe` on the counted locations, errors `a c`
  of the pairs on the injection waits), the point of pair `c` is the point of its encoding
  network plus the error `a c` (`Spec.pairX_faultOf`, `Spec.pairZ_faultOf`).

## Main definitions

* `SingleShotBlocks.Phys.Spec.pairIn`: the qubits of the pairs, as names of `Spec.circJ`.

## Main statements

* `SingleShotBlocks.Phys.Spec.prepFirst_circProgJ`.
* `SingleShotBlocks.Phys.Spec.pairX_faultOf`, `Spec.pairZ_faultOf`.
* `CircuitMemory.pairSymp_xCoord`, `CircuitMemory.pairSymp_zCoord`: the coordinates of the
  two-bit vector of a symplectic vector.
* `CSSLine.ext_add_bool`: the extension by `false` is additive.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Sections 6–7.
-/

open Finset CSSTower CSSTower.BlockProg SingleShotBlocks.Phys CSSInput CircuitMemory

namespace CircuitMemory

variable {Q : Type}

/-- The coordinate `xCoord o` of `pairSymp v` is the `X` part of `v` at `o`. -/
theorem pairSymp_xCoord (v : Symp (Q ⊕ Q) F2) (o : Q ⊕ Q) :
    pairSymp v (xCoord o) = Symp.x v o := by
  rcases o with q | q <;> rfl

/-- The coordinate `zCoord o` of `pairSymp v` is the `Z` part of `v` at `o`. -/
theorem pairSymp_zCoord (v : Symp (Q ⊕ Q) F2) (o : Q ⊕ Q) :
    pairSymp v (zCoord o) = Symp.z v o := by
  rcases o with q | q <;> rfl

end CircuitMemory

namespace CSSLine

/-- The extension by `false` of a sum of bit vectors is the sum of the extensions. -/
theorem ext_add_bool {α : Type} [DecidableEq α] {S : Finset α} (r g : S → Bool) :
    CSSLine.ext (r + g) = CSSLine.ext r + CSSLine.ext g := by
  funext y
  simp only [CSSLine.ext, Pi.add_apply]
  split_ifs <;> rfl

end CSSLine

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  (E : Spec B T Nt Ni Q CX CZ)

/-! ### The qubits of the pairs -/

/-- **The qubits of the pairs**: qubit `o` of pair `c` is the fresh name `Spec.pairName c o`. -/
def pairIn : (Σ _ : Fin (Nt + Ni), Q ⊕ Q) ↪ E.Name :=
  ⟨fun p => E.pairName p.1 p.2, by
    rintro ⟨c, o⟩ ⟨c', o'⟩ h
    obtain ⟨rfl, rfl⟩ := E.eq_of_pairName_eq h
    rfl⟩

theorem pairIn_apply (p : Σ _ : Fin (Nt + Ni), Q ⊕ Q) : E.pairIn p = E.pairName p.1 p.2 :=
  rfl

variable [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]

/-- The labels of the engine without the pairs are not labels of the pairs. -/
theorem isPair_of_mem_labsJ {l : E.Lab} (hl : l ∈ E.labsJ) : E.isPair l = false := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hl)
  simpa using (List.mem_filter.1 hy).2

/-- **Every qubit of the engine outside the pairs is prepared before it is used.** -/
theorem prepFirst_circProgJ : PrepFirst (Set.range E.pairIn) E.circProgJ := by
  have h := prepFirst_filter (S' := Set.range E.pairIn) E.isPair
    (prepFirst_unfoldL E.prepFirst_prog) fun x hx hD n hn => by
      have hx' : x ∈ E.pairProg := by
        rw [← E.filter_unfoldL_prog]
        exact List.mem_filter.2 ⟨hx, hD⟩
      obtain ⟨c, o, rfl⟩ := E.supp_pairProg hx' hn
      exact ⟨⟨c, o⟩, rfl⟩
  rw [Set.empty_union] at h
  exact prepFirst_pmap _ _ h

/-! ### The point of the pairs -/

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- The fault pattern `faultOf Fe a` does not see the errors `a` outside the labels of the
pairs. -/
theorem faultOf_of_isPair {l : E.Lab} (hl : E.isPair l = false) (Fe : E.Cells → Fault)
    (a : Fin (Nt + Ni) → (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2) : E.faultOf Fe a l = E.faultOf Fe 0 l := by
  rcases l with l | l | l | l | l
  · rfl
  · exact absurd hl (by simp [isPair])
  · exact absurd hl (by simp [isPair])
  · exact absurd hl (by simp [isPair])
  · rfl

private theorem bf_ofF {α : Type} (u : α → F2) (q : α) : F2.ofBool (ofF u q) = u q := by
  rw [← toF_apply, toF_ofF]

omit [Fintype CX] [Fintype CZ] in
/-- **The `X` picture of the point of the pairs** for the fault pattern `faultOf Fe a`: on the
qubits of the pairs, the point of the encoding networks plus the `X` parts of the errors `a`;
`0` elsewhere. -/
theorem pairX_faultOf (Fe : E.Cells → Fault)
    (a : Fin (Nt + Ni) → (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2) (ω : E.Lab → Bool) :
    E.pairX (E.faultOf Fe a) ω = Function.extend E.pairIn
      ((fun p => ofF (Symp.x (E.pairPt ω p.1)) p.2) +
        fun p => ofF (fun o => a p.1 (xCoord o)) p.2) 0 := by
  funext n
  by_cases hn : ∃ p, E.pairIn p = n
  · obtain ⟨⟨c, o⟩, rfl⟩ := hn
    rw [E.pairIn.injective.extend_apply]
    refine F2.ofBool_injective ?_
    rw [pairIn_apply, E.bf_pairX (E.encFree_faultOf Fe a), ← E.injVec_xCoord,
      E.injVec_faultOf, Pi.add_apply, bf_add, bf_ofF, bf_ofF]
  · rw [Function.extend_apply' _ _ _ hn]
    exact E.pairX_of_ne _ ω fun c o h => hn ⟨⟨c, o⟩, h.symm⟩

omit [Fintype CX] [Fintype CZ] in
/-- **The `Z` picture of the point of the pairs** for the fault pattern `faultOf Fe a`. -/
theorem pairZ_faultOf (Fe : E.Cells → Fault)
    (a : Fin (Nt + Ni) → (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2) (ω : E.Lab → Bool) :
    E.pairZ (E.faultOf Fe a) ω = Function.extend E.pairIn
      ((fun p => ofF (Symp.z (E.pairPt ω p.1)) p.2) +
        fun p => ofF (fun o => a p.1 (zCoord o)) p.2) 0 := by
  funext n
  by_cases hn : ∃ p, E.pairIn p = n
  · obtain ⟨⟨c, o⟩, rfl⟩ := hn
    rw [E.pairIn.injective.extend_apply]
    refine F2.ofBool_injective ?_
    rw [pairIn_apply, E.bf_pairZ (E.encFree_faultOf Fe a), ← E.injVec_zCoord,
      E.injVec_faultOf, Pi.add_apply, bf_add, bf_ofF, bf_ofF]
  · rw [Function.extend_apply' _ _ _ hn]
    exact E.pairZ_of_ne _ ω fun c o h => hn ⟨⟨c, o⟩, h.symm⟩

end SingleShotBlocks.Phys.Spec
