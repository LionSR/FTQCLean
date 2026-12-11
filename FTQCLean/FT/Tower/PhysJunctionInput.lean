/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhysJunctionCirc
import FTQCLean.FT.Tower.TowerOutCoef
import FTQCLean.FT.HGPSingleShotPhysLaw

/-!
# The physical circuit as the engine on its pairs: the law

`FTQCLean.FT.Tower.PhysJunctionCirc` shows that the record of the physical circuit
`SingleShotBlocks.Phys.Spec.circ` of one run of the single-shot engine is the record of the
engine with the pairs as inputs (`Spec.circJ`), run from the point of the pairs. This file puts
that point and the law of the outcome in the form used to compare the circuit with the outputs
of the unencoding towers (Gottesman `arXiv:1310.2984v3`, Sections 6–7):

* the qubits of the pairs are the inputs of `Spec.circJ` (`Spec.pairIn`), and every other qubit
  is prepared before it is used (`Spec.prepFirst_circProgJ`);
* for the fault pattern `Spec.faultOf Fe a` (faults `Fe` on the counted locations, errors `a c`
  of the pairs on the injection waits), the point of pair `c` is the point of its encoding
  network plus the error `a c` (`Spec.pairX_faultOf`, `Spec.pairZ_faultOf`);
* the Born law of the physical circuit is the average, over the bits `t` of the preparations of
  the encoding networks, of the law of the outcome of `Spec.circJ` from that point under the
  uniform tape of its own labels (`Spec.bornLaw_circ_faultOf`).

## Main definitions

* `SingleShotBlocks.Phys.Spec.pairIn`: the qubits of the pairs, as names of `Spec.circJ`.
* `SingleShotBlocks.Phys.Spec.encPtX`, `Spec.encPtZ`: the bits of the points prepared by the
  encoding networks of all pairs from the bits `t` of their preparations.

## Main statements

* `SingleShotBlocks.Phys.Spec.prepFirst_circProgJ`.
* `SingleShotBlocks.Phys.Spec.pairX_faultOf`, `Spec.pairZ_faultOf`.
* `SingleShotBlocks.Phys.Spec.bornLaw_circ_faultOf`.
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

/-- The bits of the `X` parts of the points prepared by the encoding networks of the pairs from
the bits `t` of their preparations. -/
noncomputable def encPtX (t : (Σ _ : Fin (Nt + Ni), Q ⊕ Q) → Bool) :
    (Σ _ : Fin (Nt + Ni), Q ⊕ Q) → Bool :=
  fun p => ofF (Symp.x (BlockCSS.encPoint (E.enc p.1) (toF fun b => t ⟨p.1, b⟩))) p.2

/-- The bits of the `Z` parts of the points prepared by the encoding networks of the pairs. -/
noncomputable def encPtZ (t : (Σ _ : Fin (Nt + Ni), Q ⊕ Q) → Bool) :
    (Σ _ : Fin (Nt + Ni), Q ⊕ Q) → Bool :=
  fun p => ofF (Symp.z (BlockCSS.encPoint (E.enc p.1) (toF fun b => t ⟨p.1, b⟩))) p.2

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

private theorem bf_ofF {α : Type} (u : α → F2) (q : α) : bf (ofF u q) = u q := by
  rw [← toF_apply, toF_ofF]

omit [Fintype CX] [Fintype CZ] in
/-- **The `X` picture of the point of the pairs** for the fault pattern `faultOf Fe a`: on the
qubits of the pairs, the point of the encoding networks plus the `X` parts of the errors `a`;
`0` elsewhere. -/
theorem pairX_faultOf (hT : 0 < T) (Fe : E.Cells → Fault)
    (a : Fin (Nt + Ni) → (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2) (ω : E.Lab → Bool) :
    E.pairX (E.faultOf Fe a) ω = Function.extend E.pairIn
      ((fun p => ofF (Symp.x (E.pairPt ω p.1)) p.2) +
        fun p => ofF (fun o => a p.1 (xCoord o)) p.2) 0 := by
  funext n
  by_cases hn : ∃ p, E.pairIn p = n
  · obtain ⟨⟨c, o⟩, rfl⟩ := hn
    rw [E.pairIn.injective.extend_apply]
    refine bf_injective ?_
    rw [pairIn_apply, E.bf_pairX hT (E.encFree_faultOf Fe a), ← E.injVec_xCoord,
      E.injVec_faultOf, Pi.add_apply, bf_add, bf_ofF, bf_ofF]
  · rw [Function.extend_apply' _ _ _ hn]
    exact E.pairX_of_ne _ ω fun c o h => hn ⟨⟨c, o⟩, h.symm⟩

omit [Fintype CX] [Fintype CZ] in
/-- **The `Z` picture of the point of the pairs** for the fault pattern `faultOf Fe a`. -/
theorem pairZ_faultOf (hT : 0 < T) (Fe : E.Cells → Fault)
    (a : Fin (Nt + Ni) → (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2) (ω : E.Lab → Bool) :
    E.pairZ (E.faultOf Fe a) ω = Function.extend E.pairIn
      ((fun p => ofF (Symp.z (E.pairPt ω p.1)) p.2) +
        fun p => ofF (fun o => a p.1 (zCoord o)) p.2) 0 := by
  funext n
  by_cases hn : ∃ p, E.pairIn p = n
  · obtain ⟨⟨c, o⟩, rfl⟩ := hn
    rw [E.pairIn.injective.extend_apply]
    refine bf_injective ?_
    rw [pairIn_apply, E.bf_pairZ hT (E.encFree_faultOf Fe a), ← E.injVec_zCoord,
      E.injVec_faultOf, Pi.add_apply, bf_add, bf_ofF, bf_ofF]
  · rw [Function.extend_apply' _ _ _ hn]
    exact E.pairZ_of_ne _ ω fun c o h => hn ⟨⟨c, o⟩, h.symm⟩

/-! ### The law of the outcome -/

/-- The labels of the preparations of the encoding networks and the labels of the engine without
the pairs, embedded in the labels of the circuit. -/
def tapeEmb (hT : 0 < T) : (Σ _ : Fin (Nt + Ni), Q ⊕ Q) ⊕ E.labsJ ↪ E.labs :=
  ⟨Sum.elim (fun p => ⟨E.lEP p.1 p.2, E.lEP_mem_labs hT p.1 p.2⟩)
    (fun l => ⟨l.1, E.labsJ_subset l.2⟩), by
    rintro (⟨c, o⟩ | l) (⟨c', o'⟩ | l') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
    · simp only [lEP, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · have h' := E.isPair_of_mem_labsJ l'.2
      rw [← h] at h'
      exact absurd h' (by simp [lEP, isPair])
    · have h' := E.isPair_of_mem_labsJ l.2
      rw [h] at h'
      exact absurd h' (by simp [lEP, isPair])
    · exact congrArg Sum.inr (Subtype.ext h)⟩

variable {Out : Type} [DecidableEq Out] (rdo : (E.Lab → Bool) → Out)

/-- **The Born law of the physical circuit as the engine on the pairs** (Gottesman
`arXiv:1310.2984v3`, Sections 6–7): with the fault pattern `faultOf Fe a`, the Born law of the
physical circuit is the average, over the bits `t` of the preparations of the encoding networks,
of the law under the uniform tape of the outcome of `Spec.circJ` run from the points prepared
from `t` plus the errors `a` of the pairs, with the faults `Fe` on its labels. -/
theorem bornLaw_circ_faultOf (hT : 0 < T) (Fe : E.Cells → Fault)
    (a : Fin (Nt + Ni) → (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2) (o : Out) :
    (E.circ rdo).bornLaw (E.circFault (E.faultOf Fe a)) o =
      ((2 : ℝ) ^ Fintype.card (Σ _ : Fin (Nt + Ni), Q ⊕ Q))⁻¹ *
        ∑ t : (Σ _ : Fin (Nt + Ni), Q ⊕ Q) → Bool, lawOf (fun ωJ : E.labsJ → Bool =>
          (E.circJ rdo).readout (grecord (E.circJ rdo)
            (Function.extend E.pairIn (E.encPtX t + fun p => ofF (fun o => a p.1 (xCoord o)) p.2)
              0)
            (Function.extend E.pairIn (E.encPtZ t + fun p => ofF (fun o => a p.1 (zCoord o)) p.2)
              0)
            (fun l => E.faultOf Fe 0 l.1) ωJ)) o := by
  set g : ((Σ _ : Fin (Nt + Ni), Q ⊕ Q) ⊕ E.labsJ → Bool) → Out := fun τ =>
    (E.circJ rdo).readout (grecord (E.circJ rdo)
      (Function.extend E.pairIn
        (E.encPtX (fun p => τ (Sum.inl p)) + fun p => ofF (fun o => a p.1 (xCoord o)) p.2) 0)
      (Function.extend E.pairIn
        (E.encPtZ (fun p => τ (Sum.inl p)) + fun p => ofF (fun o => a p.1 (zCoord o)) p.2) 0)
      (fun l => E.faultOf Fe 0 l.1) fun l => τ (Sum.inr l)) with hg
  have key : ∀ ω, (E.circ rdo).outcome (E.circFault (E.faultOf Fe a)) ω =
      g (ω ∘ E.tapeEmb hT) := by
    intro ω
    have hω : (fun l : E.labs => CSSLine.ext ω l.1) = ω := funext fun l => by
      simp [CSSLine.ext, l.2]
    have hF : (fun l : E.labsJ => E.faultOf Fe a l.1) = fun l => E.faultOf Fe 0 l.1 :=
      funext fun l => E.faultOf_of_isPair (E.isPair_of_mem_labsJ l.2) Fe a
    have hpt : ∀ p : Σ _ : Fin (Nt + Ni), Q ⊕ Q,
        CSSLine.ext ω (E.lEP p.1 p.2) = (ω ∘ E.tapeEmb hT) (Sum.inl p) := fun p => by
      simp only [CSSLine.ext, E.lEP_mem_labs hT, dite_true]
      rfl
    have hJ : (fun l : E.labsJ => CSSLine.ext ω l.1) =
        fun l => (ω ∘ E.tapeEmb hT) (Sum.inr l) := funext fun l => by
      simp only [CSSLine.ext, E.labsJ_subset l.2, dite_true]
      rfl
    have hX : E.pairX (E.faultOf Fe a) (CSSLine.ext ω) = Function.extend E.pairIn
        (E.encPtX (fun p => (ω ∘ E.tapeEmb hT) (Sum.inl p)) +
          fun p => ofF (fun o => a p.1 (xCoord o)) p.2) 0 := by
      rw [E.pairX_faultOf hT]
      simp only [pairPt, ← hpt]
      rfl
    have hZ : E.pairZ (E.faultOf Fe a) (CSSLine.ext ω) = Function.extend E.pairIn
        (E.encPtZ (fun p => (ω ∘ E.tapeEmb hT) (Sum.inl p)) +
          fun p => ofF (fun o => a p.1 (zCoord o)) p.2) 0 := by
      rw [E.pairZ_faultOf hT]
      simp only [pairPt, ← hpt]
      rfl
    refine (congrArg ((E.circ rdo).outcome (E.circFault (E.faultOf Fe a))) hω.symm).trans
      ((E.outcome_circ_eq rdo (E.faultOf Fe a) (CSSLine.ext ω)).trans ?_)
    rw [hX, hZ]
    exact congrArg₂ (fun (G : E.labsJ → Fault) (ω' : E.labsJ → Bool) =>
      (E.circJ rdo).readout (grecord (E.circJ rdo) _ _ G ω')) hF hJ
  have h1 := lawOf_sumElim g o
  have h2 := lawOf_comp_embedding (E.tapeEmb hT) g
  refine (congrFun ((E.circ rdo).bornLaw_eq_lawOf E.prepFirst_circProg
    (E.circFault (E.faultOf Fe a))) o).trans ?_
  refine Eq.trans ?_ h1
  rw [← h2]
  exact congrFun (congrArg lawOf (funext key)) o

end SingleShotBlocks.Phys.Spec
