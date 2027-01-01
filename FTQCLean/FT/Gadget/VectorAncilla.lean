/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.ShorStatePreparation
import FTQCLean.FT.Gadget.Hilbert.MagicInjection

/-!
# Teleportation gadgets whose ancilla is a given vector

The teleportation gadget of a logical Clifford gate (Theorem 13.2), Knill error correction
(Section 12.4.1) and the gate teleportation of a gate of the third level of the Clifford
hierarchy (Protocol 13.1) are proved in `FTQCLean.FT.Gadget.Hilbert.CliffordTeleport`,
`FTQCLean.FT.Gadget.Hilbert.KnillCircuit` and `FTQCLean.FT.Gadget.Hilbert.MagicInjection` for an
ancilla that is the ideal encoded state followed by a fault location on each qubit. Here the ancilla
is any vector within `s` Pauli errors of the ideal state (`PauliFrame.Ancilla.nearSpace`), whatever
produced it, and the gadget with `r` faults in its body has the properties of a gadget with
`s + r` faults.

* `teleBody`: the body of the teleportation circuit, a circuit with locations on three blocks.
* `teleVec`: the teleportation gadget with a given ancilla vector.
* `teleVec_hilbert_isGa`: Theorem 13.2 with a given ancilla.
* `teleVec_hilbert_isFTECH`: Knill error correction with a given Bell pair.
* `magicVec`, `magicVec_hilbert_isGa`: the gate teleportation of a gate of the third level with
  the two ancillas given.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 12.4.1 (Figure 12.13), Section 13.1.3 (Theorem 13.2, Figure 13.4), Section 13.2
(Protocol 13.1, Theorem 13.3), Definitions 10.9–10.11.
-/

open Matrix

namespace PauliFrame

namespace Ancilla

open PauliFrame.ECCircuit PauliFrame.AncCircuit

variable {ι κ' lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- The locations of the body of a teleportation circuit on the qubits `ι`: a transversal `CNOT`
from the data to the first ancilla block, the wait locations of the two measured blocks and the
correction of the output block. -/
abbrev BodyLoc (ι : Type*) := ι ⊕ (ι ⊕ (ι ⊕ ι))

/-- The qubits of the locations of the body of a teleportation circuit: the data is block `0`,
the ancilla the blocks `1` and `2`, and block `2` is the output. -/
def bodySupp : BodyLoc ι → Finset (Fin 3 × ι)
  | Sum.inl i => {(0, i), (1, i)}
  | Sum.inr (Sum.inl i) => {(0, i)}
  | Sum.inr (Sum.inr (Sum.inl i)) => {(1, i)}
  | Sum.inr (Sum.inr (Sum.inr i)) => {(2, i)}

/-- **The body of the teleportation circuit** of Theorem 13.2 for the Bell record `(mx | mz)`:
the transversal `CNOT` from the data to the first ancilla block and the Pauli correction
`teleCorr M δ w mx mz` of the output block, with their fault locations. Its value is an operator
on the three blocks. For `w` the identity it is the body of Knill error correction. -/
noncomputable def teleBody (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (w : Symp ι F2 →+ Symp ι F2) (mx mz : ι → F2) :
    LocGadget (Fin 3 × ι) (BodyLoc ι) (Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ) where
  supp := bodySupp
  eval := knillBody (Pauli.toMatrix (teleCorr M δ w mx mz))

/-- The Pauli branch of the teleportation circuit with a preparation circuit `Pb` is the body
applied to the data and the Pauli branch of the preparation, followed by the transversal
measurements. -/
theorem teleCircuit_pauliBranch {Lb : Type*} (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (w : Symp ι F2 →+ Symp ι F2) (Pb : LocGadget (Fin 2 × ι) Lb ((Fin 2 × ι → F2) → ℂ))
    (mx mz : ι → F2) (Pf : KnillLoc ι Lb → Pauli (Fin 3 × ι)) :
    (teleCircuit M δ w Pb mx mz).pauliBranch Pf =
      contract (knillEquiv ι) mz mx *
        (teleBody M δ w mx mz).pauliBranch (fun l => Pf (Sum.inr l)) *
        embedLin (knillAnc Pb fun l => Pauli.toMatrix (Pf (Sum.inl l))) :=
  rfl

/-- **The teleportation gadget with a given ancilla** `Γ` on the blocks `1` and `2`, for the Bell
record `(mx | mz)`: the Kraus operator from the data block to the output block. -/
noncomputable def teleVec (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (w : Symp ι F2 →+ Symp ι F2) (Γ : (Fin 2 × ι → F2) → ℂ) (mx mz : ι → F2) :
    LocGadget (Fin 3 × ι) (BodyLoc ι) (Matrix (ι → F2) (ι → F2) ℂ) :=
  vecGadget Γ (teleBody M δ w mx mz) id (contract (knillEquiv ι) mz mx)

/-! ### A Pauli error on the ancilla as faults of its ideal preparation -/

section Reduction

omit [DecidableEq ι] in
/-- The symplectic vector of the product of the Pauli operators at the locations `L` is the sum
of their symplectic vectors. -/
theorem toSymp_lprod_eq_sum {Q L : Type*} [Fintype Q] [Fintype L]
    (P : L → Pauli Q) : (lprod P).toSymp = ∑ l, (P l).toSymp := by
  have h : ∀ R : List (Pauli Q), R.prod.toSymp = (R.map GenPauli.toSymp).sum := by
    intro R
    induction R with
    | nil => simp
    | cons P R ih => rw [List.prod_cons, GenPauli.toSymp_mul, ih, List.map_cons, List.sum_cons]
  rw [lprod, h, List.map_ofFn, List.sum_ofFn]
  exact (Fintype.equivFin L).symm.sum_comp (fun l => (P l).toSymp)

/-- The one-qubit factor at the ancilla qubit `q` of a Pauli error `E` of the two ancilla blocks,
placed on block `q.1 + 1` of the three blocks, with trivial phase. -/
def ancPiece (E : Pauli (Fin 2 × ι)) (q : Fin 2 × ι) : Pauli (Fin 3 × ι) where
  x p := if p = (q.1.succ, q.2) then E.x q else 0
  z p := if p = (q.1.succ, q.2) then E.z q else 0
  phase := 0

omit [Fintype ι] [DecidableEq ι] in
/-- Placing the two ancilla blocks as the blocks `1` and `2` is injective. -/
theorem succ_prod_eq_iff (p q : Fin 2 × ι) :
    ((p.1.succ, p.2) : Fin 3 × ι) = (q.1.succ, q.2) ↔ q = p := by
  constructor
  · intro h
    simp only [Prod.mk.injEq, Fin.succ_inj] at h
    exact Prod.ext h.1.symm h.2.symm
  · rintro rfl
    rfl

/-- The one-qubit factor at `q` acts on the qubit `(q.1 + 1, q.2)` only. -/
theorem ancPiece_support_subset (E : Pauli (Fin 2 × ι)) (q : Fin 2 × ι) :
    (ancPiece E q).support ⊆ {(q.1.succ, q.2)} := by
  intro p hp
  rw [GenPauli.mem_support] at hp
  rw [Finset.mem_singleton]
  by_contra hne
  simp [ancPiece, hne] at hp

/-- Off the support of `E` the one-qubit factor is the identity. -/
theorem ancPiece_eq_one {E : Pauli (Fin 2 × ι)} {q : Fin 2 × ι} (hq : q ∉ E.support) :
    ancPiece E q = 1 := by
  rw [GenPauli.mem_support, not_or, not_not, not_not] at hq
  ext p <;> simp [ancPiece, hq.1, hq.2]

/-- The one-qubit factors read back on the two ancilla blocks multiply to `E` up to a phase. -/
theorem toSymp_lprod_ancPiece (E : Pauli (Fin 2 × ι)) :
    (lprod fun q => pullP (fun p : Fin 2 × ι => ((p.1.succ, p.2) : Fin 3 × ι))
      (ancPiece E q)).toSymp = E.toSymp := by
  rw [toSymp_lprod_eq_sum]
  funext j
  rcases j with p | p <;>
    simp [Finset.sum_apply, GenPauli.toSymp, Symp.mk, ancPiece, ← Prod.ext_iff]

/-- **A Pauli error on the ancilla is a family of faults of its ideal preparation.** For a Pauli
branch `Pf` of the body on the fault path `Ψ` and a Pauli error `E` of the two ancilla blocks, the
teleportation gadget with the ancilla `E Γ₀` is, up to a phase, the Pauli branch of the
teleportation circuit with the ideal preparation of `Γ₀` in which the preparation location of
each qubit `q` carries the one-qubit factor of `E` at `q`. That branch is faulty on the support of
`E` and on `Ψ`. -/
theorem teleBody_branch_eq (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (w : Symp ι F2 →+ Symp ι F2) (Γ₀ : (Fin 2 × ι → F2) → ℂ) (mx mz : ι → F2)
    (E : Pauli (Fin 2 × ι)) {Ψ : Finset (BodyLoc ι)} {Pf : BodyLoc ι → Pauli (Fin 3 × ι)}
    (hPf : (teleBody M δ w mx mz).IsPauliFault Ψ Pf) :
    (teleCircuit M δ w (idealPrep Γ₀) mx mz).IsPauliFault (E.support.disjSum Ψ)
        (Sum.elim (ancPiece E) Pf) ∧
      ∃ c : ℂ, contract (knillEquiv ι) mz mx * (teleBody M δ w mx mz).pauliBranch Pf *
          embedLin (Pauli.toMatrix E *ᵥ Γ₀) =
        c • (teleCircuit M δ w (idealPrep Γ₀) mx mz).pauliBranch (Sum.elim (ancPiece E) Pf) := by
  set e : Fin 2 × ι → Fin 3 × ι := fun p => (p.1.succ, p.2) with he
  refine ⟨⟨fun l hl => ?_, fun l hl => ?_⟩, ?_⟩
  · rcases l with q | l
    · refine (ancPiece_support_subset E q).trans ?_
      intro p hp
      rw [Finset.mem_singleton] at hp
      subst hp
      exact Finset.mem_image_of_mem _ (Finset.mem_singleton_self q)
    · have h := hPf.1 l (Finset.inr_mem_disjSum.1 hl)
      rcases l with i | i | i | i <;> exact h
  · rcases l with q | l
    · exact ancPiece_eq_one fun h => hl (Finset.inl_mem_disjSum.2 h)
    · exact hPf.2 l fun h => hl (Finset.inr_mem_disjSum.2 h)
  · have hrange : ∀ q, ∀ p ∉ Set.range e, (ancPiece E q).x p = 0 ∧ (ancPiece E q).z p = 0 := by
      intro q p hp
      have hne : p ≠ (q.1.succ, q.2) := fun h => hp ⟨q, h.symm⟩
      simp [ancPiece, hne]
    have heinj : Function.Injective e := fun p q h => ((succ_prod_eq_iff p q).1 h).symm
    have hanc : knillAnc (idealPrep Γ₀) (fun l => Pauli.toMatrix (Sum.elim (ancPiece E) Pf
        (Sum.inl l))) = Pauli.toMatrix (lprod fun q => pullP e (ancPiece E q)) *ᵥ Γ₀ := by
      change applyLin Γ₀ (prodML _ _ fun q => restrictLin e (Pauli.toMatrix (ancPiece E q))) = _
      simp_rw [restrictLin_toMatrix heinj (hrange _)]
      rw [prodML_toMatrix_lprod]
      rfl
    obtain ⟨a, ha⟩ := exists_eq_scalar_mul_of_toSymp_eq (toSymp_lprod_ancPiece E).symm
    have hE : Pauli.toMatrix E =
        Complex.I ^ a.val • Pauli.toMatrix (lprod fun q => pullP e (ancPiece E q)) := by
      conv_lhs => rw [ha]
      rw [map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]
    refine ⟨Complex.I ^ a.val, ?_⟩
    rw [teleCircuit_pauliBranch, hanc, hE, Matrix.smul_mulVec, map_smul, Matrix.mul_smul]
    simp only [Sum.elim_inr]

/-- **A property of the teleportation circuit with the ideal ancilla preparation passes to the
gadget with a given ancilla.** Let `V n` be a family of subspaces growing with `n`, and let every
Pauli branch of the teleportation circuit with the ideal preparation of `Γ₀` on a fault path `Ψ'`
lie in `V #Ψ'`. Then for an ancilla `Γ` within `s` Pauli errors of `Γ₀`, every Pauli branch of the
body on a fault path `Ψ` gives, with the ancilla `Γ`, an operator of `V (s + #Ψ)`. -/
theorem teleBody_branch_mem {M : κ' → Symp ι F2} {δ : (κ' → F2) → Symp ι F2}
    {w : Symp ι F2 →+ Symp ι F2} {Γ₀ Γ : (Fin 2 × ι → F2) → ℂ} {s : ℕ}
    (hΓ : Γ ∈ nearSpace Γ₀ s) {mx mz : ι → F2}
    {V : ℕ → Submodule ℂ (Matrix (ι → F2) (ι → F2) ℂ)} (hV : Monotone V)
    (hT : ∀ (Ψ' : Finset (KnillLoc ι (Fin 2 × ι))) (Pf' : KnillLoc ι (Fin 2 × ι) →
      Pauli (Fin 3 × ι)), (teleCircuit M δ w (idealPrep Γ₀) mx mz).IsPauliFault Ψ' Pf' →
        (teleCircuit M δ w (idealPrep Γ₀) mx mz).pauliBranch Pf' ∈ V Ψ'.card)
    {Ψ : Finset (BodyLoc ι)} {Pf : BodyLoc ι → Pauli (Fin 3 × ι)}
    (hPf : (teleBody M δ w mx mz).IsPauliFault Ψ Pf) :
    contract (knillEquiv ι) mz mx * (teleBody M δ w mx mz).pauliBranch Pf * embedLin Γ ∈
      V (s + Ψ.card) := by
  induction hΓ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨E, hE, rfl⟩ := hx
    obtain ⟨hf, c, hc⟩ := teleBody_branch_eq M δ w Γ₀ mx mz E hPf
    rw [hc]
    refine Submodule.smul_mem _ c (hV ?_ (hT _ _ hf))
    rw [Finset.card_disjSum]
    exact Nat.add_le_add_right hE _
  | zero => rw [map_zero, Matrix.mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add, Matrix.mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul, Matrix.mul_smul]; exact Submodule.smul_mem _ c hx

/-- **Corollary 10.2 for the teleportation gadget with a given ancilla**: under the hypotheses of
`teleBody_branch_mem`, every Kraus operator of the gadget with arbitrary CP faults on a fault path
`Φ` of the body lies in `V (s + #Φ)`. -/
theorem teleVec_krausOp_mem {M : κ' → Symp ι F2} {δ : (κ' → F2) → Symp ι F2}
    {w : Symp ι F2 →+ Symp ι F2} {Γ₀ Γ : (Fin 2 × ι → F2) → ℂ} {s : ℕ}
    (hΓ : Γ ∈ nearSpace Γ₀ s) {mx mz : ι → F2}
    {V : ℕ → Submodule ℂ (Matrix (ι → F2) (ι → F2) ℂ)} (hV : Monotone V)
    (hT : ∀ (Ψ' : Finset (KnillLoc ι (Fin 2 × ι))) (Pf' : KnillLoc ι (Fin 2 × ι) →
      Pauli (Fin 3 × ι)), (teleCircuit M δ w (idealPrep Γ₀) mx mz).IsPauliFault Ψ' Pf' →
        (teleCircuit M δ w (idealPrep Γ₀) mx mz).pauliBranch Pf' ∈ V Ψ'.card)
    {Φ : Finset (BodyLoc ι)} {A : BodyLoc ι → Type*}
    {K : ∀ l, A l → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ}
    (hK : (teleVec M δ w Γ mx mz).IsKrausFault Φ K) (a : ∀ l, A l) :
    (teleVec M δ w Γ mx mz).krausOp K a ∈ V (s + Φ.card) :=
  vecGadget_krausOp_mem Function.injective_id
    (fun _ hPf => teleBody_branch_mem hΓ hV hT hPf) hK a

/-- A Pauli branch of the teleportation gadget with a given ancilla is the body on a Pauli branch
with the same fault path, applied to the data and the ancilla, followed by the measurements. -/
theorem teleVec_pauliBranch_eq {M : κ' → Symp ι F2} {δ : (κ' → F2) → Symp ι F2}
    {w : Symp ι F2 →+ Symp ι F2} {Γ : (Fin 2 × ι → F2) → ℂ} {mx mz : ι → F2}
    {Φ : Finset (BodyLoc ι)} {Pf : BodyLoc ι → Pauli (Fin 3 × ι)}
    (hPf : (teleVec M δ w Γ mx mz).IsPauliFault Φ Pf) :
    ∃ P : BodyLoc ι → Pauli (Fin 3 × ι), (teleBody M δ w mx mz).IsPauliFault Φ P ∧
      (teleVec M δ w Γ mx mz).pauliBranch Pf =
        contract (knillEquiv ι) mz mx * (teleBody M δ w mx mz).pauliBranch P * embedLin Γ := by
  obtain ⟨h1, h2⟩ := restrict_pauli (teleBody M δ w mx mz) Function.injective_id hPf.1 hPf.2
  refine ⟨_, h1, ?_⟩
  change contract (knillEquiv ι) mz mx * (teleBody M δ w mx mz).eval
    (fun l => restrictLin id (Pauli.toMatrix (Pf l))) * embedLin Γ = _
  rw [h2]
  rfl

/-- Pauli branches of two circuits on the fault paths `Ψ₁` and `Ψ₂` form a Pauli branch of the
first circuit followed by the second on the fault path `Ψ₁ ⊔ Ψ₂`. -/
theorem thenGadget_isPauliFault_disjSum {Q L₁ L₂ : Type*} [Fintype Q] [DecidableEq Q]
    {A : LocGadget Q L₁ (Matrix (ι → F2) (ι → F2) ℂ)}
    {B : LocGadget Q L₂ (Matrix (ι → F2) (ι → F2) ℂ)} {Ψ₁ : Finset L₁} {Ψ₂ : Finset L₂}
    {P₁ : L₁ → Pauli Q} {P₂ : L₂ → Pauli Q} (h₁ : A.IsPauliFault Ψ₁ P₁)
    (h₂ : B.IsPauliFault Ψ₂ P₂) :
    (thenGadget A B).IsPauliFault (Ψ₁.disjSum Ψ₂) (Sum.elim P₁ P₂) := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · rcases l with l | l
    · exact h₁.1 l (Finset.inl_mem_disjSum.1 hl)
    · exact h₂.1 l (Finset.inr_mem_disjSum.1 hl)
  · rcases l with l | l
    · exact h₁.2 l fun h => hl (Finset.inl_mem_disjSum.2 h)
    · exact h₂.2 l fun h => hl (Finset.inr_mem_disjSum.2 h)

end Reduction

section Hilbert

variable [Fintype κ] [DecidableEq κ]

/-- The gate properties GPP and GCP with `s` faults imply them with more faults. -/
theorem isGa_mono' {S : StabCode ι} {F : S.Frame lam κ} {z : F.toLogicalFrame.ZeroState} {t : ℕ}
    {U : Matrix (lam → F2) (lam → F2) ℂ} {op : Matrix (ι → F2) (ι → F2) ℂ} {s s' : ℕ}
    (h : Gadget.IsGa F z t U op s) (hs : s ≤ s') : Gadget.IsGa F z t U op s' :=
  ⟨fun r hr ψ hψ => S.errorSpace_mono (by omega) (h.prop r (by omega) ψ hψ),
    fun r hr => h.correct r (by omega)⟩

/-- The error-correction properties ECRP and ECCP with `s` faults imply them with more faults. -/
theorem isFTECH_mono' {S : StabCode ι} {F : S.Frame lam κ} {z : F.toLogicalFrame.ZeroState}
    {t : ℕ} {op : Matrix (ι → F2) (ι → F2) ℂ} {s s' : ℕ} (h : Gadget.IsFTECH F z t op s)
    (hs : s ≤ s') : Gadget.IsFTECH F z t op s' :=
  ⟨fun hs' ψ => S.errorSpace_mono hs (h.ecrp (hs.trans hs') ψ),
    fun r hr => h.eccp r (by omega)⟩

/-- **Theorem 13.2 with a given ancilla** (Section 13.1.3, Figure 13.4). Let `S` be a stabilizer
code of distance at least `2 t + 1` with generators `M`, a decoder `δ` correcting `t` errors and
a frame of least weight, and let `Ū` implement the logical gate `U_L` and act on the Pauli frame
by `w`. If the ancilla `Γ` is within `s` Pauli errors of `(I ⊗ Ū)|Φ̄⟩`, then for every Bell
record, every fault path `Φ` of the body and arbitrary Kraus operators at its locations, the
Kraus operator of the teleportation gadget satisfies the gate properties GPP and GCP for `U_L`
with `s + #Φ` faults. -/
theorem teleVec_hilbert_isGa {S : StabCode ι} {M : κ' → Symp ι F2} {t : ℕ}
    {δ : (κ' → F2) → Symp ι F2} {w : Symp ι F2 →+ Symp ι F2}
    {Ubar : Matrix (ι → F2) (ι → F2) ℂ} {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    (hM : Submodule.span F2 (Set.range M) = S.hat) (hd : S.DistGE (2 * t + 1))
    (hδ : IsSympDecoder M t δ) (hU : ImplementsAction S Ubar w) (hw : IsFrameAction S.hat w)
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hUL : Ubar * F.encoderMatrix z = F.encoderMatrix z * U_L)
    {Γ : (Fin 2 × ι → F2) → ℂ} {s : ℕ} (hΓ : Γ ∈ nearSpace (cliffordAncState S Ubar) s)
    (mx mz : ι → F2) {Φ : Finset (BodyLoc ι)} {A : BodyLoc ι → Type*}
    {K : ∀ l, A l → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ}
    (hK : (teleVec M δ w Γ mx mz).IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsGa F z t U_L ((teleVec M δ w Γ mx mz).krausOp K a) (s + Φ.card) := by
  refine Gadget.mem_gaSpace.1 (teleVec_krausOp_mem hΓ
    (V := Gadget.gaSpace F z t U_L) (fun _ _ h _ hx => Gadget.mem_gaSpace.2
      (isGa_mono' (Gadget.mem_gaSpace.1 hx) h)) (fun Ψ' Pf' hPf' => ?_) hK a)
  exact Gadget.mem_gaSpace.2 (teleCircuit_hilbert_isGa hM hd hδ hU hw
    (TwoPrepGadget.idealWithError_isPPP _ t)
    (TwoPrepGadget.idealWithError_isPCP_of_zero_mem _ t)
    (fun _ _ hPf => idealPrep_realizesTwoPrep _ hPf) F z hMin hUL mx mz
    (K := fun l (_ : Unit) => Pauli.toMatrix (Pf' l)) (fun _ => hPf'.isFaultFamily)
    fun _ => ())

/-- **Knill error correction with a given Bell pair** (Section 12.4.1, Figure 12.13). Let `S` be
a stabilizer code of distance at least `2 t + 1` with generators `M`, a decoder `δ` correcting
`t` errors and a frame of least weight. If the ancilla `Γ` is within `s` Pauli errors of the
encoded Bell pair `|Φ̄⟩`, then for every Bell record, every fault path `Φ` of the body and
arbitrary Kraus operators at its locations, the Kraus operator of the Knill circuit satisfies
the error-correction properties ECRP and ECCP with `s + #Φ` faults. -/
theorem teleVec_hilbert_isFTECH {S : StabCode ι} {M : κ' → Symp ι F2} {t : ℕ}
    {δ : (κ' → F2) → Symp ι F2} (hM : Submodule.span F2 (Set.range M) = S.hat)
    (hd : S.DistGE (2 * t + 1)) (hδ : IsSympDecoder M t δ) (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {Γ : (Fin 2 × ι → F2) → ℂ} {s : ℕ}
    (hΓ : Γ ∈ nearSpace (bellState S) s) (mx mz : ι → F2) {Φ : Finset (BodyLoc ι)}
    {A : BodyLoc ι → Type*} {K : ∀ l, A l → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ}
    (hK : (teleVec M δ (AddMonoidHom.id _) Γ mx mz).IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsFTECH F z t ((teleVec M δ (AddMonoidHom.id _) Γ mx mz).krausOp K a)
      (s + Φ.card) := by
  refine Gadget.mem_ftecSpace.1 (teleVec_krausOp_mem hΓ
    (V := Gadget.ftecSpace F z t) (fun _ _ h _ hx => Gadget.mem_ftecSpace.2
      (isFTECH_mono' (Gadget.mem_ftecSpace.1 hx) h)) (fun Ψ' Pf' hPf' => ?_) hK a)
  exact Gadget.mem_ftecSpace.2 (knillCircuit_hilbert_isFTECH hM hd hδ
    (TwoPrepGadget.idealWithError_isPPP _ t) (TwoPrepGadget.idealWithError_isPCP _ t)
    (fun _ _ hPf => idealPrep_realizesTwoPrep _ hPf) F z hMin mx mz
    (K := fun l (_ : Unit) => Pauli.toMatrix (Pf' l)) (fun _ => hPf'.isFaultFamily)
    fun _ => ())

/-- **The gate teleportation of a gate of the third level with given ancillas** (Protocol 13.1
at the encoded level). The data is teleported through the ancilla `Γ` with no correction (record
`(mx | mz)`); then the Clifford correction `U P U†` for the logical Pauli operator `P` of the
decoded record is teleported through the ancilla `Γ'` (record `(mx' | mz')`). -/
noncomputable def magicVec {S : StabCode ι} (F : S.Frame lam κ)
    {U : Matrix.unitaryGroup (lam → F2) ℂ} (hU : U ∈ Clifford.hierarchy lam 3)
    (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2) (Γ Γ' : (Fin 2 × ι → F2) → ℂ)
    (mx mz mx' mz' : ι → F2) :
    LocGadget (Fin 3 × ι) (BodyLoc ι ⊕ BodyLoc ι) (Matrix (ι → F2) (ι → F2) ℂ) :=
  thenGadget (teleVec M δ 0 Γ mx mz)
    (teleVec M δ (cliffordAction F.toLogicalFrame
      (magicCorr hU (recordPauli F.toLogicalFrame M δ mx mz))) Γ' mx' mz')

/-- **Protocol 13.1 with given ancillas** (the non-Clifford gate of Theorem 13.3). Let `S` be a
stabilizer code of distance at least `2 t + 1` with a frame of least weight and `U` a logical
gate of the third level of the Clifford hierarchy. If `Γ` is within `s` Pauli errors of the
magic ancilla `(I ⊗ Ū)|Φ̄⟩` and `Γ'` is within `s'` Pauli errors of the ancilla of the Clifford
correction for the first record, then for all records, every fault path `Φ` of the two bodies
and arbitrary Kraus operators at its locations, the Kraus operator of the gadget satisfies the
gate properties GPP and GCP for `U` with `s + s' + #Φ` faults. -/
theorem magicVec_hilbert_isGa (S : StabCode ι) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {U : Matrix.unitaryGroup (lam → F2) ℂ} (hU : U ∈ Clifford.hierarchy lam 3)
    (mx mz mx' mz' : ι → F2) {Γ Γ' : (Fin 2 × ι → F2) → ℂ} {s s' : ℕ}
    (hΓ : Γ ∈ nearSpace (cliffordAncState S
      (encodedGate F z (U : Matrix (lam → F2) (lam → F2) ℂ))) s)
    (hΓ' : Γ' ∈ nearSpace (cliffordAncState S (encodedGate F z
      ((magicCorr hU (recordPauli F.toLogicalFrame (Subtype.val : S.hat → Symp ι F2)
        (minWeightSympDecoder Subtype.val) mx mz) : Matrix.unitaryGroup (lam → F2) ℂ) :
          Matrix (lam → F2) (lam → F2) ℂ))) s')
    {Φ : Finset (BodyLoc ι ⊕ BodyLoc ι)} {A : BodyLoc ι ⊕ BodyLoc ι → Type*}
    {K : ∀ l, A l → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ}
    (hK : (magicVec F hU (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
      Γ Γ' mx mz mx' mz').IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsGa F z t (U : Matrix (lam → F2) (lam → F2) ℂ)
      ((magicVec F hU (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
        Γ Γ' mx mz mx' mz').krausOp K a) (s + s' + Φ.card) := by
  set M : S.hat → Symp ι F2 := Subtype.val
  set δ := minWeightSympDecoder M
  set w := cliffordAction F.toLogicalFrame (magicCorr hU (recordPauli F.toLogicalFrame M δ mx mz))
  set Γ₀ := cliffordAncState S (encodedGate F z (U : Matrix (lam → F2) (lam → F2) ℂ))
  set Γ₀' := cliffordAncState S (encodedGate F z
    ((magicCorr hU (recordPauli F.toLogicalFrame M δ mx mz) :
      Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ))
  -- every Pauli branch of the circuit with the ideal preparations is a gate branch
  have hT : ∀ (Ψ : Finset (KnillLoc ι (Fin 2 × ι) ⊕ KnillLoc ι (Fin 2 × ι))) Pf,
      (magicCircuit F z hU M δ mx mz mx' mz').IsPauliFault Ψ Pf →
        Gadget.IsGa F z t (U : Matrix (lam → F2) (lam → F2) ℂ)
          ((magicCircuit F z hU M δ mx mz mx' mz').pauliBranch Pf) Ψ.card := fun _ _ hP =>
    TInjection.isGa_of_realizesGatePauli _ F z hMin hd (encodedGate_mul_encoderMatrix F z _)
      (fun _ hP' => magicCircuit_realizesGatePauli (span_range_subtype_val S.hat) hd
        (isSympDecoder_minWeightSympDecoder _ t) F z hU mx mz mx' mz' hP') hP.isFaultFamily
  refine Gadget.mem_gaSpace.1 ((magicVec F hU M δ Γ Γ' mx mz mx' mz').krausOp_mem_of_forall_pauli
    (fun Pf hPf => ?_) hK a)
  have h1 : (teleVec M δ 0 Γ mx mz).IsPauliFault Φ.toLeft fun l => Pf (Sum.inl l) :=
    ⟨fun l hl => hPf.1 (Sum.inl l) (Finset.mem_toLeft.1 hl),
      fun l hl => hPf.2 (Sum.inl l) fun h' => hl (Finset.mem_toLeft.2 h')⟩
  have h2 : (teleVec M δ w Γ' mx' mz').IsPauliFault Φ.toRight fun l => Pf (Sum.inr l) :=
    ⟨fun l hl => hPf.1 (Sum.inr l) (Finset.mem_toRight.1 hl),
      fun l hl => hPf.2 (Sum.inr l) fun h' => hl (Finset.mem_toRight.2 h')⟩
  obtain ⟨P₁, hP₁, e₁⟩ := teleVec_pauliBranch_eq h1
  obtain ⟨P₂, hP₂, e₂⟩ := teleVec_pauliBranch_eq h2
  change (teleVec M δ w Γ' mx' mz').pauliBranch (fun l => Pf (Sum.inr l)) *
    (teleVec M δ 0 Γ mx mz).pauliBranch (fun l => Pf (Sum.inl l)) ∈ _
  rw [e₁, e₂, ← Finset.card_toLeft_add_card_toRight (u := Φ)]
  clear e₁ e₂ h1 h2 hPf hK
  induction hΓ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨E, hE, rfl⟩ := hx
    obtain ⟨hf₁, c₁, hc₁⟩ := teleBody_branch_eq M δ 0 Γ₀ mx mz E hP₁
    induction hΓ' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨E', hE', rfl⟩ := hy
      obtain ⟨hf₂, c₂, hc₂⟩ := teleBody_branch_eq M δ w Γ₀' mx' mz' E' hP₂
      have hf : (magicCircuit F z hU M δ mx mz mx' mz').IsPauliFault _ _ :=
        thenGadget_isPauliFault_disjSum hf₁ hf₂
      have hG := hT _ _ hf
      rw [magicCircuit, thenGadget_pauliBranch] at hG
      simp only [Sum.elim_inl, Sum.elim_inr] at hG
      rw [hc₁, hc₂, Matrix.smul_mul, Matrix.mul_smul]
      refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Gadget.mem_gaSpace.2 ?_))
      refine isGa_mono' hG ?_
      rw [Finset.card_disjSum, Finset.card_disjSum, Finset.card_disjSum]
      change E.support.card ≤ s at hE
      change E'.support.card ≤ s' at hE'
      omega
    | zero => rw [map_zero, Matrix.mul_zero, Matrix.zero_mul]; exact Submodule.zero_mem _
    | add y y' _ _ hy hy' =>
      rw [map_add, Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hy hy'
    | smul c y _ hy =>
      rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c hy
  | zero => rw [map_zero, Matrix.mul_zero, Matrix.mul_zero]; exact Submodule.zero_mem _
  | add x x' _ _ hx hx' =>
    rw [map_add, Matrix.mul_add, Matrix.mul_add]; exact Submodule.add_mem _ hx hx'
  | smul c x _ hx =>
    rw [map_smul, Matrix.mul_smul, Matrix.mul_smul]; exact Submodule.smul_mem _ c hx

end Hilbert

end Ancilla

end PauliFrame
