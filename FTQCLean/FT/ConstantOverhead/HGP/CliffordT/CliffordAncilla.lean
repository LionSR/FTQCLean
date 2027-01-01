/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Overhead.PhysGuarantee
import FTQCLean.FT.Gadget.LogicalCircuits.CliffordWordLaw

/-!
# The encoded Clifford ancilla in the constant-overhead protocol

Gottesman (`arXiv:1310.2984v3`, Section 6, lines 441–449) performs a logical Clifford gate `U` by
teleporting a code block through the encoded ancilla `(I ⊗ Ū)|Φ̄⟩` on two blocks; the Pauli frame
of the teleported block is then corrected by the action of `U` on logical Pauli operators. This
file makes the ancilla `SingleShotCSS.PairPrep.ofGates` of a list of logical Hadamard, phase and
controlled-NOT gates usable by the protocol theorem `constant_overhead_protocolIn`.

The logical coordinates of a Pauli point `(x, z)` of one block (`FTQCLean.Tower.cssLogCoord`) are
the bits of `x` at the logical pivots after the network of the `X` stabilizers, and the dot
products of `z` with the logical `X` operators. On the points of zero syndrome they vanish exactly
on the stabilizers (`cssLogCoord_eq_zero_of_mem`, `mem_sympStab_of_cssLogCoord_eq_zero`) and
take every value (`cssLogCoord_range`), and the
encoded ancilla is fixed by a Pauli operator `(u₁, u₂)` with halves of zero syndrome only if the
logical coordinates of `u₂` are those of `u₁` moved by the frame map `frameLin` of the logical
circuit (`cssLogCoord_snd_of_mem_stateStab`). The frame map of the gates
(`FTQCLean.Tower.cssCliffFrame`) is a section of the logical coordinates after `frameLin`.

## Main definitions

* `FTQCLean.Tower.cssLogCoord`: the logical coordinates of the Pauli points of a block.
* `FTQCLean.Tower.cssLogSection`: a section of the logical coordinates by points of zero
  syndrome.
* `FTQCLean.Tower.cssCliffFrame`: the frame map of a list of logical gates.
* `SingleShotCSS.logReadEquiv`: the joint logical read-out `(logRead, logReadZ)` as a linear
  equivalence with the logical coordinates.
* `SingleShotCSS.cliffLogAct`: the action of the logical gates on the joint read-outs.
* `SingleShotCSS.CSSProtocol.cliffPrep`, `SingleShotCSSFamily.cliffProtocol`: the protocol of a
  sequence of teleported logical Clifford gates on CSS initial pairs.

## Main statements

* `SingleShotCSS.PairPrep.sp_ofGates_le_graphStab`: the residual subspace of the encoded ancilla
  lies in the graph subspace of the frame map of its gates.
* `SingleShotCSS.cssCliffFrame_mem_hgpSympStab`, `SingleShotCSS.hgpSympCheck_cssCliffFrame`: the
  frame map preserves the stabilizers and the points of zero syndrome.
* `SingleShotCSS.logRead_prod_cssCliffFrame`, `SingleShotCSS.cliffLogAct_logReadEquiv`: the frame
  map acts on the joint read-outs by `cliffLogAct`, which is `frameLin` of the logical circuit
  under `logReadEquiv`.
* `SingleShotCSSFamily.constant_overhead_cliffProtocol_physIn`: the constant-overhead family with
  teleported logical Clifford gates satisfies the guarantees of the protocol and the bound of its
  physical circuit against the signed logical law of the pair states.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and Section 6,
lines 441–449.
-/

open Matrix Finset CircuitMemory CSSTower

namespace FTQCLean.Tower

open EncGate

/-! ### Stabilizers through the encoding networks -/

section Split

variable {R : Type} [Fintype R] [DecidableEq R] {V W : LinearCode F2 R}

/-- **A Pauli point fixes a state exactly when its operator `X^x Z^z` does.** -/
theorem mem_stateStab_iff_pmat {ρ : Matrix (R → F2) (R → F2) ℂ} {v : Symp R F2} :
    v ∈ stateStab ρ ↔ pmat (Symp.x v) (Symp.z v) * ρ * (pmat (Symp.x v) (Symp.z v))ᴴ = ρ := by
  constructor
  · rintro ⟨P, hP, h⟩
    rw [← CSSInput.toMatrix_ofSymp, ← pauli_conj_eq_of_toSymp_eq (P := P)
      (by rw [hP, GenPauli.toSymp_ofSymp])]
    exact h
  · intro h
    exact ⟨GenPauli.ofSymp v, GenPauli.toSymp_ofSymp v, by rwa [CSSInput.toMatrix_ofSymp]⟩

/-- **The Pauli points fixing a CSS state are its phase-space points**: the phase-point
coefficients of `cssRho V` live on `cssPhase V`, and a Pauli point fixing the state shifts them
into themselves (`CSSInput.ppCoef_add_of_mem_stateStab`). -/
theorem mem_cssPhase_of_mem_stateStab_cssRho {v : Symp R F2}
    (hv : v ∈ stateStab (CSSInput.cssRho V)) : v ∈ SingleShotBlocks.BlockCSS.cssPhase V := by
  obtain ⟨x, z, hxz⟩ : ∃ x z, CSSInput.ppCoef (CSSInput.cssRho V) x z ≠ 0 := by
    by_contra h
    have h' : ∀ x z, CSSInput.ppCoef (CSSInput.cssRho V) x z = 0 := fun x z =>
      by_contra fun hc => h ⟨x, z, hc⟩
    have htr := CSSInput.trace_cssRho V
    rw [CSSInput.trace_eq_sum_ppCoef] at htr
    simp [h'] at htr
  have h2 := (CSSInput.ppCoef_add_of_mem_stateStab hv x z) ▸ hxz
  rw [CSSInput.ppCoef_cssRho] at hxz h2
  split_ifs at hxz with h1
  · split_ifs at h2 with h3
    · rw [toF_add, toF_add, CSSInput.toF_ofF, CSSInput.toF_ofF] at h3
      refine SingleShotBlocks.BlockCSS.mem_cssPhase.2 ⟨?_, ?_⟩
      · simpa [← add_assoc, F2.vec_add_self] using V.add_mem h1.1 h3.1
      · simpa [← add_assoc, F2.vec_add_self] using V.dual.add_mem h1.2 h3.2
    · exact absurd rfl h2
  · exact absurd rfl hxz

/-- The network of a pivot basis sends the unit vector of a pivot to its basis vector. -/
theorem PivotBasis.encX_single (D₀ : PivotBasis W) {q : R} (hq : q ∈ D₀.piv) :
    D₀.encX (Pi.single q 1) = D₀.vec q := by
  funext j
  by_cases hj : j ∈ D₀.piv
  · rw [CSSInput.encX_apply_of_mem D₀ _ hj, D₀.vec_piv q hq j hj, Pi.single_apply]
  · have hjq : j ≠ q := fun e => hj (e ▸ hq)
    simp only [PivotBasis.encX]
    rw [Pi.single_eq_of_ne hjq, zero_add, sum_eq_single q (fun p _ hp => by
      rw [Pi.single_eq_of_ne hp, ite_self]) (fun h => absurd (mem_univ q) h)]
    rcases F2.eq_zero_or_eq_one (D₀.vec q j) with h | h <;> simp [hq, hj, h]

namespace NetSplit

variable {D : PivotBasis V} {D₀ : PivotBasis W} {I : Finset R} (h : NetSplit D D₀ I)
include h

/-- **The encoded state of two networks determines the logical state**: its entry at the
logical `X` operators `X̄^a`, `X̄^b`, read through the second network, is `σ(a, b)` times the
nonzero constant `2^|I| / |V|`. -/
theorem netRho_injective : Function.Injective (netRho D₀ V I) := by
  intro σ τ hστ
  ext a b
  have e := congrFun (congrFun hστ (D₀.encX (logX D I a))) (D₀.encX (logX D I b))
  rw [netRho_apply, netRho_apply, CSSStateVec.encX_encX, CSSStateVec.encX_encX,
    CSSInput.encRho_apply, CSSInput.encRho_apply,
    ite_eq_left ⟨logX_mem D h.sub a, logX_mem D h.sub b⟩,
    ite_eq_left ⟨logX_mem D h.sub a, logX_mem D h.sub b⟩, logX_restrict D h.sub,
    logX_restrict D h.sub] at e
  have hc : (2 : ℂ) ^ #I / Nat.card V ≠ 0 :=
    div_ne_zero (pow_ne_zero _ two_ne_zero) (CSSInput.natCard_code_ne_zero V)
  exact mul_left_cancel₀ hc e

/-- **A Pauli operator preserving the prepared words acts on the encoded state of two networks as
a logical Pauli operator** (Gottesman `arXiv:1310.2984v3`, Section 6, lines 441–449): if the
network of `D₀` sends `x` into `V` and `z` commutes with the words of `W`, then
`X^x Z^z ρ (X^x Z^z)† = netRho (P σ P†)` with `P = X^a Z^b`, `a` the logical coordinates of the
image of `x` and `b_p = z · g_p` for the basis vectors `g_p` of `D` at the logical pivots. -/
theorem pmat_conj_netRho_logical {x z : R → F2} (hx : D₀.encX x ∈ V) (hz : z ∈ W.dual)
    (σ : Matrix (I → F2) (I → F2) ℂ) :
    pmat x z * netRho D₀ V I σ * (pmat x z)ᴴ =
      netRho D₀ V I (pmat (fun p : I => D₀.encX x p) (fun p : I => z ⬝ᵥ D.vec p) * σ *
        (pmat (fun p : I => D₀.encX x p) (fun p : I => z ⬝ᵥ D.vec p))ᴴ) := by
  have hz' : ∀ p ∈ D.piv, p ∉ I → D₀.encZ z ⬝ᵥ D.vec p = 0 := by
    intro p hp hpI
    have hp0 := h.cover p hp hpI
    rw [h.vec0 p hp0, dotProduct_comm, PivotBasis.dotProduct_encZ,
      PivotBasis.encX_single D₀ hp0]
    exact LinearCode.mem_dual.1 hz _ (D₀.vec_mem p hp0)
  have hlog : (fun p : I => D₀.encZ z ⬝ᵥ D.vec p) = fun p : I => z ⬝ᵥ D.vec p := by
    funext p
    have hfix : D₀.encX (D.vec p) = D.vec p := encX_eq_self D₀ fun q hq => by
      rw [D.vec_piv p (h.sub p.property) q (h.piv0 hq),
        ite_eq_right fun e : q = (p : R) => h.disj p p.property (e ▸ hq)]
    rw [dotProduct_comm, PivotBasis.dotProduct_encZ, hfix, dotProduct_comm]
  have hdot : ∀ u, D₀.encZ z ⬝ᵥ D₀.encX u = z ⬝ᵥ u := fun u => by
    rw [dotProduct_comm, PivotBasis.dotProduct_encZ, CSSStateVec.encX_encX, dotProduct_comm]
  ext u v
  rw [← hlog, netRho_apply, ← CSSInput.pmat_conj_encRho D h.sub hx hz' σ,
    mul_pmat_conjTranspose_apply, pmat_mul_apply, mul_pmat_conjTranspose_apply, pmat_mul_apply,
    netRho_apply, ← SingleShotBlocks.BlockCSS.encX_add, ← SingleShotBlocks.BlockCSS.encX_add,
    hdot, hdot]

end NetSplit

end Split

/-! ### The logical ancilla `(I ⊗ U)|Φ⟩` -/

section Bell

variable {Q : Type} [DecidableEq Q] {L : Finset Q}

/-- **A logical gate on the second block acts on the second block only**: its frame map fixes the
coordinates of the first block and acts on those of the second as the frame map of the gate. -/
theorem comap_frameLin_toSnd (g : EncGate L) (b : Symp (pairReg L) F2) :
    Symp.comap logFst (CliffordCircuit.frameLin [toCliff (toSnd g)] b) = Symp.comap logFst b ∧
      Symp.comap logSnd (CliffordCircuit.frameLin [toCliff (toSnd g)] b) =
        CliffordCircuit.frameLin [toCliff g] (Symp.comap logSnd b) := by
  have hs : ∀ p q : L, logSnd q = logSnd p ↔ q = p := fun p q => (logSnd_injective L).eq_iff
  have hf : ∀ p q : L, logFst q ≠ logSnd p := fun p q => logFst_ne_logSnd q p
  cases g with
  | H p =>
    simp only [EncGate.toSnd, toCliff, CliffordCircuit.frameLin_H]
    constructor <;> refine Symp.ext_xz (funext fun q => ?_) (funext fun q => ?_) <;>
      simp [Function.update_apply, hs, hf]
  | S p =>
    simp only [EncGate.toSnd, toCliff, CliffordCircuit.frameLin_S]
    constructor <;> refine Symp.ext_xz (funext fun q => ?_) (funext fun q => ?_) <;>
      simp [Function.update_apply, hs, hf]
  | CX c t h =>
    simp only [EncGate.toSnd, toCliff, CliffordCircuit.frameLin_CNOT]
    constructor <;> refine Symp.ext_xz (funext fun q => ?_) (funext fun q => ?_) <;>
      simp [Function.update_apply, hs, hf]

/-- **Logical gates on the second block act on the second block only**: the frame map of
`gs.map toSnd` fixes the coordinates of the first block and acts on those of the second as the
frame map of `gs`. -/
theorem comap_frameLin_map_toSnd (gs : List (EncGate L)) (b : Symp (pairReg L) F2) :
    Symp.comap logFst (CliffordCircuit.frameLin ((gs.map toSnd).map toCliff) b) =
        Symp.comap logFst b ∧
      Symp.comap logSnd (CliffordCircuit.frameLin ((gs.map toSnd).map toCliff) b) =
        CliffordCircuit.frameLin (gs.map toCliff) (Symp.comap logSnd b) := by
  induction gs generalizing b with
  | nil => simp [CliffordCircuit.frameLin_nil]
  | cons g gs ih =>
    have e : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (a : CliffordGate ι) (C : CliffordCircuit ι)
        (p : Symp ι F2), CliffordCircuit.frameLin (a :: C) p =
          CliffordCircuit.frameLin C (CliffordCircuit.frameLin [a] p) := fun a C p =>
      CliffordCircuit.frameLin_append [a] C p
    obtain ⟨h1, h2⟩ := comap_frameLin_toSnd g b
    obtain ⟨h3, h4⟩ := ih (CliffordCircuit.frameLin [toCliff (toSnd g)] b)
    simp only [List.map_cons]
    rw [e (toCliff (toSnd g)), e (toCliff g), h3, h1, h4, h2]
    exact ⟨rfl, rfl⟩

omit [DecidableEq Q] in
/-- **The phase-space points of the logical Bell pairs agree on the two blocks.** -/
theorem comap_logFst_eq_of_mem_cssPhase_bell {b : Symp (pairReg L) F2}
    (hb : b ∈ SingleShotBlocks.BlockCSS.cssPhase (bellLogCode L)) :
    Symp.comap logFst b = Symp.comap logSnd b := by
  classical
  obtain ⟨hx, hz⟩ := SingleShotBlocks.BlockCSS.mem_cssPhase.1 hb
  refine Symp.ext_xz (funext fun p => hx p) (funext fun p => ?_)
  have hw : Pi.single (logFst p) 1 + Pi.single (logSnd p) 1 ∈ bellLogCode L := by
    intro p'
    have h1 : logFst p' ≠ logSnd p := logFst_ne_logSnd p' p
    have h2 : logSnd p' ≠ logFst p := fun e => logFst_ne_logSnd p p' e.symm
    by_cases hp : p' = p
    · subst hp
      simp [h1, h2]
    · have h3 : logFst p' ≠ logFst p := fun e => hp (by
        simpa [logFst] using congrArg Subtype.val e)
      have h4 : logSnd p' ≠ logSnd p := fun e => hp ((logSnd_injective L) e)
      simp [h1, h2, h3, h4]
  have h0 := LinearCode.mem_dual.1 hz _ hw
  rw [add_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul] at h0
  exact (by decide : ∀ a c : F2, a + c = 0 → a = c) _ _ h0

/-- **The Pauli operators fixing the logical ancilla** `(I ⊗ U)|Φ⟩⟨Φ|(I ⊗ U)†` (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 441–449): a Pauli operator `X^x Z^z` of the pair register
fixes it only if its point on the second block is the frame map of `U` applied to its point on
the first block. The point is `frameLin` of the gates applied to a point `b` fixing the Bell
pairs (`toMatrix_mul_pmat`, with the inverse automorphism giving `b`), and the points fixing the
Bell pairs agree on the two blocks. -/
theorem comap_logSnd_of_pmat_conj (gs : List (EncGate L)) {r : Symp (pairReg L) F2}
    (h : pmat (Symp.x r) (Symp.z r) *
        (CliffordCircuit.toMatrix ((gs.map toSnd).map toCliff) *
          CSSInput.cssRho (bellLogCode L) *
          (CliffordCircuit.toMatrix ((gs.map toSnd).map toCliff))ᴴ) *
        (pmat (Symp.x r) (Symp.z r))ᴴ =
      CliffordCircuit.toMatrix ((gs.map toSnd).map toCliff) * CSSInput.cssRho (bellLogCode L) *
        (CliffordCircuit.toMatrix ((gs.map toSnd).map toCliff))ᴴ) :
    Symp.comap logSnd r = CliffordCircuit.frameLin (gs.map toCliff) (Symp.comap logFst r) := by
  set C := (gs.map toSnd).map toCliff with hC
  set U := CliffordCircuit.toMatrix C with hU
  set Φ := CSSInput.cssRho (bellLogCode L)
  set b := (CliffordCircuit.toPauliAut C)⁻¹.symplecticMatrix *ᵥ r with hbdef
  have hb : CliffordCircuit.frameLin C b = r := by
    rw [CliffordCircuit.frameLin, Matrix.mulVecLin_apply, hbdef, Matrix.mulVec_mulVec,
      ← PauliAut.symplecticMatrix_mul, mul_inv_cancel, PauliAut.symplecticMatrix_one,
      Matrix.one_mulVec]
  obtain ⟨c, hc, hUb⟩ := CliffordCircuit.toMatrix_mul_pmat C b
  rw [hb] at hUb
  have hu := CliffordCircuit.toMatrix_mem_unitaryGroup C
  have h1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hu
  have hcc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  have hfix : pmat (Symp.x b) (Symp.z b) * Φ * (pmat (Symp.x b) (Symp.z b))ᴴ = Φ := by
    have e : U * (pmat (Symp.x b) (Symp.z b) * Φ * (pmat (Symp.x b) (Symp.z b))ᴴ) * Uᴴ =
        U * Φ * Uᴴ := by
      calc U * (pmat (Symp.x b) (Symp.z b) * Φ * (pmat (Symp.x b) (Symp.z b))ᴴ) * Uᴴ
          = (U * pmat (Symp.x b) (Symp.z b)) * Φ * (U * pmat (Symp.x b) (Symp.z b))ᴴ := by
            rw [conjTranspose_mul]
            simp only [Matrix.mul_assoc]
        _ = (c * star c) • (pmat (Symp.x r) (Symp.z r) * (U * Φ * Uᴴ) *
              (pmat (Symp.x r) (Symp.z r))ᴴ) := by
            rw [hUb, conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.smul_mul, smul_smul, mul_comm (star c) c]
            simp only [Matrix.mul_assoc]
            rfl
        _ = U * Φ * Uᴴ := by rw [hcc, one_smul, h]
    calc pmat (Symp.x b) (Symp.z b) * Φ * (pmat (Symp.x b) (Symp.z b))ᴴ
        = Uᴴ * (U * (pmat (Symp.x b) (Symp.z b) * Φ * (pmat (Symp.x b) (Symp.z b))ᴴ) * Uᴴ) *
            U := by
          simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
          simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = Φ := by
          rw [e]
          simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
          simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
  have hbell := comap_logFst_eq_of_mem_cssPhase_bell
    (mem_cssPhase_of_mem_stateStab_cssRho (mem_stateStab_iff_pmat.2 hfix))
  obtain ⟨hf, hs⟩ := comap_frameLin_map_toSnd gs b
  rw [← hC, hb] at hf hs
  rw [hs, hf, hbell]

end Bell

/-! ### Logical coordinates of the Pauli points of a block -/

section CSSNet

variable {Q : Type} [Fintype Q] [DecidableEq Q] (C : CSSCode Q)

/-- The basis vectors of the first network at the logical pivots are logical `X` operators. -/
theorem cssPrepBasis_vec_mem_dual (p : cssLogPiv C) : (cssPrepBasis C).vec p ∈ C.C_Z.dual := by
  have hp := mem_sdiff.1 p.property
  simp only [cssPrepBasis, PivotBasis.ofVecs, cssPrepVec, hp.2, ↓reduceIte]
  exact (cssDualBasis C).vec_mem _ hp.1

/-- **The logical coordinates of a Pauli point of one block** (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 441–449): for `(x, z)`, the bits at the logical pivots of the image of `x` under
the network of the `X` stabilizers, and the dot products `z · g_p` with the logical `X` operators
`g_p` of the first network. On a point of zero syndrome these are the coordinates of the logical
Pauli operator it implements on the encoding of `cssPairState`
(`NetSplit.pmat_conj_netRho_logical`). -/
noncomputable def cssLogCoord : Symp Q F2 →ₗ[F2] Symp (cssLogPiv C) F2 :=
  AddMonoidHom.toZModLinearMap 2
    { toFun := fun v => Symp.mk (fun p : cssLogPiv C => (cssStabBasis C).encX (Symp.x v) p)
        (fun p : cssLogPiv C => Symp.z v ⬝ᵥ (cssPrepBasis C).vec p)
      map_zero' := by
        rw [map_zero, map_zero, encX_eq_self (cssStabBasis C) (x := 0) fun _ _ => rfl]
        simp
        rfl
      map_add' := fun v w => by
        rw [map_add, map_add, SingleShotBlocks.BlockCSS.encX_add, Symp.mk_add]
        congr 1
        funext p
        exact add_dotProduct _ _ _ }

theorem cssLogCoord_apply (v : Symp Q F2) :
    cssLogCoord C v = Symp.mk (fun p : cssLogPiv C => (cssStabBasis C).encX (Symp.x v) p)
      (fun p : cssLogPiv C => Symp.z v ⬝ᵥ (cssPrepBasis C).vec p) :=
  rfl

/-- **The logical coordinates vanish on the stabilizers.** -/
theorem cssLogCoord_eq_zero_of_mem {s : Symp Q F2} (hs : s ∈ C.sympStab) :
    cssLogCoord C s = 0 := by
  obtain ⟨hx, hz⟩ := CSSCode.mem_sympStab.1 hs
  rw [cssLogCoord_apply, Symp.mk_eq_zero]
  refine ⟨funext fun p => (netSplit_css C).encX_apply_of_mem hx p.property, funext fun p => ?_⟩
  exact LinearCode.mem_dual.1 (cssPrepBasis_vec_mem_dual C p) _ hz

/-- **A point of zero syndrome with vanishing logical coordinates is a stabilizer**: its `X` part
lies in `C_X` (`NetSplit.encX_mem_iff`), and its `Z` part pairs to `0` with the logical `X`
operators and with `C_X`, hence with `C_Z^⊥` (`exists_logX_add_mem`), so it lies in `C_Z`. -/
theorem mem_sympStab_of_cssLogCoord_eq_zero {v : Symp Q F2} (hx : Symp.x v ∈ C.C_Z.dual)
    (hz : Symp.z v ∈ C.C_X.dual) (h0 : cssLogCoord C v = 0) : v ∈ C.sympStab := by
  rw [cssLogCoord_apply, Symp.mk_eq_zero] at h0
  refine CSSCode.mem_sympStab.2 ⟨?_, ?_⟩
  · have e := ((netSplit_css C).encX_mem_iff (Symp.x v) 0).1
      ⟨(encX_mem_cssPrepCode_iff C _).2 hx, h0.1⟩
    have hL0 : logX (cssPrepBasis C) (cssLogPiv C) 0 = 0 := by simp [logX]
    rwa [hL0, add_zero] at e
  · rw [← LinearCode.dual_dual C.C_Z]
    refine LinearCode.mem_dual.2 fun w hw => ?_
    obtain ⟨a, ha⟩ := exists_logX_add_mem C hw
    have hlog : logX (cssPrepBasis C) (cssLogPiv C) a ⬝ᵥ Symp.z v = 0 := by
      rw [logX, sum_dotProduct]
      refine sum_eq_zero fun p _ => ?_
      rw [smul_dotProduct, dotProduct_comm, congrFun h0.2 p, Pi.zero_apply, smul_zero]
    have e : w = (w + logX (cssPrepBasis C) (cssLogPiv C) a) +
        logX (cssPrepBasis C) (cssLogPiv C) a := (F2.vec_add_add_cancel _ _).symm
    rw [e, add_dotProduct, LinearCode.mem_dual.1 hz _ ha, hlog, add_zero]

/-- **The logical coordinates take every value on the points of zero syndrome**: the `X` part
is reached by the logical `X` operators `logX`, and the `Z` part since a combination `c` of the
logical `X` operators pairing to `0` with every `Z`-type operator commuting with `C_X` lies in
`C_X`, which forces `c = 0` (`NetSplit.encX_mem_iff`). -/
theorem cssLogCoord_range :
    (cssLogCoord C ∘ₗ (sumStab C.C_Z.dual C.C_X.dual).subtype).range = ⊤ := by
  set D := cssPrepBasis C
  set ψ : (Q → F2) →ₗ[F2] (cssLogPiv C → F2) :=
    { toFun := fun z p => z ⬝ᵥ D.vec p
      map_add' := fun z z' => funext fun p => add_dotProduct _ _ _
      map_smul' := fun c z => funext fun p => smul_dotProduct _ _ _ } with hψ
  have hdual : LinearCode.dual (C.C_X.dual.map ψ) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun c hc => ?_
    have hL : logX D (cssLogPiv C) c ∈ C.C_X := by
      rw [← LinearCode.dual_dual C.C_X]
      refine LinearCode.mem_dual.2 fun z hz => ?_
      have h := LinearCode.mem_dual.1 hc _ (Submodule.mem_map_of_mem hz)
      rw [← h, logX, dotProduct_sum, dotProduct]
      refine sum_congr rfl fun p _ => ?_
      rw [dotProduct_smul, smul_eq_mul, mul_comm]
      rfl
    have e := ((netSplit_css C).encX_mem_iff 0 c).2 (by rwa [zero_add])
    rw [← e.2, encX_eq_self (cssStabBasis C) (x := 0) fun _ _ => rfl]
    rfl
  have htop : C.C_X.dual.map ψ = ⊤ := by
    rw [← LinearCode.dual_dual (C.C_X.dual.map ψ), hdual]
    exact eq_top_iff.2 fun y _ => LinearCode.mem_dual.2 fun x hx => by
      rw [(Submodule.mem_bot _).1 hx, zero_dotProduct]
  refine eq_top_iff.2 fun t _ => ?_
  obtain ⟨z, hz, hzt⟩ := (Submodule.mem_map).1 (htop ▸ Submodule.mem_top : Symp.z t ∈ _)
  refine ⟨⟨Symp.mk (logX D (cssLogPiv C) (Symp.x t)) z, logX_mem_dual C _, hz⟩, ?_⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply, cssLogCoord_apply, Symp.x_mk, Symp.z_mk,
    (netSplit_css C).encX_logX, logX_restrict D (netSplit_css C).sub]
  exact Symp.ext_xz rfl hzt

/-- **A section of the logical coordinates by points of zero syndrome**: a linear map sending a
logical point to a point of zero syndrome with these logical coordinates
(`cssLogCoord_cssLogSection`). -/
noncomputable def cssLogSection : Symp (cssLogPiv C) F2 →ₗ[F2] Symp Q F2 :=
  (sumStab C.C_Z.dual C.C_X.dual).subtype ∘ₗ
    (LinearMap.exists_rightInverse_of_surjective _ (cssLogCoord_range C)).choose

theorem cssLogCoord_cssLogSection (a : Symp (cssLogPiv C) F2) :
    cssLogCoord C (cssLogSection C a) = a :=
  LinearMap.congr_fun
    (LinearMap.exists_rightInverse_of_surjective _ (cssLogCoord_range C)).choose_spec a

theorem cssLogSection_mem (a : Symp (cssLogPiv C) F2) :
    Symp.x (cssLogSection C a) ∈ C.C_Z.dual ∧ Symp.z (cssLogSection C a) ∈ C.C_X.dual :=
  ((LinearMap.exists_rightInverse_of_surjective _ (cssLogCoord_range C)).choose a).property

/-- **A point of zero syndrome is its section up to a stabilizer.** -/
theorem add_cssLogSection_mem_sympStab {v : Symp Q F2} (hx : Symp.x v ∈ C.C_Z.dual)
    (hz : Symp.z v ∈ C.C_X.dual) : v + cssLogSection C (cssLogCoord C v) ∈ C.sympStab := by
  refine mem_sympStab_of_cssLogCoord_eq_zero C ?_ ?_ ?_
  · rw [map_add]
    exact add_mem hx (cssLogSection_mem C _).1
  · rw [map_add]
    exact add_mem hz (cssLogSection_mem C _).2
  · rw [map_add, cssLogCoord_cssLogSection, F2.vec_add_self]

/-! ### The frame map of logical Clifford gates -/

/-- **The frame map of a list of logical Hadamard, phase and controlled-NOT gates** (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 441–449): the logical coordinates, then the frame map
`frameLin` of the logical circuit, then the section `cssLogSection` by points of zero syndrome.
It is the Pauli-frame correction of the teleportation through the encoded ancilla
`cssPairRho C gs`: it preserves the stabilizers and the points of zero syndrome, and it acts on
the logical coordinates as `frameLin` (`cssLogCoord_cssCliffFrame`). -/
noncomputable def cssCliffFrame (gs : List (EncGate (cssLogPiv C))) : Symp Q F2 →ₗ[F2] Symp Q F2 :=
  cssLogSection C ∘ₗ CliffordCircuit.frameLin (gs.map toCliff) ∘ₗ cssLogCoord C

variable {C}

/-- **The frame map acts on the logical coordinates as the frame map of the logical circuit.** -/
theorem cssLogCoord_cssCliffFrame (gs : List (EncGate (cssLogPiv C))) (v : Symp Q F2) :
    cssLogCoord C (cssCliffFrame C gs v) =
      CliffordCircuit.frameLin (gs.map toCliff) (cssLogCoord C v) :=
  cssLogCoord_cssLogSection C _

/-- **The frame map sends every point to a point of zero syndrome.** -/
theorem cssCliffFrame_mem (gs : List (EncGate (cssLogPiv C))) (v : Symp Q F2) :
    Symp.x (cssCliffFrame C gs v) ∈ C.C_Z.dual ∧ Symp.z (cssCliffFrame C gs v) ∈ C.C_X.dual :=
  cssLogSection_mem C _

variable (C) in
/-- **The logical coordinates of the first block of a pair** (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 441–449): the coordinates of a point `w` of two blocks read through the networks
of the pair (the logical point by which `X^x Z^z` acts on the encoding of the pair,
`NetSplit.pmat_conj_netRho_logical`), restricted to the logical qubits of the first block, are
the logical coordinates `cssLogCoord` of the first half of `w`. -/
theorem comap_logFst_pairCoord (w : Symp (Q ⊕ Q) F2) :
    Symp.comap logFst (Symp.mk (fun p => (cssStabBasis C).pair.encX (Symp.x w) p)
      (fun p => Symp.z w ⬝ᵥ (cssPrepBasis C).pair.vec p)) =
      cssLogCoord C (Symp.mk (fstBlock (Symp.x w)) (fstBlock (Symp.z w))) := by
  refine Symp.ext_xz (funext fun p => ?_) (funext fun p => ?_)
  · simp [cssLogCoord_apply, logFst, PivotBasis.pair_encX]
  · simp [cssLogCoord_apply, logFst, PivotBasis.pair, CSSCode.dotProduct_blocks, fstBlock_sumElim,
      sndBlock_sumElim]

variable (C) in
/-- **The logical coordinates of the second block of a pair**: the twin of
`comap_logFst_pairCoord` for the logical qubits of the second block. -/
theorem comap_logSnd_pairCoord (w : Symp (Q ⊕ Q) F2) :
    Symp.comap logSnd (Symp.mk (fun p => (cssStabBasis C).pair.encX (Symp.x w) p)
      (fun p => Symp.z w ⬝ᵥ (cssPrepBasis C).pair.vec p)) =
      cssLogCoord C (Symp.mk (sndBlock (Symp.x w)) (sndBlock (Symp.z w))) := by
  refine Symp.ext_xz (funext fun p => ?_) (funext fun p => ?_)
  · simp [cssLogCoord_apply, logSnd, PivotBasis.pair_encX]
  · simp [cssLogCoord_apply, logSnd, PivotBasis.pair, CSSCode.dotProduct_blocks, fstBlock_sumElim,
      sndBlock_sumElim]

/-- **The frame map sends the stabilizers to `0`**, in particular into the stabilizers. -/
theorem cssCliffFrame_mem_sympStab (gs : List (EncGate (cssLogPiv C))) {s : Symp Q F2}
    (hs : s ∈ C.sympStab) : cssCliffFrame C gs s ∈ C.sympStab := by
  have h0 : cssCliffFrame C gs s = 0 := by
    simp only [cssCliffFrame, LinearMap.comp_apply, cssLogCoord_eq_zero_of_mem C hs, map_zero]
  rw [h0]
  exact zero_mem _

/-- **The Pauli operators fixing the encoded ancilla** (Gottesman `arXiv:1310.2984v3`, Section 6,
lines 441–449): if `X^x Z^z` fixes `cssPairRho C gs` and both halves of `x` lie in `C_Z^⊥` and
both halves of `z` in `C_X^⊥`, then the logical coordinates of its second half are the frame map
of the logical circuit applied to those of its first half. The operator acts on the encoding as a
logical Pauli operator (`NetSplit.pmat_conj_netRho_logical`), which then fixes the logical
ancilla (`NetSplit.netRho_injective`), and `comap_logSnd_of_pmat_conj` applies. -/
theorem cssLogCoord_snd_of_mem_stateStab (gs : List (EncGate (cssLogPiv C)))
    {w : Symp (Q ⊕ Q) F2} (hw : w ∈ stateStab (cssPairRho C gs))
    (hx1 : fstBlock (Symp.x w) ∈ C.C_Z.dual) (hx2 : sndBlock (Symp.x w) ∈ C.C_Z.dual)
    (hz1 : fstBlock (Symp.z w) ∈ C.C_X.dual) (hz2 : sndBlock (Symp.z w) ∈ C.C_X.dual) :
    cssLogCoord C (Symp.mk (sndBlock (Symp.x w)) (sndBlock (Symp.z w))) =
      CliffordCircuit.frameLin (gs.map toCliff)
        (cssLogCoord C (Symp.mk (fstBlock (Symp.x w)) (fstBlock (Symp.z w)))) := by
  have hx : (cssStabBasis C).pair.encX (Symp.x w) ∈
      (cssPrepCode C).comap fstBlock ⊓ (cssPrepCode C).comap sndBlock := by
    rw [PivotBasis.pair_encX]
    exact Submodule.mem_inf.2 ⟨(encX_mem_cssPrepCode_iff C _).2 hx1,
      (encX_mem_cssPrepCode_iff C _).2 hx2⟩
  have hz : Symp.z w ∈ LinearCode.dual (C.C_X.comap fstBlock ⊓ C.C_X.comap sndBlock) :=
    SingleShotCSS.mem_dual_pairCode.2 ⟨hz1, hz2⟩
  rw [mem_stateStab_iff_pmat, cssPairRho_eq,
    (netSplit_cssPair C).pmat_conj_netRho_logical hx hz] at hw
  have key := comap_logSnd_of_pmat_conj gs
    (r := Symp.mk (fun p => (cssStabBasis C).pair.encX (Symp.x w) p)
      (fun p => Symp.z w ⬝ᵥ (cssPrepBasis C).pair.vec p))
    (by rw [Symp.x_mk, Symp.z_mk]; exact (netSplit_cssPair C).netRho_injective hw)
  rw [← comap_logFst_pairCoord, ← comap_logSnd_pairCoord]
  exact key

end CSSNet

end FTQCLean.Tower

/-! ### The encoded Clifford ancilla of `hgp H H` -/

namespace SingleShotCSS

open FTQCLean.Tower HGPSSF SingleShotBlocks EncGate

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

/-- A point of zero syndrome of `hgp H H` has `X` part in `C_Z^⊥` and `Z` part in `C_X^⊥`. -/
theorem dual_mem_of_hgpSympCheck {v : Symp (Qb κ ι) F2} (hv : hgpSympCheck H *ᵥ v = 0) :
    Symp.x v ∈ (hgpEngineCode H).C_Z.dual ∧ Symp.z v ∈ (hgpEngineCode H).C_X.dual :=
  ⟨(hgpHX_mulVec_eq_zero_iff_mem_dual H _).1 (hgpHX_mulVec_x_of_hgpSympCheck hv),
    (hgpHZ_mulVec_eq_zero_iff_mem_dual H _).1 (hgpHZ_mulVec_z_of_hgpSympCheck hv)⟩

/-- A point with `X` part in `C_Z^⊥` and `Z` part in `C_X^⊥` has zero syndrome. -/
theorem hgpSympCheck_of_mem_dual {v : Symp (Qb κ ι) F2}
    (hx : Symp.x v ∈ (hgpEngineCode H).C_Z.dual) (hz : Symp.z v ∈ (hgpEngineCode H).C_X.dual) :
    hgpSympCheck H *ᵥ v = 0 := by
  rw [← Symp.mk_x_z v]
  exact hgpSympCheck_mulVec_mk ((hgpHX_mulVec_eq_zero_iff_mem_dual H _).2 hx)
    ((hgpHZ_mulVec_eq_zero_iff_mem_dual H _).2 hz)

/-- **The frame map of logical Clifford gates preserves the stabilizers of `hgp H H`** (the
hypothesis `hΓS` of `SingleShotCSSFamily.protocolIn`). -/
theorem cssCliffFrame_mem_hgpSympStab (gs : List (EncGate (cssLogPiv (hgpEngineCode H)))) :
    ∀ v ∈ hgpSympStab H, cssCliffFrame (hgpEngineCode H) gs v ∈ hgpSympStab H :=
  fun _ hv => cssCliffFrame_mem_sympStab gs hv

/-- **The frame map of logical Clifford gates sends points of zero syndrome to points of zero
syndrome** (the hypothesis `hΓ0` of `SingleShotCSSFamily.protocolIn`). -/
theorem hgpSympCheck_cssCliffFrame (gs : List (EncGate (cssLogPiv (hgpEngineCode H)))) :
    ∀ v, hgpSympCheck H *ᵥ v = 0 → hgpSympCheck H *ᵥ cssCliffFrame (hgpEngineCode H) gs v = 0 :=
  fun v _ => hgpSympCheck_of_mem_dual (cssCliffFrame_mem gs v).1 (cssCliffFrame_mem gs v).2

/-- **The residual subspace of the encoded Clifford ancilla lies in the graph subspace of the frame
map of its gates** (Gottesman `arXiv:1310.2984v3`, Section 6, lines 441–449; the hypothesis
`hSp` of `constant_overhead_protocolIn`): every Pauli operator `(u₁, u₂)` fixing
`(I ⊗ Ū)|Φ̄⟩` has both halves of zero syndrome (`PairPrep.SynFree.halves`), and `u₂` and
`Γ u₁` have the same logical coordinates (`cssLogCoord_snd_of_mem_stateStab`), so they differ by
a stabilizer (`add_cssLogSection_mem_sympStab`). -/
theorem PairPrep.sp_ofGates_le_graphStab (gs : List (EncGate (cssLogPiv (hgpEngineCode H))))
    (hgs : 2 * #(cssLogPiv (hgpEngineCode H)) + gs.length ≤ 2 * Fintype.card (Qb κ ι)) :
    (PairPrep.ofGates gs hgs).Sp ≤
      graphStab (hgpSympCheck H) (hgpSympStab H) (cssCliffFrame (hgpEngineCode H) gs) := by
  intro v hv
  have hhalves := (PairPrep.synFree_ofGates gs hgs).halves v hv
  have hw : pairSymp.symm v ∈ stateStab (cssPairRho (hgpEngineCode H) gs) :=
    (PairPrep.ofGates gs hgs).fix v hv
  have hv' : v = pairSymp (pairSymp.symm v) := (LinearEquiv.apply_symm_apply _ v).symm
  rw [hv', fstBlock_pairSymp, sndBlock_pairSymp] at hhalves
  obtain ⟨hx1, hz1⟩ := dual_mem_of_hgpSympCheck hhalves.1
  obtain ⟨hx2, hz2⟩ := dual_mem_of_hgpSympCheck hhalves.2
  rw [Symp.x_mk] at hx1 hx2
  rw [Symp.z_mk] at hz1 hz2
  refine mem_graphStab_iff.2 ⟨?_, ?_⟩
  · rw [hv', fstBlock_pairSymp]
    exact hhalves.1
  · rw [hv', fstBlock_pairSymp, sndBlock_pairSymp]
    have key := cssLogCoord_snd_of_mem_stateStab gs hw hx1 hx2 hz1 hz2
    have e : cssCliffFrame (hgpEngineCode H) gs
        (Symp.mk (fstBlock (Symp.x (pairSymp.symm v))) (fstBlock (Symp.z (pairSymp.symm v)))) =
        cssLogSection (hgpEngineCode H) (cssLogCoord (hgpEngineCode H)
          (Symp.mk (sndBlock (Symp.x (pairSymp.symm v)))
            (sndBlock (Symp.z (pairSymp.symm v))))) := by
      rw [key]
      rfl
    rw [e]
    exact add_cssLogSection_mem_sympStab (hgpEngineCode H)
      (v := Symp.mk (sndBlock (Symp.x (pairSymp.symm v))) (sndBlock (Symp.z (pairSymp.symm v))))
      hx2 hz2

/-! ### The action on the logical read-outs -/

/-- On a point of zero syndrome, the joint read-out is that of the section of its logical
coordinates: the two differ by a stabilizer, on which the read-outs vanish. -/
theorem logRead_prod_cssLogSection {v : Symp (Qb κ ι) F2} (hv : hgpSympCheck H *ᵥ v = 0) :
    (logRead H).prod (logReadZ H)
      (cssLogSection (hgpEngineCode H) (cssLogCoord (hgpEngineCode H) v)) =
      (logRead H).prod (logReadZ H) v := by
  have hs := add_cssLogSection_mem_sympStab (hgpEngineCode H) (dual_mem_of_hgpSympCheck hv).1
    (dual_mem_of_hgpSympCheck hv).2
  have h0 : (logRead H).prod (logReadZ H)
      (v + cssLogSection (hgpEngineCode H) (cssLogCoord (hgpEngineCode H) v)) = 0 :=
    Prod.ext (logRead_stab _ hs) (logReadZ_stab _ hs)
  rw [map_add] at h0
  have h2 : ∀ y : LogX H × LogZ H, y + y = 0 := fun y => by
    rw [← two_smul F2 y, show (2 : F2) = 0 from rfl, zero_smul]
  calc _ = (logRead H).prod (logReadZ H) v + ((logRead H).prod (logReadZ H) v +
        (logRead H).prod (logReadZ H)
          (cssLogSection (hgpEngineCode H) (cssLogCoord (hgpEngineCode H) v))) := by
        rw [← add_assoc, h2, zero_add]
    _ = _ := by rw [h0, add_zero]

/-- The joint read-out of the section of the logical coordinates is injective: a point of zero
syndrome with vanishing read-outs is a stabilizer, whose logical coordinates vanish. -/
theorem logRead_prod_cssLogSection_injective :
    Function.Injective ((logRead H).prod (logReadZ H) ∘ₗ cssLogSection (hgpEngineCode H)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  obtain ⟨hx, hz⟩ := cssLogSection_mem (hgpEngineCode H) a
  rw [LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_apply, Prod.mk_eq_zero,
    logRead_of_mem hx, logReadZ_of_mem hz, Submodule.Quotient.mk_eq_zero,
    Submodule.Quotient.mk_eq_zero] at ha
  have hs : cssLogSection (hgpEngineCode H) a ∈ (hgpEngineCode H).sympStab :=
    CSSCode.mem_sympStab.2 ⟨ha.1, ha.2⟩
  rw [← cssLogCoord_cssLogSection (hgpEngineCode H) a, cssLogCoord_eq_zero_of_mem _ hs]

/-- **The joint logical read-out as a linear equivalence with the logical coordinates** (the
identification of the logical basis): the read-outs `(logRead, logReadZ)` of the section
`cssLogSection` of a logical point. Every point of zero syndrome is read as its logical
coordinates (`logRead_prod_eq_logReadEquiv`). -/
noncomputable def logReadEquiv (H : Matrix κ ι F2) :
    Symp (cssLogPiv (hgpEngineCode H)) F2 ≃ₗ[F2] LogX H × LogZ H :=
  LinearEquiv.ofBijective ((logRead H).prod (logReadZ H) ∘ₗ cssLogSection (hgpEngineCode H))
    ⟨logRead_prod_cssLogSection_injective, fun y => by
      obtain ⟨y₁, y₂⟩ := y
      induction y₁ using Submodule.Quotient.induction_on with
      | _ c =>
      induction y₂ using Submodule.Quotient.induction_on with
      | _ a =>
      have hv : hgpSympCheck H *ᵥ Symp.mk (c : Qb κ ι → F2) a = 0 :=
        hgpSympCheck_of_mem_dual c.property a.property
      refine ⟨cssLogCoord (hgpEngineCode H) (Symp.mk (c : Qb κ ι → F2) a), ?_⟩
      rw [LinearMap.comp_apply, logRead_prod_cssLogSection hv, LinearMap.prod_apply,
        Function.prod_apply,
        logRead_of_mem (v := Symp.mk (c : Qb κ ι → F2) a) c.property,
        logReadZ_of_mem (v := Symp.mk (c : Qb κ ι → F2) a) a.property]
      rfl⟩

/-- **Every point of zero syndrome is read as its logical coordinates.** -/
theorem logRead_prod_eq_logReadEquiv {v : Symp (Qb κ ι) F2} (hv : hgpSympCheck H *ᵥ v = 0) :
    (logRead H).prod (logReadZ H) v = logReadEquiv H (cssLogCoord (hgpEngineCode H) v) :=
  (logRead_prod_cssLogSection hv).symm

/-- **The action of logical Clifford gates on the joint read-outs** (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 441–449): the frame map `frameLin` of the logical circuit,
read through `logReadEquiv`. -/
noncomputable def cliffLogAct (H : Matrix κ ι F2)
    (gs : List (EncGate (cssLogPiv (hgpEngineCode H)))) :
    (LogX H × LogZ H) →ₗ[F2] LogX H × LogZ H :=
  (logReadEquiv H).toLinearMap ∘ₗ CliffordCircuit.frameLin (gs.map toCliff) ∘ₗ
    (logReadEquiv H).symm.toLinearMap

/-- **The action on the read-outs is the frame map of the logical circuit** under the
identification `logReadEquiv`. -/
theorem cliffLogAct_logReadEquiv (gs : List (EncGate (cssLogPiv (hgpEngineCode H))))
    (a : Symp (cssLogPiv (hgpEngineCode H)) F2) :
    cliffLogAct H gs (logReadEquiv H a) =
      logReadEquiv H (CliffordCircuit.frameLin (gs.map toCliff) a) := by
  simp [cliffLogAct]

/-- **The frame map of logical Clifford gates acts on the joint read-outs by `cliffLogAct`** on
points of zero syndrome: this is the hypothesis on `M` of `CSSProtocol.PhysBoundIn` for the
frame map `cssCliffFrame`. -/
theorem logRead_prod_cssCliffFrame (gs : List (EncGate (cssLogPiv (hgpEngineCode H))))
    {v : Symp (Qb κ ι) F2} (hv : hgpSympCheck H *ᵥ v = 0) :
    (logRead H).prod (logReadZ H) (cssCliffFrame (hgpEngineCode H) gs v) =
      cliffLogAct H gs ((logRead H).prod (logReadZ H) v) := by
  rw [logRead_prod_eq_logReadEquiv (hgpSympCheck_cssCliffFrame gs v hv),
    cssLogCoord_cssCliffFrame, logRead_prod_eq_logReadEquiv hv, cliffLogAct_logReadEquiv]

/-! ### The protocol of teleported logical Clifford gates -/

/-- **The preparations of teleported logical Clifford gates on CSS initial pairs** (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 441–449): the encoded ancillas `(I ⊗ Ū_k)|Φ̄⟩` of the
logical gates `gs k` (`PairPrep.ofGates`), then the CSS states of the codes `V0 j` of the initial
pairs (`PairPrep.ofCSS`). -/
noncomputable def CSSProtocol.cliffPrep {Nt Ni : ℕ}
    (gs : Fin Nt → List (EncGate (cssLogPiv (hgpEngineCode H))))
    (hgs : ∀ k, 2 * #(cssLogPiv (hgpEngineCode H)) + (gs k).length ≤ 2 * Fintype.card (Qb κ ι))
    (V0 : Fin Ni → LinearCode F2 (Qb κ ι ⊕ Qb κ ι)) : Fin (Nt + Ni) → PairPrep H :=
  Fin.append (fun k => PairPrep.ofGates (gs k) (hgs k)) fun j => PairPrep.ofCSS (V0 j)

/-- The residual subspace of the encoded ancilla of gate `k` lies in the graph subspace of the
frame map of its logical gates (`PairPrep.sp_ofGates_le_graphStab`). -/
theorem CSSProtocol.cliffPrep_sp_le {Nt Ni : ℕ}
    (gs : Fin Nt → List (EncGate (cssLogPiv (hgpEngineCode H))))
    (hgs : ∀ k, 2 * #(cssLogPiv (hgpEngineCode H)) + (gs k).length ≤ 2 * Fintype.card (Qb κ ι))
    (V0 : Fin Ni → LinearCode F2 (Qb κ ι ⊕ Qb κ ι)) (k : Fin Nt) :
    (CSSProtocol.cliffPrep gs hgs V0 (Fin.castAdd Ni k)).Sp ≤
      graphStab (hgpSympCheck H) (hgpSympStab H) (cssCliffFrame (hgpEngineCode H) (gs k)) := by
  rw [CSSProtocol.cliffPrep, Fin.append_left]
  exact PairPrep.sp_ofGates_le_graphStab _ _

end SingleShotCSS

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotBlocks HGPSSF FTQCLean FTQCLean.Tower ExtractionSchedule
  SingleShotSpace

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

/-- **The protocol of teleported logical Clifford gates at the parameters of the family**:
`protocolIn` with the frame maps `cssCliffFrame` of the logical gates `gs k` and the preparations
`CSSProtocol.cliffPrep gs hgs V0` of their encoded ancillas and of the CSS states of the codes
`V0 j` of the initial pairs. -/
noncomputable def cliffProtocol (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt eT W m B Nt Ni : ℕ) (tele : Fin Nt → TeleGate B) (link : Fin Nt → Option (Fin B × Fin B))
    (hlink : ∀ k e, link k = some e → e.1 ≠ e.2)
    (gs : Fin Nt → List (EncGate (cssLogPiv (hgpEngineCode (F.H m)))))
    (hgs : ∀ k, 2 * #(cssLogPiv (hgpEngineCode (F.H m))) + (gs k).length ≤
      2 * Fintype.card (Qb (κ m) (ι m)))
    (i₁ i₂ : Fin Ni → Fin B) (V0 : Fin Ni → LinearCode F2 (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m))) :
    CSSProtocol (F.H m) B Nt Ni :=
  F.protocolIn s hs S₀ βt eT W m B Nt Ni tele link hlink
    (fun k => cssCliffFrame (hgpEngineCode (F.H m)) (gs k))
    (fun k => cssCliffFrame_mem_hgpSympStab (gs k)) (fun k => hgpSympCheck_cssCliffFrame (gs k))
    (CSSProtocol.cliffPrep gs hgs V0) i₁ i₂

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **The constant-overhead protocol for sequences of teleported logical Clifford gates, with the
bound of its physical circuit against the signed logical law of the pair states** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and Section 6, lines 441–449; the code family in the single-shot
form of Fawzi–Grospellier–Leverrier `arXiv:1808.03821`, Theorem 1 and Lemma 5).

In words: let `F` be a single-shot CSS family of degree at most `D` with rate bound `R`, and let
`η > 1`. Take the extraction slot of `S₀ = 2 (3 D - 1) + 2` steps with the `X` checks first. There
are a stagger period `s ≥ 1` and a threshold `pT > 0` such that for every exponent `βt` of the
number of towers and every exponent `eT ≥ Steane.pairBudgetExp` of the tower budget there are
constants `C`, `C'`, `K₀`, `c₀` and `e₀`, which do not depend on the target `ε`, such that for
every `ε > 0`, every scale `V` and every number `W` of logical qubits with `Scale c₀ e₀ ε V W`
there are a code `hgp H_m H_m`
of the family with `N ≤ K₀ (⌊log₂ V⌋ + 1) ^ 2` qubits per block and a number `B` of blocks with
`W ≤ B k_m` and `B N ≤ η / R · W`, and for every sequence of `Nt` lists `gs k` of logical Hadamard,
phase and controlled-NOT gates on the logical pivots of `hgp H_m H_m`, teleported through the
encoded ancillas `(I ⊗ Ū_k)|Φ̄⟩` on blocks `tele k` (with `2 k_m + |gs k| ≤ 2 N`, so that the
ancilla preparations fit a tower), each followed by a transversal CNOT `link k` between two distinct
blocks or by none, and every family of `Ni` initial pairs, CSS states of codes `V0 j` on blocks
`i₁ j`, `i₂ j`, with `Nt + Ni ≤ V ^ βt`, the protocol
`F.cliffProtocol s hs S₀ βt eT V m B Nt Ni tele link hlink gs hgs i₁ i₂ V0` has data for its
physical circuit and satisfies:

* the guarantees `CSSProtocol.Guarantee` of `constant_overhead_protocolIn` with spreads `2 D`
  and multiplicities `S₀`, the residual subspace of every ancilla lying in the graph subspace of
  the frame map of its gates (`CSSProtocol.cliffPrep_sp_le`);
* the bound `CSSProtocol.PhysBoundIn` at every rate `p ≤ pT`: for every target below `1`, the law
  of the controller's read-outs of the physical circuit is within `ε` in total variation of the
  signed pushforward `CSSInput.ppPush` of the phase-point coefficients of the tensor product of
  the pair states along the logical run of the read-outs (`Phys.Spec.pairLogicalOut`), for every
  action `M` of the frame maps on the joint read-outs; the frame maps act by `cliffLogAct`
  (`logRead_prod_cssCliffFrame`), the frame map `frameLin` of the logical circuits under the
  identification `logReadEquiv` (`cliffLogAct_logReadEquiv`).

The identification of the signed law with the law of the logical Clifford circuit is not part of
this statement. The scope restriction of
`FTQCLean/FT/ConstantOverhead/HGP/Overhead/PhysGuarantee.lean` applies. -/
theorem constant_overhead_cliffProtocol_physIn (F : SingleShotCSSFamily κ ι D R) {η : ℝ}
    (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt eT : ℕ, Steane.pairBudgetExp ≤ eT →
      ∃ (C : ℕ) (C' : ℝ) (K₀ c₀ e₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∀ V W : ℕ, Scale c₀ e₀ ε V W →
      ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 V + 1) ^ 2 ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        ∀ Nt Ni : ℕ, Nt + Ni ≤ V ^ βt →
        ∀ (tele : Fin Nt → TeleGate B) (link : Fin Nt → Option (Fin B × Fin B))
          (hlink : ∀ k e, link k = some e → e.1 ≠ e.2)
          (gs : Fin Nt → List (EncGate (cssLogPiv (hgpEngineCode (F.H m)))))
          (hgs : ∀ k, 2 * #(cssLogPiv (hgpEngineCode (F.H m))) + (gs k).length ≤
            2 * Fintype.card (Qb (κ m) (ι m)))
          (i₁ i₂ : Fin Ni → Fin B) (V0 : Fin Ni → LinearCode F2 (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m))),
          Nonempty (F.cliffProtocol s hs (2 * (D + D + D - 1) + 2) βt eT V m B Nt Ni tele link hlink
            gs hgs i₁ i₂ V0).PhysData ∧
          (F.cliffProtocol s hs (2 * (D + D + D - 1) + 2) βt eT V m B Nt Ni tele link hlink gs hgs
            i₁ i₂ V0).Guarantee
            (η / R * W) (C * (Nat.log 2 V + 1) ^ eT) (C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ eT)
            (2 * D) (2 * (D + D + D - 1) + 2) pT ε ∧
          ∀ p, p ≤ pT → (F.cliffProtocol s hs (2 * (D + D + D - 1) + 2) βt eT V m B Nt Ni tele link
            hlink gs hgs i₁ i₂ V0).PhysBoundIn p ε := by
  have hD := F.one_le_deg
  obtain ⟨s, hs, h⟩ := F.constant_overhead_protocolIn hη
  obtain ⟨pT, hpT, h2⟩ := h (2 * (D + D + D - 1) + 2) (2 * D) (2 * (D + D + D - 1) + 2)
    (by omega) (by omega)
  refine ⟨s, hs, pT, hpT, fun βt eT heT => ?_⟩
  obtain ⟨C, C', K₀, c₀, e₀, h3⟩ := h2 βt eT heT
  refine ⟨C, C', K₀, c₀, e₀, fun ε hε V W hVW => ?_⟩
  obtain ⟨m, B, h4, hN, h5, h6⟩ := h3 ε hε V W hVW
  refine ⟨m, B, h4, hN, h5, fun Nt Ni hNi tele link hlink gs hgs i₁ i₂ V0 => ?_⟩
  have g := h6 Nt Ni hNi tele link hlink _ (fun k => cssCliffFrame_mem_hgpSympStab (gs k))
    (fun k => hgpSympCheck_cssCliffFrame (gs k)) (CSSProtocol.cliffPrep gs hgs V0) i₁ i₂
    (CSSProtocol.cliffPrep_sp_le gs hgs V0)
  refine ⟨?_, g, fun p hp => CSSProtocol.physBoundIn_of_towerBound _ hD (F.card_cn_le m)
    (F.card_rn_le m) (g.towerBound p hp)⟩
  obtain ⟨τX, τZ, -, -, hx⟩ := exists_xfirst_hgp hD (F.card_cn_le m) (F.card_rn_le m)
  exact ⟨{ enc := fun _ => Classical.choice (PivotBasis.nonempty _)
           τX := slotFst τX
           τZ := slotSnd τZ
           evenOrder := hx.toEvenOrder
           finalBasis := fun _ => false }⟩

end SingleShotCSSFamily
