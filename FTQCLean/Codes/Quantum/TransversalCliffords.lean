/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.TransversalPower
import FTQCLean.Stabilizer.GF4

/-!
# Transversal Clifford gates of the `[[4, 2, 2]]`, `[[7, 1, 3]]`, five-qubit and Shor codes

**The `[[4, 2, 2]]` code** (Gottesman, Sections 11.2.2–11.2.3).
* `U^⊗4` is a valid `m`-block gadget for every `m`-qubit Clifford `U`
  (`Code422.mapAut_transversalPow_blockPower`, `Code422.map_codeSpace_tensorPow_blockPower`).
* The single-block transversal Clifford gadgets `⨂ᵢ uᵢ` are exactly the products `P · V^⊗4`
  with `P ∈ N(S)` and `V` a single-qubit Clifford (`Code422.mapAut_sitewise_iff`); `V` is unique
  up to a Pauli operator (that is, as an element of `Č₁ = Ĉ₁ / P₁`) and `P` is unique up to the
  stabilizer and phases (`Code422.eq_of_inner_mul_transversal1_eq`).
* Not every logical two-qubit Clifford is transversal: no single-block transversal gadget
  performs a Hadamard on the first encoded qubit alone, even up to logical Paulis
  (`Code422.not_exists_sitewise_autLogical_hadamard`).
* Eqs. (11.10)–(11.17): with the book's logical operators `X̄₁ = XXII`, `X̄₂ = XIXI`,
  `Z̄₁ = IZIZ`, `Z̄₂ = IIZZ`, `H^⊗4` performs `SWAP ∘ (H ⊗ H)` (`Code422.autLogical_transversalH`).

**The `[[7, 1, 3]]` code** (Section 11.3): `U^⊗7` is a valid `m`-block gadget for every
`m`-qubit Clifford `U`, and it performs the complex conjugate `U*` on the `m` encoded qubits
(`Steane713.autLogical_transversalPow`, and on the code space
`Steane713.tensorPow_mul_encoderMatrix`).

**GF(4)** (Section 5.2, Tables 5.3 and 5.4). The order-3 single-qubit Clifford
`T = R_{π/4} H` (`X → Z → Y → X`) acts as multiplication by `ω` under `Symp.gf4Equiv`
(`Symp.gf4Equiv_toSymp_transversal1_omegaGate`); the image of a stabilizer is a `GF(4)`-linear
code iff the stabilizer is invariant under transversal `T` up to signs
(`StabCode.omega_closed_iff`). The five-qubit code gives a linear `[5, 2]` code over `GF(4)`
(`FiveQubit513.exists_linearCode_eq`), and Shor's nine-qubit code gives a non-linear one
(`Shor913.not_omega_closed`).

**Section 11.5.** Transversal gate – permutation gadget – transversal gate is not fault tolerant:
one fault leaves two errors in one block (`PauliAut.transversalCNOT_perm_X_mul_X`,
`PauliAut.weight_blockSlice_transversalCNOT_perm`). The repetition code has a classically
universal set of transversal gadgets (`RepetitionCode.transversal_encode`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 5.2.3, 11.2.2, 11.2.3, 11.3, 11.5.2 and 11.5.3.
-/

open scoped Matrix

/-! ### Clifford operations with the same symplectic action -/

namespace PauliAut

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two Clifford operations whose images of the generators have the same symplectic vectors
differ by conjugation by a Pauli operator. -/
theorem exists_eq_inner_mul_of_toSymp {φ ψ : PauliAut ι}
    (hX : ∀ j, (φ (X j)).toSymp = (ψ (X j)).toSymp)
    (hZ : ∀ j, (φ (Z j)).toSymp = (ψ (Z j)).toSymp) : ∃ q : Pauli ι, φ = inner q * ψ := by
  let H : Subgroup (Pauli ι) :=
    { carrier := {P | (φ P).toSymp = (ψ P).toSymp}
      mul_mem' := fun {P Q} hP hQ => by
        change (φ (P * Q)).toSymp = (ψ (P * Q)).toSymp
        rw [map_mul, map_mul, GenPauli.toSymp_mul, GenPauli.toSymp_mul, hP, hQ]
      one_mem' := by
        change (φ 1).toSymp = (ψ 1).toSymp
        rw [map_one, map_one]
      inv_mem' := fun {P} hP => by
        change (φ P⁻¹).toSymp = (ψ P⁻¹).toSymp
        rw [map_inv, map_inv, GenPauli.toSymp_inv, GenPauli.toSymp_inv, hP] }
  have hH : ∀ P, (φ P).toSymp = (ψ P).toSymp := by
    have htop : (⊤ : Subgroup (Pauli ι)) ≤ H := by
      rw [← Pauli.closure_generators, Subgroup.closure_le]
      rintro Q ((rfl | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · change (φ (scalar 1)).toSymp = (ψ (scalar 1)).toSymp
        rw [apply_scalar, apply_scalar]
      · exact hX j
      · exact hZ j
    exact fun P => htop (Subgroup.mem_top P)
  have hker : φ * ψ⁻¹ ∈ (toSymplectic (ι := ι)).ker := by
    rw [MonoidHom.mem_ker, toSymplectic_eq_one_iff]
    intro P
    rw [mul_apply, hH, apply_inv_apply]
  rw [ker_toSymplectic] at hker
  obtain ⟨q, hq⟩ := hker
  exact ⟨q, by rw [hq, inv_mul_cancel_right]⟩

omit [DecidableEq ι] in
/-- Conjugation by a Pauli operator does not change symplectic vectors. -/
theorem toSymp_inner_apply (R P : Pauli ι) : (inner R P).toSymp = P.toSymp := by
  rw [inner_apply, GenPauli.toSymp_mul, GenPauli.toSymp_mul, GenPauli.toSymp_inv]
  abel

theorem toSymplectic_inner (q : Pauli ι) : toSymplectic (inner q) = 1 := by
  have : inner q ∈ (toSymplectic (ι := ι)).ker := by
    rw [ker_toSymplectic]
    exact ⟨q, rfl⟩
  exact this

omit [DecidableEq ι] in
/-- A permutation of the qubits commutes with every transversal gate `V^⊗n`. -/
theorem perm_mul_transversal1 (σ : Equiv.Perm ι) (V : PauliAut Unit) :
    perm σ * transversal1 V = transversal1 V * perm σ := by
  set e := (Equiv.punitProd ι).symm
  have hre : ∀ (a : ZMod 4) (M : ι → Pauli Unit),
      GenPauli.reindex σ (scalar a * colProd e M) = scalar a * colProd e (M ∘ σ.symm) := by
    intro a M
    rw [map_mul, GenPauli.reindex_scalar]
    congr 1
    ext1
    · funext i; rfl
    · funext i; rfl
    · change ∑ i, (M i).phase = ∑ i, (M (σ.symm i)).phase
      exact (Equiv.sum_comp σ.symm (fun i => (M i).phase)).symm
  refine ext fun P => ?_
  rw [mul_apply, mul_apply, perm_apply, perm_apply, eq_scalar_mul_colProd_colSlice e P,
    transversal1, transversalPow, colwise_scalar_mul_colProd, hre, hre,
    colwise_scalar_mul_colProd]
  rfl

end PauliAut

/-! ### The `[[4, 2, 2]]` code -/

namespace Code422

open Pauli PauliAut

theorem one_mem_classicalCode : (1 : Fin 4 → F2) ∈ classicalCode := by
  rw [classicalCode_eq_span]
  exact Submodule.mem_span_singleton_self _

/-- The words of `span {1111}` are constant. -/
theorem eq_of_mem_classicalCode {x : Fin 4 → F2} (hx : x ∈ classicalCode) (i : Fin 4) :
    x i = x 0 := by
  rw [classicalCode_eq_span, Submodule.mem_span_singleton] at hx
  obtain ⟨a, rfl⟩ := hx
  rfl

/-- **`U^⊗4` is a valid `m`-block gadget for every `m`-qubit Clifford `U`** (Gottesman,
Section 11.2.2, p. 183). -/
theorem mapAut_transversalPow_blockPower {β : Type*} [Fintype β] (φ : PauliAut β) :
    (code.blockPower β).mapAut (transversalPow (Equiv.refl (β × Fin 4)) φ) = code.blockPower β :=
  css.mapAut_transversalPow_blockPower isSelfDual isDoublyEven φ

/-- The unitary `U^⊗4` maps the code space of `m` blocks of the `[[4, 2, 2]]` code onto itself
for every `m`-qubit Clifford unitary `U`. -/
theorem map_codeSpace_tensorPow_blockPower {β : Type*} [Fintype β] [DecidableEq β]
    (U : Clifford β) :
    (code.blockPower β).codeSpace.map
        ((Clifford.tensorPow (Equiv.refl (β × Fin 4)) U : Matrix.unitaryGroup (β × Fin 4 → F2) ℂ) :
          Matrix (β × Fin 4 → F2) (β × Fin 4 → F2) ℂ).mulVecLin =
      (code.blockPower β).codeSpace :=
  css.map_codeSpace_tensorPow_blockPower isSelfDual isDoublyEven U

/-- `V^⊗4` is a single-block gadget for every single-qubit Clifford `V`. -/
theorem mapAut_transversal1 (V : PauliAut Unit) : code.mapAut (transversal1 V) = code :=
  css.mapAut_transversal1 isSelfDual isDoublyEven V

private theorem ofX_one_eq : (ofX 1 : Pauli (Fin 4)) =
    colProd (Equiv.punitProd (Fin 4)).symm fun _ => X () := by
  ext1
  · funext a; simp [GenPauli.X_def]
  · funext a; simp [GenPauli.X_def]
  · simp [GenPauli.X_def]

private theorem ofZ_one_eq : (ofZ 1 : Pauli (Fin 4)) =
    colProd (Equiv.punitProd (Fin 4)).symm fun _ => Z () := by
  ext1
  · funext a; simp [GenPauli.Z_def]
  · funext a; simp [GenPauli.Z_def]
  · simp [GenPauli.Z_def]

/-- If a column product preserves the stabilizer, the factors have the same symplectic vector
on `X^⊗4` and `Z^⊗4`. -/
private theorem toSymp_eq_of_colProd_mem {M : Fin 4 → Pauli Unit}
    (h : colProd (Equiv.punitProd (Fin 4)).symm M ∈ code) (i : Fin 4) :
    (M i).toSymp = (M 0).toSymp := by
  obtain ⟨hx, hz, -⟩ := (CSSCode.mem_toStabCode).1 h
  have hxi := eq_of_mem_classicalCode hx i
  have hzi := eq_of_mem_classicalCode hz i
  simp only [colProd_x, colProd_z, Equiv.punitProd_symm_apply] at hxi hzi
  apply Symp.ext_xz <;> funext j
  · exact hxi
  · exact hzi

/-- **The single-block transversal Clifford gadgets of the `[[4, 2, 2]]` code** (Gottesman,
Section 11.2.2, p. 183): a tensor product `⨂ᵢ uᵢ` of single-qubit Clifford operations preserves
the stabilizer iff it is `P · V^⊗4` for a logical Pauli operator `P ∈ N(S)` and a single-qubit
Clifford operation `V`. -/
theorem mapAut_sitewise_iff (u : Fin 4 → PauliAut Unit) :
    code.mapAut (sitewise u) = code ↔
      ∃ P ∈ code.normalizer, ∃ V : PauliAut Unit, sitewise u = inner P * transversal1 V := by
  constructor
  · intro h
    have hX : sitewise u (ofX 1) ∈ code :=
      (StabCode.apply_mem_iff_of_mapAut_eq h).2 (CSSCode.ofX_mem_toStabCode one_mem_classicalCode)
    have hZ : sitewise u (ofZ 1) ∈ code :=
      (StabCode.apply_mem_iff_of_mapAut_eq h).2 (CSSCode.ofZ_mem_toStabCode one_mem_classicalCode)
    rw [ofX_one_eq, sitewise, colwise_colProd] at hX
    rw [ofZ_one_eq, sitewise, colwise_colProd] at hZ
    have hq : ∀ i, ∃ q : Pauli Unit, u i = inner q * u 0 := fun i =>
      exists_eq_inner_mul_of_toSymp (fun j => toSymp_eq_of_colProd_mem hX i)
        (fun j => toSymp_eq_of_colProd_mem hZ i)
    choose q hq using hq
    have hu : sitewise u =
        inner (colProd (Equiv.punitProd (Fin 4)).symm q) * transversal1 (u 0) := by
      rw [← sitewise_inner, transversal1, transversalPow, ← sitewise, ← sitewise_mul]
      congr 1
      funext i
      exact hq i
    refine ⟨_, ?_, u 0, hu⟩
    refine StabCode.mapAut_inner_eq_iff.1 ?_
    have : inner (colProd (Equiv.punitProd (Fin 4)).symm q) =
        sitewise u * (transversal1 (u 0))⁻¹ := by
      rw [hu, mul_inv_cancel_right]
    rw [this]
    exact StabCode.mapAut_mul_of_eq h (StabCode.mapAut_inv_of_eq (mapAut_transversal1 _))
  · rintro ⟨P, hP, V, hV⟩
    rw [hV]
    exact StabCode.mapAut_mul_of_eq (StabCode.mapAut_inner_eq_iff.2 hP) (mapAut_transversal1 V)

/-- **Uniqueness of the decomposition `P · V^⊗4`** (Gottesman, Section 11.2.2): the
single-qubit Clifford `V` is determined up to a Pauli operator (its symplectic matrix, an element
of `Č₁`, is determined), and the Pauli operator `P` is determined up to the stabilizer and
phases. -/
theorem eq_of_inner_mul_transversal1_eq {P P' : Pauli (Fin 4)} {V V' : PauliAut Unit}
    (h : inner P * transversal1 V = inner P' * transversal1 V') :
    toSymplectic V = toSymplectic V' ∧ (P⁻¹ * P').toSymp ∈ code.hat := by
  set e := (Equiv.punitProd (Fin 4)).symm
  have hW : transversal1 (V' * V⁻¹) = inner (P'⁻¹ * P) := by
    rw [transversal1_mul, transversal1_inv, map_mul, map_inv, eq_inv_mul_iff_mul_eq,
      ← mul_assoc, ← h, mul_assoc, mul_inv_cancel, mul_one]
  set W := V' * V⁻¹
  have hgen : ∀ Q : Pauli Unit, (W Q).toSymp = Q.toSymp := by
    intro Q
    have h1 := congrArg GenPauli.toSymp
      (congrArg (fun φ : PauliAut (Fin 4) => φ (colProd e (Pi.mulSingle 0 Q))) hW)
    rw [transversal1, transversalPow, colwise_colProd, toSymp_inner_apply] at h1
    apply Symp.ext_xz <;> funext ⟨⟩
    · have := congrFun (congrArg Symp.x h1) 0
      change (W ((Pi.mulSingle 0 Q : Fin 4 → Pauli Unit) 0)).x () =
        ((Pi.mulSingle 0 Q : Fin 4 → Pauli Unit) 0).x () at this
      rw [Pi.mulSingle_eq_same] at this
      exact this
    · have := congrFun (congrArg Symp.z h1) 0
      change (W ((Pi.mulSingle 0 Q : Fin 4 → Pauli Unit) 0)).z () =
        ((Pi.mulSingle 0 Q : Fin 4 → Pauli Unit) 0).z () at this
      rw [Pi.mulSingle_eq_same] at this
      exact this
  obtain ⟨q, hq⟩ := exists_eq_inner_mul_of_toSymp (φ := W) (ψ := 1)
    (fun j => by rw [hgen, PauliAut.one_apply]) (fun j => by rw [hgen, PauliAut.one_apply])
  rw [mul_one] at hq
  refine ⟨?_, ?_⟩
  · have : V' = W * V := by rw [inv_mul_cancel_right]
    rw [this, map_mul, hq, toSymplectic_inner, one_mul]
  · have h2 : inner (colProd e fun _ => q) = inner (P'⁻¹ * P) := by
      rw [← hW, hq, ← sitewise_inner]
      rfl
    have h3 : inner ((colProd e fun _ => q) * (P'⁻¹ * P)⁻¹) = 1 := by
      rw [map_mul, h2, map_inv, mul_inv_cancel]
    obtain ⟨k, hk⟩ := inner_eq_one_iff.1 h3
    have h4 : (P'⁻¹ * P).toSymp = (colProd e fun _ => q).toSymp := by
      have := congrArg GenPauli.toSymp hk
      rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv, GenPauli.toSymp_scalar,
        add_neg_eq_zero] at this
      exact this.symm
    have h5 : (P⁻¹ * P').toSymp = -(P'⁻¹ * P).toSymp := by
      rw [← GenPauli.toSymp_inv, _root_.mul_inv_rev, inv_inv]
    rw [h5, h4]
    refine Submodule.neg_mem _ ?_
    rw [code, CSSCode.mem_hat_toStabCode]
    have hx : Symp.x (colProd e fun _ => q).toSymp = q.x () • (1 : Fin 4 → F2) := by
      funext a
      rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      rfl
    have hz : Symp.z (colProd e fun _ => q).toSymp = q.z () • (1 : Fin 4 → F2) := by
      funext a
      rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      rfl
    rw [hx, hz]
    exact ⟨Submodule.smul_mem _ _ one_mem_classicalCode,
      Submodule.smul_mem _ _ one_mem_classicalCode⟩

/-! #### The logical action of transversal Hadamard (eqs. (11.10)–(11.17)) -/

theorem mem_classicalCode_dual_iff {v : Fin 4 → F2} :
    v ∈ classicalCode.dual ↔ checkMatrix *ᵥ v = 0 := by
  rw [classicalCode, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]

/-- The book's logical `X` operators `X̄₁ = X ⊗ X ⊗ I ⊗ I`, `X̄₂ = X ⊗ I ⊗ X ⊗ I`
(Gottesman, eqs. (11.10)–(11.11)). -/
def bookX : Fin 2 → Pauli (Fin 4)
  | 0 => ofX ![1, 1, 0, 0]
  | 1 => ofX ![1, 0, 1, 0]

/-- The book's logical `Z` operators `Z̄₁ = I ⊗ Z ⊗ I ⊗ Z`, `Z̄₂ = I ⊗ I ⊗ Z ⊗ Z`
(Gottesman, eqs. (11.12)–(11.13)). -/
def bookZ : Fin 2 → Pauli (Fin 4)
  | 0 => ofZ ![0, 1, 0, 1]
  | 1 => ofZ ![0, 0, 1, 1]

/-- The logical frame of the `[[4, 2, 2]]` code used in Gottesman, Section 11.2.3. -/
def bookFrame : code.LogicalFrame (Fin 2) where
  xbar := bookX
  zbar := bookZ
  isHermitian_xbar := by decide
  isHermitian_zbar := by decide
  xbar_mem j := by
    fin_cases j
    · exact CSSCode.ofX_mem_normalizer_toStabCode_iff.2 (mem_classicalCode_dual_iff.2 (by decide))
    · exact CSSCode.ofX_mem_normalizer_toStabCode_iff.2 (mem_classicalCode_dual_iff.2 (by decide))
  zbar_mem j := by
    fin_cases j
    · exact CSSCode.ofZ_mem_normalizer_toStabCode_iff.2 (mem_classicalCode_dual_iff.2 (by decide))
    · exact CSSCode.ofZ_mem_normalizer_toStabCode_iff.2 (mem_classicalCode_dual_iff.2 (by decide))
  isSymplecticFamily :=
    { apply_x_x := by decide
      apply_z_z := by decide
      apply_z_x_self := by decide
      apply_z_x_of_ne := by decide }
  card_eq := by rw [Fintype.card_fin, numLogical_code]

/-- Eqs. (11.10)–(11.13): `H^⊗4` maps `X̄₁ ↦ ZZII`, `X̄₂ ↦ ZIZI`, `Z̄₁ ↦ IXIX`, `Z̄₂ ↦ IIXX`. -/
theorem transversalH_bookX_bookZ :
    transversalH (Fin 4) (bookX 0) = ofZ ![1, 1, 0, 0] ∧
      transversalH (Fin 4) (bookX 1) = ofZ ![1, 0, 1, 0] ∧
      transversalH (Fin 4) (bookZ 0) = ofX ![0, 1, 0, 1] ∧
      transversalH (Fin 4) (bookZ 1) = ofX ![0, 0, 1, 1] :=
  ⟨transversalH_ofX _, transversalH_ofX _, transversalH_ofZ _, transversalH_ofZ _⟩

/-- The gate "rudely" changes the representative (Gottesman, p. 184): `Z Z I I` is not a product
of `Z̄₁` and `Z̄₂`, but `Z Z I I = (Z Z Z Z)(I I Z Z) = Z̄₂` up to the stabilizer. -/
theorem ofZ_1100_eq : (ofZ ![1, 1, 0, 0] : Pauli (Fin 4)) = ofZ 1 * bookZ 1 := by
  decide

/-- **Eqs. (11.14)–(11.17): transversal Hadamard on the `[[4, 2, 2]]` code performs the logical
`SWAP ∘ (H ⊗ H)`**: `X̄₁ ↦ Z̄₂`, `X̄₂ ↦ Z̄₁`, `Z̄₁ ↦ X̄₂`, `Z̄₂ ↦ X̄₁` (Gottesman, p. 184). -/
theorem autLogical_transversalH :
    bookFrame.autLogical isSelfDual.mapAut_transversalH =
      PauliAut.swap 0 1 * (PauliAut.hadamard 0 * PauliAut.hadamard 1) := by
  have hS : ∀ v : Fin 4 → F2, v = 1 →
      (ofX v : Pauli (Fin 4)) ∈ code ∧ (ofZ v : Pauli (Fin 4)) ∈ code :=
    fun v hv => hv ▸ ⟨CSSCode.ofX_mem_toStabCode one_mem_classicalCode,
      CSSCode.ofZ_mem_toStabCode one_mem_classicalCode⟩
  refine bookFrame.autLogical_ext _ (fun j => ?_) (fun j => ?_)
  · match j with
    | 0 =>
      have h1 : ((PauliAut.swap 0 1 * (PauliAut.hadamard 0 * PauliAut.hadamard 1) :
          PauliAut (Fin 2))) (X 0 : Pauli (Fin 2)) = Z 1 := by decide
      rw [h1, StabCode.LogicalFrame.toHom_Z]
      have h2 : (bookFrame.zbar 1)⁻¹ * transversalH (Fin 4) (bookFrame.xbar 0) = ofZ 1 := by
        decide
      rw [h2]
      exact (hS 1 rfl).2
    | 1 =>
      have h1 : ((PauliAut.swap 0 1 * (PauliAut.hadamard 0 * PauliAut.hadamard 1) :
          PauliAut (Fin 2))) (X 1 : Pauli (Fin 2)) = Z 0 := by decide
      rw [h1, StabCode.LogicalFrame.toHom_Z]
      have h2 : (bookFrame.zbar 0)⁻¹ * transversalH (Fin 4) (bookFrame.xbar 1) = ofZ 1 := by
        decide
      rw [h2]
      exact (hS 1 rfl).2
  · match j with
    | 0 =>
      have h1 : ((PauliAut.swap 0 1 * (PauliAut.hadamard 0 * PauliAut.hadamard 1) :
          PauliAut (Fin 2))) (Z 0 : Pauli (Fin 2)) = X 1 := by decide
      rw [h1, StabCode.LogicalFrame.toHom_X]
      have h2 : (bookFrame.xbar 1)⁻¹ * transversalH (Fin 4) (bookFrame.zbar 0) = ofX 1 := by
        decide
      rw [h2]
      exact (hS 1 rfl).1
    | 1 =>
      have h1 : ((PauliAut.swap 0 1 * (PauliAut.hadamard 0 * PauliAut.hadamard 1) :
          PauliAut (Fin 2))) (Z 1 : Pauli (Fin 2)) = X 0 := by decide
      rw [h1, StabCode.LogicalFrame.toHom_X]
      have h2 : (bookFrame.xbar 0)⁻¹ * transversalH (Fin 4) (bookFrame.zbar 1) = ofX 1 := by
        decide
      rw [h2]
      exact (hS 1 rfl).1

/-! #### Not every logical Clifford is transversal -/

/-- The logical operation of `SWAP₂,₃` with the frame `Code422.logicalFrame` is the logical
SWAP. -/
theorem autLogical_perm_swap (h : code.mapAut (PauliAut.perm (Equiv.swap 1 2)) = code) :
    logicalFrame.autLogical h = PauliAut.swap 0 1 :=
  PauliAut.ext fun P => by
    rw [logicalFrame.autLogical_perm (reindex_code _), permLogical_swap]
    rfl

/-- **Not every logical two-qubit Clifford can be performed transversally on the `[[4, 2, 2]]`
code** (Gottesman, Section 11.2.3, p. 184): no single-block transversal gadget `⨂ᵢ uᵢ` performs
the Hadamard on the first encoded qubit alone, not even up to logical Pauli operators. (Every
such gadget is `P · V^⊗4`, which commutes with the permutation gadget `SWAP₂,₃` up to a logical
Pauli; the logical SWAP does not commute with `H ⊗ I` up to Paulis.) -/
theorem not_exists_sitewise_autLogical_hadamard :
    ¬ ∃ (u : Fin 4 → PauliAut Unit) (h : code.mapAut (sitewise u) = code),
      toSymplectic (logicalFrame.autLogical h) = toSymplectic (PauliAut.hadamard 0) := by
  rintro ⟨u, h, hH⟩
  obtain ⟨P, hP, V, hV⟩ := (mapAut_sitewise_iff u).1 h
  have hT := mapAut_transversal1 V
  have hI := StabCode.mapAut_inner_eq_iff.2 hP
  have hπ : code.mapAut (PauliAut.perm (Equiv.swap (1 : Fin 4) 2)) = code := by
    rw [StabCode.mapAut_perm]
    exact reindex_code _
  set L := logicalFrame
  have h1 : L.autLogical h = L.autLogical hI * L.autLogical hT := by
    rw [L.autLogical_congr hV h (StabCode.mapAut_mul_of_eq hI hT),
      L.autLogical_mul hI hT]
  have h2 : toSymplectic (L.autLogical h) = toSymplectic (L.autLogical hT) := by
    rw [h1, map_mul, L.autLogical_inner hP, toSymplectic_inner, one_mul]
  have hcomm : L.autLogical hπ * L.autLogical hT = L.autLogical hT * L.autLogical hπ := by
    rw [← L.autLogical_mul hπ hT (StabCode.mapAut_mul_of_eq hπ hT),
      ← L.autLogical_mul hT hπ (StabCode.mapAut_mul_of_eq hT hπ)]
    exact L.autLogical_congr (perm_mul_transversal1 _ V) _ _
  rw [autLogical_perm_swap] at hcomm
  have h3 : toSymplectic (PauliAut.swap (0 : Fin 2) 1 * PauliAut.hadamard 0) =
      toSymplectic (PauliAut.hadamard 0 * PauliAut.swap 0 1) := by
    rw [map_mul, map_mul, ← hH, h2, ← map_mul, ← map_mul, hcomm]
  have h4 := congrArg (fun M : Matrix.symplecticGroup (Fin 2) F2 =>
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F2) *ᵥ (X 0 : Pauli (Fin 2)).toSymp) h3
  simp only [coe_toSymplectic, ← toSymp_apply] at h4
  have h5 : ((PauliAut.swap 0 1 * PauliAut.hadamard 0 : PauliAut (Fin 2))) (X 0) = Z 1 := by
    decide
  have h6 : ((PauliAut.hadamard 0 * PauliAut.swap 0 1 : PauliAut (Fin 2))) (X 0) = X 1 := by
    decide
  rw [h5, h6] at h4
  exact absurd h4 (by decide)

end Code422

/-! ### The `[[7, 1, 3]]` code: `U^⊗7` performs `U*` (Section 11.3) -/

namespace Steane713

open Pauli PauliAut

variable (β : Type*) [Fintype β]

/-- **`U^⊗7` is a valid `m`-block gadget for every `m`-qubit Clifford `U`** (Gottesman,
Section 11.3, p. 184). -/
theorem mapAut_transversalPow_blockPower (φ : PauliAut β) :
    (code.blockPower β).mapAut (transversalPow (Equiv.refl (β × Fin 7)) φ) = code.blockPower β :=
  css.mapAut_transversalPow_blockPower isSelfDual isDoublyEven φ

variable [DecidableEq β]

/-- The logical frame of `m` blocks of the 7-qubit code: `X̄_b = X^⊗7` and `Z̄_b = Z^⊗7` on
block `b`. -/
def blockFrame : (code.blockPower β).LogicalFrame β :=
  (logicalFrame.blockPower β).reindex (Equiv.prodUnique β (Fin 1))

@[simp] theorem blockFrame_xbar (b : β) : (blockFrame β).xbar b = embedBlock b logicalX := rfl

@[simp] theorem blockFrame_zbar (b : β) : (blockFrame β).zbar b = embedBlock b logicalZ := rfl

theorem colRep_one_X (b : β) :
    colRep (Equiv.refl (β × Fin 7)) 1 (X b) = embedBlock b logicalX := by
  ext1
  · funext p
    by_cases h : p.1 = b
    · simp [h, logicalX, GenPauli.X_def]
    · simp [h, logicalX, GenPauli.X_def]
  · funext p
    simp [logicalX, GenPauli.X_def]
  · simp [logicalX, GenPauli.X_def]

theorem colRep_one_Z (b : β) :
    colRep (Equiv.refl (β × Fin 7)) 1 (Z b) = embedBlock b logicalZ := by
  ext1
  · funext p
    simp [logicalZ, GenPauli.Z_def]
  · funext p
    by_cases h : p.1 = b
    · simp [h, logicalZ, GenPauli.Z_def]
    · simp [h, logicalZ, GenPauli.Z_def]
  · simp [logicalZ, GenPauli.Z_def]

omit [DecidableEq β] in
/-- `(i I)^{⊗7} = i^7 = -i`: the phase of the repeated operator is the source of the complex
conjugation (Gottesman, eq. (11.22)). -/
theorem colRep_one_scalar :
    colRep (Equiv.refl (β × Fin 7)) 1 (scalar 1 : Pauli β) = scalar (-1) := by
  ext1
  · funext p; simp
  · funext p; simp
  · rw [colRep_phase, GenPauli.scalar_phase, GenPauli.scalar_phase,
      show hammingNorm (1 : Fin 7 → F2) = 7 by decide, mul_one]
    decide

/-- The repeated operator `Q^{⊗7}` on `m` blocks is the logical operator of `Q*`, up to the
stabilizer: this is the statement "the transversal `U` gives the complex conjugate `U*`". -/
theorem toHom_star_inv_mul_colRep_mem (Q : Pauli β) :
    ((blockFrame β).toHom (starMulEquiv Q))⁻¹ * colRep (Equiv.refl (β × Fin 7)) 1 Q ∈
      code.blockPower β := by
  set L := blockFrame β
  set B := colRep (Equiv.refl (β × Fin 7)) (1 : Fin 7 → F2)
  set A : Pauli β →* Pauli (β × Fin 7) := L.toHom.comp (starMulEquiv : Pauli β ≃* Pauli β)
  have hA : ∀ Q, A Q = L.toHom (starMulEquiv Q) := fun _ => rfl
  let H : Subgroup (Pauli β) :=
    { carrier := {Q | (A Q)⁻¹ * B Q ∈ code.blockPower β}
      mul_mem' := fun {Q R} hQ hR => by
        change (A (Q * R))⁻¹ * B (Q * R) ∈ code.blockPower β
        have hc : Commute ((A Q)⁻¹ * B Q) (A R)⁻¹ :=
          (StabCode.mem_normalizer.1 (L.toHom_mem_normalizer _) _ hQ).inv_right
        have : (A (Q * R))⁻¹ * B (Q * R) = ((A Q)⁻¹ * B Q) * ((A R)⁻¹ * B R) := by
          rw [map_mul, map_mul, _root_.mul_inv_rev, mul_assoc, ← mul_assoc (A Q)⁻¹,
            ← mul_assoc, ← hc.eq]
          simp only [mul_assoc]
        rw [this]
        exact mul_mem hQ hR
      one_mem' := by
        change (A 1)⁻¹ * B 1 ∈ code.blockPower β
        rw [map_one, map_one, inv_one, one_mul]
        exact one_mem _
      inv_mem' := fun {Q} hQ => by
        change (A Q⁻¹)⁻¹ * B Q⁻¹ ∈ code.blockPower β
        have hc : Commute ((A Q)⁻¹ * B Q) (A Q) :=
          StabCode.mem_normalizer.1 (L.toHom_mem_normalizer _) _ hQ
        have : (A Q⁻¹)⁻¹ * B Q⁻¹ = ((A Q)⁻¹ * B Q)⁻¹ := by
          set t := (A Q)⁻¹ * B Q with ht
          have hB : B Q = A Q * t := by rw [ht, mul_inv_cancel_left]
          rw [map_inv, map_inv, inv_inv, hB, _root_.mul_inv_rev, ← mul_assoc,
            ← hc.inv_left.eq, mul_inv_cancel_right]
        rw [this]
        exact inv_mem hQ }
  have htop : (⊤ : Subgroup (Pauli β)) ≤ H := by
    rw [← Pauli.closure_generators, Subgroup.closure_le]
    rintro R ((rfl | ⟨b, rfl⟩) | ⟨b, rfl⟩)
    · change (A (scalar 1))⁻¹ * B (scalar 1) ∈ code.blockPower β
      rw [hA, starMulEquiv_scalar, StabCode.LogicalFrame.toHom_scalar, colRep_one_scalar,
        inv_mul_cancel]
      exact one_mem _
    · change (A (X b))⁻¹ * B (X b) ∈ code.blockPower β
      rw [hA, starMulEquiv_X, StabCode.LogicalFrame.toHom_X, blockFrame_xbar, colRep_one_X,
        inv_mul_cancel]
      exact one_mem _
    · change (A (Z b))⁻¹ * B (Z b) ∈ code.blockPower β
      rw [hA, starMulEquiv_Z, StabCode.LogicalFrame.toHom_Z, blockFrame_zbar, colRep_one_Z,
        inv_mul_cancel]
      exact one_mem _
  exact htop (Subgroup.mem_top Q)

/-- **Transversal `U` on `m` blocks of the 7-qubit code performs the logical `U*`**
(Gottesman, Section 11.3, p. 185): the logical operation of `U^⊗7` is the complex conjugate of
`U`, `P ↦ (U P* U†)*`. For the generators: `H^⊗7` is logical `H`, `CNOT^⊗7` is logical CNOT, and
`R_{π/4}^⊗7` is logical `R_{π/4}* = R_{π/4}†` (eqs. (11.18)–(11.26)). -/
theorem autLogical_transversalPow (φ : PauliAut β)
    (h : (code.blockPower β).mapAut (transversalPow (Equiv.refl (β × Fin 7)) φ) =
      code.blockPower β) :
    (blockFrame β).autLogical h = complexConj φ := by
  refine (blockFrame β).autLogical_ext h (fun b => ?_) (fun b => ?_)
  · rw [complexConj_apply, starMulEquiv_X, blockFrame_xbar, ← colRep_one_X,
      transversalPow_colRep]
    exact toHom_star_inv_mul_colRep_mem β _
  · rw [complexConj_apply, starMulEquiv_Z, blockFrame_zbar, ← colRep_one_Z,
      transversalPow_colRep]
    exact toHom_star_inv_mul_colRep_mem β _

/-- **On the code space, `U^⊗7` acts as `U*` on the encoded qubits** (Gottesman, Section 11.3):
for the encoder `E` of `m` blocks, `U^⊗7 E = c E U*` for a phase `c`. -/
theorem tensorPow_mul_encoderMatrix (U : Clifford β) (z : (blockFrame β).ZeroState) :
    ∃ c : ℂ, star c * c = 1 ∧
      ((Clifford.tensorPow (Equiv.refl (β × Fin 7)) U : Matrix.unitaryGroup (β × Fin 7 → F2) ℂ) :
          Matrix (β × Fin 7 → F2) (β × Fin 7 → F2) ℂ) * (blockFrame β).encoderMatrix z =
        c • ((blockFrame β).encoderMatrix z *
          ((Clifford.conj U : Matrix.unitaryGroup (β → F2) ℂ) : Matrix (β → F2) (β → F2) ℂ)) := by
  have hφ := mapAut_transversalPow_blockPower β (Clifford.conjAut U)
  have hU : (code.blockPower β).mapAut
      (Clifford.conjAut (Clifford.tensorPow (Equiv.refl (β × Fin 7)) U)) = code.blockPower β := by
    rw [Clifford.conjAut_tensorPow]
    exact hφ
  obtain ⟨V, hV, hUE⟩ := (blockFrame β).exists_clifford_mul_encoderMatrix z _ hU
  have hVconj : Clifford.conjAut V = Clifford.conjAut (Clifford.conj U) := by
    rw [hV, Clifford.conjAut_conj,
      (blockFrame β).autLogical_congr (Clifford.conjAut_tensorPow _ U) hU hφ,
      autLogical_transversalPow]
  obtain ⟨c, hc, hVc⟩ := Clifford.exists_smul_eq_of_forall_conj_eq
    (V : Matrix.unitaryGroup (β → F2) ℂ).property
    (Clifford.conj U : Matrix.unitaryGroup (β → F2) ℂ).property
    fun P => by rw [← Clifford.toMatrix_conjAut, ← Clifford.toMatrix_conjAut, hVconj]
  refine ⟨c, hc, ?_⟩
  rw [hUE, hVc, Matrix.mul_smul]

end Steane713

/-! ### GF(4): Tables 5.3 and 5.4 -/

namespace PauliAut

open Pauli

/-- The order-three single-qubit Clifford operation `T = R_{π/4} H`, `X ↦ Z ↦ Y ↦ X`
(Gottesman, Table 5.3, "unitary `T`"). -/
def omegaGate : PauliAut Unit :=
  phaseGate () * hadamard ()

theorem omegaGate_pow_three : omegaGate ^ 3 = 1 :=
  phaseGate_mul_hadamard_pow_three ()

@[simp] theorem omegaGate_x (Q : Pauli Unit) : (omegaGate Q).x () = Q.z () := by
  simp [omegaGate, phaseFun, hadamardFun]

@[simp] theorem omegaGate_z (Q : Pauli Unit) : (omegaGate Q).z () = Q.x () + Q.z () := by
  simp [omegaGate, phaseFun, hadamardFun, add_comm]

end PauliAut

namespace Symp

open Pauli PauliAut

variable {ι : Type*} [Fintype ι]

/-- **Table 5.3, "unitary `T` ↔ multiplication by `ω`"** (Gottesman, Section 5.2.2, p. 83):
under the identification `I, X, Z, Y ↔ 0, 1, ω, ω²`, the transversal Clifford `T^⊗n` multiplies
the `GF(4)` word of a Pauli operator by `ω`. -/
theorem gf4Equiv_toSymp_transversal1_omegaGate (P : Pauli ι) :
    gf4Equiv ι (transversal1 omegaGate P).toSymp = GF4.ω • gf4Equiv ι P.toSymp := by
  set e := (Equiv.punitProd ι).symm
  have hT : transversal1 omegaGate P =
      scalar P.phase * colProd e fun i => omegaGate (colSlice e P i) := by
    conv_lhs => rw [eq_scalar_mul_colProd_colSlice e P]
    exact colwise_scalar_mul_colProd e _ _ _
  funext a
  rw [Pi.smul_apply, smul_eq_mul, gf4Equiv_apply, gf4Equiv_apply, hT, GenPauli.x_toSymp,
    GenPauli.z_toSymp, GenPauli.x_toSymp, GenPauli.z_toSymp, GenPauli.scalar_mul_eq]
  change GF4.mk ((omegaGate (colSlice e P a)).x ()) ((omegaGate (colSlice e P a)).z ()) = _
  rw [omegaGate_x, omegaGate_z]
  change GF4.mk (P.z a) (P.x a + P.z a) = GF4.ω * GF4.mk (P.x a) (P.z a)
  generalize P.x a = x
  generalize P.z a = z
  revert x z
  decide

end Symp

namespace StabCode

open Pauli PauliAut

variable {ι : Type*} [Fintype ι]

/-- **A stabilizer gives a `GF(4)`-linear code iff it is invariant under transversal `T`**
(Gottesman, Section 5.2.3, p. 83): the image of `S` in `GF(4)^n` is closed under multiplication
by `ω` exactly when `T^⊗n` maps the stabilizer to itself up to signs. -/
theorem omega_closed_iff (S : StabCode ι) :
    (∀ u ∈ S.hat.map (Symp.gf4Equiv ι : Symp ι F2 →ₗ[F2] (ι → GF4)),
        GF4.ω • u ∈ S.hat.map (Symp.gf4Equiv ι : Symp ι F2 →ₗ[F2] (ι → GF4))) ↔
      (S.mapAut (transversal1 omegaGate)).hat ≤ S.hat := by
  constructor
  · intro h v hv
    obtain ⟨Q, hQ, rfl⟩ := mem_hat.1 hv
    rw [mem_mapAut] at hQ
    have hP := h _ (Submodule.mem_map_of_mem (toSymp_mem_hat hQ))
    rw [LinearEquiv.coe_toLinearMap, ← Symp.gf4Equiv_toSymp_transversal1_omegaGate,
      PauliAut.apply_inv_apply] at hP
    obtain ⟨w, hw, hwv⟩ := hP
    rw [LinearEquiv.coe_toLinearMap] at hwv
    rwa [(Symp.gf4Equiv ι).injective hwv] at hw
  · rintro h u ⟨v, hv, rfl⟩
    obtain ⟨P, hP, rfl⟩ := mem_hat.1 hv
    rw [LinearEquiv.coe_toLinearMap, ← Symp.gf4Equiv_toSymp_transversal1_omegaGate]
    refine Submodule.mem_map_of_mem (h (mem_hat.2 ⟨_, ?_, rfl⟩))
    rw [mem_mapAut, PauliAut.inv_apply_apply]
    exact hP

end StabCode

namespace LinearCode

variable {ι : Type*}

/-- An additive code over `GF(4)` closed under multiplication by `ω` is `GF(4)`-linear
(Gottesman, Section 5.2.3, p. 83). -/
def ofOmegaClosed (W : Submodule F2 (ι → GF4)) (h : ∀ u ∈ W, GF4.ω • u ∈ W) :
    LinearCode GF4 ι where
  carrier := W
  add_mem' := W.add_mem
  zero_mem' := W.zero_mem
  smul_mem' c u hu := by
    have hc : c = algebraMap F2 GF4 c.re + algebraMap F2 GF4 c.im * GF4.ω := by
      rw [GF4.algebraMap_apply, GF4.algebraMap_apply]
      cases c with
      | mk re im =>
        revert re im
        decide
    rw [hc, add_smul, mul_smul, algebraMap_smul, algebraMap_smul]
    exact W.add_mem (W.smul_mem _ hu) (W.smul_mem _ (h u hu))

theorem restrictScalars_ofOmegaClosed (W : Submodule F2 (ι → GF4))
    (h : ∀ u ∈ W, GF4.ω • u ∈ W) : (ofOmegaClosed W h).restrictScalars F2 = W :=
  rfl

end LinearCode

namespace FiveQubit513

open Pauli

/-- The `GF(4)` words of the four cyclic generators (the rows of Table 5.4). -/
noncomputable def row (k : Fin 4) : Fin 5 → GF4 :=
  Symp.gf4Equiv (Fin 5) (cyclicGenerators k).toSymp

/-- The rows of Table 5.4: `1ωω10`, `01ωω1`, `101ωω`, `ω101ω`. -/
theorem row_eq : row 0 = ![1, GF4.ω, GF4.ω, 1, 0] ∧ row 1 = ![0, 1, GF4.ω, GF4.ω, 1] ∧
    row 2 = ![1, 0, 1, GF4.ω, GF4.ω] ∧ row 3 = ![GF4.ω, 1, 0, 1, GF4.ω] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> decide

/-- Multiplying the rows of Table 5.4 by `ω` stays in their span: `ω r₀ = r₀ + r₂ + r₃`,
`ω r₁ = r₀ + r₂`, `ω r₂ = r₁ + r₃`, `ω r₃ = r₀ + r₁ + r₃`. -/
theorem omega_smul_row :
    GF4.ω • row 0 = row 0 + row 2 + row 3 ∧ GF4.ω • row 1 = row 0 + row 2 ∧
      GF4.ω • row 2 = row 1 + row 3 ∧ GF4.ω • row 3 = row 0 + row 1 + row 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> decide

/-- **Table 5.4: the five-qubit code is a linear code over `GF(4)`** (Gottesman, Section 5.2.3,
p. 83): the `GF(4)` image of the stabilizer is closed under multiplication by `ω`. -/
theorem omega_closed :
    ∀ u ∈ cyclic.hat.map (Symp.gf4Equiv (Fin 5) : Symp (Fin 5) F2 →ₗ[F2] (Fin 5 → GF4)),
      GF4.ω • u ∈ cyclic.hat.map
        (Symp.gf4Equiv (Fin 5) : Symp (Fin 5) F2 →ₗ[F2] (Fin 5 → GF4)) := by
  have hspan : cyclic.hat.map (Symp.gf4Equiv (Fin 5) : Symp (Fin 5) F2 →ₗ[F2] (Fin 5 → GF4)) =
      Submodule.span F2 (Set.range row) := by
    rw [cyclic_isBasis.isGeneratedBy.hat_eq, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hspan]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨k, rfl⟩ := hv
    have hr : ∀ j, row j ∈ Submodule.span F2 (Set.range row) :=
      fun j => Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨h0, h1, h2, h3⟩ := omega_smul_row
    fin_cases k
    · exact h0 ▸ add_mem (add_mem (hr 0) (hr 2)) (hr 3)
    · exact h1 ▸ add_mem (hr 0) (hr 2)
    · exact h2 ▸ add_mem (hr 1) (hr 3)
    · exact h3 ▸ add_mem (add_mem (hr 0) (hr 1)) (hr 3)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [smul_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [smul_comm]
    exact Submodule.smul_mem _ c hx

/-- **The five-qubit code is a linear `[5, 2]` code over `GF(4)`** (Gottesman, Table 5.4). -/
theorem exists_linearCode_eq :
    ∃ C : LinearCode GF4 (Fin 5),
      C.restrictScalars F2 =
          cyclic.hat.map (Symp.gf4Equiv (Fin 5) : Symp (Fin 5) F2 →ₗ[F2] (Fin 5 → GF4)) ∧
        Module.finrank GF4 C = 2 := by
  refine ⟨LinearCode.ofOmegaClosed _ omega_closed, rfl, ?_⟩
  have h1 := LinearCode.finrank_restrictScalars_eq_two_mul
    (LinearCode.ofOmegaClosed _ omega_closed)
  rw [LinearCode.restrictScalars_ofOmegaClosed, LinearEquiv.finrank_map_eq] at h1
  change cyclic.rank = _ at h1
  rw [rank_cyclic] at h1
  omega

end FiveQubit513

namespace Shor913

open Pauli

/-- **Some stabilizer codes give non-linear `GF(4)` codes** (Gottesman, Section 5.2.3, p. 83):
the `GF(4)` image of Shor's nine-qubit code is not closed under multiplication by `ω`. The
operator `Z₀₀ Z₀₁` is in the stabilizer, but `ω (Z Z) = Y Y` is not even up to phase, since
`X₀₀ X₀₁` anticommutes with `Z₀₁ Z₀₂`. -/
theorem not_omega_closed :
    ¬ ∀ u ∈ code.hat.map
        (Symp.gf4Equiv (Fin 3 × Fin 3) : Symp (Fin 3 × Fin 3) F2 →ₗ[F2] (Fin 3 × Fin 3 → GF4)),
      GF4.ω • u ∈ code.hat.map
        (Symp.gf4Equiv (Fin 3 × Fin 3) : Symp (Fin 3 × Fin 3) F2 →ₗ[F2] (Fin 3 × Fin 3 → GF4)) := by
  intro h
  set r : Fin 3 × Fin 3 → F2 := HZ.row (0, 0)
  have hr : r ∈ css.C_Z := LinearCode.row_mem_ofGenerator HZ (0, 0)
  have hv : Symp.mk 0 r ∈ code.hat := by
    rw [code, CSSCode.mem_hat_toStabCode, Symp.x_mk, Symp.z_mk]
    exact ⟨css.C_X.zero_mem, hr⟩
  have hω : GF4.ω • Symp.gf4Equiv _ (Symp.mk 0 r) = Symp.gf4Equiv _ (Symp.mk r r) := by
    funext p
    rw [Pi.smul_apply, smul_eq_mul, Symp.gf4Equiv_apply, Symp.gf4Equiv_apply]
    simp only [Symp.x_mk, Symp.z_mk, Pi.zero_apply]
    generalize r p = a
    revert a
    decide
  have hmem := h _ (Submodule.mem_map_of_mem hv)
  rw [LinearEquiv.coe_toLinearMap, hω] at hmem
  obtain ⟨w, hw, hwv⟩ := hmem
  rw [LinearEquiv.coe_toLinearMap] at hwv
  rw [(Symp.gf4Equiv _).injective hwv, SetLike.mem_coe, code, CSSCode.mem_hat_toStabCode,
    Symp.x_mk] at hw
  have hd := LinearCode.mem_dual.1 (css.orth hw.1) (HZ.row (0, 1))
    (LinearCode.row_mem_ofGenerator HZ (0, 1))
  exact absurd hd (by decide)

end Shor913

/-! ### Section 11.5: transversal–permutation–transversal, and the repetition code -/

namespace PauliAut

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Transversal gate – permutation – transversal gate is not fault tolerant** (Gottesman,
Section 11.5.2, p. 189): a single fault in the `i`-th CNOT of a transversal CNOT may leave errors
`X` on qubit `i` of both blocks; a permutation gadget acting on one block only (here the
transposition of qubits `i` and `j` of the control block) moves one of them to qubit `j`, and the
second transversal CNOT copies it to qubit `j` of the target block. The target block then has
errors on the two qubits `i` and `j` although there was a single fault. -/
theorem transversalCNOT_perm_X_mul_X {i j : ι} (hij : i ≠ j) :
    transversalCNOT ι (perm (Equiv.swap (false, i) (false, j)) (X (false, i) * X (true, i))) =
      X (false, j) * (X (true, i) * X (true, j)) := by
  ext1
  · funext ⟨b, k⟩
    cases b <;> by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp [transversalCNOTFun, GenPauli.reindex, Equiv.swap_apply_def, Pi.single_apply, hki, hkj,
        hij, hij.symm, GenPauli.X_def]
  · funext ⟨b, k⟩
    cases b <;> simp [transversalCNOTFun, GenPauli.reindex, GenPauli.X_def]
  · simp [transversalCNOTFun, GenPauli.reindex, GenPauli.X_def]

/-- The error in the target block after transversal–permutation–transversal has weight `2`. -/
theorem weight_blockSlice_transversalCNOT_perm {i j : ι} (hij : i ≠ j) :
    (blockSlice (transversalCNOT ι (perm (Equiv.swap (false, i) (false, j))
      (X (false, i) * X (true, i)))) true).weight = 2 := by
  rw [transversalCNOT_perm_X_mul_X hij]
  have : blockSlice (X (false, j) * (X (true, i) * X (true, j)) : Pauli (Bool × ι)) true =
      ofX (Pi.single i 1 + Pi.single j 1) := by
    ext1
    · funext k; simp [GenPauli.X_def, Pi.single_apply, Prod.ext_iff]
    · funext k; simp [GenPauli.X_def]
    · rfl
  rw [this, GenPauli.weight_eq_card_support]
  have hsupp : (ofX (Pi.single i 1 + Pi.single j 1) : Pauli ι).support = {i, j} := by
    ext k
    rw [GenPauli.mem_support]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all
  rw [hsupp, Finset.card_pair hij]

end PauliAut

namespace RepetitionCode

variable {β : Type*} (n : ℕ)

/-- The encoding of classical bits into the `n`-bit repetition code, `m` blocks at a time. -/
def encode (x : β → Bool) : β × Fin n → Bool := fun p => x p.1

/-- A classical gate on `m` bits applied transversally: to the `i`-th bits of the `m` blocks,
for each `i`. -/
def transversal (g : (β → Bool) → β → Bool) (y : β × Fin n → Bool) : β × Fin n → Bool :=
  fun p => g (fun b => y (b, p.2)) p.1

/-- **The repetition code has a classically universal set of transversal gadgets** (Gottesman,
Section 11.5.3, p. 190): every classical gate `g` on `m` bits, applied transversally to `m`
blocks of the repetition code, maps encoded states to encoded states and performs `g` on the
encoded bits. -/
theorem transversal_encode (g : (β → Bool) → β → Bool) (x : β → Bool) :
    transversal n g (encode n x) = encode n (g x) :=
  rfl

end RepetitionCode
