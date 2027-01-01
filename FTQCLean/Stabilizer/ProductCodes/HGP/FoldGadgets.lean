/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP.LogicalBasis
import FTQCLean.Stabilizer.ProductCodes.HGP.CliffordGeneration

/-!
# The H-SWAP and CZ-S gadgets of a symmetric hypergraph product code

arXiv:2407.18490 (Xu et al.), Tab. `tab:HGP_gadgets` and §III.D: on a symmetric hypergraph
product code, `H₁ = H₂ = H`, the qubit grid `(n × n) ⊕ (r × r)` has the transpose
`τ : (a, b) ↦ (b, a)` (on both blocks). The fold-transversal gadgets are

* **H-SWAP**: transversal `H` followed by the qubit permutation `τ`; binary symplectic action
  `(x, z) ↦ (z ∘ τ, x ∘ τ)`;
* **CZ-S**: `CZ` on every pair `{q, τ q}` with `q ≠ τ q` and `S` on every fixed point of `τ`;
  binary symplectic action `(x, z) ↦ (x, z + x ∘ τ)`.

This file proves, at the binary (sign-free) stabilizer level, that both maps are symplectic, that
both preserve the stabilizer group of `CSSCode.hgp H H` (the transpose exchanges the rows of the
`X`- and `Z`-check matrices, `hgpHZ H H (j, c) = hgpHX H H (c, j) ∘ τ`), and that on the canonical
logical basis of arXiv:2407.18490, eq. (HGP_canonical_logicals), taken with the same information
set on both factors, they act as

* H-SWAP: `X̄_{ij} ↦ Z̄_{ji}`, `Z̄_{ij} ↦ X̄_{ji}`;
* CZ-S: `X̄_{ij} ↦ X̄_{ij} Z̄_{ji}`, `Z̄_{ij} ↦ Z̄_{ij}`.

These are exact identities of binary vectors, not only modulo stabilizers. On the logical qubits
`I × I` the CZ-S action is `logicalCZS`; it is not a CSS map, and applied to the CSS state
`|+⟩_{(i,i)} |0⟩^{⊗ rest}` it gives the non-CSS state `S_{(i,i)} |+⟩_{(i,i)} |0⟩^{⊗ rest}`
(`map_logicalCZS_plusZeroState`). So the obstruction `HGPCliffordGeneration.run_ne_phasePlus`
does not apply once CZ-S is available.

**Scope restriction (binary stabilizer level):** the gadgets are their binary symplectic actions;
signs (the `S` versus `S†` choice on fixed points) are dropped here; the stabilizer signs are in
`FT/ConstantOverhead/HGP/FoldSigned.lean`. Generation of `Sp(2k, F₂)` by H-SWAP, CZ-S and in-block
`CNOT`s (as primitives) is `Stabilizer/ProductCodes/HGP/FoldGeneration.lean`; the depth count is
`Stabilizer/ProductCodes/HGP/CliffordDepth.lean`. See
`docs/paper-gaps/xu24_hgp_clifford_generation.tex`.
-/

open Matrix

namespace HGPFold

variable {r n : Type*}

/-- The transpose `τ` of the qubit grid `(n × n) ⊕ (r × r)` of a symmetric hypergraph product,
`(a, b) ↦ (b, a)` on both blocks (arXiv:2407.18490, §III.D, the fold of the square grid). -/
def transpose (r n : Type*) : Equiv.Perm ((n × n) ⊕ (r × r)) :=
  hgpSwapEquiv r n r n

@[simp] theorem transpose_inl (a b : n) :
    transpose r n (Sum.inl (a, b)) = Sum.inl (b, a) := rfl

@[simp] theorem transpose_inr (c d : r) :
    transpose r n (Sum.inr (c, d)) = Sum.inr (d, c) := rfl

/-- `τ` is an involution. -/
@[simp] theorem transpose_transpose (q : (n × n) ⊕ (r × r)) :
    transpose r n (transpose r n q) = q := by
  rcases q with ⟨a, b⟩ | ⟨c, d⟩ <;> rfl

/-- `τ⁻¹ = τ`. -/
@[simp] theorem transpose_symm : (transpose r n).symm = transpose r n :=
  Equiv.ext fun q => (Equiv.symm_apply_eq _).2 (transpose_transpose q).symm

/-- `v ∘ τ ∘ τ = v`. -/
@[simp] theorem comp_transpose_comp_transpose {K : Type*} (v : (n × n) ⊕ (r × r) → K) :
    (v ∘ transpose r n) ∘ transpose r n = v :=
  funext fun q => congrArg v (transpose_transpose q)

variable [Fintype r] [Fintype n]

/-- Reindexing a dot product along `τ`. -/
theorem comp_transpose_dotProduct (v w : (n × n) ⊕ (r × r) → F2) :
    (v ∘ transpose r n) ⬝ᵥ (w ∘ transpose r n) = v ⬝ᵥ w :=
  comp_equiv_dotProduct_comp_equiv v w (transpose r n)

/-- `(v ∘ τ) ⬝ᵥ w = v ⬝ᵥ (w ∘ τ)`. -/
theorem comp_transpose_dotProduct_eq (v w : (n × n) ⊕ (r × r) → F2) :
    (v ∘ transpose r n) ⬝ᵥ w = v ⬝ᵥ (w ∘ transpose r n) := by
  rw [← comp_transpose_dotProduct v (w ∘ transpose r n), comp_transpose_comp_transpose]

section Checks

variable [DecidableEq r] [DecidableEq n]

omit [Fintype r] [Fintype n] in
/-- **The transpose exchanges the check matrices**: the `Z`-check row `(j, c)` of the symmetric
hypergraph product is the `X`-check row `(c, j)` composed with `τ`. -/
theorem hgpHZ_eq_submatrix (H : Matrix r n F2) :
    hgpHZ H H = (hgpHX H H).submatrix (Equiv.prodComm n r) (transpose r n) := by
  rw [hgpHZ_eq_submatrix_hgpHX, Equiv.coe_prodComm]
  rfl

/-- `C_Z` of the symmetric hypergraph product is `C_X ∘ τ`. -/
theorem mem_C_Z_iff (H : Matrix r n F2) (v : (n × n) ⊕ (r × r) → F2) :
    v ∈ (CSSCode.hgp H H).C_Z ↔ v ∘ transpose r n ∈ (CSSCode.hgp H H).C_X := by
  simp only [CSSCode.hgp, CSSCode.ofCheck_C_Z, CSSCode.ofCheck_C_X, LinearCode.mem_ofGenerator,
    hgpHZ_eq_submatrix, submatrix_vecMul_equiv]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c ∘ (Equiv.prodComm n r).symm, (comp_transpose_comp_transpose _).symm⟩
  · rintro ⟨c, hc⟩
    refine ⟨c ∘ Equiv.prodComm n r, ?_⟩
    have : c ∘ ⇑(Equiv.prodComm n r) ∘ ⇑(Equiv.prodComm n r).symm = c := by
      funext i; simp
    rw [Function.comp_assoc, this, hc, comp_transpose_comp_transpose]

/-- `v ∘ τ ∈ C_Z ↔ v ∈ C_X`. -/
theorem comp_transpose_mem_C_Z_iff (H : Matrix r n F2) (v : (n × n) ⊕ (r × r) → F2) :
    v ∘ transpose r n ∈ (CSSCode.hgp H H).C_Z ↔ v ∈ (CSSCode.hgp H H).C_X := by
  rw [mem_C_Z_iff, comp_transpose_comp_transpose]

/-- `v ∘ τ ∈ C_X ↔ v ∈ C_Z`. -/
theorem comp_transpose_mem_C_X_iff (H : Matrix r n F2) (v : (n × n) ⊕ (r × r) → F2) :
    v ∘ transpose r n ∈ (CSSCode.hgp H H).C_X ↔ v ∈ (CSSCode.hgp H H).C_Z :=
  (mem_C_Z_iff H v).symm

/-- The transpose exchanges the `X`- and `Z`-logical candidates: `v ∘ τ ∈ C_X^⊥ ↔ v ∈ C_Z^⊥`. -/
theorem comp_transpose_mem_dual_C_X_iff (H : Matrix r n F2) (v : (n × n) ⊕ (r × r) → F2) :
    v ∘ transpose r n ∈ (CSSCode.hgp H H).C_X.dual ↔ v ∈ (CSSCode.hgp H H).C_Z.dual := by
  simp only [LinearCode.mem_dual]
  constructor
  · intro h w hw
    have := h (w ∘ transpose r n) ((comp_transpose_mem_C_X_iff H w).2 hw)
    rwa [comp_transpose_dotProduct] at this
  · intro h w hw
    have := h (w ∘ transpose r n) ((mem_C_Z_iff H _).2 (by rwa [comp_transpose_comp_transpose]))
    rwa [comp_transpose_dotProduct_eq] at this

/-- `v ∘ τ ∈ C_Z^⊥ ↔ v ∈ C_X^⊥`. -/
theorem comp_transpose_mem_dual_C_Z_iff (H : Matrix r n F2) (v : (n × n) ⊕ (r × r) → F2) :
    v ∘ transpose r n ∈ (CSSCode.hgp H H).C_Z.dual ↔ v ∈ (CSSCode.hgp H H).C_X.dual := by
  rw [← comp_transpose_mem_dual_C_X_iff, comp_transpose_comp_transpose]

end Checks

/-! ### The gadgets as binary symplectic maps -/

/-- The binary symplectic action of **H-SWAP** (arXiv:2407.18490, Tab. `tab:HGP_gadgets`):
transversal `H` exchanges `x` and `z`, then the qubits are permuted by `τ`:
`(x, z) ↦ (z ∘ τ, x ∘ τ)`. -/
def hSwap (r n : Type*) [Fintype r] [Fintype n] :
    Symp ((n × n) ⊕ (r × r)) F2 →ₗ[F2] Symp ((n × n) ⊕ (r × r)) F2 where
  toFun v := Symp.mk (Symp.z v ∘ transpose r n) (Symp.x v ∘ transpose r n)
  map_add' v w := by
    rw [map_add, map_add, Symp.mk_add]
    rfl
  map_smul' c v := by
    rw [map_smul, map_smul, RingHom.id_apply, Symp.smul_mk]
    rfl

/-- The binary symplectic action of **CZ-S** (arXiv:2407.18490, Tab. `tab:HGP_gadgets`): `CZ` on
every pair `{q, τ q}` with `q ≠ τ q` and `S` on every fixed point of `τ`,
`(x, z) ↦ (x, z + x ∘ τ)`. -/
def czS (r n : Type*) [Fintype r] [Fintype n] :
    Symp ((n × n) ⊕ (r × r)) F2 →ₗ[F2] Symp ((n × n) ⊕ (r × r)) F2 where
  toFun v := Symp.mk (Symp.x v) (Symp.z v + Symp.x v ∘ transpose r n)
  map_add' v w := by
    rw [map_add, map_add, Symp.mk_add]
    congr 1
    funext q
    simp only [Pi.add_apply, Function.comp_apply]
    ring
  map_smul' c v := by
    rw [map_smul, map_smul, RingHom.id_apply, Symp.smul_mk]
    congr 1
    funext q
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    ring

@[simp] theorem hSwap_mk (a b : (n × n) ⊕ (r × r) → F2) :
    hSwap r n (Symp.mk a b) = Symp.mk (b ∘ transpose r n) (a ∘ transpose r n) := rfl

@[simp] theorem czS_mk (a b : (n × n) ⊕ (r × r) → F2) :
    czS r n (Symp.mk a b) = Symp.mk a (b + a ∘ transpose r n) := rfl

omit [Fintype r] [Fintype n] in
/-- Over `F₂` every function is its own negative. -/
theorem fun_add_self (f : (n × n) ⊕ (r × r) → F2) : f + f = 0 :=
  funext fun _ => CharTwo.add_self_eq_zero _

/-- H-SWAP is an involution. -/
@[simp] theorem hSwap_hSwap (v : Symp ((n × n) ⊕ (r × r)) F2) : hSwap r n (hSwap r n v) = v := by
  rw [← Symp.mk_x_z v, hSwap_mk, hSwap_mk, comp_transpose_comp_transpose,
    comp_transpose_comp_transpose]

/-- CZ-S is an involution (in the sign-free binary description). -/
@[simp] theorem czS_czS (v : Symp ((n × n) ⊕ (r × r)) F2) : czS r n (czS r n v) = v := by
  rw [← Symp.mk_x_z v, czS_mk, czS_mk, add_assoc, fun_add_self, add_zero]

/-- **H-SWAP is symplectic.** -/
theorem form_hSwap (v w : Symp ((n × n) ⊕ (r × r)) F2) :
    Symp.form (hSwap r n v) (hSwap r n w) = Symp.form v w := by
  rw [← Symp.mk_x_z v, ← Symp.mk_x_z w, hSwap_mk, hSwap_mk, Symp.form_mk, Symp.form_mk,
    comp_transpose_dotProduct, comp_transpose_dotProduct]
  simp only [CharTwo.sub_eq_add]
  ring

/-- **CZ-S is symplectic**: the two cross terms `x ⬝ (x' ∘ τ)` and `(x ∘ τ) ⬝ x'` agree because
`τ` is an involution, and cancel over `F₂`. -/
theorem form_czS (v w : Symp ((n × n) ⊕ (r × r)) F2) :
    Symp.form (czS r n v) (czS r n w) = Symp.form v w := by
  rw [← Symp.mk_x_z v, ← Symp.mk_x_z w, czS_mk, czS_mk, Symp.form_mk, Symp.form_mk,
    add_dotProduct, dotProduct_add, comp_transpose_dotProduct_eq, dotProduct_comm (Symp.x v)]
  simp only [CharTwo.sub_eq_add]
  linear_combination CharTwo.add_self_eq_zero ((Symp.x w ∘ transpose r n) ⬝ᵥ Symp.x v)

section Stab

variable [DecidableEq r] [DecidableEq n]

/-- **H-SWAP preserves the stabilizer group** of the symmetric hypergraph product
(arXiv:2407.18490, Tab. `tab:HGP_gadgets`, requires `H₁ = H₂`). -/
theorem hSwap_mem_hat_iff (H : Matrix r n F2) (v : Symp ((n × n) ⊕ (r × r)) F2) :
    hSwap r n v ∈ (CSSCode.hgp H H).toStabCode.hat ↔ v ∈ (CSSCode.hgp H H).toStabCode.hat := by
  rw [← Symp.mk_x_z v, hSwap_mk, CSSCode.mem_hat_toStabCode, CSSCode.mem_hat_toStabCode,
    Symp.x_mk, Symp.z_mk, Symp.x_mk, Symp.z_mk, comp_transpose_mem_C_X_iff,
    comp_transpose_mem_C_Z_iff, and_comm]

/-- **CZ-S preserves the stabilizer group** of the symmetric hypergraph product
(arXiv:2407.18490, Tab. `tab:HGP_gadgets`, requires `H₁ = H₂`): an `X` stabilizer `x` is sent
to `x` times the `Z` stabilizer `x ∘ τ`. -/
theorem czS_mem_hat_iff (H : Matrix r n F2) (v : Symp ((n × n) ⊕ (r × r)) F2) :
    czS r n v ∈ (CSSCode.hgp H H).toStabCode.hat ↔ v ∈ (CSSCode.hgp H H).toStabCode.hat := by
  rw [← Symp.mk_x_z v, czS_mk, CSSCode.mem_hat_toStabCode, CSSCode.mem_hat_toStabCode,
    Symp.x_mk, Symp.z_mk, Symp.x_mk, Symp.z_mk]
  constructor
  · rintro ⟨hx, hz⟩
    refine ⟨hx, ?_⟩
    have h2 := (comp_transpose_mem_C_Z_iff H _).2 hx
    have := Submodule.add_mem _ hz h2
    rwa [add_assoc, fun_add_self, add_zero] at this
  · rintro ⟨hx, hz⟩
    exact ⟨hx, Submodule.add_mem _ hz ((comp_transpose_mem_C_Z_iff H _).2 hx)⟩

/-- An involution preserving a submodule maps it onto itself. -/
private theorem map_eq_of_involutive {V : Type*} [AddCommGroup V] [Module F2 V]
    {f : V →ₗ[F2] V} (hf : ∀ v, f (f v) = v) {S : Submodule F2 V}
    (hS : ∀ v, f v ∈ S ↔ v ∈ S) : S.map f = S := by
  ext v
  refine ⟨fun ⟨w, hw, hwv⟩ => hwv ▸ (hS w).2 hw, fun hv => ⟨f v, (hS v).2 hv, hf v⟩⟩

/-- H-SWAP maps the stabilizer group of the symmetric hypergraph product onto itself. -/
theorem map_hSwap_hat (H : Matrix r n F2) :
    (CSSCode.hgp H H).toStabCode.hat.map (hSwap r n) = (CSSCode.hgp H H).toStabCode.hat :=
  map_eq_of_involutive hSwap_hSwap (hSwap_mem_hat_iff H)

/-- CZ-S maps the stabilizer group of the symmetric hypergraph product onto itself. -/
theorem map_czS_hat (H : Matrix r n F2) :
    (CSSCode.hgp H H).toStabCode.hat.map (czS r n) = (CSSCode.hgp H H).toStabCode.hat :=
  map_eq_of_involutive czS_czS (czS_mem_hat_iff H)

end Stab

/-! ### Logical action on the canonical basis -/

variable [DecidableEq n]

omit [Fintype r] [Fintype n] in
/-- `(e_a ⊗ v) ∘ τ = v ⊗ e_a`. -/
theorem hgpLogicalX_comp_transpose (a : n) (v : n → F2) :
    hgpLogicalX r r a v ∘ transpose r n = hgpLogicalZ r r v a := by
  funext q
  rcases q with ⟨p₁, p₂⟩ | ⟨c, d⟩ <;> rfl

omit [Fintype r] [Fintype n] in
/-- `(u ⊗ e_b) ∘ τ = e_b ⊗ u`. -/
theorem hgpLogicalZ_comp_transpose (u : n → F2) (b : n) :
    hgpLogicalZ r r u b ∘ transpose r n = hgpLogicalX r r b u := by
  funext q
  rcases q with ⟨p₁, p₂⟩ | ⟨c, d⟩ <;> rfl

variable {H : Matrix r n F2} {I : Finset n}

omit [Fintype r] in
/-- `X̄_{ij} ∘ τ = Z̄_{ji}` for the canonical basis with the same information set on both
factors (arXiv:2407.18490, eq. (HGP_canonical_logicals)). -/
theorem hgpCanonicalX_comp_transpose (hI : (LinearCode.ofCheck H).IsInfoSet I) (q : I × I) :
    hgpCanonicalX hI hI q ∘ transpose r n = hgpCanonicalZ hI hI q.swap :=
  hgpLogicalX_comp_transpose _ _

omit [Fintype r] in
/-- `Z̄_{ij} ∘ τ = X̄_{ji}`. -/
theorem hgpCanonicalZ_comp_transpose (hI : (LinearCode.ofCheck H).IsInfoSet I) (q : I × I) :
    hgpCanonicalZ hI hI q ∘ transpose r n = hgpCanonicalX hI hI q.swap :=
  hgpLogicalZ_comp_transpose _ _

/-- **H-SWAP on the canonical logicals**: `X̄_{ij} ↦ Z̄_{ji}`. -/
theorem hSwap_canonicalX (hI : (LinearCode.ofCheck H).IsInfoSet I) (q : I × I) :
    hSwap r n (Symp.mk (hgpCanonicalX hI hI q) 0) = Symp.mk 0 (hgpCanonicalZ hI hI q.swap) := by
  rw [hSwap_mk, hgpCanonicalX_comp_transpose]
  rfl

/-- **H-SWAP on the canonical logicals**: `Z̄_{ij} ↦ X̄_{ji}`. -/
theorem hSwap_canonicalZ (hI : (LinearCode.ofCheck H).IsInfoSet I) (q : I × I) :
    hSwap r n (Symp.mk 0 (hgpCanonicalZ hI hI q)) = Symp.mk (hgpCanonicalX hI hI q.swap) 0 := by
  rw [hSwap_mk, hgpCanonicalZ_comp_transpose]
  rfl

/-- **CZ-S on the canonical logicals**: `X̄_{ij} ↦ X̄_{ij} Z̄_{ji}`. -/
theorem czS_canonicalX (hI : (LinearCode.ofCheck H).IsInfoSet I) (q : I × I) :
    czS r n (Symp.mk (hgpCanonicalX hI hI q) 0) =
      Symp.mk (hgpCanonicalX hI hI q) (hgpCanonicalZ hI hI q.swap) := by
  rw [czS_mk, zero_add, hgpCanonicalX_comp_transpose]

/-- **CZ-S on the canonical logicals**: `Z̄_{ij} ↦ Z̄_{ij}`. -/
theorem czS_canonicalZ (hI : (LinearCode.ofCheck H).IsInfoSet I) (q : I × I) :
    czS r n (Symp.mk 0 (hgpCanonicalZ hI hI q)) = Symp.mk 0 (hgpCanonicalZ hI hI q) := by
  rw [czS_mk]
  congr 1
  funext p
  simp

/-! ### The logical CZ-S gate in the logical stabilizer model -/

section Logical

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The logical action of CZ-S on the logical qubits `κ × κ` (arXiv:2407.18490,
Tab. `tab:HGP_gadgets`): `X_{ij} ↦ X_{ij} Z_{ji}`, `Z_{ij} ↦ Z_{ij}`, i.e.
`(a, b) ↦ (a, b + a ∘ swap)`. By `czS_canonicalX` and `czS_canonicalZ` it is the action of the
physical CZ-S on the canonical logical basis. -/
def logicalCZS (κ : Type*) [Fintype κ] : Symp (κ × κ) F2 →ₗ[F2] Symp (κ × κ) F2 where
  toFun v := Symp.mk (Symp.x v) (Symp.z v + Symp.x v ∘ Prod.swap)
  map_add' v w := by
    rw [map_add, map_add, Symp.mk_add]
    congr 1
    funext q
    simp only [Pi.add_apply, Function.comp_apply]
    ring
  map_smul' c v := by
    rw [map_smul, map_smul, RingHom.id_apply, Symp.smul_mk]
    congr 1
    funext q
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    ring

omit [DecidableEq κ] in
@[simp] theorem logicalCZS_mk (a b : κ × κ → F2) :
    logicalCZS κ (Symp.mk a b) = Symp.mk a (b + a ∘ Prod.swap) := rfl

/-- The logical `Z_q`. -/
def logZ (q : κ × κ) : Symp (κ × κ) F2 := Symp.mk 0 (Pi.single q 1)

/-- The CSS state `|+⟩_j |0⟩^{⊗ rest}`: stabilizers `X_j` and `Z_q` for `q ≠ j`. -/
def plusZeroState (j : κ × κ) : Submodule F2 (Symp (κ × κ) F2) :=
  Submodule.span F2 (insert (Symp.eX j) (logZ '' {q | q ≠ j}))

/-- The state `S_j |+⟩_j |0⟩^{⊗ rest}`: stabilizers `Y_j` and `Z_q` for `q ≠ j`. -/
def phaseZeroState (j : κ × κ) : Submodule F2 (Symp (κ × κ) F2) :=
  Submodule.span F2 (insert (HGPCliffordGeneration.logY j) (logZ '' {q | q ≠ j}))

omit [Fintype κ] in
/-- `|+⟩_j |0⟩^{⊗ rest}` is a CSS state. -/
theorem isCSS_plusZeroState (j : κ × κ) : HGPCliffordGeneration.IsCSS (plusZeroState j) := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    rcases hv with rfl | ⟨q, hq, rfl⟩
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · have : HGPCliffordGeneration.xProj (logZ q) = 0 := by
        refine Symp.ext_xz ?_ ?_ <;> rfl
      rw [this]
      exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add v w _ _ hv hw => rw [map_add]; exact Submodule.add_mem _ hv hw
  | smul c v _ hv => rw [map_smul]; exact Submodule.smul_mem _ c hv

omit [Fintype κ] in
/-- `S_{(i,i)} |+⟩ |0⟩^{⊗ rest}` is not a CSS state: `Y_{(i,i)}` is a stabilizer but `X_{(i,i)}`
is not. -/
theorem not_isCSS_phaseZeroState (j : κ × κ) :
    ¬ HGPCliffordGeneration.IsCSS (phaseZeroState j) := by
  intro h
  have hY : HGPCliffordGeneration.logY j ∈ phaseZeroState j :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hX := h _ hY
  have key : ∀ v ∈ phaseZeroState j, v (Sum.inl j) = v (Sum.inr j) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      rcases hv with rfl | ⟨q, hq, rfl⟩
      · rfl
      · simp [logZ, Symp.mk, Ne.symm (show q ≠ j from hq)]
    | zero => rfl
    | add v w _ _ hv hw => simp only [Pi.add_apply, hv, hw]
    | smul c v _ hv => simp only [Pi.smul_apply, hv]
  have := key _ hX
  simp [HGPCliffordGeneration.xProj, HGPCliffordGeneration.logY, Symp.mk] at this

/-- **CZ-S reaches a non-CSS state** (arXiv:2407.18490, Tab. `tab:HGP_gadgets`): on a diagonal
logical qubit `j = (i, i)`, the logical CZ-S maps the CSS state `|+⟩_j |0⟩^{⊗ rest}` to
`S_j |+⟩_j |0⟩^{⊗ rest}`. With the fold-transversal CZ-S of a symmetric code, the obstruction
`HGPCliffordGeneration.run_ne_phasePlus` to generating the logical phase gate disappears. -/
theorem map_logicalCZS_plusZeroState (i : κ) :
    (plusZeroState (i, i)).map (logicalCZS κ) = phaseZeroState (i, i) := by
  rw [plusZeroState, phaseZeroState, Submodule.map_span, Set.image_insert_eq, Set.image_image]
  congr 2
  · refine Symp.ext_xz rfl ?_
    funext q
    rcases q with ⟨a, b⟩
    simp only [Symp.eX, HGPCliffordGeneration.logY, logicalCZS_mk,
      Symp.z_mk, zero_add, Function.comp_apply, Prod.swap_prod_mk,
      Pi.single_apply, Prod.mk.injEq]
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]
  · refine Set.image_congr fun q _ => ?_
    simp only [logZ, logicalCZS_mk]
    congr 1
    funext p
    simp

omit [DecidableEq κ] in
/-- The logical CZ-S is not a CSS map (it is the gadget missing from
`HGPCliffordGeneration.Gadget`). -/
theorem not_isCSSMap_logicalCZS (i : κ) :
    ¬ HGPCliffordGeneration.IsCSSMap (logicalCZS κ) := by
  classical
  intro h
  have h1 := (isCSS_plusZeroState (i, i)).map h
  rw [map_logicalCZS_plusZeroState] at h1
  exact not_isCSS_phaseZeroState _ h1

end Logical

end HGPFold
