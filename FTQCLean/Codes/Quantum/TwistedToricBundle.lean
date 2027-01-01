/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.BalancedProduct.FiberBundle
import FTQCLean.Codes.Quantum.TwistedToric
import FTQCLean.Codes.Quantum.CSSReindex

/-!
# The `[[12, 2, 3]]` twisted toric code as a fibre bundle

The caption of Fig. 6 of Breuckmann and Eberhardt (arXiv:2103.06309v2, §4.4, main.tex L578–580;
§4.2, L528) describes the `[[12, 2, 3]]` twisted toric code also as a fibre bundle code: the
base is the cycle with two vertices and two edges, the fibre is the cycle with three vertices
and three edges, and one of the four incidences of the base is twisted by the rotation of the
fibre by one step (Hastings–Haah–O'Donnell, arXiv:2009.03921). This file builds that bundle with
`FiberBundle.complex` and shows that its code is `TwistedToric.code` up to relabelling the
qubits: the lifted-product qubit `((), i, h)` of the first block is the bundle qubit
`(i, −h) ∈ B₀ × F₁`, and `((), j, h)` of the second block is `(j, −h) ∈ B₁ × F₀`. The
identification is a finite check of the check matrices.

## Main definitions

* `TwistedToricBundle.twist`, `TwistedToricBundle.complex`, `TwistedToricBundle.code`.

## Main statements

* `TwistedToricBundle.code_eq_reindex`: the bundle code is the twisted toric code relabelled.
* `TwistedToricBundle.numLogical_code`, `TwistedToricBundle.xDistance_code`,
  `TwistedToricBundle.zDistance_code`, `TwistedToricBundle.distance_code`: `[[12, 2, 3]]`.
-/

open Matrix

namespace TwistedToricBundle

open TwistedToric

/-- The boundary map of the base, the cycle with two vertices and two edges. -/
abbrev baseCheck : Matrix (Fin 2) (Fin 2) F2 := ringRepCheck 2 le_rfl

/-- The boundary map of the fibre, the cycle with three vertices and three edges. -/
abbrev fibreCheck : Matrix (Fin 3) (Fin 3) F2 := ringRepCheck 3 (by norm_num)

/-- The rotation of the fibre by one step, `f ↦ f + 1`. -/
def shift : Matrix (Fin 3) (Fin 3) F2 := Matrix.of fun i j => if i = j + 1 then 1 else 0

theorem fibreCheck_mul_shift : fibreCheck * shift = shift * fibreCheck := by
  decide +kernel

/-- The twist: the rotation `shift` on the incidence of the edge `1` with the vertex `0`, the
identity on the three other incidences (Breuckmann–Eberhardt, arXiv:2103.06309v2, Fig. 6
caption; App. A.4, L1018–1020). -/
def twist (b1 b0 : Fin 2) : Matrix (Fin 3) (Fin 3) F2 :=
  if b1 = 1 ∧ b0 = 0 then shift else 1

theorem isTwist_twist : FiberBundle.IsTwist fibreCheck twist twist := fun b1 b0 => by
  unfold twist
  split_ifs
  · exact fibreCheck_mul_shift
  · rw [Matrix.mul_one, Matrix.one_mul]

/-- The fibre bundle complex `B ⊗_φ F` of the twisted toric code. -/
abbrev complex : BasedComplex := FiberBundle.complex baseCheck fibreCheck isTwist_twist

/-- **The twisted toric code as a fibre bundle code** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, §4.4, Fig. 6 caption).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/fiber_bundle> -/
abbrev code : CSSCode ((Fin 2 × Fin 3) ⊕ (Fin 2 × Fin 3)) := complex.css 0

/-- Negation on `ℤ₃`, read as a map to `Fin 3`. -/
def negF (g : Z3) : Fin 3 := -(Multiplicative.toAdd g : ZMod 3)

/-- The inverse of `negF`. -/
def negZ (f : Fin 3) : Z3 := Multiplicative.ofAdd (-(f : ZMod 3))

theorem negZ_negF (g : Z3) : negZ (negF g) = g := by decide +revert

theorem negF_negZ (f : Fin 3) : negF (negZ f) = f := by decide +revert

/-- The checks `Unit × Fin 2 × ℤ₃` of the lifted product, as the cells `Fin 2 × Fin 3` of the
bundle. -/
def checkEquiv : Unit × Fin 2 × Z3 ≃ Fin 2 × Fin 3 where
  toFun r := (r.2.1, negF r.2.2)
  invFun p := ((), p.1, negZ p.2)
  left_inv r := by simp [negZ_negF]
  right_inv p := by simp [negF_negZ]

/-- The qubits of the lifted product as the qubits `(B₁ × F₀) ⊕ (B₀ × F₁)` of the bundle. -/
def qubitEquiv : TwistedToric.Qubit ≃ (Fin 2 × Fin 3) ⊕ (Fin 2 × Fin 3) where
  toFun
    | Sum.inl r => Sum.inr (r.2.1, negF r.2.2)
    | Sum.inr r => Sum.inl (r.2.1, negF r.2.2)
  invFun
    | Sum.inl p => Sum.inr ((), p.1, negZ p.2)
    | Sum.inr p => Sum.inl ((), p.1, negZ p.2)
  left_inv q := by rcases q with r | r <;> simp [negZ_negF]
  right_inv q := by rcases q with p | p <;> simp [negF_negZ]

/-- The first boundary map of the bundle. -/
abbrev d0 := FiberBundle.d0 baseCheck fibreCheck twist

/-- The second boundary map of the bundle. -/
abbrev d1 := FiberBundle.d1 baseCheck fibreCheck twist

theorem hX_eq_submatrix : hX = d0.submatrix checkEquiv qubitEquiv := by
  decide +kernel

theorem hZ_eq_submatrix : hZ = d1ᵀ.submatrix checkEquiv qubitEquiv := by
  decide +kernel

theorem d0_mul_d1 : d0 * d1ᵀᵀ = 0 := by
  rw [Matrix.transpose_transpose]; exact FiberBundle.d0_mul_d1 _ _ isTwist_twist

theorem code_eq_ofCheck : code = CSSCode.ofCheck d0 d1ᵀ d0_mul_d1 := rfl

/-- **The fibre bundle code is the twisted toric code** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, §4.4, L578–580, Fig. 6 caption): up to relabelling the qubits along
`qubitEquiv`, the bundle over the `2`-cycle with fibre the `3`-cycle and one twisted incidence
is the lifted product `TwistedToric.code`. -/
theorem code_eq_reindex : code = TwistedToric.code.reindex qubitEquiv := by
  have h := CSSCode.ofCheck_submatrix d0 d1ᵀ d0_mul_d1 checkEquiv checkEquiv qubitEquiv
    (by rw [← hX_eq_submatrix, ← hZ_eq_submatrix]; exact hX_mul_hZ_transpose)
  have h' : TwistedToric.code = (code.reindex qubitEquiv.symm) := by
    rw [code_eq_ofCheck, ← h, code_eq]
    ext y
    · change y ∈ LinearCode.ofGenerator hX ↔ y ∈ LinearCode.ofGenerator _
      rw [hX_eq_submatrix]
    · change y ∈ LinearCode.ofGenerator hZ ↔ y ∈ LinearCode.ofGenerator _
      rw [hZ_eq_submatrix]
  rw [h']
  ext y <;> simp only [CSSCode.mem_reindex_C_X, CSSCode.mem_reindex_C_Z, Function.comp_assoc,
    Equiv.self_comp_symm, Function.comp_id]

/-- The fibre bundle code has `12` qubits. -/
theorem card_qubits : Fintype.card ((Fin 2 × Fin 3) ⊕ (Fin 2 × Fin 3)) = 12 := by simp

/-- The fibre bundle code encodes `2` logical qubits (Breuckmann–Eberhardt, Fig. 6). -/
theorem numLogical_code : code.toStabCode.numLogical = 2 := by
  rw [code_eq_reindex, CSSCode.numLogical_reindex, TwistedToric.numLogical]

/-- The fibre bundle code has `X`-distance `3`. -/
theorem xDistance_code : code.xDistance = 3 := by
  rw [code_eq_reindex, CSSCode.xDistance_reindex, TwistedToric.xDistance]

/-- The fibre bundle code has `Z`-distance `3`. -/
theorem zDistance_code : code.zDistance = 3 := by
  rw [code_eq_reindex, CSSCode.zDistance_reindex, TwistedToric.zDistance]

/-- **The twisted fibre bundle is a `[[12, 2, 3]]` code** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, §4.4, Fig. 6 and caption). -/
theorem distance_code : code.toStabCode.distance = 3 := by
  rw [code_eq_reindex, CSSCode.distance_reindex, TwistedToric.distance]

end TwistedToricBundle
