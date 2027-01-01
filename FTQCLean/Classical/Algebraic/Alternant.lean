/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Algebraic.GeneralizedReedSolomon
import FTQCLean.Classical.Algebraic.SubfieldSubcode

/-!
# Alternant codes

An **alternant code** over `K` is the subfield subcode of a generalized Reed–Solomon code over a
finite separable extension `L / K` of degree `m`:
`A = GRS_{n-r}(a, v)|_K`.
BCH codes and Goppa codes are alternant codes. Combining the MDS property of GRS codes with
Delsarte's dimension bound for subfield subcodes gives (MacWilliams–Sloane, Chapter 12,
Theorem 1):

* `dim_K A ≥ n - m r`;
* every nonzero codeword of `A` has weight at least `r + 1`.

## Main results

* `Alternant.code`: the alternant code.
* `Alternant.finrank_ge`: `n ≤ dim_K A + m r`.
* `Alternant.le_hammingNorm`: `r + 1 ≤ wt x` for nonzero `x ∈ A`.
* `Alternant.dual_eq_traceCode`: `A^⊥ = Tr(GRS_r(a, w))` for `v_i w_i = u_i` (Delsarte).
-/

open Finset Function Module

namespace Alternant

variable (K : Type*) {L ι : Type*} [Field K] [Field L] [Algebra K L] [Fintype ι]

/-- The alternant code `GRS_{n-r}(a, v)|_K`. -/
noncomputable def code (a v : ι → L) (r : ℕ) : LinearCode K ι :=
  LinearCode.subfieldSubcode K (GRS.code a v (Fintype.card ι - r))

variable {K}

/-- **Minimum distance of alternant codes.** A nonzero codeword has weight at least `r + 1`. -/
theorem le_hammingNorm [DecidableEq K] {a v : ι → L} (ha : Injective a)
    (hv : ∀ i, v i ≠ 0) {r : ℕ} (hr : r ≤ Fintype.card ι) {x : ι → K} (hx : x ∈ code K a v r)
    (hx0 : x ≠ 0) : r + 1 ≤ hammingNorm x := by
  classical
  have hne : (fun i => algebraMap K L (x i)) ≠ 0 := fun h => hx0 (funext fun i => by
    simpa using congrFun h i)
  have := GRS.le_hammingNorm ha hv (LinearCode.mem_subfieldSubcode.1 hx) hne
  rw [LinearCode.hammingNorm_algebraMap] at this
  omega

variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- **Dimension of alternant codes.** `n ≤ dim_K A + [L : K] · r`. -/
theorem finrank_ge {a v : ι → L} (ha : Injective a) (hv : ∀ i, v i ≠ 0) {r : ℕ}
    (hr : r ≤ Fintype.card ι) :
    Fintype.card ι ≤ finrank K (code K a v r) + finrank K L * r := by
  have h := LinearCode.finrank_subfieldSubcode_ge (K := K) (GRS.code a v (Fintype.card ι - r))
  rw [GRS.finrank_code ha hv (by omega)] at h
  have e : Fintype.card ι - (Fintype.card ι - r) = r := by omega
  rw [e] at h
  exact h

/-- **The dual of an alternant code** is the trace code of a GRS code (Delsarte's theorem). -/
theorem dual_eq_traceCode [DecidableEq ι] {a v w : ι → L} (ha : Injective a)
    (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0) (hvw : ∀ i, v i * w i = GRS.u a i) {r : ℕ}
    (hr : r ≤ Fintype.card ι) :
    (code K a v r).dual = LinearCode.traceCode K (GRS.code a w r) := by
  rw [code, LinearCode.dual_subfieldSubcode]
  congr 1
  have hwv : ∀ i, w i * v i = GRS.u a i := fun i => by rw [mul_comm, hvw]
  have h := GRS.dual_code ha hw hv hwv (k := r) hr
  rw [h]

end Alternant
