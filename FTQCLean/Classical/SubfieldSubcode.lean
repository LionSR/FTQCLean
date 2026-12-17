/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Dual
import Mathlib.RingTheory.Trace.Basic

/-!
# Subfield subcodes, trace codes and Delsarte's theorem

Let `L / K` be a finite separable field extension of degree `m` and `C ⊆ L^n` a linear code. The
**subfield subcode** `C|_K = C ∩ K^n` and the **trace code** `Tr(C) = {(Tr x_i)_i : x ∈ C}` are
`K`-linear codes of the same length. Delsarte's theorem (Delsarte 1975) says that they are dual
to each other:
`(C|_K)^⊥ = Tr(C^⊥)`.
BCH codes, Goppa codes and alternant codes are all subfield subcodes, so this gives their
dimension bound `dim_K C|_K ≥ n - m (n - dim_L C)` directly.

## Main results

* `LinearCode.subfieldSubcode`, `LinearCode.traceCode`: the two constructions.
* `LinearCode.traceCode_dual_le`: `Tr(C^⊥) ⊆ (C|_K)^⊥`, from `Tr(∑ x_i y_i) = ∑ x_i Tr y_i`.
* `LinearCode.dual_subfieldSubcode`: **Delsarte's theorem**, `(C|_K)^⊥ = Tr(C^⊥)`. The other
  inclusion uses that the trace form of a separable extension is nondegenerate.
* `LinearCode.finrank_traceCode_le`: `dim_K Tr(C) ≤ m · dim_L C`.
* `LinearCode.finrank_subfieldSubcode_ge`: `dim_K C|_K + m (n - dim_L C) ≥ n`.
* `LinearCode.hammingNorm_algebraMap`: a subfield subcode has the weights of `C`, so its minimum
  distance is at least that of `C`.
-/

open Finset Module

namespace LinearCode

variable (K : Type*) {L ι : Type*} [Field K] [Field L] [Algebra K L]

/-- The subfield subcode `C|_K`: the words over `K` whose image in `L^n` lies in `C`. -/
def subfieldSubcode (C : LinearCode L ι) : LinearCode K ι :=
  (C.restrictScalars K).comap ((Algebra.linearMap K L).compLeft ι)

/-- The trace code `Tr(C)`: the coordinatewise traces of the codewords of `C`. -/
noncomputable def traceCode (C : LinearCode L ι) : LinearCode K ι :=
  (C.restrictScalars K).map ((Algebra.trace K L).compLeft ι)

variable {K}

theorem mem_subfieldSubcode {C : LinearCode L ι} {x : ι → K} :
    x ∈ subfieldSubcode K C ↔ (fun i => algebraMap K L (x i)) ∈ C :=
  Iff.rfl

theorem mem_traceCode {C : LinearCode L ι} {x : ι → K} :
    x ∈ traceCode K C ↔ ∃ y ∈ C, ∀ i, Algebra.trace K L (y i) = x i := by
  simp only [traceCode, Submodule.mem_map, Submodule.restrictScalars_mem, funext_iff]
  rfl

/-- Embedding into a larger field does not change the Hamming weight. -/
theorem hammingNorm_algebraMap [DecidableEq K] [DecidableEq L] [Fintype ι] (x : ι → K) :
    hammingNorm (fun i => algebraMap K L (x i)) = hammingNorm x := by
  simp [hammingNorm]

theorem trace_dotProduct [Fintype ι] (x : ι → K) (y : ι → L) :
    Algebra.trace K L ((fun i => algebraMap K L (x i)) ⬝ᵥ y) =
      x ⬝ᵥ fun i => Algebra.trace K L (y i) := by
  simp only [dotProduct, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]

/-- The trace code has `K`-dimension at most `[L : K] · dim_L C`. -/
theorem finrank_traceCode_le [Finite ι] [FiniteDimensional K L] (C : LinearCode L ι) :
    finrank K (traceCode K C) ≤ finrank K L * finrank L C := by
  rw [Module.finrank_mul_finrank K L C]
  exact Submodule.finrank_map_le _ _

variable [Fintype ι]

/-- The trace code of the dual is orthogonal to the subfield subcode. -/
theorem traceCode_dual_le (C : LinearCode L ι) :
    traceCode K C.dual ≤ (subfieldSubcode K C).dual := by
  intro z hz
  obtain ⟨y, hy, hyz⟩ := mem_traceCode.1 hz
  rw [mem_dual]
  intro x hx
  have h := (mem_dual.1 hy) _ (mem_subfieldSubcode.1 hx)
  rw [← funext hyz, ← trace_dotProduct, h, map_zero]

variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- A word over `K` orthogonal to the trace code of `D` lies in the subfield subcode of `D^⊥`. -/
theorem dual_traceCode_le (D : LinearCode L ι) :
    (traceCode K D).dual ≤ subfieldSubcode K D.dual := by
  intro x hx
  rw [mem_subfieldSubcode, mem_dual]
  intro y hy
  have hnd := traceForm_nondegenerate K L
  have h0 : y ⬝ᵥ (fun i => algebraMap K L (x i)) = 0 := by
    refine hnd.1 _ fun l => ?_
    have hly : l • y ∈ D := D.smul_mem l hy
    have h1 := (mem_dual.1 hx) _ (mem_traceCode.2 ⟨l • y, hly, fun i => rfl⟩)
    rw [Algebra.traceForm_apply]
    have e : (y ⬝ᵥ fun i => algebraMap K L (x i)) * l =
        (fun i => algebraMap K L (x i)) ⬝ᵥ (l • y) := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, trace_dotProduct, dotProduct_comm]
    exact h1
  exact h0

/-- **Delsarte's theorem.** For a finite separable extension `L / K`, the dual of the subfield
subcode is the trace code of the dual: `(C|_K)^⊥ = Tr(C^⊥)`. -/
theorem dual_subfieldSubcode (C : LinearCode L ι) :
    (subfieldSubcode K C).dual = traceCode K C.dual := by
  refine le_antisymm ?_ (traceCode_dual_le C)
  have h := dual_traceCode_le (K := K) C.dual
  rw [dual_dual] at h
  have := dual_anti h
  rwa [dual_dual] at this

/-- Equivalently, the subfield subcode is the dual of the trace code of the dual. -/
theorem subfieldSubcode_eq_dual_traceCode (C : LinearCode L ι) :
    subfieldSubcode K C = (traceCode K C.dual).dual := by
  rw [← dual_subfieldSubcode, dual_dual]

/-- **Dimension of a subfield subcode.** `dim_K C|_K + [L : K] (n - dim_L C) ≥ n`. -/
theorem finrank_subfieldSubcode_ge (C : LinearCode L ι) :
    Fintype.card ι ≤
      finrank K (subfieldSubcode K C) + finrank K L * (Fintype.card ι - finrank L C) := by
  have h1 := finrank_dual_add_finrank (subfieldSubcode K C)
  have h2 := finrank_dual_add_finrank C
  have h3 := finrank_traceCode_le (K := K) C.dual
  rw [← dual_subfieldSubcode] at h3
  have : finrank L C.dual = Fintype.card ι - finrank L C := by omega
  rw [this] at h3
  omega

end LinearCode
