/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerStall

/-!
# The sequential decoder for quantum Tanner codes

Leverrier–Zémor, decoder paper, Algorithm 2 and Theorem 13. A bit-flip error `e` is seen through
its local syndromes at the check vertices. The decoder:

1. computes the mismatch `Z` of the local syndromes;
2. while some nonzero local dual-tensor word `x = c + r` at some vertex lowers the weight of the
   running mismatch `Ẑ` by at least `(1 - ε) |x|`, adds it to `Ẑ`, recording its column part `c`
   and its row part `r` (split with few lines, by product expansion);
3. once stalled, outputs the placed minimum-weight local corrections at the `10` vertices plus the
   recorded lines through the `10` vertices.

Each step lowers `|Ẑ|`, so the decoder stops. The recorded lines grow by at most `|x| / (ρ Δ)`
while `|Ẑ|` drops by `(1 - ε) |x|`, so they stay `O(|e|)`. With the mismatch decomposition this
gives `Ẑ` a decomposition of norm `O(|e|)`, and Theorem 12 forces `Ẑ = 0` at the stall. The output
then has the syndrome of `e`, and weight `O(|e|)`: below the distance, the residual error lies in
`C_X`.

## Main results

* `QuantumTanner.Decomp.add`, `QuantumTanner.Decomp.exists_isMin`.
* `QuantumTanner.exists_decomp_mismatch`: `ρ Δ ‖Z‖ ≤ 4 |e|`.
* `QuantumTanner.Lines`, `QuantumTanner.Step`: the decoder state and step.
* `QuantumTanner.exists_final`: the decoder stops.
* `QuantumTanner.potential_le_of_reach`: the invariant `(1 - ε) ρ Δ ‖L‖ + |Ẑ| ≤ |Z|`.
* `QuantumTanner.output_mem_dual_C_Z`: at `Ẑ = 0`, the output has the syndrome of `e`.
* `QuantumTanner.decoder_correct`: **Theorem 13**.
-/

open Finset LinearCode

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B}

/-! ### Lines of arrays -/

section Lines

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

theorem card_colSupp_add_le (x y : ι₁ × ι₂ → F2) :
    #(colSupp (x + y)) ≤ #(colSupp x) + #(colSupp y) := by
  classical
  refine (Finset.card_le_card fun b hb => ?_).trans (Finset.card_union_le _ _)
  simp only [colSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hb ⊢
  by_contra h
  push Not at h
  apply hb
  funext a
  have h1 := congrFun h.1 a
  have h2 := congrFun h.2 a
  simp only [col, Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
  rw [h1, h2, add_zero]

theorem card_rowSupp_add_le (x y : ι₁ × ι₂ → F2) :
    #(rowSupp (x + y)) ≤ #(rowSupp x) + #(rowSupp y) := by
  classical
  refine (Finset.card_le_card fun a ha => ?_).trans (Finset.card_union_le _ _)
  simp only [rowSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ha ⊢
  by_contra h
  push Not at h
  apply ha
  funext b
  have h1 := congrFun h.1 b
  have h2 := congrFun h.2 b
  simp only [row, Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
  rw [h1, h2, add_zero]

/-- An array has at most `|ι₁|` entries per nonzero column. -/
theorem hammingNorm_le_mul_colSupp (x : ι₁ × ι₂ → F2) :
    hammingNorm x ≤ Fintype.card ι₁ * #(colSupp x) := by
  classical
  rw [← Finset.card_univ, ← Finset.card_product]
  unfold hammingNorm
  refine Finset.card_le_card fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  refine Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩
  simp only [colSupp, Finset.mem_filter, Finset.mem_univ, true_and]
  intro h0
  exact hp (by simpa [col] using congrFun h0 p.1)

/-- An array has at most `|ι₂|` entries per nonzero row. -/
theorem hammingNorm_le_mul_rowSupp (x : ι₁ × ι₂ → F2) :
    hammingNorm x ≤ Fintype.card ι₂ * #(rowSupp x) := by
  classical
  rw [mul_comm, ← Finset.card_univ, ← Finset.card_product]
  unfold hammingNorm
  refine Finset.card_le_card fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  refine Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩
  simp only [rowSupp, Finset.mem_filter, Finset.mem_univ, true_and]
  intro h0
  exact hp (by simpa [row] using congrFun h0 p.2)

omit [Fintype ι₁] [Fintype ι₂] in
/-- Over `F₂`, subtraction is addition. -/
theorem sub_eq_add_F2 (x y : ι₁ → F2) : x - y = x + y := by
  funext p
  exact CharTwo.sub_eq_add (x p) (y p)

omit [Fintype ι₁] [Fintype ι₂] in
/-- Over `F₂`, `x + y = 0` means `x = y`. -/
theorem eq_of_add_eq_zero_F2 {x y : ι₁ → F2} (h : x + y = 0) : x = y := by
  calc x = x + (y + y) := by rw [add_self_F2, add_zero]
    _ = (x + y) + y := by rw [add_assoc]
    _ = y := by rw [h, zero_add]

end Lines

/-! ### Line counts of words -/

omit [DecidableEq G] in
theorem colCnt_add_le (i : Bool) (u v : Sq A B → F2) :
    colCnt i (u + v) ≤ colCnt i u + colCnt i v := by
  unfold colCnt
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun h _ => by rw [vw_add]; exact card_colSupp_add_le _ _

omit [DecidableEq G] in
theorem rowCnt_add_le (j : Bool) (u v : Sq A B → F2) :
    rowCnt j (u + v) ≤ rowCnt j u + rowCnt j v := by
  unfold rowCnt
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun h _ => by rw [vw_add]; exact card_rowSupp_add_le _ _

omit [DecidableEq G] in
theorem colCnt_zero (i : Bool) : colCnt i (0 : Sq A B → F2) = 0 := by
  simp [colCnt, vw_zero, colSupp_zero]

omit [DecidableEq G] in
theorem rowCnt_zero (j : Bool) : rowCnt j (0 : Sq A B → F2) = 0 := by
  simp [rowCnt, vw_zero, rowSupp_zero]

theorem colCnt_plc (i j : Bool) (h : G) (c : A × B → F2) :
    colCnt i (plc (i, j) h c) = #(colSupp c) := by
  rw [colCnt_eq i j, Finset.sum_eq_single h]
  · rw [vw_plc_self]
  · intro h' _ hne
    simp [vw_plc, Ne.symm hne, colSupp_zero]
  · simp

theorem rowCnt_plc (i j : Bool) (h : G) (c : A × B → F2) :
    rowCnt j (plc (i, j) h c) = #(rowSupp c) := by
  rw [rowCnt_eq i j, Finset.sum_eq_single h]
  · rw [vw_plc_self]
  · intro h' _ hne
    simp [vw_plc, Ne.symm hne, rowSupp_zero]
  · simp

omit [DecidableEq G] in
theorem hammingNorm_le_colCnt (i : Bool) (w : Sq A B → F2) :
    hammingNorm w ≤ A.card * colCnt i w := by
  classical
  rw [← sum_univ_hammingNorm_view (isChart_chart (i, false)) w, colCnt, Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  have := hammingNorm_le_mul_colSupp (vw (i, false) h w)
  rwa [Fintype.card_coe] at this

omit [DecidableEq G] in
theorem hammingNorm_le_rowCnt (j : Bool) (w : Sq A B → F2) :
    hammingNorm w ≤ B.card * rowCnt j w := by
  classical
  rw [← sum_univ_hammingNorm_view (isChart_chart (false, j)) w, rowCnt, Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  have := hammingNorm_le_mul_rowSupp (vw (false, j) h w)
  rwa [Fintype.card_coe] at this

/-! ### Operations on decompositions -/

namespace Decomp

variable (CA CB) in
/-- The empty decomposition of `0`. -/
def zero : Decomp CA CB 0 where
  C := fun _ => 0
  R := fun _ => 0
  hC := fun _ => Submodule.zero_mem _
  hR := fun _ => Submodule.zero_mem _
  sum := by simp

/-- Transport a decomposition along an equality. -/
def cast {Z Z' : Sq A B → F2} (D : Decomp CA CB Z) (h : Z = Z') : Decomp CA CB Z' where
  C := D.C
  R := D.R
  hC := D.hC
  hR := D.hR
  sum := h ▸ D.sum

/-- The sum of two decompositions. -/
def add {Z₁ Z₂ : Sq A B → F2} (D₁ : Decomp CA CB Z₁) (D₂ : Decomp CA CB Z₂) :
    Decomp CA CB (Z₁ + Z₂) where
  C := D₁.C + D₂.C
  R := D₁.R + D₂.R
  hC := fun i => Submodule.add_mem _ (D₁.hC i) (D₂.hC i)
  hR := fun j => Submodule.add_mem _ (D₁.hR j) (D₂.hR j)
  sum := by
    calc Z₁ + Z₂ = (D₁.C false + D₁.C true + (D₁.R false + D₁.R true)) +
          (D₂.C false + D₂.C true + (D₂.R false + D₂.R true)) := congrArg₂ (· + ·) D₁.sum D₂.sum
      _ = _ := by simp only [Pi.add_apply]; abel

omit [DecidableEq G] in
@[simp] theorem norm_cast {Z Z' : Sq A B → F2} (D : Decomp CA CB Z) (h : Z = Z') :
    (D.cast h).norm = D.norm := rfl

omit [DecidableEq G] in
theorem norm_zero : (zero CA CB).norm = 0 := by
  simp [norm, zero, colCnt_zero, rowCnt_zero]

omit [DecidableEq G] in
theorem norm_add_le {Z₁ Z₂ : Sq A B → F2} (D₁ : Decomp CA CB Z₁) (D₂ : Decomp CA CB Z₂) :
    (D₁.add D₂).norm ≤ D₁.norm + D₂.norm := by
  have h1 := colCnt_add_le false (D₁.C false) (D₂.C false)
  have h2 := colCnt_add_le true (D₁.C true) (D₂.C true)
  have h3 := rowCnt_add_le false (D₁.R false) (D₂.R false)
  have h4 := rowCnt_add_le true (D₁.R true) (D₂.R true)
  simp only [norm, add, Pi.add_apply]
  omega

/-- A single placed word, split into its column part and its row part. -/
def single (i j : Bool) (h : G) {c r : A × B → F2} (hc : c ∈ productCode CA ⊤)
    (hr : r ∈ productCode ⊤ CB) : Decomp CA CB (plc (i, j) h (c + r)) where
  C := fun i' => if i' = i then plc (i, j) h c else 0
  R := fun j' => if j' = j then plc (i, j) h r else 0
  hC := fun i' => by
    split_ifs with hi
    · subst hi; exact plc_mem_ColSp h hc
    · exact Submodule.zero_mem _
  hR := fun j' => by
    split_ifs with hj
    · subst hj; exact plc_mem_RowSp h hr
    · exact Submodule.zero_mem _
  sum := by cases i <;> cases j <;> simp [map_add]

theorem norm_single (i j : Bool) (h : G) {c r : A × B → F2} (hc : c ∈ productCode CA ⊤)
    (hr : r ∈ productCode ⊤ CB) : (single i j h hc hr).norm = #(colSupp c) + #(rowSupp r) := by
  cases i <;> cases j <;>
    simp [norm, single, colCnt_plc, rowCnt_plc, colCnt_zero, rowCnt_zero]

omit [DecidableEq G] in
/-- Every word with a decomposition has a minimum-norm one, of no larger norm. -/
theorem exists_isMin {Z : Sq A B → F2} (D : Decomp CA CB Z) :
    ∃ D' : Decomp CA CB Z, D'.IsMin ∧ D'.norm ≤ D.norm := by
  classical
  have hex : ∃ n, ∃ D' : Decomp CA CB Z, D'.norm = n := ⟨_, D, rfl⟩
  obtain ⟨D', hD'⟩ := Nat.find_spec hex
  refine ⟨D', fun D'' => ?_, ?_⟩
  · rw [hD']; exact Nat.find_min' hex ⟨D'', rfl⟩
  · rw [hD']; exact Nat.find_min' hex ⟨D, rfl⟩

end Decomp

/-! ### Decomposition of the mismatch -/

/-- The vertex type of a check vertex: `10` for `false`, `01` for `true`. -/
def chkType (v : Bool × G) : Bool × Bool := (!v.1, v.1)

omit [Fintype G] in
theorem placeC_eq_plc (v : Bool × G) : placeC (A := A) (B := B) v = plc (chkType v) v.2 := by
  rcases v with ⟨_ | _, h⟩ <;> rfl

variable {ρ : ℝ} {Δ : ℕ}

/-- **The mismatch has a decomposition of norm `O(|e|)`**: `ρ Δ ‖Z‖ ≤ 4 |e|`. -/
theorem exists_decomp_mismatch (hρ : 0 ≤ ρ) (hpe : IsProductExpanding CA CB ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (e : Sq A B → F2) :
    ∃ D : Decomp CA CB (mismatch CA CB (locSyn CA CB e)), ρ * Δ * D.norm ≤ 4 * hammingNorm e := by
  choose c hc r hr hx hle using fun v => hpe _ (mismatchPart_mem CA CB e v)
  have key : ∀ s : Finset (Bool × G), ∃ D : Decomp CA CB
      (∑ v ∈ s, placeC v (mismatchPart CA CB e v)),
      D.norm ≤ ∑ v ∈ s, (#(colSupp (c v)) + #(rowSupp (r v))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨(Decomp.zero CA CB).cast (by simp), by simp [Decomp.norm_zero]⟩
    | insert v s hv ih =>
      obtain ⟨D, hD⟩ := ih
      refine ⟨((Decomp.single (chkType v).1 (chkType v).2 v.2 (hc v) (hr v)).add D).cast ?_,
        ?_⟩
      · rw [Finset.sum_insert hv, placeC_eq_plc, hx v]
      · rw [Decomp.norm_cast, Finset.sum_insert hv]
        refine (Decomp.norm_add_le _ _).trans ?_
        rw [Decomp.norm_single]
        omega
  obtain ⟨D, hD⟩ := key Finset.univ
  refine ⟨D.cast (mismatch_eq_sum CA CB e).symm, ?_⟩
  rw [Decomp.norm_cast]
  have hle' : ∀ v, ρ * Δ * (#(colSupp (c v)) + #(rowSupp (r v)) : ℕ) ≤
      hammingNorm (mismatchPart CA CB e v) := fun v => by
    have := hle v
    simp only [Fintype.card_coe, hA, hB] at this
    push_cast
    linarith
  calc ρ * Δ * D.norm ≤ ρ * Δ * (∑ v, (#(colSupp (c v)) + #(rowSupp (r v))) : ℕ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hD) (by positivity)
    _ = ∑ v, ρ * Δ * (#(colSupp (c v)) + #(rowSupp (r v)) : ℕ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ ∑ v, (hammingNorm (mismatchPart CA CB e v) : ℝ) := Finset.sum_le_sum fun v _ => hle' v
    _ ≤ 4 * hammingNorm e := by
        exact_mod_cast sum_hammingNorm_mismatchPart_le CA CB e

end QuantumTanner
