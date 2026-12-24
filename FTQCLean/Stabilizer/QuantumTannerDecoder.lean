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

/-! ### The decoder state and step -/

variable (CA CB) in
/-- The decoder state: the recorded lines, columns of family `i` in `C i`, rows of family `j` in
`R j`. The running mismatch is `Z + sum`. -/
structure Lines where
  /-- The recorded columns. -/
  C : Bool → Sq A B → F2
  /-- The recorded rows. -/
  R : Bool → Sq A B → F2
  hC : ∀ i, C i ∈ ColSp CA i
  hR : ∀ j, R j ∈ RowSp CB j

namespace Lines

variable (L : Lines CA CB)

/-- The sum of the recorded lines. -/
def sum : Sq A B → F2 := L.C false + L.C true + (L.R false + L.R true)

/-- The recorded lines as a decomposition of their sum. -/
def toDecomp : Decomp CA CB L.sum := ⟨L.C, L.R, L.hC, L.hR, rfl⟩

/-- The number of recorded lines. -/
def norm : ℕ := L.toDecomp.norm

variable (CA CB) in
/-- The initial state: nothing recorded. -/
def zero : Lines CA CB := ⟨fun _ => 0, fun _ => 0, fun _ => Submodule.zero_mem _,
  fun _ => Submodule.zero_mem _⟩

omit [Fintype G] [DecidableEq G] in
theorem sum_zero : (zero CA CB).sum = 0 := by simp [sum, zero]

omit [DecidableEq G] in
theorem norm_zero : (zero CA CB).norm = 0 := by
  simp [norm, toDecomp, Decomp.norm, zero, colCnt_zero, rowCnt_zero]

/-- Record the column part `c` and the row part `r` of a flip at the vertex `h` of type
`(i, j)`. -/
def flip (i j : Bool) (h : G) {c r : A × B → F2} (hc : c ∈ productCode CA ⊤)
    (hr : r ∈ productCode ⊤ CB) : Lines CA CB where
  C := Function.update L.C i (L.C i + plc (i, j) h c)
  R := Function.update L.R j (L.R j + plc (i, j) h r)
  hC := fun i' => by
    rcases eq_or_ne i' i with rfl | hi
    · rw [Function.update_self]; exact Submodule.add_mem _ (L.hC _) (plc_mem_ColSp h hc)
    · rw [Function.update_of_ne hi]; exact L.hC i'
  hR := fun j' => by
    rcases eq_or_ne j' j with rfl | hj
    · rw [Function.update_self]; exact Submodule.add_mem _ (L.hR _) (plc_mem_RowSp h hr)
    · rw [Function.update_of_ne hj]; exact L.hR j'

omit [Fintype G] in
theorem sum_flip (i j : Bool) (h : G) {c r : A × B → F2} (hc : c ∈ productCode CA ⊤)
    (hr : r ∈ productCode ⊤ CB) : (L.flip i j h hc hr).sum = L.sum + plc (i, j) h (c + r) := by
  rw [map_add]
  cases i <;> cases j <;>
    (simp only [sum, flip, Function.update_self, ne_eq, Bool.false_eq_true, not_false_eq_true,
        Function.update_of_ne, Bool.true_eq_false]
     abel)

theorem norm_flip_le (i j : Bool) (h : G) {c r : A × B → F2} (hc : c ∈ productCode CA ⊤)
    (hr : r ∈ productCode ⊤ CB) :
    (L.flip i j h hc hr).norm ≤ L.norm + #(colSupp c) + #(rowSupp r) := by
  have h1 := colCnt_add_le i (L.C i) (plc (i, j) h c)
  have h2 := rowCnt_add_le j (L.R j) (plc (i, j) h r)
  rw [colCnt_plc] at h1
  rw [rowCnt_plc] at h2
  cases i <;> cases j <;>
    (simp only [norm, toDecomp, Decomp.norm, flip, Function.update_self, ne_eq,
        Bool.false_eq_true, not_false_eq_true, Function.update_of_ne, Bool.true_eq_false] at h1 h2 ⊢
     omega)

end Lines

variable (CA CB) in
/-- **One step of the decoder** (Algorithm 2): a nonzero local dual-tensor word `c + r`, split
with few lines, lowers the weight of the running mismatch `Z + L.sum` by at least
`(1 - ε) |c + r|`; its column and row parts are recorded. -/
def Step (Z : Sq A B → F2) (ε ρ : ℝ) (L L' : Lines CA CB) : Prop :=
  ∃ (i j : Bool) (h : G) (c r : A × B → F2) (hc : c ∈ productCode CA ⊤)
    (hr : r ∈ productCode ⊤ CB), c + r ≠ 0 ∧
    ρ * (A.card * #(colSupp c) + B.card * #(rowSupp r)) ≤ hammingNorm (c + r) ∧
    (1 - ε) * hammingNorm (c + r) ≤
      (hammingNorm (Z + L.sum) : ℝ) - hammingNorm (Z + L.sum + plc (i, j) h (c + r)) ∧
    L' = L.flip i j h hc hr

variable {Z : Sq A B → F2} {ε : ℝ}

/-- Each step lowers the weight of the running mismatch. -/
theorem Step.lt (hε : ε < 1) {L L' : Lines CA CB} (hst : Step CA CB Z ε ρ L L') :
    hammingNorm (Z + L'.sum) < hammingNorm (Z + L.sum) := by
  obtain ⟨i, j, h, c, r, hc, hr, h0, -, hdec, rfl⟩ := hst
  rw [Lines.sum_flip, ← add_assoc]
  have hpos : (0 : ℝ) < hammingNorm (c + r) := by exact_mod_cast hammingNorm_pos_iff.2 h0
  have : (0 : ℝ) < (1 - ε) * hammingNorm (c + r) := mul_pos (by linarith) hpos
  exact_mod_cast (by linarith : (hammingNorm (Z + L.sum + plc (i, j) h (c + r)) : ℝ) <
    hammingNorm (Z + L.sum))

/-- **The potential does not grow**: `(1 - ε) ρ Δ ‖L‖ + |Z + L.sum|`. -/
theorem Step.potential_le (hε : ε ≤ 1) (hρ : 0 ≤ ρ) (hA : A.card = Δ) (hB : B.card = Δ)
    {L L' : Lines CA CB} (hst : Step CA CB Z ε ρ L L') :
    (1 - ε) * ρ * Δ * L'.norm + hammingNorm (Z + L'.sum) ≤
      (1 - ε) * ρ * Δ * L.norm + hammingNorm (Z + L.sum) := by
  obtain ⟨i, j, h, c, r, hc, hr, -, hsplit, hdec, rfl⟩ := hst
  have hn := L.norm_flip_le i j h hc hr
  rw [Lines.sum_flip, ← add_assoc]
  rw [hA, hB] at hsplit
  have hn' : ((L.flip i j h hc hr).norm : ℝ) ≤ L.norm + #(colSupp c) + #(rowSupp r) := by
    exact_mod_cast hn
  have h1 : (0 : ℝ) ≤ (1 - ε) * ρ * Δ := by
    have : 0 ≤ 1 - ε := by linarith
    positivity
  have h2 := mul_le_mul_of_nonneg_left hn' h1
  have h3 : (1 - ε) * (ρ * (Δ * #(colSupp c) + Δ * #(rowSupp r))) ≤
      (1 - ε) * hammingNorm (c + r) := mul_le_mul_of_nonneg_left hsplit (by linarith)
  nlinarith

/-- The potential along a run of the decoder. -/
theorem potential_le_of_reach (hε : ε ≤ 1) (hρ : 0 ≤ ρ) (hA : A.card = Δ) (hB : B.card = Δ)
    {L L' : Lines CA CB} (hr : Relation.ReflTransGen (Step CA CB Z ε ρ) L L') :
    (1 - ε) * ρ * Δ * L'.norm + hammingNorm (Z + L'.sum) ≤
      (1 - ε) * ρ * Δ * L.norm + hammingNorm (Z + L.sum) := by
  induction hr with
  | refl => exact le_rfl
  | tail _ hst ih => exact (hst.potential_le hε hρ hA hB).trans ih

/-- **The decoder stops**: from any state, a run reaches a state with no further step. -/
theorem exists_final (hε : ε < 1) (L : Lines CA CB) :
    ∃ L', Relation.ReflTransGen (Step CA CB Z ε ρ) L L' ∧ ∀ L'', ¬ Step CA CB Z ε ρ L' L'' := by
  induction hn : hammingNorm (Z + L.sum) using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    by_cases hf : ∃ L', Step CA CB Z ε ρ L L'
    · obtain ⟨L', hL'⟩ := hf
      obtain ⟨L'', h1, h2⟩ := ih _ (hn ▸ hL'.lt hε) L' rfl
      exact ⟨L'', Relation.ReflTransGen.head hL' h1, h2⟩
    · push Not at hf
      exact ⟨L, Relation.ReflTransGen.refl, hf⟩

/-- A state with no further step is stalled. -/
theorem stalled_of_final (hpe : IsProductExpanding CA CB ρ) {L : Lines CA CB}
    (hf : ∀ L', ¬ Step CA CB Z ε ρ L L') : Stalled CA CB (Z + L.sum) ε := by
  intro τ h x hx hx0
  by_contra hc
  push Not at hc
  obtain ⟨c, hc', r, hr', rfl, hle⟩ := hpe x hx
  rcases τ with ⟨i, j⟩
  simp only [Fintype.card_coe] at hle
  exact hf _ ⟨i, j, h, c, r, hc', hr', hx0, hle, hc, rfl⟩

/-! ### The number of steps -/

variable (CA CB) in
/-- A run of `n` decoder steps. -/
inductive Run (Z : Sq A B → F2) (ε ρ : ℝ) : ℕ → Lines CA CB → Lines CA CB → Prop
  | nil (L : Lines CA CB) : Run Z ε ρ 0 L L
  | cons {n : ℕ} {L L' L'' : Lines CA CB} : Step CA CB Z ε ρ L L' → Run Z ε ρ n L' L'' →
      Run Z ε ρ (n + 1) L L''

/-- Each step lowers the weight of the running mismatch, so a run of `n` steps lowers it by
at least `n`. -/
theorem Run.add_le (hε : ε < 1) {n : ℕ} {L L' : Lines CA CB} (hr : Run CA CB Z ε ρ n L L') :
    hammingNorm (Z + L'.sum) + n ≤ hammingNorm (Z + L.sum) := by
  induction hr with
  | nil => simp
  | cons hst _ ih =>
    have := hst.lt hε
    omega

theorem Run.reflTransGen {n : ℕ} {L L' : Lines CA CB} (hr : Run CA CB Z ε ρ n L L') :
    Relation.ReflTransGen (Step CA CB Z ε ρ) L L' := by
  induction hr with
  | nil => exact Relation.ReflTransGen.refl
  | cons hst _ ih => exact Relation.ReflTransGen.head hst ih

/-- **The decoder takes at most `4 |e|` steps** on the local syndromes of `e`. -/
theorem Run.le_four_mul (hε : ε < 1) (e : Sq A B → F2) {n : ℕ} {L : Lines CA CB}
    (hr : Run CA CB (mismatch CA CB (locSyn CA CB e)) ε ρ n (Lines.zero CA CB) L) :
    n ≤ 4 * hammingNorm e := by
  have h1 := hr.add_le hε
  rw [Lines.sum_zero, add_zero] at h1
  have h2 := hammingNorm_mismatch_le CA CB e
  omega

/-! ### The output -/

variable (CA CB) in
/-- **The decoder output**: the placed minimum-weight local corrections at the `10` vertices and
the recorded lines through the `10` vertices (columns of family `true`, rows of family
`false`). -/
noncomputable def output (σ : Bool × G → LocSyn CA CB) (L : Lines CA CB) : Sq A B → F2 :=
  ∑ h, placeC (false, h) (minRep CA CB (σ (false, h))) + L.C true + L.R false

theorem view_sum_placeC (b : Bool) (u : G → A × B → F2) (g : G) :
    (bif b then view sq01 g else view sq10 g) (∑ h, placeC (b, h) (u h)) = u g := by
  cases b
  · exact view_sum_place isChart_10 u g
  · exact view_sum_place isChart_01 u g

/-- **At `Ẑ = 0` the output has the syndrome of `e`.** -/
theorem output_mem_dual_C_Z (e : Sq A B → F2) (L : Lines CA CB)
    (h0 : mismatch CA CB (locSyn CA CB e) + L.sum = 0) :
    e + output CA CB (locSyn CA CB e) L ∈ (code CA CB).C_Z.dual := by
  set σ := locSyn CA CB e
  have hmem : ∀ v : Bool × G, chkView e v + minRep CA CB (σ v) ∈ dualTensor CA CB := fun v => by
    rw [add_comm, ← sub_eq_add_F2]
    exact minRep_sub_mem CA CB (chkView e v)
  have hZ : mismatch CA CB σ = ∑ h, placeC (false, h) (minRep CA CB (σ (false, h))) +
      ∑ h, placeC (true, h) (minRep CA CB (σ (true, h))) := by
    rw [mismatch, sum_placeC]; rfl
  have hout : output CA CB σ L = ∑ h, placeC (true, h) (minRep CA CB (σ (true, h))) +
      L.C false + L.R true := by
    apply eq_of_add_eq_zero_F2
    calc output CA CB σ L + (∑ h, placeC (true, h) (minRep CA CB (σ (true, h))) + L.C false +
          L.R true) = mismatch CA CB σ + L.sum := by
            rw [hZ]; simp only [output, Lines.sum]; abel
      _ = 0 := h0
  rw [mem_dual_C_Z_iff]
  intro g
  constructor
  · have hv : view sq10 g (e + output CA CB σ L) = (chkView e (false, g) +
        minRep CA CB (σ (false, g))) + vw (true, false) g (L.C true) +
        vw (true, false) g (L.R false) := by
      have := view_sum_placeC false (fun h => minRep CA CB (σ (false, h))) g
      simp only [Bool.cond_false] at this
      simp only [output]
      funext p
      simp only [view, Pi.add_apply, vw_apply, chkView, Bool.cond_false] at this ⊢
      rw [← congrFun this p]
      simp only [view]
      abel
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _ (hmem _)
      (Submodule.mem_sup_left (vw_mem_of_mem_ColSp (L.hC true) false g)))
      (Submodule.mem_sup_right (vw_mem_of_mem_RowSp (L.hR false) true g))
  · have hv : view sq01 g (e + output CA CB σ L) = (chkView e (true, g) +
        minRep CA CB (σ (true, g))) + vw (false, true) g (L.C false) +
        vw (false, true) g (L.R true) := by
      have := view_sum_placeC true (fun h => minRep CA CB (σ (true, h))) g
      simp only [Bool.cond_true] at this
      rw [hout]
      funext p
      simp only [view, Pi.add_apply, vw_apply, chkView, Bool.cond_true] at this ⊢
      rw [← congrFun this p]
      simp only [view]
      abel
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _ (hmem _)
      (Submodule.mem_sup_left (vw_mem_of_mem_ColSp (L.hC false) true g)))
      (Submodule.mem_sup_right (vw_mem_of_mem_RowSp (L.hR true) false g))

omit [DecidableEq G] in
theorem colCnt_le_norm (L : Lines CA CB) (i : Bool) : colCnt i (L.C i) ≤ L.norm := by
  cases i <;> (simp only [Lines.norm, Lines.toDecomp, Decomp.norm]; omega)

omit [DecidableEq G] in
theorem rowCnt_le_norm (L : Lines CA CB) (j : Bool) : rowCnt j (L.R j) ≤ L.norm := by
  cases j <;> (simp only [Lines.norm, Lines.toDecomp, Decomp.norm]; omega)

/-- `|ê| ≤ |e| + (|A| + |B|) ‖L‖`. -/
theorem hammingNorm_output_le (e : Sq A B → F2) (L : Lines CA CB) :
    hammingNorm (output CA CB (locSyn CA CB e) L) ≤
      hammingNorm e + A.card * L.norm + B.card * L.norm := by
  have h1 : hammingNorm (∑ h, placeC (false, h) (minRep CA CB (locSyn CA CB e (false, h)))) ≤
      hammingNorm e := by
    refine (hammingNorm_sum_le _ _).trans ?_
    calc ∑ h, hammingNorm (placeC (false, h) (minRep CA CB (locSyn CA CB e (false, h))))
        ≤ ∑ h, hammingNorm (view sq10 h e) := Finset.sum_le_sum fun h _ => by
          rw [hammingNorm_placeC]
          exact hammingNorm_minRep_le CA CB _ rfl
      _ = hammingNorm e := sum_univ_hammingNorm_view isChart_10 e
  have h2 := (hammingNorm_le_colCnt true (L.C true)).trans
    (Nat.mul_le_mul_left _ (colCnt_le_norm L true))
  have h3 := (hammingNorm_le_rowCnt false (L.R false)).trans
    (Nat.mul_le_mul_left _ (rowCnt_le_norm L false))
  calc hammingNorm (output CA CB (locSyn CA CB e) L)
      ≤ hammingNorm (∑ h, placeC (false, h) (minRep CA CB (locSyn CA CB e (false, h))) +
          L.C true) + hammingNorm (L.R false) := _root_.hammingNorm_add_le _ _
    _ ≤ _ := by
        have := _root_.hammingNorm_add_le
          (∑ h, placeC (false, h) (minRep CA CB (locSyn CA CB e (false, h)))) (L.C true)
        omega

/-! ### Correctness -/

/-- **Leverrier–Zémor, Theorem 13: the sequential decoder corrects errors of weight `O(|G|)`.**
The decoder, run on the local syndromes of `e`, stops; and at any state where it stops, the output
`ê` has `e + ê ∈ C_X`. The hypotheses are those of Theorem 12 for a decomposition of norm
`N₀ = 4 |e| / (ρ Δ) + 4 |e| / ((1 - ε) ρ Δ)`, and `(2 + 8 / ((1 - ε) ρ)) |e|` below the weight
`d_X` from which low-weight words of `C_Z^⊥` lie in `C_X`. -/
theorem decoder_correct {α lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ)
    (hα : 0 < α) (hpe : IsProductExpanding CA CB ρ) (hA : A.card = Δ) (hB : B.card = Δ)
    (hΔ : 0 < Δ) (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x)
    (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ ε * d / 2 - α * Δ)
    (hK : 4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * m ^ 2 +
        4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * (ε * ρ * α * Δ ^ 2 / 2) ^ 2 <
      (ε * ρ * α * Δ ^ 2 / 2) ^ 2 * m ^ 2)
    {dX : ℝ} (hdist : ∀ x ∈ (code CA CB).C_Z.dual, (hammingNorm x : ℝ) < dX →
      x ∈ (code CA CB).C_X)
    (e : Sq A B → F2)
    (hNw : 2 * (Δ ^ 2 / Fintype.card G) *
        (4 * hammingNorm e / (ρ * Δ) + 4 * hammingNorm e / ((1 - ε) * ρ * Δ)) ≤
      ε * ρ * α * Δ ^ 2 / 2)
    (hNm : 2 * (Δ / Fintype.card G) *
        (4 * hammingNorm e / (ρ * Δ) + 4 * hammingNorm e / ((1 - ε) * ρ * Δ)) ≤ m)
    (hX : 2 * hammingNorm e + 8 * hammingNorm e / ((1 - ε) * ρ) < dX) :
    (∃ L, Relation.ReflTransGen (Step CA CB (mismatch CA CB (locSyn CA CB e)) ε ρ)
        (Lines.zero CA CB) L ∧
      ∀ L', ¬ Step CA CB (mismatch CA CB (locSyn CA CB e)) ε ρ L L') ∧
    ∀ L, Relation.ReflTransGen (Step CA CB (mismatch CA CB (locSyn CA CB e)) ε ρ)
        (Lines.zero CA CB) L →
      (∀ L', ¬ Step CA CB (mismatch CA CB (locSyn CA CB e)) ε ρ L L') →
      e + output CA CB (locSyn CA CB e) L ∈ (code CA CB).C_X := by
  refine ⟨exists_final hε1 _, fun L hreach hfinal => ?_⟩
  set Z := mismatch CA CB (locSyn CA CB e)
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have h1ε : 0 < 1 - ε := by linarith
  -- the recorded lines are few
  have hpot := potential_le_of_reach hε1.le hρ.le hA hB hreach
  rw [Lines.norm_zero, Lines.sum_zero, add_zero, Nat.cast_zero, mul_zero, zero_add] at hpot
  have hZe : (hammingNorm Z : ℝ) ≤ 4 * hammingNorm e := by
    exact_mod_cast hammingNorm_mismatch_le CA CB e
  have hLn : (L.norm : ℝ) ≤ 4 * hammingNorm e / ((1 - ε) * ρ * Δ) := by
    rw [le_div_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ hammingNorm (Z + L.sum) := Nat.cast_nonneg _
    nlinarith
  -- a small decomposition of the running mismatch
  obtain ⟨DZ, hDZ⟩ := exists_decomp_mismatch hρ.le hpe hA hB e
  have hDZn : (DZ.norm : ℝ) ≤ 4 * hammingNorm e / (ρ * Δ) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨D, hDmin, hDle⟩ := (DZ.add L.toDecomp).exists_isMin
  have hDn : (D.norm : ℝ) ≤
      4 * hammingNorm e / (ρ * Δ) + 4 * hammingNorm e / ((1 - ε) * ρ * Δ) := by
    have : D.norm ≤ DZ.norm + L.norm := hDle.trans (Decomp.norm_add_le _ _)
    have : (D.norm : ℝ) ≤ DZ.norm + L.norm := by exact_mod_cast this
    linarith
  have hG : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  -- Theorem 12 at the stall
  have h0 := D.eq_zero_of_stalled hDmin.isLocMin (stalled_of_final hpe hfinal)
      hε hρ hα hpe hA hB hΔ hdA
    hdB hlamA hlamB hspA hspB hm0 hm
    ((mul_le_mul_of_nonneg_left hDn (by positivity)).trans hNw)
    ((mul_le_mul_of_nonneg_left hDn (by positivity)).trans hNm) hK
  -- the output
  have hcz := output_mem_dual_C_Z e L h0
  refine hdist _ hcz (lt_of_le_of_lt ?_ hX)
  have hw1 := _root_.hammingNorm_add_le e (output CA CB (locSyn CA CB e) L)
  have hw2 := hammingNorm_output_le e L
  rw [hA, hB] at hw2
  have hw : (hammingNorm (e + output CA CB (locSyn CA CB e) L) : ℝ) ≤
      2 * hammingNorm e + 2 * Δ * L.norm := by
    have : hammingNorm (e + output CA CB (locSyn CA CB e) L) ≤
        2 * hammingNorm e + 2 * Δ * L.norm := by
      have := hw1.trans (Nat.add_le_add_left hw2 _)
      linarith
    exact_mod_cast this
  have heq : 2 * (Δ : ℝ) * (4 * hammingNorm e / ((1 - ε) * ρ * Δ)) =
      8 * hammingNorm e / ((1 - ε) * ρ) := by
    field_simp
    ring
  nlinarith [mul_le_mul_of_nonneg_left hLn (by positivity : (0 : ℝ) ≤ 2 * Δ)]

end QuantumTanner
