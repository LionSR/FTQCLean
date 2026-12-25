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
* `QuantumTanner.Lines`, `QuantumTanner.Step`: the decoder state and step.
* `QuantumTanner.exists_final`: the decoder stops.
* `QuantumTanner.potential_le_of_reach`: the invariant `(1 - ε) ρ Δ ‖L‖ + |Ẑ| ≤ |Z|`.
* `QuantumTanner.noisySynU`, `QuantumTanner.mismatchU`, `QuantumTanner.outputU`: noisy local
  syndromes, mismatch and output, for check vertices of any type `τ₀` and its diagonal partner
  `diag τ₀`. Nothing in the analysis depends on the type: `τ₀ = 10` is the bit-flip decoder, and
  `τ₀ = 00` with the dual local codes is the phase-flip decoder.
* `QuantumTanner.exists_decomp_noisyU`: `ρ Δ ‖D‖ ≤ 4 |e| + 2 |η|` for the mismatch without the
  placed noise.
* `QuantumTanner.residualU_views`: the residual error for noisy syndromes. Zero noise gives
  `QuantumTanner.outputU_views`: at `Ẑ = 0`, the output has the syndrome of `e`.
* `QuantumTanner.decoderU_correct`: **Theorem 13** for check types `τ₀`, `diag τ₀`.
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
  calc x = x + (y + y) := by rw [F2.vec_add_self, add_zero]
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

variable {ρ : ℝ} {Δ : ℕ}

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

/-! ### Local syndromes at check vertices of types `τ₀` and `diag τ₀` -/

/-- The type of the check vertex `(b, h)`: `τ₀` for `false`, `diag τ₀` for `true`. -/
def ckT (τ₀ : Bool × Bool) (b : Bool) : Bool × Bool := bif b then diag τ₀ else τ₀

/-- The local view at a check vertex. -/
def ckVw (τ₀ : Bool × Bool) (x : Sq A B → F2) (v : Bool × G) : A × B → F2 :=
  vw (ckT τ₀ v.1) v.2 x

variable (CA CB) in
/-- The local syndromes of an error at the check vertices. -/
def locSynU (τ₀ : Bool × Bool) (e : Sq A B → F2) (v : Bool × G) : LocSyn CA CB :=
  Submodule.Quotient.mk (ckVw τ₀ e v)

variable (CA CB) in
/-- The mismatch: the placed minimum-weight local corrections. -/
noncomputable def mismatchU (τ₀ : Bool × Bool) (σ : Bool × G → LocSyn CA CB) : Sq A B → F2 :=
  ∑ v : Bool × G, plc (ckT τ₀ v.1) v.2 (minRep CA CB (σ v))

theorem sum_plc_ckVw (τ₀ : Bool × Bool) (x : Sq A B → F2) :
    ∑ v : Bool × G, plc (ckT τ₀ v.1) v.2 (ckVw τ₀ x v) = 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [ckVw, ckT, Bool.cond_true, Bool.cond_false]
  rw [sum_plc_vw, sum_plc_vw, F2.vec_add_self]

omit [DecidableEq G] in
theorem sum_hammingNorm_ckVw (τ₀ : Bool × Bool) (x : Sq A B → F2) :
    ∑ v : Bool × G, hammingNorm (ckVw τ₀ x v) = 2 * hammingNorm x := by
  classical
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [ckVw, ckT, Bool.cond_true, Bool.cond_false, vw]
  rw [sum_univ_hammingNorm_view (isChart_chart _), sum_univ_hammingNorm_view (isChart_chart _)]
  ring

variable (CA CB) in
/-- The noisy local syndromes at the check vertices of types `τ₀` and `diag τ₀`. -/
def noisySynU (τ₀ : Bool × Bool) (e : Sq A B → F2) (η : Bool × G → A × B → F2)
    (v : Bool × G) : LocSyn CA CB :=
  Submodule.Quotient.mk (ckVw τ₀ e v + η v)

/-- The weight of the syndrome noise. -/
def noiseWt (η : Bool × G → A × B → F2) : ℕ := ∑ v, hammingNorm (η v)

/-- The placed noise. -/
def noiseWordU (τ₀ : Bool × Bool) (η : Bool × G → A × B → F2) : Sq A B → F2 :=
  ∑ v : Bool × G, plc (ckT τ₀ v.1) v.2 (η v)

/-- The placed noise at the vertices of type `τ₀`. -/
def noiseWordU0 (τ₀ : Bool × Bool) (η : Bool × G → A × B → F2) : Sq A B → F2 :=
  ∑ h, plc τ₀ h (η (false, h))

omit [Group G] [DecidableEq G] in
theorem sum_false_le_noiseWt (η : Bool × G → A × B → F2) :
    ∑ h, hammingNorm (η (false, h)) ≤ noiseWt η := by
  unfold noiseWt
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  omega

theorem hammingNorm_noiseWordU_le (τ₀ : Bool × Bool) (η : Bool × G → A × B → F2) :
    hammingNorm (noiseWordU τ₀ η) ≤ noiseWt η := by
  refine (hammingNorm_sum_le _ _).trans_eq ?_
  simp only [hammingNorm_plc, noiseWt]

theorem hammingNorm_noiseWordU0_le (τ₀ : Bool × Bool) (η : Bool × G → A × B → F2) :
    hammingNorm (noiseWordU0 τ₀ η) ≤ noiseWt η := by
  refine (hammingNorm_sum_le _ _).trans ?_
  simp only [hammingNorm_plc]
  exact sum_false_le_noiseWt η

variable (CA CB) in
/-- The local dual-tensor words of the noisy mismatch. -/
noncomputable def noisyPartU (τ₀ : Bool × Bool) (e : Sq A B → F2) (η : Bool × G → A × B → F2)
    (v : Bool × G) : A × B → F2 :=
  minRep CA CB (noisySynU CA CB τ₀ e η v) - (ckVw τ₀ e v + η v)

omit [Fintype G] [DecidableEq G] in
theorem noisyPartU_mem (τ₀ : Bool × Bool) (e : Sq A B → F2) (η : Bool × G → A × B → F2)
    (v : Bool × G) : noisyPartU CA CB τ₀ e η v ∈ dualTensor CA CB :=
  minRep_sub_mem CA CB _

omit [Fintype G] [DecidableEq G] in
theorem ckVw_add_minRep_memU (τ₀ : Bool × Bool) (e : Sq A B → F2)
    (η : Bool × G → A × B → F2) (v : Bool × G) :
    ckVw τ₀ e v + (minRep CA CB (noisySynU CA CB τ₀ e η v) + η v) ∈ dualTensor CA CB := by
  have := noisyPartU_mem (CA := CA) (CB := CB) τ₀ e η v
  unfold noisyPartU at this
  rw [sub_eq_add_F2] at this
  convert this using 1
  abel

theorem mismatchU_noisySynU_eq (τ₀ : Bool × Bool) (e : Sq A B → F2)
    (η : Bool × G → A × B → F2) :
    mismatchU CA CB τ₀ (noisySynU CA CB τ₀ e η) =
      ∑ v : Bool × G, plc (ckT τ₀ v.1) v.2 (noisyPartU CA CB τ₀ e η v) + noiseWordU τ₀ η := by
  simp only [mismatchU, noisyPartU, noiseWordU, map_sub, map_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sum_plc_ckVw, zero_add, sub_add_cancel]

omit [Fintype G] [DecidableEq G] in
theorem hammingNorm_minRep_noisySynU_le (τ₀ : Bool × Bool) (e : Sq A B → F2)
    (η : Bool × G → A × B → F2) (v : Bool × G) :
    hammingNorm (minRep CA CB (noisySynU CA CB τ₀ e η v)) ≤
      hammingNorm (ckVw τ₀ e v) + hammingNorm (η v) :=
  (hammingNorm_minRep_le CA CB _ rfl).trans (_root_.hammingNorm_add_le _ _)

theorem hammingNorm_mismatchU_noisySynU_le (τ₀ : Bool × Bool) (e : Sq A B → F2)
    (η : Bool × G → A × B → F2) :
    hammingNorm (mismatchU CA CB τ₀ (noisySynU CA CB τ₀ e η)) ≤
      2 * hammingNorm e + noiseWt η := by
  refine (hammingNorm_sum_le _ _).trans ?_
  simp only [hammingNorm_plc]
  calc ∑ v : Bool × G, hammingNorm (minRep CA CB (noisySynU CA CB τ₀ e η v))
      ≤ ∑ v : Bool × G, (hammingNorm (ckVw τ₀ e v) + hammingNorm (η v)) :=
        Finset.sum_le_sum fun v _ => hammingNorm_minRep_noisySynU_le τ₀ e η v
    _ = 2 * hammingNorm e + noiseWt η := by
        rw [Finset.sum_add_distrib, sum_hammingNorm_ckVw]; rfl

omit [DecidableEq G] in
theorem sum_hammingNorm_noisyPartU_le (τ₀ : Bool × Bool) (e : Sq A B → F2)
    (η : Bool × G → A × B → F2) :
    ∑ v, hammingNorm (noisyPartU CA CB τ₀ e η v) ≤ 4 * hammingNorm e + 2 * noiseWt η := by
  calc ∑ v, hammingNorm (noisyPartU CA CB τ₀ e η v)
      ≤ ∑ v, 2 * (hammingNorm (ckVw τ₀ e v) + hammingNorm (η v)) :=
        Finset.sum_le_sum fun v _ => (hammingNorm_minRep_sub_le CA CB _).trans
          (Nat.mul_le_mul_left _ (_root_.hammingNorm_add_le _ _))
    _ = 4 * hammingNorm e + 2 * noiseWt η := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_hammingNorm_ckVw, noiseWt]; ring

/-- Typed placed local dual-tensor words have a decomposition with `ρ Δ ‖D‖ ≤ ∑ |x_v|`. -/
theorem exists_decomp_sum_plcU (τ₀ : Bool × Bool) (hρ : 0 ≤ ρ)
    (hpe : IsProductExpanding CA CB ρ) (hA : A.card = Δ) (hB : B.card = Δ)
    (x : Bool × G → A × B → F2) (hx : ∀ v, x v ∈ dualTensor CA CB) :
    ∃ D : Decomp CA CB (∑ v : Bool × G, plc (ckT τ₀ v.1) v.2 (x v)),
      ρ * Δ * D.norm ≤ ∑ v, (hammingNorm (x v) : ℝ) := by
  choose c hc r hr hxe hle using fun v => hpe _ (hx v)
  have key : ∀ s : Finset (Bool × G), ∃ D : Decomp CA CB
      (∑ v ∈ s, plc (ckT τ₀ v.1) v.2 (x v)),
      D.norm ≤ ∑ v ∈ s, (#(colSupp (c v)) + #(rowSupp (r v))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨(Decomp.zero CA CB).cast (by simp), by simp [Decomp.norm_zero]⟩
    | insert v s hv ih =>
      obtain ⟨D, hD⟩ := ih
      refine ⟨((Decomp.single (ckT τ₀ v.1).1 (ckT τ₀ v.1).2 v.2 (hc v) (hr v)).add D).cast ?_,
        ?_⟩
      · rw [Finset.sum_insert hv, hxe v]
      · rw [Decomp.norm_cast, Finset.sum_insert hv]
        refine (Decomp.norm_add_le _ _).trans ?_
        rw [Decomp.norm_single]
        omega
  obtain ⟨D, hD⟩ := key Finset.univ
  refine ⟨D, ?_⟩
  have hle' : ∀ v, ρ * Δ * (#(colSupp (c v)) + #(rowSupp (r v)) : ℕ) ≤
      hammingNorm (x v) := fun v => by
    have := hle v
    simp only [Fintype.card_coe, hA, hB] at this
    push_cast
    linarith
  calc ρ * Δ * D.norm ≤ ρ * Δ * (∑ v, (#(colSupp (c v)) + #(rowSupp (r v))) : ℕ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hD) (by positivity)
    _ = ∑ v, ρ * Δ * (#(colSupp (c v)) + #(rowSupp (r v)) : ℕ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun v _ => hle' v

theorem exists_decomp_noisyU (τ₀ : Bool × Bool) (hρ : 0 ≤ ρ) (hpe : IsProductExpanding CA CB ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (e : Sq A B → F2) (η : Bool × G → A × B → F2) :
    ∃ D : Decomp CA CB (∑ v : Bool × G, plc (ckT τ₀ v.1) v.2 (noisyPartU CA CB τ₀ e η v)),
      ρ * Δ * D.norm ≤ 4 * hammingNorm e + 2 * noiseWt η := by
  obtain ⟨D, hD⟩ := exists_decomp_sum_plcU τ₀ hρ hpe hA hB _ (noisyPartU_mem τ₀ e η)
  refine ⟨D, hD.trans ?_⟩
  exact_mod_cast sum_hammingNorm_noisyPartU_le τ₀ e η

/-! ### The output -/

variable (CA CB) in
/-- The decoder output: the placed minimum-weight local corrections at the `τ₀` vertices and the
recorded lines through the `τ₀` vertices. -/
noncomputable def outputU (τ₀ : Bool × Bool) (σ : Bool × G → LocSyn CA CB) (L : Lines CA CB) :
    Sq A B → F2 :=
  ∑ h, plc τ₀ h (minRep CA CB (σ (false, h))) + L.C τ₀.1 + L.R τ₀.2

theorem vw_sum_plc (τ : Bool × Bool) (u : G → A × B → F2) (g : G) :
    vw τ g (∑ h, plc τ h (u h)) = u g := by
  have := view_sum_place (isChart_chart τ) u g
  exact this

omit [DecidableEq G] in
theorem colCnt_le_norm (L : Lines CA CB) (i : Bool) : colCnt i (L.C i) ≤ L.norm := by
  cases i <;> (simp only [Lines.norm, Lines.toDecomp, Decomp.norm]; omega)

omit [DecidableEq G] in
theorem rowCnt_le_norm (L : Lines CA CB) (j : Bool) : rowCnt j (L.R j) ≤ L.norm := by
  cases j <;> (simp only [Lines.norm, Lines.toDecomp, Decomp.norm]; omega)

/-! ### The residual error -/

/-- **The uniform residual identity.** If the running mismatch is `W + N` with `N` the placed
noise, then for any decomposition `D` of `W` every local view at a check vertex of
`e + ê + (D.C τ₀.1 + D.R τ₀.2) + N₀` lies in the dual tensor code, where `N₀` is the placed noise
at the vertices of type `τ₀`. -/
theorem residualU_views (τ₀ : Bool × Bool) (e : Sq A B → F2) (η : Bool × G → A × B → F2)
    (L : Lines CA CB) {W : Sq A B → F2} (D : Decomp CA CB W)
    (hW : mismatchU CA CB τ₀ (noisySynU CA CB τ₀ e η) + L.sum = W + noiseWordU τ₀ η) (g : G) :
    vw τ₀ g (e + outputU CA CB τ₀ (noisySynU CA CB τ₀ e η) L + (D.C τ₀.1 + D.R τ₀.2) +
        noiseWordU0 τ₀ η) ∈ dualTensor CA CB ∧
      vw (diag τ₀) g (e + outputU CA CB τ₀ (noisySynU CA CB τ₀ e η) L +
        (D.C τ₀.1 + D.R τ₀.2) + noiseWordU0 τ₀ η) ∈ dualTensor CA CB := by
  set σ := noisySynU CA CB τ₀ e η
  obtain ⟨i, j⟩ := τ₀
  have hZ : mismatchU CA CB (i, j) σ = ∑ h, plc (i, j) h (minRep CA CB (σ (false, h))) +
      ∑ h, plc (diag (i, j)) h (minRep CA CB (σ (true, h))) := by
    rw [mismatchU, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    rfl
  have hN : noiseWordU (i, j) η = ∑ h, plc (i, j) h (η (false, h)) +
      ∑ h, plc (diag (i, j)) h (η (true, h)) := by
    rw [noiseWordU, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    rfl
  have hr2 : e + outputU CA CB (i, j) σ L + (D.C (i, j).1 + D.R (i, j).2) + noiseWordU0 (i, j) η =
      e + ∑ h, plc (diag (i, j)) h (minRep CA CB (σ (true, h)) + η (true, h)) +
        (L.C (!i) + D.C (!i)) + (L.R (!j) + D.R (!j)) := by
    apply eq_of_add_eq_zero_F2
    calc e + outputU CA CB (i, j) σ L + (D.C (i, j).1 + D.R (i, j).2) + noiseWordU0 (i, j) η +
          (e + ∑ h, plc (diag (i, j)) h (minRep CA CB (σ (true, h)) + η (true, h)) +
            (L.C (!i) + D.C (!i)) + (L.R (!j) + D.R (!j)))
        = (e + e) + ((∑ h, plc (i, j) h (minRep CA CB (σ (false, h))) +
            ∑ h, plc (diag (i, j)) h (minRep CA CB (σ (true, h))) + L.sum) +
            ((D.C false + D.C true + (D.R false + D.R true)) +
              (∑ h, plc (i, j) h (η (false, h)) + ∑ h, plc (diag (i, j)) h (η (true, h))))) := by
          cases i <;> cases j <;>
            (simp only [outputU, noiseWordU0, Lines.sum, map_add, Finset.sum_add_distrib,
              Bool.not_false, Bool.not_true]; abel)
      _ = 0 := by
          rw [← D.sum, ← hZ, ← hN, hW, F2.vec_add_self, F2.vec_add_self, add_zero]
  constructor
  · have hv : vw (i, j) g (e + outputU CA CB (i, j) σ L + (D.C (i, j).1 + D.R (i, j).2) +
        noiseWordU0 (i, j) η) = (ckVw (i, j) e (false, g) + (minRep CA CB (σ (false, g)) +
          η (false, g))) + vw (i, j) g (L.C i + D.C i) + vw (i, j) g (L.R j + D.R j) := by
      simp only [outputU, noiseWordU0, vw_add, vw_sum_plc, ckVw, ckT, Bool.cond_false]
      abel
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _ (ckVw_add_minRep_memU (i, j) e η (false, g))
      (Submodule.mem_sup_left (vw_mem_of_mem_ColSp (Submodule.add_mem _ (L.hC i) (D.hC i)) j g)))
      (Submodule.mem_sup_right (vw_mem_of_mem_RowSp (Submodule.add_mem _ (L.hR j) (D.hR j)) i g))
  · have hv : vw (diag (i, j)) g (e + outputU CA CB (i, j) σ L + (D.C (i, j).1 + D.R (i, j).2) +
        noiseWordU0 (i, j) η) = (ckVw (i, j) e (true, g) + (minRep CA CB (σ (true, g)) +
          η (true, g))) + vw (!i, !j) g (L.C (!i) + D.C (!i)) +
            vw (!i, !j) g (L.R (!j) + D.R (!j)) := by
      rw [hr2]
      simp only [vw_add, vw_sum_plc, ckVw, ckT, Bool.cond_true]
      simp only [diag]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _ (ckVw_add_minRep_memU (i, j) e η (true, g))
      (Submodule.mem_sup_left
        (vw_mem_of_mem_ColSp (Submodule.add_mem _ (L.hC (!i)) (D.hC (!i))) (!j) g)))
      (Submodule.mem_sup_right
        (vw_mem_of_mem_RowSp (Submodule.add_mem _ (L.hR (!j)) (D.hR (!j))) (!i) g))

/-- `|ê| ≤ |e| + |η| + (|A| + |B|) ‖L‖` for the noisy syndromes. -/
theorem hammingNorm_outputU_noisy_le (τ₀ : Bool × Bool) (e : Sq A B → F2)
    (η : Bool × G → A × B → F2) (L : Lines CA CB) :
    hammingNorm (outputU CA CB τ₀ (noisySynU CA CB τ₀ e η) L) ≤
      hammingNorm e + noiseWt η + A.card * L.norm + B.card * L.norm := by
  have h1 : hammingNorm (∑ h, plc τ₀ h (minRep CA CB (noisySynU CA CB τ₀ e η (false, h)))) ≤
      hammingNorm e + noiseWt η := by
    classical
    refine (hammingNorm_sum_le _ _).trans ?_
    calc ∑ h, hammingNorm (plc τ₀ h (minRep CA CB (noisySynU CA CB τ₀ e η (false, h))))
        ≤ ∑ h, (hammingNorm (vw τ₀ h e) + hammingNorm (η (false, h))) :=
          Finset.sum_le_sum fun h _ => by
            rw [hammingNorm_plc]
            exact hammingNorm_minRep_noisySynU_le τ₀ e η (false, h)
      _ = hammingNorm e + ∑ h, hammingNorm (η (false, h)) := by
          rw [Finset.sum_add_distrib, show ∑ h, hammingNorm (vw τ₀ h e) = hammingNorm e from
            sum_univ_hammingNorm_view (isChart_chart τ₀) e]
      _ ≤ hammingNorm e + noiseWt η := Nat.add_le_add_left (sum_false_le_noiseWt η) _
  have h2 := (hammingNorm_le_colCnt τ₀.1 (L.C τ₀.1)).trans
    (Nat.mul_le_mul_left _ (colCnt_le_norm L τ₀.1))
  have h3 := (hammingNorm_le_rowCnt τ₀.2 (L.R τ₀.2)).trans
    (Nat.mul_le_mul_left _ (rowCnt_le_norm L τ₀.2))
  have h4 := _root_.hammingNorm_add_le
    (∑ h, plc τ₀ h (minRep CA CB (noisySynU CA CB τ₀ e η (false, h)))) (L.C τ₀.1)
  have h5 := _root_.hammingNorm_add_le
    (∑ h, plc τ₀ h (minRep CA CB (noisySynU CA CB τ₀ e η (false, h))) + L.C τ₀.1) (L.R τ₀.2)
  simp only [outputU]
  omega

/-! ### Noiseless syndromes -/

omit [Fintype G] [DecidableEq G] in
/-- The noiseless syndromes are the noisy ones with zero noise. -/
theorem noisySynU_zero (τ₀ : Bool × Bool) (e : Sq A B → F2) :
    noisySynU CA CB τ₀ e 0 = locSynU CA CB τ₀ e := by
  funext v
  simp [locSynU, noisySynU]

omit [Group G] [DecidableEq G] in
@[simp] theorem noiseWt_zero : noiseWt (0 : Bool × G → A × B → F2) = 0 := by
  simp [noiseWt]

@[simp] theorem noiseWordU_zero (τ₀ : Bool × Bool) :
    noiseWordU τ₀ (0 : Bool × G → A × B → F2) = 0 := by
  simp [noiseWordU]

/-- **The mismatch has a decomposition of norm `O(|e|)`**: `ρ Δ ‖Z‖ ≤ 4 |e|`
(Leverrier–Zémor, decoder paper, Lemma 17, second bound). -/
theorem exists_decomp_mismatchU (τ₀ : Bool × Bool) (hρ : 0 ≤ ρ)
    (hpe : IsProductExpanding CA CB ρ) (hA : A.card = Δ) (hB : B.card = Δ) (e : Sq A B → F2) :
    ∃ D : Decomp CA CB (mismatchU CA CB τ₀ (locSynU CA CB τ₀ e)),
      ρ * Δ * D.norm ≤ 4 * hammingNorm e := by
  obtain ⟨D, hD⟩ := exists_decomp_noisyU τ₀ hρ hpe hA hB e 0
  have h : ∑ v : Bool × G, plc (ckT τ₀ v.1) v.2 (noisyPartU CA CB τ₀ e 0 v) =
      mismatchU CA CB τ₀ (locSynU CA CB τ₀ e) := by
    rw [← noisySynU_zero, mismatchU_noisySynU_eq, noiseWordU_zero, add_zero]
  exact ⟨D.cast h, by simpa [Decomp.norm_cast] using hD⟩

/-- **The mismatch is small**: `|Z| ≤ 2 |e|`. -/
theorem hammingNorm_mismatchU_le (τ₀ : Bool × Bool) (e : Sq A B → F2) :
    hammingNorm (mismatchU CA CB τ₀ (locSynU CA CB τ₀ e)) ≤ 2 * hammingNorm e := by
  simpa [noisySynU_zero] using hammingNorm_mismatchU_noisySynU_le (CA := CA) (CB := CB) τ₀ e 0

/-- **At `Ẑ = 0` the output has the local syndromes of `e`**: every local view of `e + ê` at a
check vertex lies in the dual tensor code. -/
theorem outputU_views (τ₀ : Bool × Bool) (e : Sq A B → F2) (L : Lines CA CB)
    (h0 : mismatchU CA CB τ₀ (locSynU CA CB τ₀ e) + L.sum = 0) (g : G) :
    vw τ₀ g (e + outputU CA CB τ₀ (locSynU CA CB τ₀ e) L) ∈ dualTensor CA CB ∧
      vw (diag τ₀) g (e + outputU CA CB τ₀ (locSynU CA CB τ₀ e) L) ∈ dualTensor CA CB := by
  have h := residualU_views τ₀ e 0 L (Decomp.zero CA CB)
    (by rw [noisySynU_zero, h0, noiseWordU_zero, add_zero]) g
  simpa [noisySynU_zero, Decomp.zero, noiseWordU0] using h

/-- `|ê| ≤ |e| + (|A| + |B|) ‖L‖`. -/
theorem hammingNorm_outputU_le (τ₀ : Bool × Bool) (e : Sq A B → F2) (L : Lines CA CB) :
    hammingNorm (outputU CA CB τ₀ (locSynU CA CB τ₀ e) L) ≤
      hammingNorm e + A.card * L.norm + B.card * L.norm := by
  simpa [noisySynU_zero] using hammingNorm_outputU_noisy_le τ₀ e 0 L

/-! ### Errors with the same syndromes -/

omit [Fintype G] [DecidableEq G] in
/-- The syndromes of `x` and `y` agree if the check-vertex views of `x + y` lie in the dual tensor
code. -/
theorem noisySynU_eq_of_views (τ₀ : Bool × Bool) (η : Bool × G → A × B → F2)
    {x y : Sq A B → F2} (h : ∀ g, vw τ₀ g (x + y) ∈ dualTensor CA CB ∧
      vw (diag τ₀) g (x + y) ∈ dualTensor CA CB) :
    noisySynU CA CB τ₀ x η = noisySynU CA CB τ₀ y η := by
  funext v
  rw [noisySynU, noisySynU, Submodule.Quotient.eq]
  have : ckVw τ₀ x v + η v - (ckVw τ₀ y v + η v) = ckVw τ₀ (x + y) v := by
    rw [add_sub_add_right_eq_sub, sub_eq_add_F2]
    rfl
  rw [this]
  rcases v with ⟨_ | _, g⟩
  exacts [(h g).1, (h g).2]

/-! ### Correctness for any pair of check types -/

/-- **Theorem 13 for check types `τ₀`, `diag τ₀`.** The decoder stops, and at every state where
it stops, `e + ê` has all its check-vertex views in the dual tensor code and weight at most
`(2 + 8 / ((1 - ε) ρ)) |e|`. -/
theorem decoderU_correct (τ₀ : Bool × Bool) {α lamA lamB : ℝ} {d : ℕ} (hε : 0 < ε)
    (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) (hpe : IsProductExpanding CA CB ρ)
    (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ)
    (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x) (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x)
    (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ ε * d / 2 - α * Δ)
    (hK : 4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * m ^ 2 +
        4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * (ε * ρ * α * Δ ^ 2 / 2) ^ 2 <
      (ε * ρ * α * Δ ^ 2 / 2) ^ 2 * m ^ 2)
    (e : Sq A B → F2)
    (hNw : 2 * (Δ ^ 2 / Fintype.card G) *
        (4 * hammingNorm e / (ρ * Δ) + 4 * hammingNorm e / ((1 - ε) * ρ * Δ)) ≤
      ε * ρ * α * Δ ^ 2 / 2)
    (hNm : 2 * (Δ / Fintype.card G) *
        (4 * hammingNorm e / (ρ * Δ) + 4 * hammingNorm e / ((1 - ε) * ρ * Δ)) ≤ m) :
    (∃ L, Relation.ReflTransGen (Step CA CB (mismatchU CA CB τ₀ (locSynU CA CB τ₀ e)) ε ρ)
        (Lines.zero CA CB) L ∧
      ∀ L', ¬ Step CA CB (mismatchU CA CB τ₀ (locSynU CA CB τ₀ e)) ε ρ L L') ∧
    ∀ L, Relation.ReflTransGen (Step CA CB (mismatchU CA CB τ₀ (locSynU CA CB τ₀ e)) ε ρ)
        (Lines.zero CA CB) L →
      (∀ L', ¬ Step CA CB (mismatchU CA CB τ₀ (locSynU CA CB τ₀ e)) ε ρ L L') →
      (∀ g, vw τ₀ g (e + outputU CA CB τ₀ (locSynU CA CB τ₀ e) L) ∈ dualTensor CA CB ∧
        vw (diag τ₀) g (e + outputU CA CB τ₀ (locSynU CA CB τ₀ e) L) ∈ dualTensor CA CB) ∧
      (hammingNorm (e + outputU CA CB τ₀ (locSynU CA CB τ₀ e) L) : ℝ) ≤
        2 * hammingNorm e + 8 * hammingNorm e / ((1 - ε) * ρ) := by
  refine ⟨exists_final hε1 _, fun L hreach hfinal => ?_⟩
  set Z := mismatchU CA CB τ₀ (locSynU CA CB τ₀ e)
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have h1ε : 0 < 1 - ε := by linarith
  have hpot := potential_le_of_reach hε1.le hρ.le hA hB hreach
  rw [Lines.norm_zero, Lines.sum_zero, add_zero, Nat.cast_zero, mul_zero, zero_add] at hpot
  have hZe : (hammingNorm Z : ℝ) ≤ 4 * hammingNorm e := by
    have : (hammingNorm Z : ℝ) ≤ 2 * hammingNorm e := by
      exact_mod_cast hammingNorm_mismatchU_le τ₀ e
    linarith [(Nat.cast_nonneg (hammingNorm e) : (0 : ℝ) ≤ hammingNorm e)]
  have hLn : (L.norm : ℝ) ≤ 4 * hammingNorm e / ((1 - ε) * ρ * Δ) := by
    rw [le_div_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ hammingNorm (Z + L.sum) := Nat.cast_nonneg _
    nlinarith
  obtain ⟨DZ, hDZ⟩ := exists_decomp_mismatchU τ₀ hρ.le hpe hA hB e
  have hDZn : (DZ.norm : ℝ) ≤ 4 * hammingNorm e / (ρ * Δ) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨D, hDmin, hDle⟩ := (DZ.add L.toDecomp).exists_isMin
  have hDn : (D.norm : ℝ) ≤
      4 * hammingNorm e / (ρ * Δ) + 4 * hammingNorm e / ((1 - ε) * ρ * Δ) := by
    have : D.norm ≤ DZ.norm + L.norm := hDle.trans (Decomp.norm_add_le _ _)
    have : (D.norm : ℝ) ≤ DZ.norm + L.norm := by exact_mod_cast this
    linarith
  have hG : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  have h0 := D.eq_zero_of_stalled hDmin.isLocMin (stalled_of_final hpe hfinal) hε hρ hα hpe hA hB hΔ
    hdA hdB hlamA hlamB hspA hspB hm0 hm
    ((mul_le_mul_of_nonneg_left hDn (by positivity)).trans hNw)
    ((mul_le_mul_of_nonneg_left hDn (by positivity)).trans hNm) hK
  refine ⟨outputU_views τ₀ e L h0, ?_⟩
  have hw1 := _root_.hammingNorm_add_le e (outputU CA CB τ₀ (locSynU CA CB τ₀ e) L)
  have hw2 := hammingNorm_outputU_le τ₀ e L
  rw [hA, hB] at hw2
  have hw : (hammingNorm (e + outputU CA CB τ₀ (locSynU CA CB τ₀ e) L) : ℝ) ≤
      2 * hammingNorm e + 2 * Δ * L.norm := by
    have : hammingNorm (e + outputU CA CB τ₀ (locSynU CA CB τ₀ e) L) ≤
        2 * hammingNorm e + 2 * Δ * L.norm := by
      have := hw1.trans (Nat.add_le_add_left hw2 _)
      linarith
    exact_mod_cast this
  have heq : 2 * (Δ : ℝ) * (4 * hammingNorm e / ((1 - ε) * ρ * Δ)) =
      8 * hammingNorm e / ((1 - ε) * ρ) := by
    field_simp
    ring
  nlinarith [mul_le_mul_of_nonneg_left hLn (by positivity : (0 : ℝ) ≤ 2 * Δ)]

/-! ### The bit-flip decoder

The bit-flip decoder is the case `τ₀ = 10`. -/

omit [Fintype G] [DecidableEq G] in
theorem locSyn_eq_locSynU (e : Sq A B → F2) :
    locSyn CA CB e = locSynU CA CB (true, false) e := by
  funext ⟨b, h⟩
  cases b <;> rfl

theorem mismatch_eq_mismatchU (σ : Bool × G → LocSyn CA CB) :
    mismatch CA CB σ = mismatchU CA CB (true, false) σ := by
  refine Finset.sum_congr rfl fun ⟨b, h⟩ _ => ?_
  cases b <;> rfl

variable (CA CB) in
/-- **The mismatch is small**: `|Z(e)| ≤ 4 |e|` (Leverrier–Zémor, decoder paper, Lemma 17, first
bound). -/
theorem hammingNorm_mismatch_le (e : Sq A B → F2) :
    hammingNorm (mismatch CA CB (locSyn CA CB e)) ≤ 4 * hammingNorm e := by
  rw [mismatch_eq_mismatchU, locSyn_eq_locSynU]
  have := hammingNorm_mismatchU_le (CA := CA) (CB := CB) (true, false) e
  omega

/-- **The decoder takes at most `4 |e|` steps** on the local syndromes of `e`. -/
theorem Run.le_four_mul (hε : ε < 1) (e : Sq A B → F2) {n : ℕ} {L : Lines CA CB}
    (hr : Run CA CB (mismatch CA CB (locSyn CA CB e)) ε ρ n (Lines.zero CA CB) L) :
    n ≤ 4 * hammingNorm e := by
  have h1 := hr.add_le hε
  rw [Lines.sum_zero, add_zero] at h1
  have h2 := hammingNorm_mismatch_le CA CB e
  omega

variable (CA CB) in
/-- **The decoder output**: the placed minimum-weight local corrections at the `10` vertices and
the recorded lines through the `10` vertices (columns of family `true`, rows of family
`false`). -/
noncomputable def output (σ : Bool × G → LocSyn CA CB) (L : Lines CA CB) : Sq A B → F2 :=
  ∑ h, placeC (false, h) (minRep CA CB (σ (false, h))) + L.C true + L.R false

theorem output_eq_outputU (σ : Bool × G → LocSyn CA CB) (L : Lines CA CB) :
    output CA CB σ L = outputU CA CB (true, false) σ L := rfl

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
  simp only [mismatch_eq_mismatchU, locSyn_eq_locSynU, output_eq_outputU]
  obtain ⟨hex, hall⟩ := decoderU_correct (true, false) hε hε1 hρ hα hpe hA hB hΔ hdA hdB hlamA
    hlamB hspA hspB hm0 hm hK e hNw hNm
  refine ⟨hex, fun L hreach hfinal => ?_⟩
  obtain ⟨hviews, hwt⟩ := hall L hreach hfinal
  exact hdist _ ((mem_dual_C_Z_iff _).2 hviews) (hwt.trans_lt hX)

end QuantumTanner
