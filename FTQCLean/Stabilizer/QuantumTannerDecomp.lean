/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerTypes

/-!
# Line decompositions of the mismatch

The mismatch of the decoder is a sum of columns and rows: `Z = C₀ + C₁ + R₀ + R₁` with `Cᵢ` in
the column space of family `i` and `Rⱼ` in the row space of family `j` (Leverrier–Zémor, decoder
paper, Section 3). The **norm** of a decomposition is its number of nonzero lines.

At a vertex `v` of type `τ = (i, j)`, the **own part** `c_v + r_v` is the view of `Cᵢ + Rⱼ`:
the lines through `v`. The **other part** is the view of `C_{¬i} + R_{¬j}`. The view of `Z` is
their sum. A vertex is **active** when its own part is nonzero.

## Main results

* `QuantumTanner.Decomp`, `QuantumTanner.Decomp.norm`, `QuantumTanner.Decomp.IsMin`.
* `QuantumTanner.Decomp.exists_move`: exchanging the lines at one vertex.
* `QuantumTanner.Decomp.IsLocMin`, `QuantumTanner.Decomp.IsMin.isLocMin`: a minimum-norm
  decomposition is minimal at every vertex.
* `QuantumTanner.Decomp.mul_lnorm_le`: with product expansion `ρ`, `ρ Δ ‖c_v + r_v‖ ≤ |c_v + r_v|`.
* `QuantumTanner.Decomp.card_active_le`: each active set has at most `norm` vertices.
* `QuantumTanner.Decomp.oth_eq_own_diag`: the other part at `v` is the own part at the diagonal
  vertex sharing the square.
* `QuantumTanner.Decomp.oth_eq_own_corner`: along a column of `v`, the other part is the own part
  of the row neighbour of the column neighbour.
* `QuantumTanner.Stalled`, `QuantumTanner.Decomp.stall_own`: Lemma 14 (the stalled decoder).
-/

open Finset LinearCode

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B}

/-! ### Overlaps of binary arrays -/

section Overlap

variable {ι : Type*} [Fintype ι]

/-- The overlap of two binary words: the positions where both are nonzero. -/
def ov (x y : ι → F2) : ℕ := #{p | x p ≠ 0 ∧ y p ≠ 0}

omit [Fintype ι] in
theorem add_self_F2 (x : ι → F2) : x + x = 0 := by
  funext p
  exact CharTwo.add_self_eq_zero (x p)

/-- `|x + y| + 2 ov(x, y) = |x| + |y|` over `F₂`. -/
theorem hammingNorm_add_add_ov (x y : ι → F2) :
    hammingNorm (x + y) + 2 * ov x y = hammingNorm x + hammingNorm y := by
  have k : ∀ a b : F2, ((if a + b ≠ 0 then 1 else 0) + 2 * (if a ≠ 0 ∧ b ≠ 0 then 1 else 0) :
      ℕ) = (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) := by decide
  unfold hammingNorm ov
  simp only [Finset.card_filter, Pi.add_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => k (x p) (y p)

theorem ov_comm (x y : ι → F2) : ov x y = ov y x := by
  unfold ov; congr 1; ext p; simp [and_comm]

theorem ov_le_left (x y : ι → F2) : ov x y ≤ hammingNorm x := by
  unfold ov hammingNorm
  exact Finset.card_le_card fun p hp => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.1

/-- `ov(y + o, y) + ov(y, o) = |y|`. -/
theorem ov_add_self (y o : ι → F2) : ov (y + o) y + ov y o = hammingNorm y := by
  classical
  have k1 : ∀ a b : F2, (a + b ≠ 0 ∧ a ≠ 0) ∨ (a ≠ 0 ∧ b ≠ 0) ↔ a ≠ 0 := by decide
  have k2 : ∀ a b : F2, a + b ≠ 0 → a ≠ 0 → b ≠ 0 → False := by decide
  unfold ov hammingNorm
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
    exact k1 (y p) (o p)
  · rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at h1 h2
    exact k2 _ _ h1.1 h2.1 h2.2

/-- `|x| ≤ ov(x + r + o, x) + ov(x, r) + ov(x, o)`. -/
theorem ov_add3_ge (x r o : ι → F2) :
    hammingNorm x ≤ ov (x + r + o) x + ov x r + ov x o := by
  classical
  have k : ∀ a b c : F2, a ≠ 0 →
      (a + b + c ≠ 0 ∧ a ≠ 0) ∨ (a ≠ 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ c ≠ 0) := by decide
  unfold ov hammingNorm
  calc #{p | x p ≠ 0} ≤ #((Finset.univ.filter fun p => (x + r + o) p ≠ 0 ∧ x p ≠ 0) ∪
        (Finset.univ.filter fun p => x p ≠ 0 ∧ r p ≠ 0) ∪
        (Finset.univ.filter fun p => x p ≠ 0 ∧ o p ≠ 0)) := by
        refine Finset.card_le_card fun p hp => ?_
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Pi.add_apply, or_assoc] at hp ⊢
        exact k _ _ _ hp
    _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

theorem colSupp_zero : colSupp (0 : ι₁ × ι₂ → F2) = ∅ :=
  Finset.filter_eq_empty_iff.2 fun _ _ => not_not.2 rfl

theorem rowSupp_zero : rowSupp (0 : ι₁ × ι₂ → F2) = ∅ :=
  Finset.filter_eq_empty_iff.2 fun _ _ => not_not.2 rfl

end Overlap

/-! ### Decompositions -/

variable (CA CB) in
/-- A **line decomposition** of `Z`: `Z = C₀ + C₁ + R₀ + R₁`, columns of family `i` in `Cᵢ`,
rows of family `j` in `Rⱼ`. -/
structure Decomp (Z : Sq A B → F2) where
  /-- The column parts. -/
  C : Bool → Sq A B → F2
  /-- The row parts. -/
  R : Bool → Sq A B → F2
  hC : ∀ i, C i ∈ ColSp CA i
  hR : ∀ j, R j ∈ RowSp CB j
  sum : Z = C false + C true + (R false + R true)

namespace Decomp

variable {Z : Sq A B → F2} (D : Decomp CA CB Z)

/-- The norm: the number of nonzero lines. -/
def norm : ℕ :=
  colCnt false (D.C false) + colCnt true (D.C true) + (rowCnt false (D.R false) +
    rowCnt true (D.R true))

/-- A minimum-norm decomposition. -/
def IsMin : Prop := ∀ D' : Decomp CA CB Z, D.norm ≤ D'.norm

/-- The column part of the own part at the vertex `h` of type `τ`. -/
def cl (τ : Bool × Bool) (h : G) : A × B → F2 := vw τ h (D.C τ.1)

/-- The row part of the own part at the vertex `h` of type `τ`. -/
def rl (τ : Bool × Bool) (h : G) : A × B → F2 := vw τ h (D.R τ.2)

/-- The own part at `h`: the lines through `h`. -/
def own (τ : Bool × Bool) (h : G) : A × B → F2 := D.cl τ h + D.rl τ h

/-- The other part at `h`. -/
def oth (τ : Bool × Bool) (h : G) : A × B → F2 := vw τ h (D.C (!τ.1) + D.R (!τ.2))

/-- The local norm: the number of lines through `h`. -/
def lnorm (τ : Bool × Bool) (h : G) : ℕ := #(colSupp (D.cl τ h)) + #(rowSupp (D.rl τ h))

/-- The active vertices of type `τ`. -/
def act (τ : Bool × Bool) : Finset G := {h | D.own τ h ≠ 0}

omit [Fintype G] in
theorem cl_mem (τ : Bool × Bool) (h : G) : D.cl τ h ∈ productCode CA ⊤ :=
  vw_mem_of_mem_ColSp (D.hC τ.1) τ.2 h

omit [Fintype G] in
theorem rl_mem (τ : Bool × Bool) (h : G) : D.rl τ h ∈ productCode ⊤ CB :=
  vw_mem_of_mem_RowSp (D.hR τ.2) τ.1 h

omit [Fintype G] in
theorem own_mem (τ : Bool × Bool) (h : G) : D.own τ h ∈ dualTensor CA CB :=
  Submodule.add_mem_sup (D.cl_mem τ h) (D.rl_mem τ h)

omit [Fintype G] in
theorem vw_eq (τ : Bool × Bool) (h : G) : vw τ h Z = D.own τ h + D.oth τ h := by
  refine (congrArg (vw τ h) D.sum).trans ?_
  rcases τ with ⟨_ | _, _ | _⟩ <;>
    (funext p; simp only [own, cl, rl, oth, vw_apply, Pi.add_apply, Bool.not_false,
      Bool.not_true]; abel)

theorem sum_lnorm (τ : Bool × Bool) :
    ∑ h, D.lnorm τ h = colCnt τ.1 (D.C τ.1) + rowCnt τ.2 (D.R τ.2) := by
  rcases τ with ⟨i, j⟩
  simp only [lnorm, Finset.sum_add_distrib, cl, rl]
  rw [colCnt_eq i j, rowCnt_eq i j]

theorem sum_lnorm_le_norm (τ : Bool × Bool) : ∑ h, D.lnorm τ h ≤ D.norm := by
  rw [sum_lnorm]
  rcases τ with ⟨_ | _, _ | _⟩ <;> (simp only [norm]; omega)

/-! ### Local minimality -/

/-- Changing the view of a word at one vertex changes a sum of view functionals at that vertex
only. -/
theorem sum_vw_add_plc [DecidableEq G] (f : (A × B → F2) → ℕ) (τ : Bool × Bool) (h : G)
    (x : Sq A B → F2) (y : A × B → F2) :
    ∑ h', f (vw τ h' (x + plc τ h y)) + f (vw τ h x) =
      ∑ h', f (vw τ h' x) + f (vw τ h x + y) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h), ← Finset.add_sum_erase _ _
    (Finset.mem_univ h)]
  have hrest : ∑ h' ∈ Finset.univ.erase h, f (vw τ h' (x + plc τ h y)) =
      ∑ h' ∈ Finset.univ.erase h, f (vw τ h' x) := by
    refine Finset.sum_congr rfl fun h' hh' => ?_
    have hne : h ≠ h' := (Finset.ne_of_mem_erase hh').symm
    rw [vw_add, vw_plc]
    simp [hne]
  rw [hrest, vw_add, vw_plc_self]
  ring

/-- **Moving lines at a vertex.** A splitting `c' + r'` of the own part at `h` can replace the
lines through `h`: this gives a decomposition of the same word, and the norm changes by the change
of the number of lines at `h`. -/
theorem exists_move [DecidableEq G] (τ : Bool × Bool) (h : G) {c' r' : A × B → F2}
    (hc' : c' ∈ productCode CA ⊤) (hr' : r' ∈ productCode ⊤ CB) (he : c' + r' = D.own τ h) :
    ∃ D' : Decomp CA CB Z,
      D'.C = Function.update D.C τ.1 (D.C τ.1 + plc τ h (c' + D.cl τ h)) ∧
      D'.R = Function.update D.R τ.2 (D.R τ.2 + plc τ h (r' + D.rl τ h)) ∧
      D'.norm + D.lnorm τ h = D.norm + (#(colSupp c') + #(rowSupp r')) := by
  rcases τ with ⟨i, j⟩
  have hdc : c' + D.cl (i, j) h ∈ productCode CA ⊤ := Submodule.add_mem _ hc' (D.cl_mem _ h)
  have hdr : r' + D.rl (i, j) h ∈ productCode ⊤ CB := Submodule.add_mem _ hr' (D.rl_mem _ h)
  have hsum0 : (c' + D.cl (i, j) h) + (r' + D.rl (i, j) h) = 0 := by
    have : (c' + D.cl (i, j) h) + (r' + D.rl (i, j) h) = (c' + r') + D.own (i, j) h := by
      simp only [own]; abel
    rw [this, he, add_self_F2]
  have hz : plc (i, j) h (c' + D.cl (i, j) h) + plc (i, j) h (r' + D.rl (i, j) h) = 0 := by
    rw [← map_add, hsum0, map_zero]
  obtain ⟨D', hD'C, hD'R⟩ : ∃ D' : Decomp CA CB Z,
      D'.C = Function.update D.C i (D.C i + plc (i, j) h (c' + D.cl (i, j) h)) ∧
      D'.R = Function.update D.R j (D.R j + plc (i, j) h (r' + D.rl (i, j) h)) := by
    refine ⟨{ C := Function.update D.C i (D.C i + plc (i, j) h (c' + D.cl (i, j) h))
              R := Function.update D.R j (D.R j + plc (i, j) h (r' + D.rl (i, j) h))
              hC := fun i' => ?_
              hR := fun j' => ?_
              sum := ?_ }, rfl, rfl⟩
    · rcases eq_or_ne i' i with rfl | hi
      · rw [Function.update_self]
        exact Submodule.add_mem _ (D.hC _) (plc_mem_ColSp h hdc)
      · rw [Function.update_of_ne hi]; exact D.hC i'
    · rcases eq_or_ne j' j with rfl | hj
      · rw [Function.update_self]
        exact Submodule.add_mem _ (D.hR _) (plc_mem_RowSp h hdr)
      · rw [Function.update_of_ne hj]; exact D.hR j'
    · refine D.sum.trans ?_
      cases i <;> cases j <;>
        (simp only [Function.update_self, ne_eq, Bool.false_eq_true, not_false_eq_true,
            Function.update_of_ne, Bool.true_eq_false]
         linear_combination -hz)
  refine ⟨D', hD'C, hD'R, ?_⟩
  have hcol : colCnt i (D.C i + plc (i, j) h (c' + D.cl (i, j) h)) + #(colSupp (D.cl (i, j) h)) =
      colCnt i (D.C i) + #(colSupp c') := by
    rw [colCnt_eq i j, colCnt_eq i j]
    have := sum_vw_add_plc (fun y => #(colSupp y)) (i, j) h (D.C i) (c' + D.cl (i, j) h)
    have e : vw (i, j) h (D.C i) + (c' + D.cl (i, j) h) = c' := by
      simp only [cl]; rw [add_comm c', ← add_assoc, add_self_F2, zero_add]
    rw [e] at this
    exact this
  have hrow : rowCnt j (D.R j + plc (i, j) h (r' + D.rl (i, j) h)) + #(rowSupp (D.rl (i, j) h)) =
      rowCnt j (D.R j) + #(rowSupp r') := by
    rw [rowCnt_eq i j, rowCnt_eq i j]
    have := sum_vw_add_plc (fun y => #(rowSupp y)) (i, j) h (D.R j) (r' + D.rl (i, j) h)
    have e : vw (i, j) h (D.R j) + (r' + D.rl (i, j) h) = r' := by
      simp only [rl]; rw [add_comm r', ← add_assoc, add_self_F2, zero_add]
    rw [e] at this
    exact this
  simp only [norm, lnorm, hD'C, hD'R]
  cases i <;> cases j <;>
    (simp only [Function.update_self, ne_eq, Bool.false_eq_true, not_false_eq_true,
        Function.update_of_ne, Bool.true_eq_false]; omega)

/-- **Local minimality**: at every vertex, the lines through it are a splitting of its own part
with as few lines as possible. -/
def IsLocMin : Prop := ∀ (τ : Bool × Bool) (h : G) (c' r' : A × B → F2),
  c' ∈ productCode CA ⊤ → r' ∈ productCode ⊤ CB → c' + r' = D.own τ h →
    D.lnorm τ h ≤ #(colSupp c') + #(rowSupp r')

variable {D} in
/-- **A minimum-norm decomposition is locally minimal.** -/
theorem IsMin.isLocMin (hD : D.IsMin) : D.IsLocMin := by
  classical
  intro τ h c' r' hc' hr' he
  obtain ⟨D', -, -, hn⟩ := D.exists_move τ h hc' hr' he
  have := hD D'
  omega

omit [Fintype G] in
theorem lnorm_eq_zero_of_own (hD : D.IsLocMin) {τ : Bool × Bool} {h : G} (h0 : D.own τ h = 0) :
    D.lnorm τ h = 0 := by
  have := hD τ h 0 0 (Submodule.zero_mem _) (Submodule.zero_mem _) (by rw [h0, add_zero])
  simp only [colSupp_zero, rowSupp_zero, Finset.card_empty] at this
  omega

omit [Fintype G] in
theorem one_le_lnorm {τ : Bool × Bool} {h : G} (hh : D.own τ h ≠ 0) : 1 ≤ D.lnorm τ h := by
  by_contra h0
  push Not at h0
  have hl : D.lnorm τ h = 0 := by omega
  apply hh
  simp only [lnorm, Nat.add_eq_zero_iff, Finset.card_eq_zero] at hl
  have hc : D.cl τ h = 0 := by
    funext p
    exact eq_zero_of_not_mem_colSupp (by rw [hl.1]; exact Finset.notMem_empty _) p.1
  have hr : D.rl τ h = 0 := by
    funext p
    exact eq_zero_of_not_mem_rowSupp (by rw [hl.2]; exact Finset.notMem_empty _) p.2
  rw [own, hc, hr, add_zero]

/-- Each active set has at most `norm` vertices. -/
theorem card_act_le (τ : Bool × Bool) : #(D.act τ) ≤ D.norm := by
  calc #(D.act τ) = ∑ h ∈ D.act τ, 1 := by rw [Finset.card_eq_sum_ones]
    _ ≤ ∑ h ∈ D.act τ, D.lnorm τ h := Finset.sum_le_sum fun h hh =>
        D.one_le_lnorm (Finset.mem_filter.1 hh).2
    _ ≤ ∑ h, D.lnorm τ h := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ D.norm := D.sum_lnorm_le_norm τ

omit [Fintype G] in
/-- **Product expansion at a vertex**: `ρ Δ ‖c_v + r_v‖ ≤ |c_v + r_v|` for a locally minimal
decomposition. -/
theorem mul_lnorm_le (hD : D.IsLocMin) {ρ : ℝ} (hρ : 0 ≤ ρ) (hpe : IsProductExpanding CA CB ρ)
    {Δ : ℕ} (hA : A.card = Δ) (hB : B.card = Δ) (τ : Bool × Bool) (h : G) :
    ρ * Δ * D.lnorm τ h ≤ hammingNorm (D.own τ h) := by
  obtain ⟨c', hc', r', hr', he, hle⟩ := hpe _ (D.own_mem τ h)
  have hloc := hD τ h c' r' hc' hr' he.symm
  simp only [Fintype.card_coe, hA, hB] at hle
  calc ρ * Δ * D.lnorm τ h ≤ ρ * Δ * (#(colSupp c') + #(rowSupp r') : ℕ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hloc) (by positivity)
    _ = ρ * (Δ * #(colSupp c') + Δ * #(rowSupp r')) := by push_cast; ring
    _ ≤ _ := hle

/-! ### Transfers between vertices -/

omit [Fintype G] in
/-- The other part at `h` is the own part at the diagonal vertex of the same square. -/
theorem oth_eq_own_diag (τ : Bool × Bool) (h : G) (p : A × B) :
    D.oth τ h p = D.own (diag τ) (lab A B (diag τ) (chart τ h p)) p := by
  have hs := isChart_chart (A := A) (B := B) τ
  have hs' := isChart_chart (A := A) (B := B) (diag τ)
  have e : chart (diag τ) (lab A B (diag τ) (chart τ h p)) p = chart τ h p := by
    have := hs'.eq (chart τ h p)
    rwa [hs.coords] at this
  simp only [oth, own, cl, rl, vw_apply, Pi.add_apply]
  rw [e]
  rfl

omit [Fintype G] in
/-- Along the column `b` of `h`, the other part is the own part of the row neighbour (through
`a`) of the column neighbour (through `b`), a vertex of the diagonal type. -/
theorem oth_eq_own_corner (τ : Bool × Bool) (h : G) (a : A) (b : B) :
    D.oth τ h (a, b) = D.own (diag τ) (rowNbr (flip2 τ) (colNbr τ h b) a) (a, b) := by
  have e1 := chart_flip2 τ h (a, b)
  have e2 := chart_flip1 (flip2 τ) (colNbr τ h b) (a, b)
  have hd : flip1 (flip2 τ) = diag τ := by simp [flip1, flip2, diag]
  rw [hd] at e2
  dsimp only at e1 e2
  simp only [oth, own, cl, rl, vw_apply, Pi.add_apply]
  rw [e2, e1]
  rfl

omit [Fintype G] in
/-- Along the row `a` of `h`, the other part is the own part of the column neighbour (through
`b`) of the row neighbour (through `a`). -/
theorem oth_eq_own_corner' (τ : Bool × Bool) (h : G) (a : A) (b : B) :
    D.oth τ h (a, b) = D.own (diag τ) (colNbr (flip1 τ) (rowNbr τ h a) b) (a, b) := by
  have e1 := chart_flip1 τ h (a, b)
  have e2 := chart_flip2 (flip1 τ) (rowNbr τ h a) (a, b)
  have hd : flip2 (flip1 τ) = diag τ := by simp [flip1, flip2, diag]
  rw [hd] at e2
  dsimp only at e1 e2
  simp only [oth, own, cl, rl, vw_apply, Pi.add_apply]
  rw [e2, e1]
  rfl

omit [Fintype G] in
/-- The column `b` of `h` is the column `b` of its column neighbour. -/
theorem col_cl (τ : Bool × Bool) (h : G) (b : B) :
    col (D.cl τ h) b = col (D.cl (flip2 τ) (colNbr τ h b)) b := by
  simp only [cl]
  rw [col_vw]
  rfl

omit [Fintype G] in
/-- The row `a` of `h` is the row `a` of its row neighbour. -/
theorem row_rl (τ : Bool × Bool) (h : G) (a : A) :
    row (D.rl τ h) a = row (D.rl (flip1 τ) (rowNbr τ h a)) a := by
  simp only [rl]
  rw [row_vw]
  rfl

end Decomp

/-! ### The stalled decoder (Lemma 14) -/

variable [DecidableEq G]

variable (CA CB) in
/-- No nonzero local dual-tensor flip lowers the weight of `Z` by `(1 - ε)` times its own
weight. -/
def Stalled (Z : Sq A B → F2) (ε : ℝ) : Prop :=
  ∀ τ h x, x ∈ dualTensor CA CB → x ≠ 0 →
    (hammingNorm Z : ℝ) - hammingNorm (Z + plc τ h x) < (1 - ε) * hammingNorm x

/-- In a stalled state, `2 ov(Z_v, x) < (2 - ε) |x|` for every local dual-tensor word. -/
theorem Stalled.ov_lt {Z : Sq A B → F2} {ε : ℝ} (hs : Stalled CA CB Z ε) (τ : Bool × Bool)
    (h : G) {x : A × B → F2} (hx : x ∈ dualTensor CA CB) (hx0 : x ≠ 0) :
    2 * (ov (vw τ h Z) x : ℝ) < (2 - ε) * hammingNorm x := by
  have h1 := hs τ h x hx hx0
  have h2 := hammingNorm_add_plc τ h Z x
  have h3 := hammingNorm_add_add_ov (vw τ h Z) x
  have h2' : (hammingNorm (Z + plc τ h x) : ℝ) + hammingNorm (vw τ h Z) =
      hammingNorm Z + hammingNorm (vw τ h Z + x) := by exact_mod_cast h2
  have h3' : (hammingNorm (vw τ h Z + x) : ℝ) + 2 * ov (vw τ h Z) x =
      hammingNorm (vw τ h Z) + hammingNorm x := by exact_mod_cast h3
  linarith

namespace Decomp

variable {Z : Sq A B → F2} (D : Decomp CA CB Z)

/-- **Lemma 14, own part**: in a stalled state, `ε |y_v| < 2 ov(y_v, o_v)` at an active vertex.
-/
theorem stall_own {ε : ℝ} (hs : Stalled CA CB Z ε) {τ : Bool × Bool} {h : G}
    (h0 : D.own τ h ≠ 0) :
    ε * hammingNorm (D.own τ h) < 2 * ov (D.own τ h) (D.oth τ h) := by
  have h1 := hs.ov_lt τ h (D.own_mem τ h) h0
  rw [D.vw_eq τ h] at h1
  have h2 := ov_add_self (D.own τ h) (D.oth τ h)
  have h2' : (ov (D.own τ h + D.oth τ h) (D.own τ h) : ℝ) + ov (D.own τ h) (D.oth τ h) =
      hammingNorm (D.own τ h) := by exact_mod_cast h2
  linarith

end Decomp

end QuantumTanner
