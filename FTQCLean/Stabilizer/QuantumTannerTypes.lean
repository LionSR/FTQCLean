/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerMismatch
import FTQCLean.Classical.ProductExpansion

/-!
# The four vertex types of the left-right Cayley complex, uniformly

The decoder of quantum Tanner codes treats the four vertex types `00`, `10`, `01`, `11` on an
equal footing. This file indexes them by `τ : Bool × Bool` and describes the geometry uniformly:

* every type has a labelling `lab τ` of the squares and a chart `chart τ` (`isChart_chart`);
* **rows flip the first bit**: the row `a` at the vertex `h` of type `τ` is the row `a` at the
  vertex `rowNbr τ h a` of type `flip1 τ` (`chart_flip1`);
* **columns flip the second bit**: the column `b` at `h` is the column `b` at `colNbr τ h b` of
  type `flip2 τ` (`chart_flip2`).

So the columns come in two families, `i = 0` (shared by types `00`, `01`) and `i = 1` (types `10`,
`11`). The rows also come in two families, `j = 0` (types `00`, `10`) and `j = 1` (types `01`,
`11`). `ColSp i` is the space of words that are sums of columns of family `i` carrying
`C_A`-codewords. `RowSp j` is the same for rows of family `j` carrying `C_B`-codewords. The
number of nonzero columns (`colCnt`) can be read at either type of the family (`colCnt_eq`).
The same holds for rows (`rowCnt_eq`).

The expander mixing lemma holds uniformly for the row graphs (`card_row_le`), the column graphs
(`card_col_le`) and the diagonal square graphs between `τ` and `diag τ` (`card_diag_le`).
-/

open Finset LinearCode

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}

/-! ### Types, labels, charts -/

/-- Flip the first bit of a vertex type: the row neighbour type. -/
def flip1 (τ : Bool × Bool) : Bool × Bool := (!τ.1, τ.2)

/-- Flip the second bit of a vertex type: the column neighbour type. -/
def flip2 (τ : Bool × Bool) : Bool × Bool := (τ.1, !τ.2)

/-- The diagonal type: both bits flipped. -/
def diag (τ : Bool × Bool) : Bool × Bool := (!τ.1, !τ.2)

theorem flip1_flip1 (τ : Bool × Bool) : flip1 (flip1 τ) = τ := by simp [flip1]
theorem flip2_flip2 (τ : Bool × Bool) : flip2 (flip2 τ) = τ := by simp [flip2]
theorem diag_diag (τ : Bool × Bool) : diag (diag τ) = τ := by simp [diag]

variable (A B) in
/-- The labelling of the squares by the vertices of type `τ`. -/
def lab : Bool × Bool → Sq A B → G
  | (false, false) => L00 A B
  | (true, false) => L10 A B
  | (false, true) => L01 A B
  | (true, true) => L11 A B

/-- The chart of the vertices of type `τ`. -/
def chart : Bool × Bool → G → A × B → Sq A B
  | (false, false) => sq00
  | (true, false) => sq10
  | (false, true) => sq01
  | (true, true) => sq11

omit [Fintype G] [DecidableEq G] in
theorem isChart_chart : ∀ τ : Bool × Bool, IsChart (lab A B τ) (chart τ)
  | (false, false) => isChart_00
  | (true, false) => isChart_10
  | (false, true) => isChart_01
  | (true, true) => isChart_11

/-- The row neighbour: the vertex of type `flip1 τ` sharing the row `a` of `h`. -/
def rowNbr (τ : Bool × Bool) (h : G) (a : A) : G := bif τ.1 then (a : G)⁻¹ * h else a * h

/-- The column neighbour: the vertex of type `flip2 τ` sharing the column `b` of `h`. -/
def colNbr (τ : Bool × Bool) (h : G) (b : B) : G := bif τ.2 then h * (b : G)⁻¹ else h * b

omit [Fintype G] [DecidableEq G] in
theorem rowNbr_rowNbr (τ : Bool × Bool) (h : G) (a : A) :
    rowNbr (flip1 τ) (rowNbr τ h a) a = h := by
  rcases τ with ⟨_ | _, _ | _⟩ <;> simp [rowNbr, flip1]

omit [Fintype G] [DecidableEq G] in
theorem colNbr_colNbr (τ : Bool × Bool) (h : G) (b : B) :
    colNbr (flip2 τ) (colNbr τ h b) b = h := by
  rcases τ with ⟨_ | _, _ | _⟩ <;> simp [colNbr, flip2]

omit [Fintype G] [DecidableEq G] in
theorem lab_flip1 (τ : Bool × Bool) (q : Sq A B) :
    lab A B (flip1 τ) q = rowNbr τ (lab A B τ q) q.2.1 := by
  rcases τ with ⟨_ | _, _ | _⟩ <;>
    simp [lab, flip1, rowNbr, L00, L10, L01, L11, mul_assoc]

omit [Fintype G] [DecidableEq G] in
theorem lab_flip2 (τ : Bool × Bool) (q : Sq A B) :
    lab A B (flip2 τ) q = colNbr τ (lab A B τ q) q.2.2 := by
  rcases τ with ⟨_ | _, _ | _⟩ <;>
    simp [lab, flip2, colNbr, L00, L10, L01, L11, mul_assoc]

omit [Fintype G] [DecidableEq G] in
/-- The square `(a, b)` of `h` is the square `(a, b)` of the row neighbour through `a`. -/
theorem chart_flip1 (τ : Bool × Bool) (h : G) (p : A × B) :
    chart (flip1 τ) (rowNbr τ h p.1) p = chart τ h p := by
  have hs := isChart_chart (A := A) (B := B) τ
  have hs' := isChart_chart (A := A) (B := B) (flip1 τ)
  set q := chart τ h p
  have hl : lab A B (flip1 τ) q = rowNbr τ h p.1 := by
    rw [lab_flip1, hs.label]
    congr 1
    exact congrArg Prod.fst (hs.coords h p)
  have := hs'.eq q
  rw [hl, hs.coords] at this
  exact this

omit [Fintype G] [DecidableEq G] in
/-- The square `(a, b)` of `h` is the square `(a, b)` of the column neighbour through `b`. -/
theorem chart_flip2 (τ : Bool × Bool) (h : G) (p : A × B) :
    chart (flip2 τ) (colNbr τ h p.2) p = chart τ h p := by
  have hs := isChart_chart (A := A) (B := B) τ
  have hs' := isChart_chart (A := A) (B := B) (flip2 τ)
  set q := chart τ h p
  have hl : lab A B (flip2 τ) q = colNbr τ h p.2 := by
    rw [lab_flip2, hs.label]
    congr 1
    exact congrArg Prod.snd (hs.coords h p)
  have := hs'.eq q
  rw [hl, hs.coords] at this
  exact this

/-! ### Views and placements -/

/-- The local view at the vertex `h` of type `τ`. -/
def vw (τ : Bool × Bool) (h : G) (x : Sq A B → F2) : A × B → F2 := view (chart τ) h x

omit [Fintype G] [DecidableEq G] in
theorem vw_apply (τ : Bool × Bool) (h : G) (x : Sq A B → F2) (p : A × B) :
    vw τ h x p = x (chart τ h p) := rfl

omit [Fintype G] [DecidableEq G] in
theorem vw_add (τ : Bool × Bool) (h : G) (x y : Sq A B → F2) :
    vw τ h (x + y) = vw τ h x + vw τ h y := rfl

omit [Fintype G] [DecidableEq G] in
theorem vw_zero (τ : Bool × Bool) (h : G) : vw τ h (0 : Sq A B → F2) = 0 := rfl

omit [Fintype G] [DecidableEq G] in
theorem row_vw (τ : Bool × Bool) (h : G) (x : Sq A B → F2) (a : A) :
    row (vw τ h x) a = row (vw (flip1 τ) (rowNbr τ h a) x) a := by
  funext b
  simp only [row, vw_apply]
  exact congrArg x (chart_flip1 τ h (a, b)).symm

omit [Fintype G] [DecidableEq G] in
theorem col_vw (τ : Bool × Bool) (h : G) (x : Sq A B → F2) (b : B) :
    col (vw τ h x) b = col (vw (flip2 τ) (colNbr τ h b) x) b := by
  funext a
  simp only [col, vw_apply]
  exact congrArg x (chart_flip2 τ h (a, b)).symm

/-- Placement at the vertex `h` of type `τ`. -/
def plc (τ : Bool × Bool) (h : G) : (A × B → F2) →ₗ[F2] (Sq A B → F2) := place (lab A B τ) h

omit [Fintype G] in
theorem vw_plc (τ : Bool × Bool) (h h' : G) (c : A × B → F2) :
    vw τ h' (plc τ h c) = if h = h' then c else 0 := by
  funext p
  simp only [vw_apply, plc, place_apply, (isChart_chart τ).label, (isChart_chart τ).coords]
  by_cases hh : h = h'
  · subst hh; simp
  · simp [hh, Ne.symm hh]

omit [Fintype G] in
theorem vw_plc_self (τ : Bool × Bool) (h : G) (c : A × B → F2) : vw τ h (plc τ h c) = c := by
  rw [vw_plc]; simp

theorem sum_plc_vw (τ : Bool × Bool) (x : Sq A B → F2) : ∑ h, plc τ h (vw τ h x) = x :=
  sum_place_view (isChart_chart τ) x

theorem hammingNorm_plc (τ : Bool × Bool) (h : G) (c : A × B → F2) :
    hammingNorm (plc τ h c) = hammingNorm c :=
  hammingNorm_place (isChart_chart τ) h c

omit [DecidableEq G] in
theorem sum_hammingNorm_vw (τ : Bool × Bool) (x : Sq A B → F2) :
    ∑ h, hammingNorm (vw τ h x) = hammingNorm x :=
  sum_univ_hammingNorm_view (isChart_chart τ) x

theorem hammingNorm_add_plc (τ : Bool × Bool) (h : G) (x : Sq A B → F2) (c : A × B → F2) :
    hammingNorm (x + plc τ h c) + hammingNorm (vw τ h x) =
      hammingNorm x + hammingNorm (vw τ h x + c) := by
  have := hammingNorm_sub_place (isChart_chart τ) h x c
  have e1 : x - place (lab A B τ) h c = x + plc τ h c := by
    funext q; simp [plc, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  have e2 : view (chart τ) h x - c = vw τ h x + c := by
    funext p; simp [vw, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  rw [e1, e2] at this
  exact this

/-! ### Column and row spaces -/

variable (CA : LinearCode F2 A) (CB : LinearCode F2 B)

/-- The words that are sums of columns of family `i` carrying `C_A`-codewords. -/
def ColSp (i : Bool) : Submodule F2 (Sq A B → F2) where
  carrier := {w | ∀ h, vw (i, false) h w ∈ productCode CA ⊤}
  add_mem' hx hy h := by rw [vw_add]; exact Submodule.add_mem _ (hx h) (hy h)
  zero_mem' h := by rw [vw_zero]; exact Submodule.zero_mem _
  smul_mem' a x hx h := Submodule.smul_mem _ a (hx h)

/-- The words that are sums of rows of family `j` carrying `C_B`-codewords. -/
def RowSp (j : Bool) : Submodule F2 (Sq A B → F2) where
  carrier := {w | ∀ h, vw (false, j) h w ∈ productCode ⊤ CB}
  add_mem' hx hy h := by rw [vw_add]; exact Submodule.add_mem _ (hx h) (hy h)
  zero_mem' h := by rw [vw_zero]; exact Submodule.zero_mem _
  smul_mem' a x hx h := Submodule.smul_mem _ a (hx h)

variable {CA CB}

omit [Group G] [Fintype G] [DecidableEq G] in
theorem mem_productCode_top_iff {c : A × B → F2} :
    c ∈ productCode CA ⊤ ↔ ∀ b, col c b ∈ CA :=
  ⟨fun h => h.2, fun h => ⟨fun _ => Submodule.mem_top, h⟩⟩

omit [Group G] [Fintype G] [DecidableEq G] in
theorem mem_top_productCode_iff {c : A × B → F2} :
    c ∈ productCode ⊤ CB ↔ ∀ a, row c a ∈ CB :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ => Submodule.mem_top⟩⟩

omit [Fintype G] [DecidableEq G] in
/-- A word of `ColSp i` has column-code views at every vertex of both types of the family. -/
theorem vw_mem_of_mem_ColSp {i : Bool} {w : Sq A B → F2} (hw : w ∈ ColSp CA i) (j : Bool)
    (h : G) : vw (i, j) h w ∈ productCode CA ⊤ := by
  cases j
  · exact hw h
  · rw [mem_productCode_top_iff]
    intro b
    rw [col_vw]
    exact (mem_productCode_top_iff.1 (hw _)) b

omit [Fintype G] [DecidableEq G] in
theorem vw_mem_of_mem_RowSp {j : Bool} {w : Sq A B → F2} (hw : w ∈ RowSp CB j) (i : Bool)
    (h : G) : vw (i, j) h w ∈ productCode ⊤ CB := by
  cases i
  · exact hw h
  · rw [mem_top_productCode_iff]
    intro a
    rw [row_vw]
    exact (mem_top_productCode_iff.1 (hw _)) a

omit [Fintype G] [DecidableEq G] in
theorem mem_ColSp_of_vw {i : Bool} {w : Sq A B → F2} (j : Bool)
    (hw : ∀ h, vw (i, j) h w ∈ productCode CA ⊤) : w ∈ ColSp CA i := by
  cases j
  · exact hw
  · intro h
    rw [mem_productCode_top_iff]
    intro b
    have := col_vw (i, false) h w b
    rw [this]
    exact (mem_productCode_top_iff.1 (hw _)) b

omit [Fintype G] [DecidableEq G] in
theorem mem_RowSp_of_vw {j : Bool} {w : Sq A B → F2} (i : Bool)
    (hw : ∀ h, vw (i, j) h w ∈ productCode ⊤ CB) : w ∈ RowSp CB j := by
  cases i
  · exact hw
  · intro h
    rw [mem_top_productCode_iff]
    intro a
    have := row_vw (false, j) h w a
    rw [this]
    exact (mem_top_productCode_iff.1 (hw _)) a

omit [Fintype G] in
/-- A column-code array placed at a vertex of the family lies in the column space. -/
theorem plc_mem_ColSp {i j : Bool} (h : G) {c : A × B → F2} (hc : c ∈ productCode CA ⊤) :
    plc (i, j) h c ∈ ColSp CA i := by
  refine mem_ColSp_of_vw j fun h' => ?_
  rw [vw_plc]
  split_ifs
  · exact hc
  · exact Submodule.zero_mem _

omit [Fintype G] in
theorem plc_mem_RowSp {i j : Bool} (h : G) {c : A × B → F2} (hc : c ∈ productCode ⊤ CB) :
    plc (i, j) h c ∈ RowSp CB j := by
  refine mem_RowSp_of_vw i fun h' => ?_
  rw [vw_plc]
  split_ifs
  · exact hc
  · exact Submodule.zero_mem _

/-! ### Counting lines -/

/-- The number of nonzero columns of a word in family `i`. -/
def colCnt (i : Bool) (w : Sq A B → F2) : ℕ := ∑ h, #(colSupp (vw (i, false) h w))

/-- The number of nonzero rows of a word in family `j`. -/
def rowCnt (j : Bool) (w : Sq A B → F2) : ℕ := ∑ h, #(rowSupp (vw (false, j) h w))

omit [DecidableEq G] in
theorem sum_card_colSupp (τ : Bool × Bool) (w : Sq A B → F2) :
    ∑ h, #(colSupp (vw τ h w)) = #{p : G × B | col (vw τ p.1 w) p.2 ≠ 0} := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [colSupp, Finset.card_filter]

omit [DecidableEq G] in
theorem sum_card_rowSupp (τ : Bool × Bool) (w : Sq A B → F2) :
    ∑ h, #(rowSupp (vw τ h w)) = #{p : G × A | row (vw τ p.1 w) p.2 ≠ 0} := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [rowSupp, Finset.card_filter]

omit [DecidableEq G] in
/-- The columns can be counted from either type of the family. -/
theorem sum_card_colSupp_flip2 (τ : Bool × Bool) (w : Sq A B → F2) :
    ∑ h, #(colSupp (vw (flip2 τ) h w)) = ∑ h, #(colSupp (vw τ h w)) := by
  rw [sum_card_colSupp, sum_card_colSupp]
  refine Finset.card_nbij' (fun p => (colNbr (flip2 τ) p.1 p.2, p.2))
    (fun p => (colNbr τ p.1 p.2, p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    have hp := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    rwa [col_vw (flip2 τ), flip2_flip2] at hp
  · intro p hp
    have hp := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    rwa [col_vw τ] at hp
  · intro p _
    have := colNbr_colNbr (flip2 τ) p.1 p.2
    rw [flip2_flip2] at this
    simp [this]
  · intro p _
    simp [colNbr_colNbr]

omit [DecidableEq G] in
theorem sum_card_rowSupp_flip1 (τ : Bool × Bool) (w : Sq A B → F2) :
    ∑ h, #(rowSupp (vw (flip1 τ) h w)) = ∑ h, #(rowSupp (vw τ h w)) := by
  rw [sum_card_rowSupp, sum_card_rowSupp]
  refine Finset.card_nbij' (fun p => (rowNbr (flip1 τ) p.1 p.2, p.2))
    (fun p => (rowNbr τ p.1 p.2, p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    have hp := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    rwa [row_vw (flip1 τ), flip1_flip1] at hp
  · intro p hp
    have hp := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    rwa [row_vw τ] at hp
  · intro p _
    have := rowNbr_rowNbr (flip1 τ) p.1 p.2
    rw [flip1_flip1] at this
    simp [this]
  · intro p _
    simp [rowNbr_rowNbr]

omit [DecidableEq G] in
theorem colCnt_eq (i j : Bool) (w : Sq A B → F2) :
    colCnt i w = ∑ h, #(colSupp (vw (i, j) h w)) := by
  cases j
  · rfl
  · exact (sum_card_colSupp_flip2 (i, false) w).symm

omit [DecidableEq G] in
theorem rowCnt_eq (i j : Bool) (w : Sq A B → F2) :
    rowCnt j w = ∑ h, #(rowSupp (vw (i, j) h w)) := by
  cases i
  · rfl
  · exact (sum_card_rowSupp_flip1 (false, j) w).symm

/-! ### Mixing, uniformly -/

section Mixing

variable {lamA lamB : ℝ}

/-- **Mixing for the row graphs**: edges `h → rowNbr τ h a` between `P` and `Q`. -/
theorem card_row_le (hlamA : 0 ≤ lamA)
    (hA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (τ : Bool × Bool) (P Q : Finset G) :
    (#{e : G × A | e.1 ∈ P ∧ rowNbr τ e.1 e.2 ∈ Q} : ℝ) ≤
      A.card * P.card * Q.card / Fintype.card G + lamA * √(P.card * Q.card) := by
  rcases τ with ⟨_ | _, _⟩
  · exact card_rowL_le hlamA hA P Q
  · exact card_rowR_le hlamA hA P Q

/-- **Mixing for the column graphs**: edges `h → colNbr τ h b` between `P` and `Q`. -/
theorem card_col_le (hlamB : 0 ≤ lamB)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (τ : Bool × Bool) (P Q : Finset G) :
    (#{e : G × B | e.1 ∈ P ∧ colNbr τ e.1 e.2 ∈ Q} : ℝ) ≤
      B.card * P.card * Q.card / Fintype.card G + lamB * √(P.card * Q.card) := by
  rcases τ with ⟨_, _ | _⟩
  · exact card_colL_le hlamB hB P Q
  · exact card_colR_le hlamB hB P Q

/-- **Mixing for the diagonal square graphs** between `τ` and `diag τ`. -/
theorem card_diag_le (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB)
    (hA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (τ : Bool × Bool) (P Q : Finset G) :
    (#{q : Sq A B | lab A B τ q ∈ P ∧ lab A B (diag τ) q ∈ Q} : ℝ) ≤
      A.card * B.card * P.card * Q.card / Fintype.card G +
        lamA * lamB * √(P.card * Q.card) := by
  have swap : ∀ (L L' : Sq A B → G),
      (#{q : Sq A B | L q ∈ P ∧ L' q ∈ Q} : ℝ) = #{q : Sq A B | L' q ∈ Q ∧ L q ∈ P} := by
    intro L L'
    congr 2
    ext q; simp [and_comm]
  have e : ∀ x y : ℝ, A.card * B.card * x * y / Fintype.card G + lamA * lamB * √(x * y) =
      A.card * B.card * y * x / Fintype.card G + lamA * lamB * √(y * x) := by
    intro x y; rw [mul_comm x y, mul_right_comm _ y x]
  rcases τ with ⟨_ | _, _ | _⟩
  · exact card_square_le' hlamA hlamB hA hB P Q
  · change (#{q : Sq A B | L01 A B q ∈ P ∧ L10 A B q ∈ Q} : ℝ) ≤ _
    rw [swap, e]
    exact card_square_le hlamA hlamB hA hB Q P
  · exact card_square_le hlamA hlamB hA hB P Q
  · change (#{q : Sq A B | L11 A B q ∈ P ∧ L00 A B q ∈ Q} : ℝ) ≤ _
    rw [swap, e]
    exact card_square_le' hlamA hlamB hA hB Q P

end Mixing

end QuantumTanner
